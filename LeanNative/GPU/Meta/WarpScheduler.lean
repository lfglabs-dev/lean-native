/-!
# Multi-Warp Work-Stealing Scheduler (`LeanNative.GPU.Meta.WarpScheduler`)

Self-contained model of cooperative multi-warp job dispatch with work-stealing
accounting, per-job step budgets, bounded execution rounds, and conservation /
termination theorems.
-/

namespace LeanNative.GPU.Meta.WarpScheduler

structure WarpJobInit where
  jobId : UInt32
  workSteps : Nat
  stepBudget : Nat
  shouldFail : Bool := false
  deriving Repr, DecidableEq, Inhabited, BEq

structure WarpSlot where
  warpId : UInt32
  jobId : UInt32 := 0
  done : Bool := true
  succeeded : Bool := false
  workLeft : Nat := 0
  stepsUsed : Nat := 0
  stepBudget : Nat := 0
  shouldFail : Bool := false
  jobsTaken : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq

structure CompletedJob where
  warpId : UInt32
  jobId : UInt32
  succeeded : Bool
  stepsUsed : Nat
  deriving Repr, DecidableEq, Inhabited, BEq

structure BatchMetrics where
  totalJobs : Nat := 0
  completedOk : Nat := 0
  completedErr : Nat := 0
  stolenTasks : Nat := 0
  roundsUsed : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq

structure SchedulerState where
  slots : List WarpSlot := []
  nextJobIdx : Nat := 0
  completed : List CompletedJob := []
  metrics : BatchMetrics := {}
  deriving Repr, DecidableEq, Inhabited, BEq

structure ClaimRes where
  slots : List WarpSlot
  nextIdx : Nat
  stolen : Nat
  deriving Repr, DecidableEq, Inhabited, BEq

structure StepAllRes where
  slots : List WarpSlot
  completed : List CompletedJob
  okDelta : Nat
  errDelta : Nat
  deriving Repr, DecidableEq, Inhabited, BEq

def mkIdleSlotsAux (idx count : Nat) : List WarpSlot :=
  match count with
  | 0 => []
  | n + 1 => { warpId := idx.toUInt32, done := true } :: mkIdleSlotsAux (idx + 1) n

def sumJobsTaken (slots : List WarpSlot) : Nat :=
  match slots with
  | [] => 0
  | s :: rest => s.jobsTaken + sumJobsTaken rest

def stealsInSlots (slots : List WarpSlot) : Nat :=
  match slots with
  | [] => 0
  | s :: rest => (s.jobsTaken - 1) + stealsInSlots rest

def allWarpsDone (slots : List WarpSlot) : Bool :=
  slots.all (fun s => s.done)

def claimAux (jobs : List WarpJobInit) (slots : List WarpSlot) (nextIdx stolen : Nat) : ClaimRes :=
  match slots with
  | [] => { slots := [], nextIdx := nextIdx, stolen := stolen }
  | s :: rest =>
    if s.done then
      match jobs[nextIdx]? with
      | none =>
        let r := claimAux jobs rest nextIdx stolen
        { r with slots := s :: r.slots }
      | some job =>
        let stolen1 := if s.jobsTaken ≥ 1 then stolen + 1 else stolen
        let s' : WarpSlot := {
          s with
          jobId := job.jobId, done := false, succeeded := false
          workLeft := job.workSteps, stepsUsed := 0
          stepBudget := job.stepBudget, shouldFail := job.shouldFail
          jobsTaken := s.jobsTaken + 1 }
        let r := claimAux jobs rest (nextIdx + 1) stolen1
        { r with slots := s' :: r.slots }
    else
      let r := claimAux jobs rest nextIdx stolen
      { r with slots := s :: r.slots }

def stepSlot (s : WarpSlot) : WarpSlot × Option CompletedJob :=
  if s.done then
    (s, none)
  else
    match s.workLeft with
    | 0 =>
      let ok := !s.shouldFail
      ({ s with done := true, succeeded := ok },
       some { warpId := s.warpId, jobId := s.jobId, succeeded := ok, stepsUsed := s.stepsUsed })
    | w + 1 =>
      let used' := s.stepsUsed + 1
      if used' ≥ s.stepBudget then
        ({ s with done := true, succeeded := false, workLeft := w, stepsUsed := used' },
         some { warpId := s.warpId, jobId := s.jobId, succeeded := false, stepsUsed := used' })
      else
        ({ s with workLeft := w, stepsUsed := used' }, none)

def stepAllSlots (slots : List WarpSlot) : StepAllRes :=
  match slots with
  | [] => { slots := [], completed := [], okDelta := 0, errDelta := 0 }
  | s :: rest =>
    let (s', done?) := stepSlot s
    let r := stepAllSlots rest
    match done? with
    | none => { r with slots := s' :: r.slots }
    | some cj =>
      if cj.succeeded then
        { slots := s' :: r.slots, completed := cj :: r.completed, okDelta := r.okDelta + 1, errDelta := r.errDelta }
      else
        { slots := s' :: r.slots, completed := cj :: r.completed, okDelta := r.okDelta, errDelta := r.errDelta + 1 }

def roundStep (jobs : List WarpJobInit) (st : SchedulerState) : SchedulerState :=
  let c := claimAux jobs st.slots st.nextJobIdx st.metrics.stolenTasks
  let sr := stepAllSlots c.slots
  { slots := sr.slots
    nextJobIdx := c.nextIdx
    completed := st.completed ++ sr.completed
    metrics := {
      totalJobs := st.metrics.totalJobs
      completedOk := st.metrics.completedOk + sr.okDelta
      completedErr := st.metrics.completedErr + sr.errDelta
      stolenTasks := c.stolen
      roundsUsed := st.metrics.roundsUsed + 1 } }

def runRounds (jobs : List WarpJobInit) (roundsLeft : Nat) (st : SchedulerState) :
    Except String SchedulerState :=
  if st.nextJobIdx ≥ jobs.length && allWarpsDone st.slots then
    .ok st
  else
    match roundsLeft with
    | 0 => .error s!"runWarpBatch: exceeded round budget with {st.completed.length}/{jobs.length} done"
    | r + 1 =>
      let st' := roundStep jobs st
      if st'.nextJobIdx ≥ jobs.length && allWarpsDone st'.slots then
        .ok st'
      else
        runRounds jobs r st'

def runWarpBatch (jobs : List WarpJobInit) (numWarps maxRounds : Nat) :
    Except String SchedulerState :=
  if jobs.isEmpty then
    .ok {}
  else if numWarps == 0 then
    .error "runWarpBatch: numWarps must be > 0 when jobs is non-empty"
  else if maxRounds == 0 then
    .error s!"runWarpBatch: exceeded maxRounds (0) with 0/{jobs.length} jobs completed"
  else
    let initSt : SchedulerState := {
      slots := mkIdleSlotsAux 0 numWarps
      metrics := { totalJobs := jobs.length } }
    runRounds jobs maxRounds initSt

theorem runWarpBatch_empty_and_invalid_bounds (jobs : List WarpJobInit) (numWarps maxRounds : Nat) :
    runWarpBatch [] numWarps maxRounds = .ok {} ∧
    (jobs ≠ [] → (runWarpBatch jobs 0 maxRounds).isOk = false) ∧
    (jobs ≠ [] → 0 < numWarps → (runWarpBatch jobs numWarps 0).isOk = false) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hne
    have hEmp : jobs.isEmpty = false := by cases jobs <;> simp_all
    simp [runWarpBatch, hEmp]; rfl
  · intro hne hpos
    have hEmp : jobs.isEmpty = false := by cases jobs <;> simp_all
    have hNw : (numWarps == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
    simp [runWarpBatch, hEmp, hNw]; rfl

theorem claimAux_conserves_jobs_and_steal_count
    (jobs : List WarpJobInit) (slots : List WarpSlot) (nextIdx stolen : Nat) :
    (claimAux jobs slots nextIdx stolen).slots.length = slots.length ∧
    sumJobsTaken (claimAux jobs slots nextIdx stolen).slots + nextIdx =
      sumJobsTaken slots + (claimAux jobs slots nextIdx stolen).nextIdx ∧
    (claimAux jobs slots nextIdx stolen).stolen + stealsInSlots slots =
      stolen + stealsInSlots (claimAux jobs slots nextIdx stolen).slots ∧
    nextIdx ≤ (claimAux jobs slots nextIdx stolen).nextIdx := by
  induction slots generalizing nextIdx stolen with
  | nil => simp [claimAux, sumJobsTaken, stealsInSlots]
  | cons s rest ih =>
    by_cases hdone : s.done = true
    · cases hjob : jobs[nextIdx]? with
      | none =>
        rcases ih nextIdx stolen with ⟨h1, h2, h3, h4⟩
        simp only [claimAux, hdone, hjob, ite_true, List.length_cons, sumJobsTaken, stealsInSlots]
        exact ⟨by simp [h1], by omega, by omega, h4⟩
      | some job =>
        rcases ih (nextIdx + 1) (if s.jobsTaken ≥ 1 then stolen + 1 else stolen) with ⟨h1, h2, h3, h4⟩
        simp only [claimAux, hdone, hjob, ite_true, List.length_cons, sumJobsTaken, stealsInSlots]
        by_cases hge : s.jobsTaken ≥ 1
        · simp only [hge, ite_true] at h1 h2 h3 h4 ⊢
          refine ⟨by omega, by omega, by omega, by omega⟩
        · simp only [hge, ite_false] at h1 h2 h3 h4 ⊢
          refine ⟨by omega, by omega, by omega, by omega⟩
    · rcases ih nextIdx stolen with ⟨h1, h2, h3, h4⟩
      simp only [claimAux, hdone, Bool.false_eq_true, ite_false, List.length_cons, sumJobsTaken, stealsInSlots]
      exact ⟨by simp [h1], by omega, by omega, h4⟩

theorem stepSlot_progress_and_work_conservation (s : WarpSlot) (hactive : s.done = false) :
    (stepSlot s).1.workLeft + (if (stepSlot s).1.done then 0 else 1) < s.workLeft + 1 ∧
    ((stepSlot s).1.done = true ↔ (stepSlot s).2.isSome = true) ∧
    (0 < s.workLeft → (stepSlot s).1.stepsUsed + (stepSlot s).1.workLeft = s.stepsUsed + s.workLeft) ∧
    (stepSlot s).1.jobsTaken = s.jobsTaken := by
  cases hw : s.workLeft with
  | zero => simp [stepSlot, hactive, hw]
  | succ w =>
    by_cases hbud : s.stepsUsed + 1 ≥ s.stepBudget <;> simp [stepSlot, hactive, hw, hbud] <;> omega

theorem stepAllSlots_preserves_length_jobs_and_counts (slots : List WarpSlot) :
    (stepAllSlots slots).slots.length = slots.length ∧
    sumJobsTaken (stepAllSlots slots).slots = sumJobsTaken slots ∧
    stealsInSlots (stepAllSlots slots).slots = stealsInSlots slots ∧
    (stepAllSlots slots).completed.length = (stepAllSlots slots).okDelta + (stepAllSlots slots).errDelta := by
  induction slots with
  | nil => simp [stepAllSlots, sumJobsTaken, stealsInSlots]
  | cons s rest ih =>
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    have hsJobs : (stepSlot s).1.jobsTaken = s.jobsTaken := by
      cases hd : s.done with
      | true => simp [stepSlot, hd]
      | false => exact (stepSlot_progress_and_work_conservation s hd).2.2.2
    cases hdone : (stepSlot s).2 with
    | none =>
      simp [stepAllSlots, hdone, sumJobsTaken, stealsInSlots, hsJobs, ih1, ih2, ih3, ih4]
    | some cj =>
      cases hok : cj.succeeded with
      | true => simp [stepAllSlots, hdone, hok, sumJobsTaken, stealsInSlots, hsJobs, ih1, ih2, ih3]; omega
      | false => simp [stepAllSlots, hdone, hok, sumJobsTaken, stealsInSlots, hsJobs, ih1, ih2, ih3]; omega

private theorem roundStep_conserves (jobs : List WarpJobInit) (st : SchedulerState)
    (hsum : sumJobsTaken st.slots = st.nextJobIdx)
    (hstl : st.metrics.stolenTasks = stealsInSlots st.slots) :
    (roundStep jobs st).slots.length = st.slots.length ∧
    sumJobsTaken (roundStep jobs st).slots = (roundStep jobs st).nextJobIdx ∧
    (roundStep jobs st).metrics.stolenTasks = stealsInSlots (roundStep jobs st).slots := by
  have hClaim := claimAux_conserves_jobs_and_steal_count jobs st.slots st.nextJobIdx st.metrics.stolenTasks
  have hStep := stepAllSlots_preserves_length_jobs_and_counts (claimAux jobs st.slots st.nextJobIdx st.metrics.stolenTasks).slots
  simp only [roundStep]
  exact ⟨by rw [hStep.1, hClaim.1], by rw [hStep.2.1]; omega, by rw [hStep.2.2.1]; omega⟩

theorem runRounds_conserves_invariants
    (jobs : List WarpJobInit) (rounds : Nat) (st st' : SchedulerState)
    (hok : runRounds jobs rounds st = .ok st')
    (hsum : sumJobsTaken st.slots = st.nextJobIdx)
    (hstl : st.metrics.stolenTasks = stealsInSlots st.slots) :
    st'.slots.length = st.slots.length ∧
    sumJobsTaken st'.slots = st'.nextJobIdx ∧
    st'.metrics.stolenTasks = stealsInSlots st'.slots ∧
    jobs.length ≤ st'.nextJobIdx ∧
    allWarpsDone st'.slots = true := by
  induction rounds generalizing st with
  | zero =>
    by_cases hfin : st.nextJobIdx ≥ jobs.length ∧ allWarpsDone st.slots = true
    · simp [runRounds, hfin] at hok; subst hok; exact ⟨rfl, hsum, hstl, hfin.1, hfin.2⟩
    · simp [runRounds, hfin] at hok
  | succ r ih =>
    by_cases hfin : st.nextJobIdx ≥ jobs.length ∧ allWarpsDone st.slots = true
    · simp [runRounds, hfin] at hok; subst hok; exact ⟨rfl, hsum, hstl, hfin.1, hfin.2⟩
    · simp only [runRounds, hfin, Bool.and_eq_true, decide_eq_true_eq, ite_false] at hok
      have hRS := roundStep_conserves jobs st hsum hstl
      by_cases hfin1 : (roundStep jobs st).nextJobIdx ≥ jobs.length ∧ allWarpsDone (roundStep jobs st).slots = true
      · simp [hfin1] at hok; subst hok; exact ⟨hRS.1, hRS.2.1, hRS.2.2, hfin1.1, hfin1.2⟩
      · simp only [hfin1, ite_false] at hok
        have hrec := ih (roundStep jobs st) hok hRS.2.1 hRS.2.2
        exact ⟨by rw [hrec.1, hRS.1], hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩

end LeanNative.GPU.Meta.WarpScheduler
