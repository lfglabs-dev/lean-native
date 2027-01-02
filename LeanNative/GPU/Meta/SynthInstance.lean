/-!
# Bounded Tabled Typeclass Instance Synthesizer (`LeanNative.GPU.Meta.SynthInstance`)

Self-contained model of bounded tabled backward-chaining typeclass synthesis:
local-context precedence, ground memoization (`.inProgress` / `.solved` /
`.failed`), non-poisoning cycle rollback, and fuel-termination theorems.
-/

namespace LeanNative.GPU.Meta.SynthInstance

inductive SynthMemoEntry where
  | inProgress
  | solved (proofId : UInt32)
  | failed
  deriving Repr, DecidableEq, Inhabited, BEq

structure SynthTable where
  entries : List (UInt64 × SynthMemoEntry) := []
  deriving Repr, DecidableEq, Inhabited, BEq

structure GoalTerm where
  key      : UInt64
  classId  : UInt32
  isGround : Bool := true
  deriving Repr, DecidableEq, Inhabited, BEq

structure LocalInst where
  fvarId  : UInt32
  classId : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq

structure InstanceRule where
  declId   : UInt32
  classId  : UInt32
  premises : List GoalTerm := []
  priority : UInt32 := 1000
  deriving Repr, DecidableEq, Inhabited, BEq

inductive SynthProof where
  | localFVar (fvarId : UInt32)
  | cached (proofId : UInt32)
  | ruleApp (declId : UInt32) (subCount : Nat)
  deriving Repr, DecidableEq, Inhabited, BEq

inductive SynthOutcome where
  | solved (proof : SynthProof)
  | failed (hitCycle : Bool)
  | outOfFuel
  deriving Repr, DecidableEq, Inhabited, BEq

def SynthProof.tagId (p : SynthProof) : UInt32 :=
  match p with
  | .localFVar id => id
  | .cached id => id
  | .ruleApp id _ => id

def lookupAux (entries : List (UInt64 × SynthMemoEntry)) (k : UInt64) : Option SynthMemoEntry :=
  match entries with
  | [] => none
  | (k', v) :: rest => if k' == k then some v else lookupAux rest k

def eraseAux (entries : List (UInt64 × SynthMemoEntry)) (k : UInt64) :
    List (UInt64 × SynthMemoEntry) :=
  match entries with
  | [] => []
  | (k', v) :: rest => if k' == k then eraseAux rest k else (k', v) :: eraseAux rest k

def SynthTable.lookup (tbl : SynthTable) (k : UInt64) : Option SynthMemoEntry :=
  lookupAux tbl.entries k

def SynthTable.erase (tbl : SynthTable) (k : UInt64) : SynthTable :=
  { entries := eraseAux tbl.entries k }

def SynthTable.insert (tbl : SynthTable) (k : UInt64) (v : SynthMemoEntry) : SynthTable :=
  { entries := (k, v) :: eraseAux tbl.entries k }

def findLocal (lctx : List LocalInst) (cid : UInt32) : Option UInt32 :=
  match lctx with
  | [] => none
  | inst :: rest => if inst.classId == cid then some inst.fvarId else findLocal rest cid

def rulesForClass (rules : List InstanceRule) (cid : UInt32) : List InstanceRule :=
  rules.filter (fun r => r.classId == cid)

def synthPremises
    (synthSub : SynthTable → GoalTerm → SynthTable × SynthOutcome)
    (tbl : SynthTable) (premises : List GoalTerm) (count : Nat) :
    SynthTable × Option Nat × Bool × Bool :=
  match premises with
  | [] => (tbl, some count, false, false)
  | g :: rest =>
    let (tbl1, out) := synthSub tbl g
    match out with
    | .solved _ => synthPremises synthSub tbl1 rest (count + 1)
    | .failed cyc => (tbl1, none, cyc, false)
    | .outOfFuel => (tbl1, none, false, true)

def tryCandidates
    (synthSub : SynthTable → GoalTerm → SynthTable × SynthOutcome)
    (tbl : SynthTable) (cands : List InstanceRule) (anyCycle anyOOF : Bool) :
    SynthTable × Option SynthProof × Bool × Bool :=
  match cands with
  | [] => (tbl, none, anyCycle, anyOOF)
  | rule :: rest =>
    let (tbl1, subCount?, cyc, oof) := synthPremises synthSub tbl rule.premises 0
    match subCount? with
    | some n => (tbl1, some (.ruleApp rule.declId n), anyCycle || cyc, anyOOF || oof)
    | none => tryCandidates synthSub tbl1 rest (anyCycle || cyc) (anyOOF || oof)

def synthCore (lctx : List LocalInst) (rules : List InstanceRule) :
    Nat → SynthTable → GoalTerm → SynthTable × SynthOutcome
  | 0, tbl, _ => (tbl, .outOfFuel)
  | fuel + 1, tbl, goal =>
    match findLocal lctx goal.classId with
    | some fvarId => (tbl, .solved (.localFVar fvarId))
    | none =>
      let memoRes : Option (SynthTable × SynthOutcome) :=
        if goal.isGround then
          match tbl.lookup goal.key with
          | some .inProgress => some (tbl, .failed true)
          | some .failed => some (tbl, .failed false)
          | some (.solved pid) => some (tbl, .solved (.cached pid))
          | none => none
        else none
      match memoRes with
      | some res => res
      | none =>
        let tblExplore := if goal.isGround then tbl.insert goal.key .inProgress else tbl
        let cands := rulesForClass rules goal.classId
        let (tbl1, proof?, anyCycle, anyOOF) :=
          tryCandidates (synthCore lctx rules fuel) tblExplore cands false false
        match proof? with
        | some pr =>
          let tblOut := if goal.isGround then tbl1.insert goal.key (.solved pr.tagId) else tbl1
          (tblOut, .solved pr)
        | none =>
          if anyOOF then
            let tblOut := if goal.isGround then tbl1.erase goal.key else tbl1
            (tblOut, .outOfFuel)
          else if anyCycle then
            let tblOut := if goal.isGround then tbl1.erase goal.key else tbl1
            (tblOut, .failed true)
          else
            let tblOut := if goal.isGround then tbl1.insert goal.key .failed else tbl1
            (tblOut, .failed false)

private theorem lookupAux_eraseAux_self (entries : List (UInt64 × SynthMemoEntry)) (k : UInt64) :
    lookupAux (eraseAux entries k) k = none := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v⟩
    by_cases heq : k' == k
    · simp [eraseAux, heq, ih]
    · simp [eraseAux, lookupAux, heq, ih]

theorem synthCore_zero_fuel_fails_closed
    (lctx : List LocalInst) (rules : List InstanceRule) (tbl : SynthTable) (goal : GoalTerm) :
    synthCore lctx rules 0 tbl goal = (tbl, .outOfFuel) :=
  rfl

theorem synthCore_local_overrides_memo_and_rules
    (lctx : List LocalInst) (rules : List InstanceRule) (fuel : Nat)
    (tbl : SynthTable) (goal : GoalTerm) (fvarId : UInt32)
    (hloc : findLocal lctx goal.classId = some fvarId) :
    synthCore lctx rules (fuel + 1) tbl goal = (tbl, .solved (.localFVar fvarId)) := by
  simp [synthCore, hloc]

theorem synthCore_memo_short_circuits
    (lctx : List LocalInst) (rules : List InstanceRule) (fuel : Nat)
    (tbl : SynthTable) (goal : GoalTerm)
    (hnoloc : findLocal lctx goal.classId = none) (hground : goal.isGround = true) :
    (tbl.lookup goal.key = some .inProgress →
      synthCore lctx rules (fuel + 1) tbl goal = (tbl, .failed true)) ∧
    (tbl.lookup goal.key = some .failed →
      synthCore lctx rules (fuel + 1) tbl goal = (tbl, .failed false)) ∧
    (∀ pid, tbl.lookup goal.key = some (.solved pid) →
      synthCore lctx rules (fuel + 1) tbl goal = (tbl, .solved (.cached pid))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hm; simp [synthCore, hnoloc, hground, hm]
  · intro hm; simp [synthCore, hnoloc, hground, hm]
  · intro pid hm; simp [synthCore, hnoloc, hground, hm]

theorem synthCore_self_cycle_terminates_without_poison
    (declId classId : UInt32) (key : UInt64) (fuel : Nat) :
    (synthCore [] [{ declId := declId, classId := classId, premises := [{ key := key, classId := classId, isGround := true }] }]
      (fuel + 2) {} { key := key, classId := classId, isGround := true }).2 = .failed true ∧
    (synthCore [] [{ declId := declId, classId := classId, premises := [{ key := key, classId := classId, isGround := true }] }]
      (fuel + 2) {} { key := key, classId := classId, isGround := true }).1.lookup key = none := by
  have h1 : synthCore [] [{ declId := declId, classId := classId, premises := [{ key := key, classId := classId, isGround := true }] }]
      (fuel + 2) {} { key := key, classId := classId, isGround := true } =
      ((SynthTable.insert {} key .inProgress).erase key, .failed true) := by
    simp [synthCore, findLocal, SynthTable.lookup, lookupAux, SynthTable.insert, eraseAux,
      rulesForClass, tryCandidates, synthPremises]
  rw [h1]
  refine ⟨rfl, ?_⟩
  simp [SynthTable.lookup, SynthTable.erase, SynthTable.insert, lookupAux_eraseAux_self]

end LeanNative.GPU.Meta.SynthInstance
