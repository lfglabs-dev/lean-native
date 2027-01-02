/-!
# GPU `MetaM` Cases, Constructor & Rewrite Tactics (`LeanNative.GPU.Meta.CasesRewriteTactics`)

Defines subgoal branching for `constructor` and `cases`, motive abstraction and index
disjointness checks, equality-transport proof nodes (`Eq.mp`/`Eq.mpr`), snapshot rollback,
occurs-checked single-assignment consistency, and kernel-proved theorems.
-/

namespace LeanNative.GPU.Meta.CasesRewriteTactics

structure ArenaRef where raw : UInt32 deriving Repr, DecidableEq, Inhabited, BEq

namespace ArenaRef
def none : ArenaRef := ⟨0xFFFFFFFF⟩
@[inline] def isNone (r : ArenaRef) : Bool := r.raw == 0xFFFFFFFF
@[inline] def isSome (r : ArenaRef) : Bool := r.raw != 0xFFFFFFFF
end ArenaRef

inductive ExprNode where
  | sort (lvl : Nat) | const (nameId : UInt32) | fvar (fvarId : UInt32) | mvar (mvarId : UInt32)
  | app (fn arg : ArenaRef) | lam (binderId : UInt32) (dom body : ArenaRef)
  | eq (eqSort lhs rhs : ArenaRef)
  deriving Repr, DecidableEq, Inhabited, BEq

structure MVarSlot where
  typeRef : ArenaRef := ArenaRef.none
  lctxFVars : Array UInt32 := #[]
  assignment : ArenaRef := ArenaRef.none
  deriving Repr, DecidableEq, Inhabited, BEq
structure GoalEntry where
  mvarId : UInt32
  target : ArenaRef
  deriving Repr, DecidableEq, Inhabited, BEq
structure IndCtorSpec where
  ctorId : UInt32
  ctorIndex : UInt16
  indId : UInt32
  fieldTypes : List ArenaRef
  deriving Repr, DecidableEq, Inhabited, BEq
structure RecursorSpec where
  recId : UInt32
  indId : UInt32
  numMotives : Nat
  numMinors : Nat
  minorTypes : List ArenaRef
  deriving Repr, DecidableEq, Inhabited, BEq
structure MotiveSpec where
  binderFVars : List UInt32
  abstractedTarget : ArenaRef
  deriving Repr, DecidableEq, Inhabited, BEq
structure RewriteHit where
  newExpr : ArenaRef
  eqSort : ArenaRef
  eqProof : ArenaRef
  isBackward : Bool
  extraGoals : List GoalEntry := []
  deriving Repr, DecidableEq, Inhabited, BEq
inductive EqTransportOp where
  | eqMp
  | eqMpr
  deriving Repr, DecidableEq, Inhabited, BEq
structure EqTransportNode where
  op : EqTransportOp
  lhsType : ArenaRef
  rhsType : ArenaRef
  eqProof : ArenaRef
  subProof : ArenaRef
  deriving Repr, DecidableEq, Inhabited, BEq
structure TacticState where
  exprs : Array ExprNode := #[]
  mvars : Array MVarSlot := #[]
  goals : List GoalEntry := []
  ptxLaunches : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq
structure StateSnapshot where
  exprs : Array ExprNode
  mvars : Array MVarSlot
  goals : List GoalEntry
  deriving Repr, DecidableEq, Inhabited, BEq

def snapshotState (st : TacticState) : StateSnapshot :=
  { exprs := st.exprs, mvars := st.mvars, goals := st.goals }

def restoreSnapshot (snap : StateSnapshot) (ptxLaunches : Nat) : TacticState :=
  { exprs := snap.exprs, mvars := snap.mvars, goals := snap.goals, ptxLaunches := ptxLaunches }

def allocExpr (st : TacticState) (node : ExprNode) : TacticState × ArenaRef :=
  ({ st with exprs := st.exprs.push node }, ⟨st.exprs.size.toUInt32⟩)

def mkFreshMVar (st : TacticState) (typeRef : ArenaRef) (lctxFVars : Array UInt32) :
    TacticState × UInt32 × ArenaRef :=
  let mId := st.mvars.size.toUInt32
  let slot : MVarSlot := { typeRef := typeRef, lctxFVars := lctxFVars, assignment := ArenaRef.none }
  let (st2, ref) := allocExpr { st with mvars := st.mvars.push slot } (.mvar mId)
  (st2, mId, ref)

def mkFreshGoals (st : TacticState) (lctxFVars : Array UInt32) :
    List ArenaRef → TacticState × List GoalEntry × List ArenaRef
  | [] => (st, [], [])
  | ty :: rest =>
    let (st1, mId, mRef) := mkFreshMVar st ty lctxFVars
    let (st2, gs, refs) := mkFreshGoals st1 lctxFVars rest
    (st2, { mvarId := mId, target := ty } :: gs, mRef :: refs)

def occursMVar (exprs : Array ExprNode) (mvars : Array MVarSlot) (targetId : UInt32) :
    Nat → ArenaRef → Bool
  | 0, _ => true
  | fuel + 1, r =>
    if r.isNone then false
    else match exprs[r.raw.toNat]? with
      | none | some (.sort _) | some (.const _) | some (.fvar _) => false
      | some (.mvar mid) =>
        if mid == targetId then true
        else match mvars[mid.toNat]? with
          | some slot => if slot.assignment.isSome then occursMVar exprs mvars targetId fuel slot.assignment else false
          | none => false
      | some (.app fn arg) => occursMVar exprs mvars targetId fuel fn || occursMVar exprs mvars targetId fuel arg
      | some (.lam _ dom body) => occursMVar exprs mvars targetId fuel dom || occursMVar exprs mvars targetId fuel body
      | some (.eq s l rhs) =>
        occursMVar exprs mvars targetId fuel s || occursMVar exprs mvars targetId fuel l ||
        occursMVar exprs mvars targetId fuel rhs

def isMVarAssigned (mvars : Array MVarSlot) (mvarId : UInt32) : Bool :=
  match mvars[mvarId.toNat]? with | some slot => slot.assignment.isSome | none => false

def assignMVarChecked (st : TacticState) (mvarId : UInt32) (val : ArenaRef) (fuel : Nat) :
    Except String TacticState :=
  if h : mvarId.toNat < st.mvars.size then
    let slot := st.mvars[mvarId.toNat]
    if slot.assignment.isSome then .error "mvar already assigned"
    else if val.isNone then .error "cannot assign none ref"
    else if occursMVar st.exprs st.mvars mvarId fuel val then .error "occurs check failed"
    else .ok { st with mvars := st.mvars.set mvarId.toNat { slot with assignment := val } }
  else .error "unknown mvarId"

def filterUnassignedGoals (mvars : Array MVarSlot) (goals : List GoalEntry) : List GoalEntry :=
  goals.filter fun g => !isMVarAssigned mvars g.mvarId

def replaceGoal (mvars : Array MVarSlot) (goals : List GoalEntry) (goalIdx : Nat)
    (newFrontGoals extraTailGoals : List GoalEntry) : List GoalEntry :=
  filterUnassignedGoals mvars (goals.take goalIdx ++ newFrontGoals ++ goals.drop (goalIdx + 1) ++ extraTailGoals)

def insertCtorSorted (ctors : List IndCtorSpec) (c : IndCtorSpec) : List IndCtorSpec :=
  match ctors with
  | [] => [c]
  | hd :: tl => if c.ctorIndex.toNat < hd.ctorIndex.toNat then c :: hd :: tl else hd :: insertCtorSorted tl c

def ctorListSorted : List IndCtorSpec → Prop
  | [] | [_] => True
  | a :: b :: rest => a.ctorIndex.toNat ≤ b.ctorIndex.toNat ∧ ctorListSorted (b :: rest)

def hasNoDup : List UInt32 → Bool
  | [] => true
  | x :: xs => !xs.contains x && hasNoDup xs

def validCasesIndices (hypFVarId : UInt32) (indices : List UInt32) : Bool :=
  !indices.contains hypFVarId && hasNoDup indices

def buildMotiveSpec (hypFVarId : UInt32) (indices : List UInt32) (target : ArenaRef) : MotiveSpec :=
  { binderFVars := indices ++ [hypFVarId], abstractedTarget := target }

def mkAppSpine (st : TacticState) (fn : ArenaRef) : List ArenaRef → TacticState × ArenaRef
  | [] => (st, fn)
  | a :: rest => mkAppSpine (allocExpr st (.app fn a)).1 (allocExpr st (.app fn a)).2 rest

def constructorBranchStep (st : TacticState) (goalIndId : UInt32)
    (ctor : IndCtorSpec) (fuel : Nat) : TacticState × Bool :=
  match st.goals with
  | [] => (st, false)
  | goal :: _ =>
    if isMVarAssigned st.mvars goal.mvarId || ctor.indId != goalIndId then (st, false)
    else
      let snap := snapshotState st
      let lctx := match st.mvars[goal.mvarId.toNat]? with | some s => s.lctxFVars | none => #[]
      let (st1, subgoals, argRefs) := mkFreshGoals st lctx ctor.fieldTypes
      let (st2, headRef) := allocExpr st1 (.const ctor.ctorId)
      let (st3, proofRef) := mkAppSpine st2 headRef argRefs
      match assignMVarChecked st3 goal.mvarId proofRef fuel with
      | .error _ => (restoreSnapshot snap st.ptxLaunches, false)
      | .ok st4 => ({ st4 with goals := replaceGoal st4.mvars st.goals 0 subgoals [] }, true)

def casesBranchStep (st : TacticState) (hypFVarId : UInt32) (indices : List UInt32)
    (recSpec : RecursorSpec) (goalIndId : UInt32) (fuel : Nat) : TacticState × Bool :=
  match st.goals with
  | [] => (st, false)
  | goal :: _ =>
    if isMVarAssigned st.mvars goal.mvarId || recSpec.indId != goalIndId ||
       recSpec.numMotives != 1 || !validCasesIndices hypFVarId indices ||
       recSpec.minorTypes.length != recSpec.numMinors then (st, false)
    else
      let snap := snapshotState st
      let lctx := match st.mvars[goal.mvarId.toNat]? with | some s => s.lctxFVars | none => #[]
      let motive := buildMotiveSpec hypFVarId indices goal.target
      let (stM, motiveRef) := allocExpr st (.lam hypFVarId motive.abstractedTarget goal.target)
      let (st1, minorGoals, minorRefs) := mkFreshGoals stM lctx recSpec.minorTypes
      let (st2, headRec) := allocExpr st1 (.const recSpec.recId)
      let (st3, majorRef) := allocExpr st2 (.fvar hypFVarId)
      let (st4, proofRef) := mkAppSpine st3 headRec (motiveRef :: minorRefs ++ [majorRef])
      match assignMVarChecked st4 goal.mvarId proofRef fuel with
      | .error _ => (restoreSnapshot snap st.ptxLaunches, false)
      | .ok st5 => ({ st5 with goals := replaceGoal st5.mvars st.goals 0 minorGoals [] }, true)

def rwEffectiveBackward (symm ruleSymm : Bool) : Bool := xor symm ruleSymm

def mkEqTransportNode (oldTarget newTarget eqProof subProof : ArenaRef) (isBackward : Bool) : EqTransportNode :=
  if isBackward then { op := .eqMp, lhsType := newTarget, rhsType := oldTarget, eqProof, subProof }
  else { op := .eqMpr, lhsType := oldTarget, rhsType := newTarget, eqProof, subProof }

def rwStep (st : TacticState) (symm : Bool) (hit? : Option RewriteHit) (fuel : Nat) : TacticState × Bool :=
  match st.goals with
  | [] => (st, false)
  | goal :: _ =>
    if isMVarAssigned st.mvars goal.mvarId then (st, false)
    else
      let snap := snapshotState st
      match hit? with
      | none => (restoreSnapshot snap st.ptxLaunches, false)
      | some hit =>
        let lctx := match st.mvars[goal.mvarId.toNat]? with | some s => s.lctxFVars | none => #[]
        let effBack := rwEffectiveBackward symm hit.isBackward
        let (st1, newGoalId, newGoalRef) := mkFreshMVar st hit.newExpr lctx
        let node := mkEqTransportNode goal.target hit.newExpr hit.eqProof newGoalRef effBack
        let (st2, innerRef) := allocExpr st1 (.app hit.eqProof node.lhsType)
        let (st3, proofRef) := allocExpr st2 (.app innerRef node.subProof)
        match assignMVarChecked st3 goal.mvarId proofRef fuel with
        | .error _ => (restoreSnapshot snap st.ptxLaunches, false)
        | .ok st4 =>
          let newGoal : GoalEntry := { mvarId := newGoalId, target := hit.newExpr }
          ({ st4 with goals := replaceGoal st4.mvars st.goals 0 (newGoal :: hit.extraGoals) [] }, true)

theorem assignMVarChecked_consistent_and_acyclic
    (st st' : TacticState) (mvarId : UInt32) (val : ArenaRef) (fuel : Nat)
    (hOk : assignMVarChecked st mvarId val fuel = .ok st') :
    isMVarAssigned st.mvars mvarId = false ∧
    occursMVar st.exprs st.mvars mvarId fuel val = false ∧
    st'.mvars.size = st.mvars.size ∧
    isMVarAssigned st'.mvars mvarId = true ∧
    (∀ j, j ≠ mvarId.toNat → st'.mvars[j]? = st.mvars[j]?) ∧
    (∀ val2 fuel2, (assignMVarChecked st' mvarId val2 fuel2).isOk = false) := by
  unfold assignMVarChecked at hOk
  by_cases hBound : mvarId.toNat < st.mvars.size
  · simp only [hBound, ↓reduceDIte] at hOk
    by_cases hAss : st.mvars[mvarId.toNat].assignment.isSome = true
    · simp only [hAss, ↓reduceIte] at hOk; cases hOk
    · have hAssF : st.mvars[mvarId.toNat].assignment.isSome = false := Bool.eq_false_iff.mpr hAss
      by_cases hNone : val.isNone = true
      · simp only [hAssF, Bool.false_eq_true, ↓reduceIte, hNone] at hOk; cases hOk
      · have hNoneF : val.isNone = false := Bool.eq_false_iff.mpr hNone
        by_cases hOcc : occursMVar st.exprs st.mvars mvarId fuel val = true
        · simp only [hAssF, Bool.false_eq_true, ↓reduceIte, hNoneF, hOcc] at hOk; cases hOk
        · have hOccF : occursMVar st.exprs st.mvars mvarId fuel val = false := Bool.eq_false_iff.mpr hOcc
          simp only [hAssF, Bool.false_eq_true, ↓reduceIte, hNoneF, hOccF] at hOk; cases hOk
          have hValSome : val.isSome = true := by
            cases hvb : val.raw == 0xFFFFFFFF <;> simp_all [ArenaRef.isNone, ArenaRef.isSome]
          have hSize : (st.mvars.set mvarId.toNat { (st.mvars[mvarId.toNat]) with assignment := val }).size = st.mvars.size :=
            Array.size_set ..
          have hNowBound : mvarId.toNat < (st.mvars.set mvarId.toNat { (st.mvars[mvarId.toNat]) with assignment := val }).size := by omega
          have hGetEq : (st.mvars.set mvarId.toNat { (st.mvars[mvarId.toNat]) with assignment := val })[mvarId.toNat] =
              { (st.mvars[mvarId.toNat]) with assignment := val } := Array.getElem_set_self ..
          refine ⟨by simp [isMVarAssigned, Array.getElem?_eq_getElem hBound, hAssF], hOccF, hSize,
            by simp [isMVarAssigned, Array.getElem?_eq_getElem hNowBound, hGetEq, hValSome], ?_, ?_⟩
          · intro j hj
            by_cases hjb : j < st.mvars.size
            · have hjb' : j < (st.mvars.set mvarId.toNat { (st.mvars[mvarId.toNat]) with assignment := val }).size := by omega
              rw [Array.getElem?_eq_getElem hjb', Array.getElem?_eq_getElem hjb, Array.getElem_set_ne _ _ (Ne.symm hj)]
            · have hjb' : ¬(j < (st.mvars.set mvarId.toNat { (st.mvars[mvarId.toNat]) with assignment := val }).size) := by omega
              rw [Array.getElem?_eq_none (Nat.le_of_not_lt hjb'), Array.getElem?_eq_none (Nat.le_of_not_lt hjb)]
          · intro val2 fuel2; simp [assignMVarChecked, hBound, hGetEq, hValSome, Except.isOk, Except.toBool]
  · simp [hBound] at hOk

theorem replaceGoal_all_unassigned
    (mvars : Array MVarSlot) (goals : List GoalEntry) (goalIdx : Nat)
    (newFrontGoals extraTailGoals : List GoalEntry) (g : GoalEntry)
    (hg : g ∈ replaceGoal mvars goals goalIdx newFrontGoals extraTailGoals) :
    isMVarAssigned mvars g.mvarId = false := by
  unfold replaceGoal filterUnassignedGoals at hg; rw [List.mem_filter] at hg; simpa using hg.2

theorem insertCtorSorted_preserves_sorted_and_length
    (ctors : List IndCtorSpec) (c : IndCtorSpec) (hs : ctorListSorted ctors) :
    ctorListSorted (insertCtorSorted ctors c) ∧ (insertCtorSorted ctors c).length = ctors.length + 1 := by
  induction ctors with
  | nil => simp [insertCtorSorted, ctorListSorted]
  | cons hd tl ih =>
    by_cases hlt : c.ctorIndex.toNat < hd.ctorIndex.toNat
    · exact ⟨by simp [insertCtorSorted, hlt, ctorListSorted, Nat.le_of_lt hlt, hs], by simp [insertCtorSorted, hlt]⟩
    · have hle : hd.ctorIndex.toNat ≤ c.ctorIndex.toNat := Nat.le_of_not_lt hlt
      cases tl with
      | nil => simp [insertCtorSorted, hlt, ctorListSorted, hle]
      | cons nxt rest =>
        simp only [ctorListSorted] at hs; have ih' := ih hs.2
        by_cases hlt2 : c.ctorIndex.toNat < nxt.ctorIndex.toNat
        · have h1 := ih'.1; simp only [insertCtorSorted, hlt, hlt2, ↓reduceIte, ctorListSorted] at h1 ⊢
          exact ⟨⟨hle, h1⟩, by simp [List.length_cons]⟩
        · have h1 := ih'.1; have h2 := ih'.2
          simp only [insertCtorSorted, hlt, hlt2, ↓reduceIte, ctorListSorted] at h1 h2 ⊢
          exact ⟨⟨hs.1, h1⟩, by simp only [List.length_cons] at h2 ⊢; omega⟩

theorem eqTransport_direction_and_xor_involution
    (oldTarget newTarget eqProof subProof : ArenaRef) (symm b : Bool) :
    (mkEqTransportNode oldTarget newTarget eqProof subProof true).op = .eqMp ∧
    (mkEqTransportNode oldTarget newTarget eqProof subProof true).lhsType = newTarget ∧
    (mkEqTransportNode oldTarget newTarget eqProof subProof true).rhsType = oldTarget ∧
    (mkEqTransportNode oldTarget newTarget eqProof subProof false).op = .eqMpr ∧
    (mkEqTransportNode oldTarget newTarget eqProof subProof false).lhsType = oldTarget ∧
    (mkEqTransportNode oldTarget newTarget eqProof subProof false).rhsType = newTarget ∧
    rwEffectiveBackward symm (rwEffectiveBackward symm b) = b := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩; cases symm <;> cases b <;> rfl
theorem casesBranchStep_rejects_bad_motive_or_colliding_indices
    (st : TacticState) (hypFVarId : UInt32) (indices : List UInt32)
    (recSpec : RecursorSpec) (goalIndId : UInt32) (fuel : Nat)
    (hBad : recSpec.numMotives ≠ 1 ∨ validCasesIndices hypFVarId indices = false) :
    casesBranchStep st hypFVarId indices recSpec goalIndId fuel = (st, false) := by
  unfold casesBranchStep
  cases st.goals with | nil => rfl | cons goal rest => rcases hBad with h | h <;> simp [h]
theorem rwStep_miss_preserves_state (st : TacticState) (symm : Bool) (fuel : Nat) :
    rwStep st symm none fuel = (st, false) := by
  unfold rwStep
  cases st.goals with
  | nil => rfl
  | cons goal rest => by_cases hAss : isMVarAssigned st.mvars goal.mvarId = true <;> simp [hAss, snapshotState, restoreSnapshot]
end LeanNative.GPU.Meta.CasesRewriteTactics
