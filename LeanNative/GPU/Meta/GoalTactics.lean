/-!
# Opt-in GPU `MetaM` Core Goal Tactics (`LeanNative.GPU.Meta.GoalTactics`)

Defines stage-1 transactional goal-state transitions for the core proof tactics
(`intro`, `exact`, `apply`, `assumption`, `refl`) over metavariable goal slots
and local contexts, together with kernel-proved goal-closure, subgoal-count,
and fail-closed soundness theorems.
-/

namespace LeanNative.GPU.Meta.GoalTactics

inductive Expr where
  | bvar (idx : Nat) | fvar (id : Nat) | mvar (id : Nat) | sort (lvl : Nat)
  | const (name : Nat) | app (fn arg : Expr) | lam (dom body : Expr) | forallE (dom body : Expr)
  deriving Repr, DecidableEq, Inhabited, BEq

structure LocalDecl where
  fvarId : Nat
  type : Expr
  deriving Repr, DecidableEq, Inhabited, BEq

structure MVarSlot where
  mvarId : Nat
  type : Expr
  lctx : List LocalDecl
  assignment : Option Expr := none
  deriving Repr, DecidableEq, Inhabited, BEq

structure GoalState where
  goals : List Nat := []
  mvars : List MVarSlot := []
  nextMVar : Nat := 0
  nextFVar : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq

structure Env where
  consts : Nat → Option Expr
  defs : Nat → Option Expr
  eqId : Nat := 0
  eqReflId : Nat := 1

inductive Tactic where
  | intro | exact (e : Expr) | apply (constId : Nat) | assumption | refl
  deriving Repr, DecidableEq, Inhabited, BEq

inductive TacticError where
  | outOfFuel | noActiveGoals | unknownMVar (id : Nat) | unknownConst (id : Nat)
  | notForall | notEqGoal | typeMismatch | occursCheckFailed | noMatchingHyp | applyFailed
  deriving Repr, DecidableEq, Inhabited, BEq

def findMVar? : List MVarSlot → Nat → Option MVarSlot
  | [], _ => none
  | s :: ss, id => if s.mvarId == id then some s else findMVar? ss id

def isAssigned (mvars : List MVarSlot) (id : Nat) : Bool :=
  match findMVar? mvars id with | some s => s.assignment.isSome | none => false

def assignSlot : List MVarSlot → Nat → Expr → List MVarSlot
  | [], _, _ => []
  | s :: ss, id, val => if s.mvarId == id then { s with assignment := some val } :: ss else s :: assignSlot ss id val

def liftBVars (amt cutoff : Nat) : Expr → Expr
  | .bvar idx => if idx < cutoff then .bvar idx else .bvar (idx + amt)
  | .app fn arg => .app (liftBVars amt cutoff fn) (liftBVars amt cutoff arg)
  | .lam dom body => .lam (liftBVars amt cutoff dom) (liftBVars amt (cutoff + 1) body)
  | .forallE dom body => .forallE (liftBVars amt cutoff dom) (liftBVars amt (cutoff + 1) body)
  | e => e

def substBVar (depth : Nat) (val : Expr) : Expr → Expr
  | .bvar idx => if idx < depth then .bvar idx else if idx = depth then liftBVars depth 0 val else .bvar (idx - 1)
  | .app fn arg => .app (substBVar depth val fn) (substBVar depth val arg)
  | .lam dom body => .lam (substBVar depth val dom) (substBVar (depth + 1) val body)
  | .forallE dom body => .forallE (substBVar depth val dom) (substBVar (depth + 1) val body)
  | e => e

def abstractFVar (fv depth : Nat) : Expr → Expr
  | .fvar id => if id == fv then .bvar depth else .fvar id
  | .app fn arg => .app (abstractFVar fv depth fn) (abstractFVar fv depth arg)
  | .lam dom body => .lam (abstractFVar fv depth dom) (abstractFVar fv (depth + 1) body)
  | .forallE dom body => .forallE (abstractFVar fv depth dom) (abstractFVar fv (depth + 1) body)
  | e => e

def occursMVar (mvars : List MVarSlot) : Nat → Nat → Expr → Bool
  | 0, _, _ => true
  | fuel + 1, target, e =>
    match e with
    | .mvar id =>
      if id == target then true
      else match findMVar? mvars id with
        | some s => match s.assignment with | some v => occursMVar mvars fuel target v | none => false
        | none => false
    | .app f a => occursMVar mvars fuel target f || occursMVar mvars fuel target a
    | .lam d b | .forallE d b => occursMVar mvars fuel target d || occursMVar mvars fuel target b
    | _ => false

def whnf (env : Env) (mvars : List MVarSlot) : Nat → Expr → Except TacticError Expr
  | 0, _ => .error .outOfFuel
  | fuel + 1, .mvar id =>
    match findMVar? mvars id with
    | some s => match s.assignment with | some v => whnf env mvars fuel v | none => .ok (.mvar id)
    | none => .ok (.mvar id)
  | fuel + 1, .app fn arg =>
    match whnf env mvars fuel fn with
    | .ok (.lam _ body) => whnf env mvars fuel (substBVar 0 arg body)
    | .ok fnW => .ok (.app fnW arg)
    | .error err => .error err
  | fuel + 1, .const name => match env.defs name with | some v => whnf env mvars fuel v | none => .ok (.const name)
  | _ + 1, e => .ok e

def isDefEq (env : Env) (mvars : List MVarSlot) : Nat → Expr → Expr → Except TacticError Bool
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, t, s =>
    if t == s then .ok true
    else match whnf env mvars fuel t, whnf env mvars fuel s with
      | .error err, _ | _, .error err => .error err
      | .ok tw, .ok sw =>
        if tw == sw then .ok true
        else match tw, sw with
          | .app f1 a1, .app f2 a2 =>
            match isDefEq env mvars fuel f1 f2 with | .ok true => isDefEq env mvars fuel a1 a2 | other => other
          | .lam d1 b1, .lam d2 b2 | .forallE d1 b1, .forallE d2 b2 =>
            match isDefEq env mvars fuel d1 d2 with | .ok true => isDefEq env mvars fuel b1 b2 | other => other
          | _, _ => .ok false

def findFVarType? (lctx : List LocalDecl) (id : Nat) : Option Expr :=
  (lctx.find? fun d => d.fvarId == id).map (·.type)

def inferType (env : Env) (mvars : List MVarSlot) (lctx : List LocalDecl) : Nat → Expr → Except TacticError Expr
  | 0, _ => .error .outOfFuel
  | _ + 1, .bvar _ => .error .typeMismatch
  | _ + 1, .fvar id => match findFVarType? lctx id with | some ty => .ok ty | none => .error .typeMismatch
  | _ + 1, .mvar id => match findMVar? mvars id with | some s => .ok s.type | none => .error (.unknownMVar id)
  | _ + 1, .sort lvl => .ok (.sort (lvl + 1))
  | _ + 1, .const name => match env.consts name with | some ty => .ok ty | none => .error (.unknownConst name)
  | fuel + 1, .app fn arg =>
    match inferType env mvars lctx fuel fn with
    | .error err => .error err
    | .ok fnTy => match whnf env mvars fuel fnTy with
      | .error err => .error err
      | .ok (.forallE _ body) => .ok (substBVar 0 arg body)
      | .ok _ => .error .typeMismatch
  | fuel + 1, .lam dom body =>
    let fvId := lctx.length
    match inferType env mvars ({ fvarId := fvId, type := dom } :: lctx) fuel (substBVar 0 (.fvar fvId) body) with
    | .error err => .error err | .ok bodyTy => .ok (.forallE dom (abstractFVar fvId 0 bodyTy))
  | _ + 1, .forallE _ _ => .ok (.sort 1)

def matchEq (env : Env) : Expr → Option (Expr × Expr × Expr)
  | .app (.app (.app (.const cid) ty) lhs) rhs => if cid == env.eqId then some (ty, lhs, rhs) else none
  | _ => none

def findMatchingHyp (env : Env) (mvars : List MVarSlot) (fuel : Nat) (target : Expr) :
    List LocalDecl → Except TacticError (Option Nat)
  | [] => .ok none
  | d :: ds => match isDefEq env mvars fuel d.type target with
    | .error err => .error err | .ok true => .ok (some d.fvarId) | .ok false => findMatchingHyp env mvars fuel target ds

def applyTelescope (env : Env) (mvars : List MVarSlot) (lctx : List LocalDecl) (nextId : Nat)
    (target head : Expr) : Nat → Expr → List Nat → List MVarSlot →
    Except TacticError (Expr × List Nat × List MVarSlot × Nat)
  | 0, _, _, _ => .error .outOfFuel
  | fuel + 1, curType, subIds, accSlots =>
    match isDefEq env mvars fuel curType target with
    | .error err => .error err
    | .ok true => .ok (head, subIds, accSlots, nextId)
    | .ok false => match whnf env mvars fuel curType with
      | .error err => .error err
      | .ok (.forallE dom body) =>
        let newSlot : MVarSlot := { mvarId := nextId, type := dom, lctx := lctx }
        let mRef := Expr.mvar nextId
        applyTelescope env mvars lctx (nextId + 1) target (.app head mRef) fuel
          (substBVar 0 mRef body) (subIds ++ [nextId]) (accSlots ++ [newSlot])
      | .ok _ => .error .applyFailed

def stepTactic (env : Env) (st : GoalState) (tac : Tactic) (fuelAmt : Nat) : Except TacticError GoalState :=
  match fuelAmt with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
    match st.goals with
    | [] => .error .noActiveGoals
    | g :: rest => match findMVar? st.mvars g with
      | none => .error (.unknownMVar g)
      | some slot => match tac with
        | .intro => match whnf env st.mvars fuel slot.type with
          | .error err => .error err
          | .ok (.forallE dom body) =>
            let fvId := st.nextFVar
            let lctx' := { fvarId := fvId, type := dom } :: slot.lctx
            let bmId := st.nextMVar
            let bodySlot : MVarSlot := { mvarId := bmId, type := substBVar 0 (.fvar fvId) body, lctx := lctx' }
            let proof := Expr.lam dom (abstractFVar fvId 0 (.mvar bmId))
            .ok { goals := bmId :: rest, mvars := assignSlot (st.mvars ++ [bodySlot]) g proof, nextMVar := bmId + 1, nextFVar := fvId + 1 }
          | .ok _ => .error .notForall
        | .exact e =>
          if occursMVar st.mvars fuel g e then .error .occursCheckFailed
          else match inferType env st.mvars slot.lctx fuel e with
            | .error err => .error err
            | .ok eTy => match isDefEq env st.mvars fuel eTy slot.type with
              | .error err => .error err | .ok false => .error .typeMismatch
              | .ok true => .ok { st with goals := rest, mvars := assignSlot st.mvars g e }
        | .assumption => match findMatchingHyp env st.mvars fuel slot.type slot.lctx with
          | .error err => .error err | .ok none => .error .noMatchingHyp
          | .ok (some fvId) => .ok { st with goals := rest, mvars := assignSlot st.mvars g (.fvar fvId) }
        | .refl => match whnf env st.mvars fuel slot.type with
          | .error err => .error err
          | .ok tw => match matchEq env tw with
            | none => .error .notEqGoal
            | some (ty, lhs, rhs) => match isDefEq env st.mvars fuel lhs rhs with
              | .error err => .error err | .ok false => .error .typeMismatch
              | .ok true => .ok { st with goals := rest, mvars := assignSlot st.mvars g (.app (.app (.const env.eqReflId) ty) lhs) }
        | .apply cid => match env.consts cid with
          | none => .error (.unknownConst cid)
          | some cTy => match applyTelescope env st.mvars slot.lctx st.nextMVar slot.type (.const cid) fuel cTy [] [] with
            | .error err => .error err
            | .ok (proof, subIds, newSlots, nextM) =>
              if occursMVar st.mvars fuel g proof then .error .occursCheckFailed
              else .ok { st with goals := subIds ++ rest, mvars := assignSlot (st.mvars ++ newSlots) g proof, nextMVar := nextM }

private theorem findMVar_assignSlot_self (mvars : List MVarSlot) (g : Nat) (val : Expr) (slot : MVarSlot)
    (hf : findMVar? mvars g = some slot) :
    isAssigned (assignSlot mvars g val) g = true := by
  induction mvars with
  | nil => simp [findMVar?] at hf
  | cons s ss ih =>
    simp only [findMVar?] at hf
    simp only [isAssigned, assignSlot]
    cases hbeq : (s.mvarId == g)
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hf ⊢; simp only [findMVar?, hbeq]; exact ih hf
    · simp [findMVar?, hbeq]

private theorem findMVar_append_left (mvars extra : List MVarSlot) (g : Nat) (slot : MVarSlot)
    (hf : findMVar? mvars g = some slot) :
    findMVar? (mvars ++ extra) g = some slot := by
  induction mvars with
  | nil => simp [findMVar?] at hf
  | cons s ss ih =>
    simp only [findMVar?, List.cons_append] at hf ⊢
    cases hbeq : (s.mvarId == g) <;> simp only [hbeq] at hf ⊢; exact ih hf; exact hf

theorem stepTactic_zero_and_empty_fail_closed (env : Env) (st : GoalState) (tac : Tactic) (fuel : Nat) :
    stepTactic env st tac 0 = .error .outOfFuel ∧
    (st.goals = [] → stepTactic env st tac (fuel + 1) = .error .noActiveGoals) := by
  constructor
  · rfl
  · intro hemp; simp [stepTactic, hemp]

theorem exact_closes_front_goal (env : Env) (st st' : GoalState) (e : Expr) (fuel g : Nat) (rest : List Nat)
    (hg : st.goals = g :: rest) (hok : stepTactic env st (.exact e) (fuel + 1) = .ok st') :
    st'.goals = rest ∧ st'.goals.length + 1 = st.goals.length ∧
    isAssigned st'.mvars g = true ∧ occursMVar st.mvars fuel g e = false := by
  simp only [stepTactic, hg] at hok
  cases hf : findMVar? st.mvars g <;> simp only [hf] at hok <;> try contradiction
  rename_i slot
  cases hocc : occursMVar st.mvars fuel g e <;> simp only [hocc] at hok <;> try contradiction
  cases hinf : inferType env st.mvars slot.lctx fuel e <;> simp only [hinf] at hok <;> try contradiction
  rename_i eTy
  cases hdeq : isDefEq env st.mvars fuel eTy slot.type <;> simp only [hdeq] at hok <;> try contradiction
  rename_i eqb; cases eqb <;> try contradiction
  cases hok; exact ⟨rfl, by simp [hg], findMVar_assignSlot_self st.mvars g e slot hf, rfl⟩

theorem assumption_closes_front_goal (env : Env) (st st' : GoalState) (fuel g : Nat) (rest : List Nat)
    (hg : st.goals = g :: rest) (hok : stepTactic env st .assumption (fuel + 1) = .ok st') :
    st'.goals = rest ∧ st'.goals.length + 1 = st.goals.length ∧ isAssigned st'.mvars g = true := by
  simp only [stepTactic, hg] at hok
  cases hf : findMVar? st.mvars g <;> simp only [hf] at hok <;> try contradiction
  rename_i slot
  cases hhyp : findMatchingHyp env st.mvars fuel slot.type slot.lctx <;> simp only [hhyp] at hok <;> try contradiction
  rename_i mfv; cases mfv <;> try contradiction
  cases hok; exact ⟨rfl, by simp [hg], findMVar_assignSlot_self st.mvars g _ slot hf⟩

theorem refl_closes_front_goal (env : Env) (st st' : GoalState) (fuel g : Nat) (rest : List Nat)
    (hg : st.goals = g :: rest) (hok : stepTactic env st .refl (fuel + 1) = .ok st') :
    st'.goals = rest ∧ st'.goals.length + 1 = st.goals.length ∧ isAssigned st'.mvars g = true := by
  simp only [stepTactic, hg] at hok
  cases hf : findMVar? st.mvars g <;> simp only [hf] at hok <;> try contradiction
  rename_i slot
  cases hw : whnf env st.mvars fuel slot.type <;> simp only [hw] at hok <;> try contradiction
  rename_i tw
  cases hme : matchEq env tw <;> simp only [hme] at hok <;> try contradiction
  rename_i eqP
  cases hdeq : isDefEq env st.mvars fuel eqP.2.1 eqP.2.2 <;> simp only [hdeq] at hok <;> try contradiction
  rename_i eqb; cases eqb <;> try contradiction
  cases hok; exact ⟨rfl, by simp [hg], findMVar_assignSlot_self st.mvars g _ slot hf⟩

theorem intro_and_apply_goal_transitions (env : Env) (st st' : GoalState) (fuel g : Nat) (rest : List Nat)
    (hg : st.goals = g :: rest) :
    (stepTactic env st .intro (fuel + 1) = .ok st' →
      st'.goals = st.nextMVar :: rest ∧ isAssigned st'.mvars g = true ∧
      st'.nextMVar = st.nextMVar + 1 ∧ st'.nextFVar = st.nextFVar + 1) ∧
    (∀ cid, stepTactic env st (.apply cid) (fuel + 1) = .ok st' →
      isAssigned st'.mvars g = true ∧ ∃ subIds, st'.goals = subIds ++ rest) := by
  constructor
  · intro hok; simp only [stepTactic, hg] at hok
    cases hf : findMVar? st.mvars g <;> simp only [hf] at hok <;> try contradiction
    rename_i slot
    cases hw : whnf env st.mvars fuel slot.type <;> simp only [hw] at hok <;> try contradiction
    rename_i tw; cases tw <;> try contradiction
    cases hok; exact ⟨rfl, findMVar_assignSlot_self (st.mvars ++ _) g _ slot (findMVar_append_left st.mvars _ g slot hf), rfl, rfl⟩
  · intro cid hok; simp only [stepTactic, hg] at hok
    cases hf : findMVar? st.mvars g <;> simp only [hf] at hok <;> try contradiction
    rename_i slot
    cases hc : env.consts cid <;> simp only [hc] at hok <;> try contradiction
    rename_i cTy
    cases ht : applyTelescope env st.mvars slot.lctx st.nextMVar slot.type (.const cid) fuel cTy [] [] <;> simp only [ht] at hok <;> try contradiction
    rename_i res; cases hocc : occursMVar st.mvars fuel g res.1 <;> simp only [hocc] at hok <;> try contradiction
    cases hok; exact ⟨findMVar_assignSlot_self (st.mvars ++ _) g res.1 slot (findMVar_append_left st.mvars _ g slot hf), res.2.1, rfl⟩

end LeanNative.GPU.Meta.GoalTactics
