import LeanNative.GPU.Meta.GoalTactics

open LeanNative.GPU.Meta.GoalTactics

#check stepTactic_zero_and_empty_fail_closed
#check exact_closes_front_goal
#check assumption_closes_front_goal
#check refl_closes_front_goal
#check intro_and_apply_goal_transitions

#print axioms stepTactic_zero_and_empty_fail_closed
#print axioms exact_closes_front_goal
#print axioms assumption_closes_front_goal
#print axioms refl_closes_front_goal
#print axioms intro_and_apply_goal_transitions

def smokeTestGoalTactics : Bool :=
  let eqTy (a x y : Expr) := Expr.app (.app (.app (.const 0) a) x) y
  let env : Env :=
    { consts := fun id => if id == 10 then some (.forallE (.sort 0) (.forallE (.fvar 7) (.fvar 7))) else none
      defs := fun _ => none, eqId := 0, eqReflId := 1 }
  let g0 : MVarSlot := { mvarId := 0, type := .forallE (.sort 0) (.forallE (.bvar 0) (.bvar 1)), lctx := [] }
  let stIntroOk := match stepTactic env { goals := [0], mvars := [g0], nextMVar := 1, nextFVar := 1 } .intro 8 with
    | .ok s1 => match stepTactic env s1 .intro 8 with
      | .ok s2 => match stepTactic env s2 .assumption 8 with
        | .ok s3 => s3.goals.isEmpty && isAssigned s3.mvars 0 | .error _ => false
      | .error _ => false
    | .error _ => false
  let gEq : MVarSlot := { mvarId := 0, type := eqTy (.sort 0) (.fvar 5) (.fvar 5), lctx := [] }
  let stReflOk := match stepTactic env { goals := [0], mvars := [gEq], nextMVar := 1, nextFVar := 1 } .refl 8 with
    | .ok s1 => s1.goals.isEmpty && isAssigned s1.mvars 0 | .error _ => false
  let gApp : MVarSlot := { mvarId := 0, type := .fvar 7, lctx := [{ fvarId := 7, type := .sort 0 }, { fvarId := 8, type := .fvar 7 }] }
  let stAppOk := match stepTactic env { goals := [0], mvars := [gApp], nextMVar := 1, nextFVar := 9 } (.apply 10) 8 with
    | .ok s1 => match stepTactic env s1 (.exact (.fvar 7)) 8 with
      | .ok s2 => match stepTactic env s2 .assumption 8 with
        | .ok s3 => s3.goals.isEmpty && isAssigned s3.mvars 0 | .error _ => false
      | .error _ => false
    | .error _ => false
  stIntroOk && stReflOk && stAppOk

#guard smokeTestGoalTactics = true
