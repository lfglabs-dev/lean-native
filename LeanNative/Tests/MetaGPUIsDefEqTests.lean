import LeanNative.GPU.Meta.IsDefEq

open LeanNative.GPU.Meta.IsDefEq

#check isDefEqImpl_zero_fuel
#check isDefEqImpl_refl
#check isDefEq_symm
#check isDefEq_fuel_mono

#print axioms isDefEqImpl_zero_fuel
#print axioms isDefEqImpl_refl
#print axioms isDefEq_symm
#print axioms isDefEq_fuel_mono

def smokeTestIsDefEq : Bool :=
  let env : PersistentEnv :=
    { consts := fun id =>
        if id == 1 then some { hint := .abbrevHint, val := .lam (.sort .zero) (.bvar 0) }
        else if id == 2 then some { hint := .regular, val := .sort .zero }
        else none }
  let arena : MetaArena := { mvars := fun id => if id == 5 then some (.fvar 0) else none }
  let etaLam := Expr.lam (.sort .zero) (.app (.fvar 0) (.bvar 0))
  let isRes (r : Except DefEqError Bool) (want : Bool) := match r with | .ok b => b == want | .error _ => false
  let betaOk := isRes (isDefEq env arena .default 8 (.app (.const 1 []) (.fvar 0)) (.mvar 5)) true
  let etaOk := isRes (isDefEq env arena .default 8 etaLam (.fvar 0)) true
  let etaSymOk := isRes (isDefEq env arena .default 8 (.fvar 0) etaLam) true
  let modeDiff := isRes (isDefEq env arena .reducible 8 (.const 2 []) (.sort .zero)) false &&
                  isRes (isDefEq env arena .default 8 (.const 2 []) (.sort .zero)) true
  let lvlOk := isRes (isDefEq env arena .default 4 (.sort (.max .zero (.param 1))) (.sort (.max (.param 1) .zero))) true
  betaOk && etaOk && etaSymOk && modeDiff && lvlOk

#guard smokeTestIsDefEq = true
