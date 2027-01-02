import LeanNative.GPU.Meta.InferType

open LeanNative.GPU.Meta.InferType

#check inferType_fuel_mono
#check inferType_deterministic
#check inferType_lctx_weaken

#print axioms inferType_fuel_mono
#print axioms inferType_deterministic
#print axioms inferType_lctx_weaken

def smokeTestInferType : Bool :=
  let env : Env :=
    { consts := fun id =>
        if id == 1 then some { numParams := 1, type := .sort (.param 0) }
        else if id == 2 then some { numParams := 0, type := .forallE (.sort (.succ .zero)) (.bvar 0) }
        else none }
  let isEq (r : Except InferError Expr) (want : Expr) := match r with | .ok e => e == want | .error _ => false
  let s0 := Expr.sort .zero
  let cTy := inferType env [] 8 (.const 1 [.zero])
  let idLam := Expr.lam (.sort .zero) (.bvar 0)
  let lamTy := inferType env [] 8 idLam
  let piExpr := Expr.forallE (.sort .zero) (.bvar 0)
  let piTy := inferType env [] 8 piExpr
  let letExpr := Expr.letE (.sort (.succ .zero)) s0 (.bvar 0)
  let letTy := inferType env [] 8 letExpr
  let appTy := inferType env [] 8 (.app (.const 2 []) s0)
  isEq cTy (.sort .zero) &&
  isEq lamTy (.forallE (.sort .zero) (.sort .zero)) &&
  isEq piTy (.sort .zero) &&
  isEq letTy (.sort (.succ .zero)) &&
  isEq appTy (.sort .zero)

#guard smokeTestInferType = true
