import LeanNative.GPU.Meta.MillerUnify

open LeanNative.GPU.Meta.MillerUnify

#check validateMillerSpine_nodup_and_in_lctx
#check occursMVar_sound_no_reach
#check tryMiller_preserves_acyclic

#print axioms validateMillerSpine_nodup_and_in_lctx
#print axioms occursMVar_sound_no_reach
#print axioms tryMiller_preserves_acyclic

def smokeTestMillerUnify : Bool :=
  let env0 : MVarEnv := fun id =>
    if id == 0 then some { lctx := [1] }
    else if id == 1 then some { lctx := [1] }
    else none
  let lhsOk := Expr.app (.app (.mvar 0) (.fvar 1)) (.fvar 2)
  let rhsOk := Expr.app (.const 9) (.fvar 2)
  let dupLhs := Expr.app (.app (.mvar 0) (.fvar 1)) (.fvar 1)
  let cycRhs := Expr.app (.const 9) (.mvar 0)
  let outScopeRhs := Expr.app (.const 9) (.fvar 99)
  let resOk :=
    match tryMiller env0 [1, 2] 8 lhsOk rhsOk with
    | some env1 =>
      match env1 0 with
      | some s => s.assignment == some (.lam (.sort 0) (.lam (.sort 0) (.app (.const 9) (.bvar 0))))
      | none => false
    | none => false
  let dupRej := (tryMiller env0 [1, 2] 8 dupLhs rhsOk).isNone
  let occRej := (tryMiller env0 [1, 2] 8 (.mvar 0) cycRhs).isNone
  let scopeRej := (tryMiller env0 [1, 2] 8 (.mvar 0) outScopeRhs).isNone
  resOk && dupRej && occRej && scopeRej

#guard smokeTestMillerUnify = true
