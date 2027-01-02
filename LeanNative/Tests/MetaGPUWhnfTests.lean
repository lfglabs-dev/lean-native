import LeanNative.GPU.Meta.Whnf

open LeanNative.GPU.Meta.Whnf

#check shouldUnfold_mono
#check whnf_fuel_mono
#check whnf_idempotent
#check whnf_beta_zeta_reduce

#print axioms shouldUnfold_mono
#print axioms whnf_fuel_mono
#print axioms whnf_idempotent
#print axioms whnf_beta_zeta_reduce

def smokeTestWhnf : Bool :=
  let env : Env :=
    { defs := fun id => if id == 10 then some { hint := .abbrevHint, val := .lam (.bvar 0) }
                        else if id == 11 then some { hint := .regular, val := .sort 0 } else none
      ctors := fun id => if id == 20 then some { structId := 100, ctorTag := 0, numParams := 0, numFields := 2 } else none
      recs := fun id => if id == 30 then
        some { numParams := 0, numMotives := 0, numMinors := 0, numIndices := 0,
               rules := [{ ctorName := 20, numFields := 2, rhs := .lam (.lam (.bvar 1)) }] } else none }
  let pair := Expr.app (.app (.const 20) (.sort 1)) (.sort 2)
  whnf env .default 8 (.app (.const 10) (.sort 3)) == some (.sort 3) &&
  whnf env .default 8 (.letE (.sort 4) (.bvar 0)) == some (.sort 4) &&
  whnf env .default 8 (.proj 100 1 pair) == some (.sort 2) &&
  whnf env .default 8 (.app (.const 30) pair) == some (.sort 1) &&
  whnf env .reducible 4 (.const 11) == some (.const 11) &&
  whnf env .default 4 (.const 11) == some (.sort 0)

#guard smokeTestWhnf = true
