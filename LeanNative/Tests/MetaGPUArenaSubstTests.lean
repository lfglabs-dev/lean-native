import LeanNative.GPU.Meta.ArenaSubst

open LeanNative.GPU.Meta.ArenaSubst

#check flagsFrom_closed_range_and_algebra
#check lift_and_inst_preserve_closed_expr
#check abstractFVars_preserves_no_fvar_expr
#check subst_lift_abstract_roundtrip_witness

#print axioms flagsFrom_closed_range_and_algebra
#print axioms lift_and_inst_preserve_closed_expr
#print axioms abstractFVars_preserves_no_fvar_expr
#print axioms subst_lift_abstract_roundtrip_witness

def smokeTestArenaSubst : Bool :=
  let a0 := MetaArena.init 8 2
  match allocExpr a0 (PackedExpr.pack .bvar 0 PackedExpr.flagLooseBVar 0 1 0 0) with
  | .ok (a1, bv1) => match liftLooseBVars {} a1 16 bv1 0 2 with
    | .ok (a2, lifted) =>
      match MetaArena.readExpr? {} a2 lifted with
      | some pe => pe.tag? == some .bvar && pe.a == 3 && pe.hasLooseBVar
      | none => false
    | .error _ => false
  | .error _ => false

#guard smokeTestArenaSubst = true
