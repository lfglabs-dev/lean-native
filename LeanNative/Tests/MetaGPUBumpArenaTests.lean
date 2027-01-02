import LeanNative.GPU.Meta.BumpArena

open LeanNative.GPU.Meta.BumpArena

#check saveState_restoreState_id
#check restoreState_clamps_watermarks_and_preserves_frame
#check allocExpr_preserves_prefix_and_frame
#check allocExpr_hashcons_and_trail_rollback_witness

#print axioms saveState_restoreState_id
#print axioms restoreState_clamps_watermarks_and_preserves_frame
#print axioms allocExpr_preserves_prefix_and_frame
#print axioms allocExpr_hashcons_and_trail_rollback_witness

def smokeTestBumpArena : Bool :=
  let a0 := init 5 4 2 2 2
  match allocExpr a0 (PackedExpr.pack .bvar 0 0 0 1 0 0) with
  | .ok (a1, r1) => match allocExpr a1 (PackedExpr.pack .bvar 0 0 0 1 0 0) with
    | .ok (a2, r2) => r1 == r2 && r1.isLocal && a2.warpId == 5 && a2.exprTop == 1
    | .error _ => false
  | .error _ => false

#guard smokeTestBumpArena = true
