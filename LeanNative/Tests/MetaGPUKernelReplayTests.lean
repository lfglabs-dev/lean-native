import LeanNative.GPU.Meta.KernelReplay

open LeanNative.GPU.Meta.KernelReplay

#check reconstruct_zero_fuel_and_none_rejected
#check replayTheoremToLog_soundness_and_rejects_none
#check replayTheoremToLog_dangling_fvar_rejected
#check reconstructLevel_and_expr_roundtrip_witness

#print axioms reconstruct_zero_fuel_and_none_rejected
#print axioms replayTheoremToLog_soundness_and_rejects_none
#print axioms replayTheoremToLog_dangling_fvar_rejected
#print axioms reconstructLevel_and_expr_roundtrip_witness

def smokeTestKernelReplay : Bool :=
  let zeroLvl := PackedLevel.pack .zero
  let succLvl := PackedLevel.pack .succ (LevelRef.mkPersistent 0).raw 0
  let penv : PersistentEnv :=
    { names := #[.str .anonymous "Nat"], levels := #[zeroLvl, succLvl]
      exprs := #[PackedExpr.pack .sort 0 0 0 (LevelRef.mkPersistent 1).raw 0 0], extraWords := #[] }
  match reconstructExpr penv {} 4 (ArenaRef.mkPersistent 0), reconstructExpr penv {} 4 ArenaRef.none with
  | .ok (.sort (.succ .zero)), .error _ => ({} : ReplayLog).acceptedCount == 0
  | _, _ => false

#guard smokeTestKernelReplay = true
