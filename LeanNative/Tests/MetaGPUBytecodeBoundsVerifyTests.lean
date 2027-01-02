import LeanNative.GPU.Meta.BytecodeBoundsVerify

open LeanNative.GPU.Meta.BytecodeBoundsVerify

#check verifyOpBounds_sound_step
#check verifyModuleBounds_implies_run_no_oob
#check verifyModuleBounds_valid_and_rejects_oob_mutants

#print axioms verifyOpBounds_sound_step
#print axioms verifyModuleBounds_implies_run_no_oob
#print axioms verifyModuleBounds_valid_and_rejects_oob_mutants

def smokeTestBoundsVerify : Bool :=
  let res := runChecked witnessValidModule 8 { fnIdx := 0, pc := 0, regs := #[1, 0] }
  match res with
  | .ok st => st.halted && st.regs == #[42, 42]
  | .error _ => false

#guard smokeTestBoundsVerify = true
