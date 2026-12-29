import LeanNative.Transform.SimdLoopSpecialize

/-! # `simd-loop-specialize` changes nothing unless `d` is a closed `i64` declaration. -/

namespace LeanNative.Transform.Eligible.SimdLoopSpecialize
open LeanNative.IR.LNIR0 LeanNative.Transform.SimdLoopSpecialize

def eligible (d : Decl) : Bool :=
  d.params.isEmpty && d.retTy == .scalar .i64

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl d = d := by
  simp only [eligible] at h
  simp only [runDecl, specializeDeclWithPlan, h]
  rfl

end LeanNative.Transform.Eligible.SimdLoopSpecialize
