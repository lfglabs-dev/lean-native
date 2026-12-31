import LeanNative.Transform.SimdLoopSpecialize

/-! # `simd-loop-specialize` changes nothing unless `eligibleDecl d` holds. -/

namespace LeanNative.Transform.Eligible.SimdLoopSpecialize
open LeanNative.IR.LNIR0 LeanNative.Transform.SimdLoopSpecialize

def eligible (d : Decl) : Bool :=
  eligibleDecl d

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl d = d := by
  simp only [eligible, eligibleDecl, Bool.or_eq_false_iff] at h
  obtain ⟨⟨hClosed, hKern⟩, hF2⟩ := h
  unfold runDecl specializeDeclFull
  simp only [hClosed, hKern, hF2, Bool.false_eq_true, ↓reduceIte]

end LeanNative.Transform.Eligible.SimdLoopSpecialize
