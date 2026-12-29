import LeanNative.Transform.NatCountdownSpec

/-! # `nat-countdown-spec` looks only at recursive functions of two parameters. -/

namespace LeanNative.Transform.Eligible.NatCountdownSpec
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.NatCountdownSpec

def eligible (d : Decl) : Bool := d.recursive && d.params.length == 2

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl d = d := by
  have : candidate d = none := by
    rw [candidate_eq]
    split
    next _ _ _ _ hp _ hr => simp [eligible, hp, hr] at h
    · rfl
  simp only [runDecl, this]

end LeanNative.Transform.Eligible.NatCountdownSpec
