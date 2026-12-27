import LeanNative.Transform.RangeSpec

/-! # `range-spec` changes only what its planner has a plan for.

The planner is most of the pass, so this test saves nothing. It says which declarations can change. -/

namespace LeanNative.Transform.Eligible.RangeSpec
open LeanNative.IR.LNIR0 LeanNative.Transform.RangeSpec

def eligible (plan : Decl → Option Plan) (d : Decl) : Bool := (plan d).isSome

/-- Skipping loses no rewrite. -/
theorem complete (plan : Decl → Option Plan) (d : Decl) (h : eligible plan d = false) : runDecl plan d = d := by
  simp only [eligible, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  simp only [runDecl, h]

end LeanNative.Transform.Eligible.RangeSpec
