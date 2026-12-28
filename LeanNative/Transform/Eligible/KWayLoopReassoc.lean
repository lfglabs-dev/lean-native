import LeanNative.Transform.KWayLoopReassoc

/-! # `kway-loop-reassoc` changes nothing unless the body starts with `jp 0`. -/

namespace LeanNative.Transform.Eligible.KWayLoopReassoc
open LeanNative.IR.LNIR0 LeanNative.Transform.KWayLoopReassoc

def eligible (d : Decl) : Bool :=
  match d.body with
  | .jp 0 .. => true
  | _ => false

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl d = d := by
  rcases d with ⟨nm, ps, rt, body, rec⟩
  cases body <;> simp only [eligible] at h
  all_goals
    try (rename_i j _ _ _; cases j; · contradiction)
    simp only [runDecl, specializeCode, matchSquareBodyParam?, matchSquareBodyClosed?,
      matchAffineLoopClosed?]

end LeanNative.Transform.Eligible.KWayLoopReassoc
