import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.KWayLoopReassoc

/-! Decision records of `KWayLoopReassoc`: every top-level `jp 0` or cyclic `.jp j .. (.jmp j ..)` loop header is a site. -/

namespace LeanNative.Transform.Decision.KWayLoopReassoc
open LeanNative.IR.LNIR0 LeanNative.Transform.KWayLoopReassoc

inductive Reason where
  /-- The `.jp` loop header is not a supported sequential reduction or `>= 2`-trip affine loop. -/
  | otherShape

instance : Explains Reason where
  code | .otherShape => "other-shape"
  codes := ["other-shape"]
  code_mem r := by cases r; simp

def traceDecl (d : Decl) : Decl × Log Reason :=
  let (d', sites) := specializeDeclFull d
  (d', sites.map fun (isDecl, siteId, applied) =>
    ⟨if isDecl then .declaration else .join, siteId,
     if applied then none else some .otherShape⟩)

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl d := rfl

end LeanNative.Transform.Decision.KWayLoopReassoc
