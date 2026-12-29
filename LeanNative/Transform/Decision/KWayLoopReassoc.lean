import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.KWayLoopReassoc

/-! Decision records of `KWayLoopReassoc`: every top-level `jp 0` loop header is a site. -/

namespace LeanNative.Transform.Decision.KWayLoopReassoc
open LeanNative.IR.LNIR0 LeanNative.Transform.KWayLoopReassoc

inductive Reason where
  /-- The `jp 0` header is not a supported sequential reduction or `>= 2`-trip affine loop. -/
  | otherShape

instance : Explains Reason where
  code | .otherShape => "other-shape"
  codes := ["other-shape"]
  code_mem r := by cases r; simp

def traceDecl (d : Decl) : Decl × Log Reason :=
  let d' := runDecl d
  (d', match d.body with
    | .jp 0 .. => [⟨.join, 0, if d'.body.exactEq d.body then some .otherShape else none⟩]
    | _ => [])

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl d := rfl

end LeanNative.Transform.Decision.KWayLoopReassoc
