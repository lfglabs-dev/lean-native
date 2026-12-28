import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.SimdLoopSpecialize

/-! Decision records of `SimdLoopSpecialize`: every closed `i64` `jp 0` loop header is a site. -/

namespace LeanNative.Transform.Decision.SimdLoopSpecialize
open LeanNative.IR.LNIR0 LeanNative.Transform.SimdLoopSpecialize

inductive Reason where
  /-- The `jp 0` loop header is not a profitable SWAR or `>= 9`-byte AND-nibble classification loop. -/
  | otherShape

instance : Explains Reason where
  code | .otherShape => "other-shape"
  codes := ["other-shape"]
  code_mem r := by cases r; simp

def traceDecl (d : Decl) : Decl × Log Reason :=
  let d' := runDecl d
  (d', if d.params.isEmpty && d.retTy == .scalar .i64 then
    match d.body with
    | .jp 0 .. => [⟨.join, 0, if d'.body.exactEq d.body then some .otherShape else none⟩]
    | _ => []
  else [])

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl d := rfl

end LeanNative.Transform.Decision.SimdLoopSpecialize
