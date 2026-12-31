import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.SimdLoopSpecialize

/-! Decision records of `SimdLoopSpecialize`: closed `i64` `jp 0` headers, 2-param `i64` self-recursive scalar loops, and 2-param cyclic `.jp` loops. -/

namespace LeanNative.Transform.Decision.SimdLoopSpecialize
open LeanNative.IR.LNIR0 LeanNative.Transform.SimdLoopSpecialize

inductive Reason where
  /-- The loop header is not a supported SWAR, bit-sliced popcount, `F_2`-linear shift-XOR, or `>= 9`-byte AND-nibble loop. -/
  | otherShape

instance : Explains Reason where
  code | .otherShape => "other-shape"
  codes := ["other-shape"]
  code_mem r := by cases r; simp

def traceDecl (d : Decl) : Decl × Log Reason :=
  let (d', _, sites) := specializeDeclFull defaultSimdProfile d
  (d', sites.map fun (isDecl, siteId, applied) =>
    ⟨if isDecl then .declaration else .join, siteId,
     if applied then none else some .otherShape⟩)

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl d := rfl

end LeanNative.Transform.Decision.SimdLoopSpecialize
