import LeanNative.Proofs.Passes.OwnPass

/-!
# A word read from an object field (`LeanNative.Proofs.Passes.OwnReject2`)

`f (x0 : obj) := x1 := proj0 x0; inc x1; dec x0; x3 := 0; dec x1; alloc x2 := ctor0 [] [x3]; ret x2`

with a word in field `0` of `x0`: the projection is typed `obj`, but a `reuse` of `x1` would be
stuck. Fusion on the static type made this a counterexample to dropping `HeapShaped` from
`callAdm`. The pass now needs a 64-bit read of the slot, or its allocation, and leaves the module
alone (`fw_not_fused`). `HeapShaped` stays in `callAdm`, where the ownership proof uses it; whether
the theorem holds without it is open.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.PerceusReuse (runModule)

def fwDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj,
    body := .letOp 1 .obj (.projObj 0) [0] (.rcInc 1 1 (.rcDec 0 1
      (.letLit 3 (.scalar .i64) (.word .i64 0) (.rcDec 1 1 (.alloc 2 0 [] [(3, .i64)] (.ret 2)))))) }

def fwModule : Module := { moduleName := "fieldWord", decls := [fwDecl] }

theorem fwModule_ownFrag (extSig : Sig) : OwnFrag extSig fwModule :=
  ⟨fun d hd => by simp only [fwModule, List.mem_singleton] at hd; subst hd; rfl,
   fun d hd => by simp only [fwModule, List.mem_singleton] at hd; subst hd; rfl⟩

theorem fw_not_fused : runModule fwModule = fwModule := rfl

end LeanNative.Proofs.Passes.Own
