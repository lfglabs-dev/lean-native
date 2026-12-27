import LeanNative.Proofs.Passes.OwnCheck
import LeanNative.Proofs.Passes.PerceusAliasReject
import LeanNative.Proofs.Passes.PerceusHeapAliasReject
import LeanNative.Proofs.Passes.PerceusUniq
import LeanNative.Proofs.Passes.InlineDanglingReject

/-!
# The ownership checker against the known counterexamples (`LeanNative.Proofs.Passes.OwnReject`)

* #99 (`reuseModule`, slot read after its last token), #106 (`inlModule`, argument passed after
  `dec`) and #110 (`heapAliasModule`, slot stored in a cell, then dec'd) are rejected by the
  checker for every external signature.
* #100 (`aliasModule`, two parameters alias one cell with `rc = 1`) passes the checker: the
  aliasing is a property of the call configuration, and `OwnAdm.aliasCfg_not_ownAdm` rejects it.
* `wordSlotModule`: a word in an `obj` slot. Fusion needs a proof in the code that the slot holds
  a boxed number, so this module is left alone (`wordSlot_not_fused`). The checker rejects it too
  (`own_rejects_wordSlot`).
* Non-vacuity: `ownModule` fuses a dead owned parameter; it is in the fragment for every external
  signature and outside `LocalUnique`.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.ModRefines

/-! ## Rejected by the checker, for every external signature -/

/-- #99: the slot is read after its last token is spent. -/
theorem own_rejects_liveRead (extSig : Sig) :
    ¬ OwnOK extSig PerceusReuseReject.reuseModule := fun h =>
  absurd (h _ (List.mem_singleton_self _)) (by intro e; cases e)

/-- #106: the argument is passed after `dec`. -/
theorem own_rejects_dangling (extSig : Sig) :
    ¬ OwnOK extSig InlineDanglingReject.inlModule := fun h =>
  absurd (h InlineDanglingReject.fDecl (by simp [InlineDanglingReject.inlModule])) (by intro e; cases e)

/-- #110: the slot's token moved into a heap field, then the slot is dec'd. -/
theorem own_rejects_heapAlias (extSig : Sig) :
    ¬ OwnOK extSig PerceusHeapAliasReject.heapAliasModule := fun h =>
  absurd (h _ (List.mem_singleton_self _)) (by intro e; cases e)

/-! ## #100's code passes the checker -/

/-- A signature where every external argument is a borrowed object and every result is a pointer. -/
def borrowAllSig : Sig := fun _ n => (List.replicate n { id := 0, ty := .obj, borrow := true }, false)

theorem aliasModule_ownOK : OwnOK borrowAllSig PerceusAliasReject.aliasModule := by decide

/-! ## Non-vacuity -/

/-- `f (x0 : obj) := x2 := x0.scalar[0]; dec x0; alloc x1 := ctor0 [] [x2]; ret x1`: a dead owned
    box is reused. -/
def ownDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj,
    body := .letOp 2 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 0 1 (.alloc 1 0 [] [(2, .i64)] (.ret 1))) }

def ownModule : Module := { moduleName := "own", decls := [ownDecl] }

theorem ownModule_ownOK (extSig : Sig) : OwnOK extSig ownModule := by
  intro d hd
  simp only [ownModule, List.mem_singleton] at hd
  subst hd; rfl

theorem ownModule_not_localUnique : ¬ PerceusUniq.LocalUnique ownModule := by decide

theorem ownModule_fuses : (runDecl ownDecl).body =
    .letOp 2 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.reuse 1 0 0 [] [(2, .i64)] (.ret 1)) := rfl

/-! ## A word in an object slot

`x0 : obj` holds a word. A `reuse` of it would be stuck, while the reference decrements the word (a
no-op) and allocates. Object types therefore do not justify fusion; a 64-bit read of the slot does,
because it is stuck on a word. -/

/-- `f () := x0 : obj := word 0; x2 := 0; dec x0; alloc x1 := ctor0 [] [x2]; ret x1`. -/
def wordSlotDecl : Decl :=
  { name := "f", params := [], retTy := .obj,
    body := .letLit 0 .obj (.word .i64 0) (.letLit 2 (.scalar .i64) (.word .i64 0)
      (.rcDec 0 1 (.alloc 1 0 [] [(2, .i64)] (.ret 1)))) }

def wordSlotModule : Module := { moduleName := "wordSlot", decls := [wordSlotDecl] }

/-- The whole pass leaves the module alone. -/
theorem wordSlot_not_fused : runModule wordSlotModule = wordSlotModule := rfl

theorem own_rejects_wordSlot (sig : Sig) : okDecl sig wordSlotDecl = false := rfl

end LeanNative.Proofs.Passes.Own
