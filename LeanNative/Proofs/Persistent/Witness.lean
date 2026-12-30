import LeanNative.Proofs.Persistent.Agree
import LeanNative.Proofs.Persistent.Keep
import LeanNative.Proofs.Persistent.Mark
import LeanNative.Semantics.Wave1Specs

/-!
# Persistent objects: one heap, what may happen to it, and two wrong models (`LeanNative.Proofs.Persistent.Witness`)

The heap `h₀` is a pair of a small number and a one-field object, with count 1 each. `h₁` is `h₀` after
`lean_mark_persistent` of the pair, plus an ordinary object at 2.
-/

namespace LeanNative.Proofs.Persistent.Witness

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Semantics.Wave1Specs
open LeanNative.Proofs.Persistent

def h₀ : Heap :=
  { cells := [(0, { rc := 1, tag := 0, objs := [.imm 7, .ptr 1], scalars := [] }),
      (1, { rc := 1, tag := 1, objs := [.imm 3], scalars := [] })], nextAddr := 2 }

def h₁ : Heap :=
  { cells := [(2, { rc := 1, tag := 0, objs := [.imm 5, .imm 6], scalars := [] }),
      (1, { rc := 2, tag := 1, objs := [.imm 3], scalars := [], pers := true }),
      (0, { rc := 2, tag := 0, objs := [.imm 7, .ptr 1], scalars := [], pers := true })], nextAddr := 3 }

/-- `heapRcDecAux` is not reduced by the kernel, so its runs go through `simp`. -/
local macro "run" : tactic => `(tactic| simp [heapReuse, heapAlloc, heapRcInc, heapRcDec, heapRcDecAux, heapRcDecList, Old.heapRcDec,
  Old.heapRcDecAux, Old.heapRcDecList, Old.lookup?, Heap.lookup?, HeapObj.minRc, Heap.writeCell, Heap.eraseCell, valWellFormed,
  Heap.isLive, heapObjSet, heapTagSet, evalPrimOp, layoutScalars, h₁])

/-- Marking the pair marks what it points to. The new object at 2 has no mark. -/
theorem marked : (h₀.markPersistent (.ptr 0)).bind (heapAlloc · 0 [.imm 5, .imm 6] []) = some (.ptr 2, h₁) := by
  decide +kernel

theorem h₁_below : PersBelow h₁ := by
  rintro a ⟨o, ho, -⟩
  match a with
  | 0 | 1 | 2 => decide
  | n + 3 => simp [Heap.lookup?, h₁] at ho

/-- **A persistent object is not updated in place.** `reuse` builds a new object and leaves the old one, the setters
    are stuck, and the object looks shared. -/
theorem not_in_place :
    (heapReuse h₁ (.ptr 0) 0 [.imm 1, .imm 2] []).map (fun r => (r.1, r.2.lookup? 0)) = some (.ptr 3, h₁.lookup? 0) ∧
    heapObjSet h₁ 0 0 (.imm 9) = none ∧ heapTagSet h₁ 0 1 = none ∧
    evalPrimOp .isShared [.ptr 0] h₁ = some (.word .i8 1) := by run

/-- The ordinary object beside it is updated in place: the statement above is not true for want of reuse. -/
theorem exclusive_in_place :
    (heapReuse h₁ (.ptr 2) 0 [.imm 1, .imm 2] []).map (·.1) = some (.ptr 2) ∧
    (heapObjSet h₁ 2 0 (.imm 9)).isSome = true ∧ evalPrimOp .isShared [.ptr 2] h₁ = some (.word .i8 0) := by run

/-- **A persistent object is not freed**, however many references are given up, and `inc` does not count either. -/
theorem not_freed : heapRcDec h₁ (.ptr 0) 5 = some h₁ ∧ heapRcInc h₁ (.ptr 0) 5 = some h₁ := by run

theorem dec1 : heapRcDec h₁ (.ptr 0) 1 = some h₁ := by run

/-- Gives up `x` three times, more often than its unused count of 2, and then returns it. -/
def drop3 : Code := .rcDec 0 1 (.rcDec 0 1 (.rcDec 0 1 (.ret 0)))

/-- **A run over the persistent object ends with the heap it began with.** -/
theorem drop3_runs : OmniEval {} [(0, .ptr 0)] [] h₁ drop3 fun v h => v = .ptr 0 ∧ h = h₁ :=
  .rcDec rfl dec1
    (.rcDec rfl dec1
      (.rcDec rfl dec1 (.ret rfl (by decide +kernel) ⟨rfl, rfl⟩)))

/-- The premises of `OmniEval.frame` hold for it. -/
theorem drop3_frame : OmniEval {} [(0, .ptr 0)] [] h₁ drop3 fun v h => (v = .ptr 0 ∧ h = h₁) ∧ Frame h₁ h :=
  OmniEval.frame h₁_below (fun _ _ _ _ _ x => x.elim) drop3_runs

/-- **The model in which `dec` counts a persistent object is refused**: it does not keep the marked cells. That is
    `Old.heapRcDec`, the function before the mark. -/
theorem counting_dec_refused :
    ¬ ∀ (h h' : Heap) (v : Val) (n : Nat), PersBelow h → Old.heapRcDec h v n = some h' → Frame h h' := by
  intro H
  obtain ⟨h', e, hn⟩ : ∃ h', Old.heapRcDec h₁ (.ptr 0) 1 = some h' ∧ h'.lookup? 0 = none := by run
  have := ((H h₁ h' _ _ h₁_below e).same 0 _ rfl).1
    (by decide +kernel : h₁.lookup? 0 = some { rc := 2, tag := 0, objs := [.imm 7, .ptr 1], scalars := [], pers := true })
  rw [hn] at this; cases this

/-- The same model frees the object under a run that C carries out: `drop3` has no run in it. -/
theorem counting_dec_frees : (Old.heapRcDec h₁ (.ptr 0) 2).map (·.lookup? 0) = some none ∧
    Old.heapRcDec h₁ (.ptr 0) 3 = none := by run

/-- **Marking only the object itself is refused**: its child stays countable, so the heap is not closed. -/
theorem shallow_mark_refused : ¬ (h₀.writeCell 0
    { rc := 2, tag := 0, objs := [.imm 7, .ptr 1], scalars := [], pers := true }).PersClosed := by
  intro H
  obtain ⟨o, ho, hp⟩ := H 0 { rc := 2, tag := 0, objs := [.imm 7, .ptr 1], scalars := [], pers := true }
    (by decide +kernel) rfl 1 (by simp)
  have e : o = { rc := 1, tag := 1, objs := [.imm 3], scalars := [] } := Option.some.inj (ho.symm.trans (by decide +kernel))
  rw [e] at hp; cases hp

/-- A marked pair that points to an ordinary object: `lean_mark_persistent` never leaves such a heap behind. -/
def openHeap : Heap := h₀.writeCell 0 { rc := 2, tag := 0, objs := [.imm 7, .ptr 1], scalars := [], pers := true }

/-- **Marking does not repair a heap that is not closed**: the pair has the mark already, so its child is skipped, as in C.
So `markPersistent_closed` needs its premise. -/
theorem open_heap_stays_open : openHeap.markPersistent (.ptr 0) = some openHeap ∧ ¬ openHeap.PersClosed :=
  ⟨by decide +kernel, shallow_mark_refused⟩

/-- **`PersBelow` is needed**: if a marked cell stands at `nextAddr`, an allocation takes its place. No run that begins with
a sound heap comes there, since each new cell raises `nextAddr`. -/
theorem alloc_over_marked :
    let h : Heap := { cells := [(0, { rc := 2, tag := 1, objs := [], scalars := [], pers := true })], nextAddr := 0 }
    ¬ PersBelow h ∧ (heapAlloc h 0 [] []).map (fun r => (r.1, (r.2.lookup? 0).map (·.pers))) = some (.ptr 0, some false) :=
  ⟨fun H => absurd (H 0 ⟨_, rfl, rfl⟩) (Nat.lt_irrefl 0), by decide +kernel⟩

/-! ## `inc` and `dec` with the flag, in the source -/

private theorem var_eq (x : Lean.FVarId) : (x == x) = true := by
  cases x with | mk n => exact beq_self_eq_true n

open LCNFImpure in
/-- `inc x; dec x; dec x; dec x; return x` with the flag on each, as the LCNF compiler writes it for a constant `x`. -/
def flagged (x : Lean.FVarId) : Lean.Compiler.LCNF.Code .impure :=
  .inc x 1 true true (.dec x 1 true true none (.dec x 1 true true none (.dec x 1 true true none (.return x))))

/-- **The flagged operations run on a persistent object and leave the heap as it is**, although they take more than they
    give. The fragment accepts them. -/
theorem flagged_runs (prog : LCNFImpure.LProg) (x : Lean.FVarId) :
    LCNFImpure.LCNFEval prog [(x, .ptr 0)] [] h₁ (flagged x) (fun v h => v = .ptr 0 ∧ h = h₁) ∧
      LCNFImpure.InFragment (flagged x) = true := by
  have hx : LCNFImpure.LEnv.lookup? [(x, .ptr 0)] x = some (.ptr 0) := by simp [LCNFImpure.LEnv.lookup?, var_eq]
  have hp : LCNFImpure.valPersistent h₁ (.ptr 0) = true := by decide
  exact ⟨.incPersistent hx hp (.decPersistent hx hp (.decPersistent hx hp (.decPersistent hx hp
    (.ret hx (by decide) ⟨rfl, rfl⟩)))), by simp [LCNFImpure.InFragment, LCNFImpure.inFragAux, flagged, LCNFImpure.tokFree]⟩

/-- Refuted mutant: on the ordinary object at 2 the flag is wrong, and there is no run. A rule without the premise would
    give one that leaves the count as it is, while `ingest` emits an `rcInc` and three `rcDec` that count. -/
theorem flag_on_ordinary_stuck (prog : LCNFImpure.LProg) (x : Lean.FVarId) (Q : Val → Heap → Prop) :
    ¬ LCNFImpure.LCNFEval prog [(x, .ptr 2)] [] h₁ (flagged x) Q := by
  intro hE
  cases hE with
  | incPersistent hx hp _ =>
    simp [LCNFImpure.LEnv.lookup?, var_eq] at hx
    subst hx
    exact absurd hp (by decide)

end LeanNative.Proofs.Persistent.Witness
