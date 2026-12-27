import LeanNative.IR.ExpandDel
import LeanNative.Semantics.LCNFEval
import LeanNative.Proofs.Ingest.IngestRelHeap

/-! The replacement for `del` in `ExpandDel` leaves the same heap, if the cell is exclusive and has `n`
object fields. That the compiler emits `del` only for such cells is a premise here; nothing in the code
shows it. -/
namespace LeanNative.Proofs.Ingest.ExpandDelProofs
open Lean Lean.Compiler.LCNF
open LeanNative.Semantics LeanNative.Semantics.Wave1Specs LeanNative.Semantics.LCNFImpure
open LeanNative.IR.ExpandDel
open LeanNative.Proofs.Passes.HeapRename (lookup_writeCell_self)

theorem decList_boxes (f : Nat) (h : Heap) : ∀ n, heapRcDecList f h (List.replicate n (.imm 0)) = some h
  | 0 => by simp [heapRcDecList]
  | n+1 => by
    rw [List.replicate_succ, heapRcDecList]
    have : heapRcDecAux f h (.imm 0) 1 = some h := by cases f <;> simp [heapRcDecAux]
    simp [this, decList_boxes f h n]

/-- A drop of an exclusive cell with only `box(0)` in it frees the cell and nothing else. -/
theorem drop_cleared {h : Heap} {a : Nat} {o : HeapObj} {n : Nat} (hc : h.lookup? a = some o) (rc : o.rc = 1)
    (hn : o.objs = List.replicate n (.imm 0)) : heapRcDec h (.ptr a) 1 = some (h.eraseCell a) := by
  have pos : ∃ f, h.cells.length = f + 1 := by
    cases hl : h.cells with
    | nil => simp [Heap.lookup?, hl] at hc
    | cons c cs => exact ⟨cs.length, rfl⟩
  obtain ⟨f, hf⟩ := pos
  rw [heapRcDec, hf, heapRcDecAux]
  · simp [hc, rc, hn, decList_boxes]
  · simp

theorem erased_wf (h : Heap) : valWellFormed h (.imm 0) = true := rfl

/-- The stores change only the cell, and then `k` runs. -/
theorem clearFields_run {prog ρ jps t a Q} (ht : LEnv.lookup? ρ t = some (.ptr a)) :
    ∀ (n : Nat) {h : Heap} {o : HeapObj} {k : Code .impure}, h.lookup? a = some o → o.rc = 1 → n ≤ o.objs.length →
      (∀ h', h'.eraseCell a = h.eraseCell a →
        h'.lookup? a = some { o with objs := List.replicate n (.imm 0) ++ o.objs.drop n } →
        LCNFEval prog ρ jps h' k Q) →
      LCNFEval prog ρ jps h (clearFields t n k) Q
  | 0, h, o, k, hc, _, _, run => by
    rw [clearFields]; exact run h rfl (by rw [List.replicate_zero, List.nil_append, List.drop_zero]; exact hc)
  | n+1, h, o, k, hc, rc, le, run => by
    rw [clearFields]
    refine clearFields_run ht n hc rc (Nat.le_of_succ_le le) fun h1 he hl => ?_
    have fields : (List.replicate n (Val.imm 0) ++ o.objs.drop n).set n (.imm 0) =
        List.replicate (n+1) (.imm 0) ++ o.objs.drop (n+1) := by
      rw [List.set_append_right _ _ (by rw [List.length_replicate]; exact Nat.le_refl n), List.length_replicate,
        Nat.sub_self, List.drop_eq_getElem_cons le, List.set_cons_zero, List.replicate_succ', List.append_assoc]
      rfl
    refine .oset (v := .imm 0) ht rfl
      (h' := h1.writeCell a { o with objs := List.replicate (n+1) (.imm 0) ++ o.objs.drop (n+1) }) ?_ (run _ ?_ ?_)
    · have len : n < (List.replicate n (Val.imm 0) ++ o.objs.drop n).length := by simp; omega
      unfold heapObjSet
      rw [hl]
      dsimp only
      rw [ite_eq_left rc, ite_eq_left len, ite_eq_left (erased_wf _), fields]
    · rw [Ingest.eraseCell_writeCell_self, he]
    · exact lookup_writeCell_self _ _ _ (by simp [rc])

/-- **The replacement on the path of the cell** has every run that `del t; k` has there. -/
theorem expanded_cell {prog ρ jps t a Q} {h : Heap} {o : HeapObj} {k : Code .impure}
    (ht : LEnv.lookup? ρ t = some (.ptr a)) (hc : h.lookup? a = some o) (rc : o.rc = 1)
    (run : LCNFEval prog ρ jps (h.eraseCell a) k Q) :
    LCNFEval prog ρ jps h (clearFields t o.objs.length (.dec t 1 true false none k)) Q := by
  refine clearFields_run ht _ hc rc (Nat.le_refl _) fun h' he hl => ?_
  refine .dec ht ?_ (drop_cleared (n := o.objs.length) hl rc (by simp)) (he ▸ run)
  all_goals simp

/-- The join point `j` that holds the rest of the code. -/
def rest (i : Nat) (ty : Expr) (k : Code .impure) (ρ : LEnv) (jps : List LJPEntry) : List LJPEntry :=
  let j : FVarId := ⟨.num `_ln_del i⟩
  .mk j [] ρ jps k :: jps.filter fun e => e.id != j

theorem fvar_self (x : FVarId) : (x == x) = true := show (x.name == x.name) = true from beq_self_eq_true _

theorem rest_jump {prog ρ jps h i ty Q} {k : Code .impure} (run : LCNFEval prog ρ (rest i ty k ρ jps) h k Q) :
    LCNFEval prog ρ (rest i ty k ρ jps) h (.jmp ⟨.num `_ln_del i⟩ #[]) Q :=
  .jmp (vs := []) (ps := []) (ρ' := ρ) rfl (by simp [rest, LJPEntry.id, fvar_self]) rfl run

/-- **All of the replacement, flag `0`**: the runs of `del t; k` on an exclusive cell with `n` fields. The rest of the code sees one
more join point, whose name no source has. -/
theorem expanded_run {prog ρ jps t flag a ty i Q} {h : Heap} {o : HeapObj} {k : Code .impure}
    (hf : LEnv.lookup? ρ flag = some (.word .i8 0)) (ht : LEnv.lookup? ρ t = some (.ptr a))
    (hc : h.lookup? a = some o) (rc : o.rc = 1)
    (run : LCNFEval prog ρ (rest i ty k ρ jps) (h.eraseCell a) k Q) :
    LCNFEval prog ρ jps h (expanded i t flag o.objs.length ty k) Q :=
  .jp (.cases hf (t := 0) rfl rfl (expanded_cell ht hc rc (rest_jump run)))

/-- **Flag `1`**: there is no cell, and nothing is freed. -/
theorem expanded_skip {prog ρ jps t flag n ty i Q} {h : Heap} {k : Code .impure}
    (hf : LEnv.lookup? ρ flag = some (.word .i8 1)) (run : LCNFEval prog ρ (rest i ty k ρ jps) h k Q) :
    LCNFEval prog ρ jps h (expanded i t flag n ty k) Q :=
  .jp (.cases hf (t := 1) rfl rfl (rest_jump run))

/-! ## Planted faults -/

/-- An exclusive cell at 1 whose field is the exclusive cell at 0. -/
def parent : Heap := { cells := [(1, ⟨1, 0, [.ptr 0], []⟩), (0, ⟨1, 0, [], []⟩)], nextAddr := 2 }

/-- `del` keeps the field alive. -/
theorem del_keeps : ((parent.eraseCell 1).lookup? 0).isSome = true := by decide

/-- A plain drop does not: the field dies too, and later uses of it are stuck. -/
theorem plain_drop_frees_field : ((heapRcDec parent (.ptr 1) 1).bind (·.lookup? 0)) = none := by
  simp [parent, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell]

/-- One field too many is stuck, since the store is outside the cell. -/
theorem one_too_many_stuck : heapObjSet parent 1 1 (.imm 0) = none := by decide

/-- On a shared cell the stores are stuck too, so the premise on the count is needed. -/
theorem shared_stuck : heapObjSet { parent with cells := [(1, ⟨2, 0, [.ptr 0], []⟩)] } 1 0 (.imm 0) = none := by decide

/-- A drop of a shared cell takes one count and leaves the cell and its field to the other owner. -/
theorem shared_drop_keeps : ((heapRcDec { parent with cells := [(1, ⟨2, 0, [.ptr 0], []⟩), (0, ⟨1, 0, [], []⟩)] } (.ptr 1) 1).map
    fun h => (h.lookup? 1, h.lookup? 0)) = some (some ⟨1, 0, [.ptr 0], []⟩, some ⟨1, 0, [], []⟩) := by
  simp [parent, heapRcDec, heapRcDecAux, Heap.lookup?, Heap.writeCell]

/-- After `del` the cell is gone: a store into it and a second drop are both stuck. -/
theorem used_after_stuck : heapObjSet (parent.eraseCell 1) 1 0 (.imm 0) = none ∧
    heapRcDec (parent.eraseCell 1) (.ptr 1) 1 = none := by
  constructor
  · decide
  · simp [parent, heapRcDec, heapRcDecAux, Heap.lookup?, Heap.eraseCell]

end LeanNative.Proofs.Ingest.ExpandDelProofs
