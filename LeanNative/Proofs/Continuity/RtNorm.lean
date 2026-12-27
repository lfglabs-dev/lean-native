import LeanNative.Proofs.Lowering.RtLaws
import LeanNative.Proofs.Passes.HeapRenameOps
import LeanNative.Proofs.Passes.ValNorm

/-!
# Heaps up to what C can see (`LeanNative.Proofs.Continuity.RtNorm`)

The C code cannot tell `.unit` in an object field from the boxed 0, nor a `usize` field from an `i64` field. `nh`
picks one heap for all heaps that look the same to C. The heap operations commute with `nh` and keep `Inv`, the
conditions under which a heap can be written to memory. `RtModel` builds an oracle on this.
-/

namespace LeanNative.Proofs.Continuity.RtModel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.ValNorm

def ns : ScalarTy → ScalarTy
  | .usize => .i64
  | s => s

def nv : Val → Val
  | .unit => .imm 0
  | .word s b => .word (ns s) b
  | v => v

def nf (x : ScalarTy × BitVec 64) : ScalarTy × BitVec 64 := (ns x.1, x.1.clamp x.2)

def no (o : HeapObj) : HeapObj := { o with objs := o.objs.map nv, scalars := o.scalars.map nf }

def nh (h : Heap) : Heap := { h with cells := h.cells.map fun c => (c.1, no c.2) }

theorem ns_bits (s : ScalarTy) : (ns s).bits = s.bits := by cases s <;> rfl
theorem ns_size (s : ScalarTy) : (ns s).byteSize = s.byteSize := by cases s <;> rfl
theorem ns_clamp (s : ScalarTy) (b : BitVec 64) : (ns s).clamp b = s.clamp b := by cases s <;> rfl

theorem nh_filter (p : Addr → Bool) (l : List (Addr × HeapObj)) :
    (l.map fun c => (c.1, no c.2)).filter (fun c => p c.1) =
      (l.filter fun c => p c.1).map fun c => (c.1, no c.2) := by
  rw [List.filter_map]; rfl

theorem nh_write (h : Heap) (a : Addr) (o : HeapObj) : nh (h.writeCell a o) = (nh h).writeCell a (no o) := by
  simp only [nh, Heap.writeCell, List.map_cons, nh_filter (· != a)]

theorem nh_erase (h : Heap) (a : Addr) : nh (h.eraseCell a) = (nh h).eraseCell a := by
  simp only [nh, Heap.eraseCell, nh_filter (· != a)]

theorem nh_lookup (h : Heap) (a : Addr) : (nh h).lookup? a = (h.lookup? a).map no := by
  unfold Heap.lookup? nh
  simp only [List.find?_map]
  have : ((fun c : Addr × HeapObj => c.1 == a) ∘ fun c : Addr × HeapObj => (c.1, no c.2)) = fun c => c.1 == a := rfl
  rw [this]
  cases h.cells.find? (fun c => c.1 == a) with
  | none => rfl
  | some c =>
    simp only [Option.map_some, no]
    split <;> rfl

theorem nh_live (h : Heap) (a : Addr) : (nh h).isLive a = h.isLive a := by
  simp [Heap.isLive, nh_lookup]

theorem nh_wf (h : Heap) (v : Val) : valWellFormed (nh h) (nv v) = valWellFormed h v := by
  cases v <;> simp [valWellFormed, nv, nh_live]

theorem nh_allWf (h : Heap) (vs : List Val) : (vs.map nv).all (valWellFormed (nh h)) = vs.all (valWellFormed h) := by
  simp [List.all_map, Function.comp_def, nh_wf]

/-- What an object field may hold. The bound is that of a 64-bit boxed number. -/
def Field : Val → Prop
  | .word _ _ => False
  | .imm n => n < 2 ^ 63
  | _ => True

/-- The fields of `o` are objects, with pointers below `n`. -/
def FieldsOK (n : Nat) (o : HeapObj) : Prop := ∀ v ∈ o.objs, Field v ∧ ∀ a, v = .ptr a → a < n

/-- What memory needs of a heap. -/
structure Inv (h : Heap) : Prop where
  keys : KeysNodup h
  cells : ∀ c ∈ h.cells, c.1 < h.nextAddr ∧ FieldsOK h.nextAddr c.2

theorem Inv.look {h a o} (H : Inv h) (hl : h.lookup? a = some o) : a < h.nextAddr ∧ FieldsOK h.nextAddr o :=
  H.cells _ (lookup_mem hl)

theorem Inv.ptrs {h} (H : Inv h) : LeanNative.Proofs.Lowering.ObjRel.PtrsBelow h := fun _ _ hl =>
  ⟨(H.look hl).1, fun c hc => ((H.look hl).2 _ hc).2 c rfl⟩

theorem Inv.erase {h} (H : Inv h) (a : Addr) : Inv (h.eraseCell a) :=
  ⟨keysNodup_eraseCell H.keys a, fun c hc => H.cells c (List.mem_filter.1 hc |>.1)⟩

theorem Inv.write {h a o} (H : Inv h) (ha : a < h.nextAddr) (ho : FieldsOK h.nextAddr o) : Inv (h.writeCell a o) := by
  refine ⟨keysNodup_writeCell H.keys a o, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨ha, ho⟩
  · exact H.cells c (List.mem_filter.1 hc |>.1)

theorem Inv.next {h n} (H : Inv h) (hn : h.nextAddr ≤ n) : Inv { h with nextAddr := n } :=
  ⟨H.keys, fun c hc => ⟨Nat.lt_of_lt_of_le (H.cells c hc).1 hn, fun v hv =>
    ⟨((H.cells c hc).2 v hv).1, fun a ha => Nat.lt_of_lt_of_le (((H.cells c hc).2 v hv).2 a ha) hn⟩⟩⟩

/-- `h'` follows `h` by an operation that adds no address. -/
def Same (h h' : Heap) : Prop := Inv h' ∧ h'.nextAddr = h.nextAddr

theorem inc_nh {h v n h'} (hi : heapRcInc h v n = some h') (H : Inv h) :
    heapRcInc (nh h) (nv v) n = some (nh h') ∧ Same h h' := by
  unfold heapRcInc at hi ⊢
  split at hi
  · rename_i hn
    split at hi <;> cases hi
    rename_i hw
    simp only [hn, ↓reduceIte, nh_wf, hw]
    exact ⟨trivial, ⟨H, rfl⟩⟩
  · rename_i hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | ptr a =>
      simp only [nv, nh_lookup] at hi ⊢
      cases hl : h.lookup? a with
      | none => simp [hl] at hi
      | some o =>
        simp only [hl, Option.some.injEq, Option.map_some] at hi ⊢
        subst hi
        exact ⟨by rw [nh_write]; rfl, H.write (H.look hl).1 (H.look hl).2, rfl⟩
    | word _ _ => cases hi; exact ⟨rfl, ⟨H, rfl⟩⟩
    | imm _ => cases hi; exact ⟨rfl, ⟨H, rfl⟩⟩
    | unit => cases hi; exact ⟨rfl, ⟨H, rfl⟩⟩

theorem decList_nh {f : Nat} (hA : ∀ h v n h', heapRcDecAux f h v n = some h' → Inv h →
      heapRcDecAux f (nh h) (nv v) n = some (nh h') ∧ Same h h') :
    ∀ vs h h', heapRcDecList f h vs = some h' → Inv h →
      heapRcDecList f (nh h) (vs.map nv) = some (nh h') ∧ Same h h'
  | [], h, h', hd, H => by simp only [heapRcDecList, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecList], ⟨H, rfl⟩⟩
  | v :: vs, h, h', hd, H => by
    simp only [heapRcDecList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨h1, h1e, hd⟩ := hd
    obtain ⟨e1, I1, n1⟩ := hA _ _ _ _ h1e H
    obtain ⟨e2, I2, n2⟩ := decList_nh hA vs h1 h' hd I1
    refine ⟨?_, I2, n2.trans n1⟩
    simp only [List.map_cons, heapRcDecList, e1, Option.bind_eq_bind, Option.bind_some, e2]

theorem decAux_nh : ∀ (f : Nat) h v n h', heapRcDecAux f h v n = some h' → Inv h →
    heapRcDecAux f (nh h) (nv v) n = some (nh h') ∧ Same h h' := by
  intro f
  induction f with
  | zero =>
    intro h v n h' hd H
    cases n with
    | zero =>
      simp only [heapRcDecAux, nh_wf] at hd ⊢
      split at hd <;> cases hd
      rename_i hw
      simp only [hw, ↓reduceIte]; exact ⟨trivial, ⟨H, rfl⟩⟩
    | succ n =>
      cases v with
      | ptr a =>
        simp only [heapRcDecAux, nv, nh_lookup, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd ⊢
        obtain ⟨o, hl, hd⟩ := hd
        split at hd
        · cases hd
        · split at hd <;> cases hd
          rename_i h1 h2
          refine ⟨⟨no o, by simp [hl], ?_⟩, H.write (H.look hl).1 (H.look hl).2, rfl⟩
          simp only [no, h1, h2, ↓reduceIte, nh_write]
      | word _ _ => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], H, rfl⟩
      | imm _ => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], H, rfl⟩
      | unit => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], H, rfl⟩
  | succ f ih =>
    intro h v n h' hd H
    cases n with
    | zero =>
      simp only [heapRcDecAux, nh_wf] at hd ⊢
      split at hd <;> cases hd
      rename_i hw
      simp only [hw, ↓reduceIte]; exact ⟨trivial, ⟨H, rfl⟩⟩
    | succ n =>
      cases v with
      | ptr a =>
        simp only [heapRcDecAux, nv, nh_lookup, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd ⊢
        obtain ⟨o, hl, hd⟩ := hd
        split at hd
        · cases hd
        · rename_i h1
          split at hd
          · cases hd
            rename_i h2
            refine ⟨⟨no o, by simp [hl], ?_⟩, H.write (H.look hl).1 (H.look hl).2, rfl⟩
            simp only [no, h1, h2, ↓reduceIte, nh_write]
          · rename_i h2
            obtain ⟨e, I⟩ := decList_nh ih _ _ _ hd (H.erase a)
            refine ⟨⟨no o, by simp [hl], ?_⟩, I⟩
            simp only [no, h1, h2, ↓reduceIte, ← nh_erase, e]
      | word _ _ => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], H, rfl⟩
      | imm _ => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], H, rfl⟩
      | unit => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], H, rfl⟩

theorem nh_length (h : Heap) : (nh h).cells.length = h.cells.length := by simp [nh]

theorem dec_nh {h v n h'} (hd : heapRcDec h v n = some h') (H : Inv h) :
    heapRcDec (nh h) (nv v) n = some (nh h') ∧ Same h h' := by
  unfold heapRcDec at hd ⊢
  rw [nh_length]
  exact decAux_nh _ _ _ _ _ hd H

theorem drop_nh {h : Heap} {f vs h'} (hd : heapRcDecList f h vs = some h') (H : Inv h) :
    heapRcDecList f (nh h) (vs.map nv) = some (nh h') ∧ Same h h' :=
  decList_nh (decAux_nh f) vs h h' hd H

theorem alloc_eq {h tag objs scs v h'} (ha : heapAlloc h tag objs scs = some (v, h')) :
    objs.all (valWellFormed h) = true ∧ v = .ptr h.nextAddr ∧
      h' = { h with nextAddr := h.nextAddr + 1 }.writeCell h.nextAddr ⟨1, tag, objs, scs⟩ := by
  unfold heapAlloc at ha
  split at ha
  · cases ha
  · rename_i hw
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    exact ⟨by simpa using hw, ha.1.symm, ha.2.symm⟩

theorem alloc_nh {h tag objs scs v h'} (ha : heapAlloc h tag objs scs = some (v, h')) (H : Inv h)
    (hf : ∀ v ∈ objs, Field v) :
    heapAlloc (nh h) tag (objs.map nv) (scs.map nf) = some (v, nh h') ∧ Inv h' ∧ h'.nextAddr = h.nextAddr + 1 := by
  obtain ⟨hw, rfl, rfl⟩ := alloc_eq ha
  refine ⟨?_, (H.next (Nat.le_succ _)).write (Nat.lt_succ_self _) fun v hv => ⟨hf v hv, ?_⟩, rfl⟩
  · unfold heapAlloc
    rw [nh_allWf, hw]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    exact ⟨rfl, by rw [nh_write]; rfl⟩
  · rintro a rfl
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (show (h.lookup? a).isSome = true from List.all_eq_true.1 hw _ hv)
    exact Nat.lt_succ_of_lt (H.look ho).1

theorem scalar_nh (s : ScalarTy) : ∀ (l : List (ScalarTy × BitVec 64)) (off : Nat) b,
    lookupScalarAtByte? off s l = some b → lookupScalarAtByte? off (ns s) (l.map nf) = some b
  | [], _, _, h => by simp [lookupScalarAtByte?] at h
  | (s', b') :: l, off, b, h => by
    cases off with
    | zero =>
      simp only [lookupScalarAtByte?, List.map_cons, nf] at h ⊢
      split at h
      · rename_i e
        obtain rfl := eq_of_beq e
        simpa [ns_clamp, clamp_clamp] using h
      · cases h
    | succ n =>
      simp only [lookupScalarAtByte?, List.map_cons, nf, ns_size] at h ⊢
      split at h
      · cases h
      · rename_i e
        simp only [e, ↓reduceIte]
        exact scalar_nh s l _ _ h

/-- `heapRcDec h v 1`, with the usual cases first: a shared cell, and a cell without objects. The recursion of
    `heapRcDec` is well-founded, so the kernel cannot evaluate it; it can evaluate these cases. -/
def dec1 (h : Heap) (v : Val) : Option Heap :=
  match v with
  | .ptr a => match h.lookup? a with
    | none => none
    | some o => if 1 < o.rc then some (h.writeCell a { o with rc := o.rc - 1 })
      else if o.rc = 1 ∧ o.objs.isEmpty then some (h.eraseCell a) else heapRcDec h v 1
  | _ => some h

theorem dec1_eq (h : Heap) (v : Val) : dec1 h v = heapRcDec h v 1 := by
  cases v with
  | ptr a =>
    cases hl : h.lookup? a with
    | none => simp [dec1, heapRcDec, heapRcDecAux, hl]
    | some o =>
      by_cases h1 : 1 < o.rc
      · have : ¬ o.rc = 0 := by omega
        simp [dec1, heapRcDec, heapRcDecAux, hl, h1, this]
      · by_cases h2 : o.rc = 1 ∧ o.objs.isEmpty
        · obtain ⟨n, hn⟩ : ∃ n, h.cells.length = n + 1 := by
            cases hc : h.cells with
            | nil => simp [Heap.lookup?, hc] at hl
            | cons c r => exact ⟨r.length, rfl⟩
          simp [dec1, heapRcDec, heapRcDecAux, hl, h2.1, List.isEmpty_iff.1 h2.2, hn, heapRcDecList]
        · simp only [dec1, hl, h1, h2, ↓reduceIte]
  | _ => simp [dec1, heapRcDec, heapRcDecAux]

end LeanNative.Proofs.Continuity.RtModel
