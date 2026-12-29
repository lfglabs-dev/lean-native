import LeanNative.Proofs.Lowering.RtLaws
import LeanNative.Proofs.Passes.HeapRenameOps
import LeanNative.Proofs.Passes.ValNorm
import LeanNative.Semantics.ScalarLayout

/-!
# Heaps up to what C can see (`LeanNative.Proofs.Continuity.RtNorm`)

The C code cannot tell `.unit` in an object field from the boxed 0, nor a `usize` field from the eight bytes of an `i64`
field. It also
gives the block of a dead cell to a new cell, while LNIR0 never uses an address twice. So a heap `h` of LNIR0 appears
in memory as `nh r n h`: values are normalized, the cell at address `a` is at block `r a`, and `n` blocks are in use.
`r` sends no two cells of `h` to one block; dead addresses may share a block with a cell.

The heap operations commute with `nh` and keep `Inv`, the conditions under which a heap can be written to memory.
`RtModel` builds an oracle on this.
-/

namespace LeanNative.Proofs.Continuity.RtModel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.ValNorm LeanNative.Semantics.ScalarLayout

def ns : ScalarTy → ScalarTy
  | .usize => .i64
  | s => s

/-- The block of each address. -/
abbrev Ren := Addr → Addr

def nv (r : Ren) : Val → Val
  | .unit => .imm 0
  | .word s b => .word (ns s) b
  | .ptr a => .ptr (r a)
  | v => v

def nf (x : ScalarTy × BitVec 64) : ScalarTy × BitVec 64 := (ns x.1, x.1.clamp x.2)

def no (r : Ren) (o : HeapObj) : HeapObj := { o with objs := o.objs.map (nv r), scalars := layoutScalars (o.scalars.map nf) }

def nh (r : Ren) (n : Nat) (h : Heap) : Heap := { cells := h.cells.map fun c => (r c.1, no r c.2), nextAddr := n }

theorem ns_bits (s : ScalarTy) : (ns s).bits = s.bits := by cases s <;> rfl
theorem ns_size (s : ScalarTy) : (ns s).byteSize = s.byteSize := by cases s <;> rfl
theorem ns_clamp (s : ScalarTy) (b : BitVec 64) : (ns s).clamp b = s.clamp b := by cases s <;> rfl

/-- No cell of `h` but the one at `a` is in the block of `a`. -/
def Sep (r : Ren) (h : Heap) (a : Addr) : Prop := ∀ c ∈ h.cells, r c.1 = r a → c.1 = a

section Rename
variable {r : Ren} {n : Nat} {h : Heap} {a : Addr}

theorem nh_filter (S : Sep r h a) : (h.cells.map fun c => (r c.1, no r c.2)).filter (·.1 != r a) =
    (h.cells.filter (·.1 != a)).map fun c => (r c.1, no r c.2) := by
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun c hc => ?_
  by_cases e : c.1 = a
  · simp [e]
  · have : r c.1 ≠ r a := fun h => e (S c hc h)
    exact (bne_iff_ne.2 this).trans (bne_iff_ne.2 e).symm

theorem nh_write (S : Sep r h a) (o : HeapObj) : nh r n (h.writeCell a o) = (nh r n h).writeCell (r a) (no r o) := by
  simp only [nh, Heap.writeCell, List.map_cons, nh_filter S]

theorem nh_erase (S : Sep r h a) : nh r n (h.eraseCell a) = (nh r n h).eraseCell (r a) := by
  simp only [nh, Heap.eraseCell, nh_filter S]

theorem nh_find : ∀ (l : List (Addr × HeapObj)), (∀ c ∈ l, r c.1 = r a → c.1 = a) →
    (l.map fun c => (r c.1, no r c.2)).find? (·.1 == r a) = (l.find? (·.1 == a)).map fun c => (r c.1, no r c.2)
  | [], _ => rfl
  | c :: l, S => by
    by_cases e : c.1 = a
    · simp [e]
    · have h1 : r c.1 ≠ r a := fun h => e (S c (by simp) h)
      simp only [List.map_cons, List.find?_cons, beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 e]
      exact nh_find l fun c hc => S c (by simp [hc])

theorem nh_lookup (S : Sep r h a) : (nh r n h).lookup? (r a) = (h.lookup? a).map (no r) := by
  unfold Heap.lookup? nh
  simp only [nh_find h.cells S]
  cases h.cells.find? (fun c => c.1 == a) with
  | none => rfl
  | some c =>
    show (if c.2.rc ≥ c.2.minRc then some (no r c.2) else none) =
      (if c.2.rc ≥ c.2.minRc then some c.2 else none).map (no r)
    split <;> rfl

end Rename

/-- What an object field may hold. The bound is that of a 64-bit boxed number. -/
def Field : Val → Prop
  | .word _ _ => False
  | .imm n => n < 2 ^ 63
  | _ => True

/-- The fields of `o` are objects, with pointers below `n`. -/
def FieldsOK (n : Nat) (o : HeapObj) : Prop := ∀ v ∈ o.objs, Field v ∧ ∀ a, v = .ptr a → a < n

/-- What memory needs of a heap. -/
structure Inv (r : Ren) (n : Nat) (h : Heap) : Prop where
  keys : KeysNodup h
  cells : ∀ c ∈ h.cells, c.1 < h.nextAddr ∧ FieldsOK h.nextAddr c.2
  sep : ∀ c ∈ h.cells, Sep r h c.1
  blocks : ∀ a : Nat, a < h.nextAddr → Nat.lt (r a) n

section Invariant
variable {r : Ren} {n : Nat} {h : Heap}

theorem Inv.look {a o} (H : Inv r n h) (hl : h.lookup? a = some o) : a < h.nextAddr ∧ FieldsOK h.nextAddr o :=
  H.cells _ (lookup_mem hl)

theorem Inv.at {a o} (H : Inv r n h) (hl : h.lookup? a = some o) : Sep r h a := H.sep _ (lookup_mem hl)

theorem Inv.read {a o} (H : Inv r n h) (hl : h.lookup? a = some o) : (nh r n h).lookup? (r a) = some (no r o) := by
  rw [nh_lookup (H.at hl), hl]; rfl

theorem Inv.ptrs (H : Inv r n h) : LeanNative.Proofs.Lowering.ObjRel.PtrsBelow h := fun _ _ hl =>
  ⟨(H.look hl).1, fun c hc => ((H.look hl).2 _ hc).2 c rfl⟩

theorem Inv.wf {v} (H : Inv r n h) (hw : valWellFormed h v = true) : valWellFormed (nh r n h) (nv r v) = true := by
  cases v with
  | ptr a =>
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (show (h.lookup? a).isSome = true from hw)
    simp [valWellFormed, nv, Heap.isLive, H.read ho]
  | _ => rfl

theorem Inv.erase (H : Inv r n h) (a : Addr) : Inv r n (h.eraseCell a) :=
  have sub : ∀ c ∈ (h.eraseCell a).cells, c ∈ h.cells := fun _ hc => (List.mem_filter.1 hc).1
  ⟨keysNodup_eraseCell H.keys a, fun c hc => H.cells c (sub c hc), fun c hc d hd => H.sep c (sub c hc) d (sub d hd), H.blocks⟩

theorem Inv.write {a o} (H : Inv r n h) (ha : a < h.nextAddr) (S : Sep r h a) (ho : FieldsOK h.nextAddr o) :
    Inv r n (h.writeCell a o) := by
  refine ⟨keysNodup_writeCell H.keys a o, fun c hc => ?_, fun c hc d hd e => ?_, H.blocks⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨ha, ho⟩
    · exact H.cells c (List.mem_filter.1 hc |>.1)
  · rcases List.mem_cons.1 hc with rfl | hc <;> rcases List.mem_cons.1 hd with rfl | hd
    · rfl
    · exact S d (List.mem_filter.1 hd |>.1) e
    · exact (S c (List.mem_filter.1 hc |>.1) e.symm).symm
    · exact H.sep c (List.mem_filter.1 hc |>.1) d (List.mem_filter.1 hd |>.1) e

/-- `h'` follows `h` by an operation that adds no address and no cell. -/
structure Same (r : Ren) (n : Nat) (h h' : Heap) : Prop where
  inv : Inv r n h'
  next : h'.nextAddr = h.nextAddr
  sub : ∀ c ∈ h'.cells, ∃ d ∈ h.cells, d.1 = c.1

theorem Same.refl (H : Inv r n h) : Same r n h h := ⟨H, rfl, fun c hc => ⟨c, hc, rfl⟩⟩

theorem Same.trans {h1 h2} (a : Same r n h h1) (b : Same r n h1 h2) : Same r n h h2 :=
  ⟨b.inv, b.next.trans a.next, fun c hc => by
    obtain ⟨d, hd, e⟩ := b.sub c hc
    obtain ⟨d', hd', e'⟩ := a.sub d hd
    exact ⟨d', hd', e'.trans e⟩⟩

theorem Same.erase (H : Inv r n h) (a : Addr) : Same r n h (h.eraseCell a) :=
  ⟨H.erase a, rfl, fun c hc => ⟨c, (List.mem_filter.1 hc).1, rfl⟩⟩

theorem Same.write {a o o'} (H : Inv r n h) (hl : h.lookup? a = some o) (ho : FieldsOK h.nextAddr o') :
    Same r n h (h.writeCell a o') :=
  ⟨H.write (H.look hl).1 (H.at hl) ho, rfl, fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, lookup_mem hl, rfl⟩
    · exact ⟨c, (List.mem_filter.1 hc).1, rfl⟩⟩

theorem inc_nh {v k h'} (hi : heapRcInc h v k = some h') (H : Inv r n h) :
    heapRcInc (nh r n h) (nv r v) k = some (nh r n h') ∧ Same r n h h' := by
  unfold heapRcInc at hi ⊢
  split at hi
  · rename_i hn
    split at hi <;> cases hi
    rename_i hw
    simp only [hn, ↓reduceIte, H.wf hw]
    exact ⟨trivial, .refl H⟩
  · rename_i hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | ptr a =>
      cases hl : h.lookup? a with
      | none => simp [hl] at hi
      | some o =>
        simp only [hl] at hi
        simp only [nv, H.read hl]
        split at hi <;> rename_i hp <;> cases hi
        · exact ⟨if_pos hp, .refl H⟩
        · exact ⟨(if_neg hp).trans (by rw [nh_write (H.at hl)]; rfl), .write H hl (H.look hl).2⟩
    | word _ _ => cases hi; exact ⟨rfl, .refl H⟩
    | imm _ => cases hi; exact ⟨rfl, .refl H⟩
    | unit => cases hi; exact ⟨rfl, .refl H⟩

theorem decList_nh {f : Nat} (hA : ∀ h v k h', heapRcDecAux f h v k = some h' → Inv r n h →
      heapRcDecAux f (nh r n h) (nv r v) k = some (nh r n h') ∧ Same r n h h') :
    ∀ vs h h', heapRcDecList f h vs = some h' → Inv r n h →
      heapRcDecList f (nh r n h) (vs.map (nv r)) = some (nh r n h') ∧ Same r n h h'
  | [], h, h', hd, H => by
    simp only [heapRcDecList, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecList], .refl H⟩
  | v :: vs, h, h', hd, H => by
    simp only [heapRcDecList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨h1, h1e, hd⟩ := hd
    obtain ⟨e1, s1⟩ := hA _ _ _ _ h1e H
    obtain ⟨e2, s2⟩ := decList_nh hA vs h1 h' hd s1.inv
    refine ⟨?_, s1.trans s2⟩
    simp only [List.map_cons, heapRcDecList, e1, Option.bind_eq_bind, Option.bind_some, e2]

theorem decAux_nh : ∀ (f : Nat) h v k h', heapRcDecAux f h v k = some h' → Inv r n h →
    heapRcDecAux f (nh r n h) (nv r v) k = some (nh r n h') ∧ Same r n h h' := by
  intro f
  induction f with
  | zero =>
    intro h v k h' hd H
    cases k with
    | zero =>
      simp only [heapRcDecAux] at hd ⊢
      split at hd <;> cases hd
      rename_i hw
      simp only [H.wf hw, ↓reduceIte]; exact ⟨trivial, .refl H⟩
    | succ k =>
      cases v with
      | ptr a =>
        simp only [heapRcDecAux, nv, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd ⊢
        obtain ⟨o, hl, hd⟩ := hd
        split at hd <;> rename_i hp
        · cases hd; exact ⟨⟨no r o, H.read hl, if_pos hp⟩, .refl H⟩
        split at hd
        · cases hd
        · split at hd <;> cases hd
          rename_i h1 h2
          refine ⟨⟨no r o, H.read hl, ?_⟩, .write H hl (H.look hl).2⟩
          simp only [no, hp, Bool.false_eq_true, h1, h2, ↓reduceIte, nh_write (H.at hl)]
      | word _ _ => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], .refl H⟩
      | imm _ => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], .refl H⟩
      | unit => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], .refl H⟩
  | succ f ih =>
    intro h v k h' hd H
    cases k with
    | zero =>
      simp only [heapRcDecAux] at hd ⊢
      split at hd <;> cases hd
      rename_i hw
      simp only [H.wf hw, ↓reduceIte]; exact ⟨trivial, .refl H⟩
    | succ k =>
      cases v with
      | ptr a =>
        simp only [heapRcDecAux, nv, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd ⊢
        obtain ⟨o, hl, hd⟩ := hd
        split at hd <;> rename_i hp
        · cases hd; exact ⟨⟨no r o, H.read hl, if_pos hp⟩, .refl H⟩
        split at hd
        · cases hd
        · rename_i h1
          split at hd
          · cases hd
            rename_i h2
            refine ⟨⟨no r o, H.read hl, ?_⟩, .write H hl (H.look hl).2⟩
            simp only [no, hp, Bool.false_eq_true, h1, h2, ↓reduceIte, nh_write (H.at hl)]
          · rename_i h2
            obtain ⟨e, I⟩ := decList_nh ih _ _ _ hd (H.erase a)
            refine ⟨⟨no r o, H.read hl, ?_⟩, (Same.erase H a).trans I⟩
            simp only [no, hp, Bool.false_eq_true, h1, h2, ↓reduceIte, ← nh_erase (H.at hl), e]
      | word _ _ => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], .refl H⟩
      | imm _ => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], .refl H⟩
      | unit => simp only [heapRcDecAux, Option.some.injEq] at hd; subst hd; exact ⟨by simp [heapRcDecAux, nv], .refl H⟩

theorem nh_length : (nh r n h).cells.length = h.cells.length := by simp [nh]

theorem dec_nh {v k h'} (hd : heapRcDec h v k = some h') (H : Inv r n h) :
    heapRcDec (nh r n h) (nv r v) k = some (nh r n h') ∧ Same r n h h' := by
  unfold heapRcDec at hd ⊢
  rw [nh_length]
  exact decAux_nh _ _ _ _ _ hd H

theorem drop_nh {f vs h'} (hd : heapRcDecList f h vs = some h') (H : Inv r n h) :
    heapRcDecList f (nh r n h) (vs.map (nv r)) = some (nh r n h') ∧ Same r n h h' :=
  decList_nh (decAux_nh f) vs h h' hd H

end Invariant

theorem alloc_eq {h tag objs scs v h'} (ha : heapAlloc h tag objs scs = some (v, h')) :
    objs.all (valWellFormed h) = true ∧ v = .ptr h.nextAddr ∧
      h' = { h with nextAddr := h.nextAddr + 1 }.writeCell h.nextAddr ⟨1, tag, objs, scs, false⟩ := by
  unfold heapAlloc at ha
  split at ha
  · cases ha
  · rename_i hw
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    exact ⟨by simpa using hw, ha.1.symm, ha.2.symm⟩

/-- `r`, with address `a` in block `p`. -/
def put (r : Ren) (a p : Addr) : Ren := fun x => if x = a then p else r x

theorem put_self (r : Ren) (a p) : put r a p a = p := by simp [put]
theorem put_lt (r : Ren) {a p x : Nat} (hx : x < a) : put r a p x = r x := by
  have : x ≠ a := Nat.ne_of_lt hx
  exact ite_eq_right this

theorem nv_put {r : Ren} {a p : Addr} {v : Val} (hv : ∀ b, v = .ptr b → b < a) : nv (put r a p) v = nv r v := by
  cases v with
  | ptr b => exact congrArg Val.ptr (put_lt r (hv b rfl))
  | _ => rfl

/-- A new cell goes into any block `p` that holds no cell. -/
theorem alloc_nh {r : Ren} {n n' : Nat} {h : Heap} {tag objs scs v h'} {p : Nat}
    (ha : heapAlloc h tag objs scs = some (v, h')) (H : Inv r n h) (hf : ∀ v ∈ objs, Field v)
    (hp : p < n') (hn : n ≤ n') (free : ∀ c ∈ h.cells, r c.1 ≠ p) :
    v = .ptr h.nextAddr ∧ h'.nextAddr = h.nextAddr + 1 ∧ Inv (put r h.nextAddr p) n' h' ∧
      nh (put r h.nextAddr p) n' h' = { nh r n h with nextAddr := n' }.writeCell p ⟨1, tag, objs.map (nv r), layoutScalars (scs.map nf), false⟩ := by
  obtain ⟨hw, rfl, rfl⟩ := alloc_eq ha
  have hb : ∀ v ∈ objs, ∀ a, v = .ptr a → a < h.nextAddr := by
    rintro _ hv a rfl
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (show (h.lookup? a).isSome = true from List.all_eq_true.1 hw _ hv)
    exact (H.look ho).1
  have key : ∀ c ∈ h.cells, put r h.nextAddr p c.1 = r c.1 := fun c hc => put_lt r (H.cells c hc).1
  have H1 : Inv (put r h.nextAddr p) n' { h with nextAddr := h.nextAddr + 1 } := by
    refine ⟨H.keys, fun c hc => ?_, fun c hc d hd e => H.sep c hc d hd ?_, fun a ha => ?_⟩
    · exact ⟨Nat.lt_succ_of_lt (H.cells c hc).1, fun v hv => ⟨((H.cells c hc).2 v hv).1, fun a ha =>
        Nat.lt_succ_of_lt (((H.cells c hc).2 v hv).2 a ha)⟩⟩
    · rwa [key c hc, key d hd] at e
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · rw [put_lt r ha]; exact Nat.lt_of_lt_of_le (H.blocks a ha) hn
      · exact (put_self r _ p).symm ▸ hp
  have S : Sep (put r h.nextAddr p) { h with nextAddr := h.nextAddr + 1 } h.nextAddr := fun c hc e => by
    rw [put_self, key c hc] at e; exact absurd e (free c hc)
  refine ⟨rfl, rfl, H1.write (Nat.lt_succ_self _) S fun v hv => ⟨hf v hv, fun a ha => Nat.lt_succ_of_lt (hb v hv a ha)⟩, ?_⟩
  rw [nh_write S, put_self]
  have e1 : nh (put r h.nextAddr p) n' { h with nextAddr := h.nextAddr + 1 } = { nh r n h with nextAddr := n' } := by
    simp only [nh, Heap.mk.injEq, and_true]
    refine List.map_congr_left fun c hc => ?_
    rw [key c hc]
    refine congrArg (Prod.mk _) ?_
    simp only [no, HeapObj.mk.injEq, true_and, and_true]
    exact List.map_congr_left fun v hv => nv_put ((H.cells c hc).2 v hv).2
  have e2 : objs.map (nv (put r h.nextAddr p)) = objs.map (nv r) := List.map_congr_left fun v hv => nv_put (hb v hv)
  rw [e1]
  simp only [no, e2]

theorem byteSlots_nf : ∀ (n : Nat) (b : BitVec 64), (byteSlots n b).map nf = byteSlots n b
  | 0, _ => rfl
  | n + 1, b => by simp only [byteSlots, List.map_cons, nf, ns, clamp_clamp, byteSlots_nf n]

theorem byteSlots_congr : ∀ (n : Nat) {a b : BitVec 64}, (∀ i, i < 8 * n → a.getLsbD i = b.getLsbD i) →
    byteSlots n a = byteSlots n b
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    have h1 : ScalarTy.i8.clamp a = ScalarTy.i8.clamp b := BitVec.eq_of_getLsbD_eq fun i _ => by
      rw [getLsbD_clamp, getLsbD_clamp]
      by_cases hi : i < ScalarTy.i8.bits
      · rw [h i (by simp only [ScalarTy.bits] at hi; omega)]
      · simp only [hi, decide_false, Bool.false_and]
    have h2 : byteSlots n (a >>> 8) = byteSlots n (b >>> 8) := byteSlots_congr n fun i hi => by
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, h _ (by omega)]
    simp only [byteSlots, h1, h2]

theorem byteSlots_clamp {s : ScalarTy} {n : Nat} (hn : 8 * n ≤ s.bits) (b : BitVec 64) :
    byteSlots n (s.clamp b) = byteSlots n b :=
  byteSlots_congr n fun i hi => by
    rw [getLsbD_clamp, decide_eq_true (Nat.lt_of_lt_of_le hi hn), Bool.true_and]

/-- Normalizing the slots of a cell and normalizing its fields give the same bytes. -/
theorem layout_nf : ∀ l : List (ScalarTy × BitVec 64), layoutScalars ((layoutScalars l).map nf) = layoutScalars (l.map nf)
  | [] => rfl
  | (s, b) :: l => by
    have : layoutScalars ((slotBytes (s, b)).map nf) = slotBytes (nf (s, b)) := by
      cases s
      case i16 => simp only [slotBytes, byteSlots_nf, layout_byteSlots, nf, ns, byteSlots_clamp (s := .i16) (n := 2) (by decide)]
      case i32 => simp only [slotBytes, byteSlots_nf, layout_byteSlots, nf, ns, byteSlots_clamp (s := .i32) (n := 4) (by decide)]
      case i64 => simp only [slotBytes, byteSlots_nf, layout_byteSlots, nf, ns, byteSlots_clamp (s := .i64) (n := 8) (by decide)]
      all_goals simp only [slotBytes, List.map_cons, List.map_nil, layout_cons, layout_nil, List.append_nil]
    rw [layout_cons, List.map_append, layout_append, this, layout_nf l, List.map_cons, layout_cons]

theorem readLE_nf : ∀ (n : Nat) (l : List (ScalarTy × BitVec 64)) {v}, readLE? n l = some v → readLE? n (l.map nf) = some v
  | 0, _, _, h => h
  | _ + 1, [], _, h => by cases h
  | n + 1, (s, b) :: l, v, h => by
    cases s <;> simp only [readLE?, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    simp only [List.map_cons, nf, ns, readLE?, readLE_nf n l hw, Option.map_some, clamp_clamp]

theorem scalar_nf (s : ScalarTy) : ∀ (l : List (ScalarTy × BitVec 64)) (off : Nat) b,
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
      · split at h
        · cases h
        · rename_i hne h1
          obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
          -- The first slot is a byte.
          have hb : s' = .i8 := by
            cases s <;> cases s' <;> first | rfl | simp [ScalarTy.byteSize, readLE?] at hw
          subst hb
          have hr : readLE? (ns s).byteSize ((.i8, ScalarTy.i8.clamp b') :: l.map nf) = some w := by
            rw [ns_size]; exact readLE_nf _ _ hw
          have e1 : ((ns .i8) == ns s) = false := by cases s <;> first | rfl | exact absurd rfl hne
          have e2 : (ns s == .i1) = false := by cases s <;> first | rfl | exact absurd rfl h1
          simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
          exact (congrArg (Option.map _) hr).trans (congrArg some (ns_clamp s w))
    | succ n =>
      simp only [lookupScalarAtByte?, List.map_cons, nf, ns_size] at h ⊢
      split at h
      · cases h
      · rename_i e
        simp only [e, ↓reduceIte]
        exact scalar_nf s l _ _ h

theorem scalar_nh {s : ScalarTy} {l : List (ScalarTy × BitVec 64)} {off : Nat} {b} (h : lookupScalarAtByte? off s l = some b) :
    lookupScalarAtByte? off (ns s) (layoutScalars (l.map nf)) = some b := lookup_layout (scalar_nf s l off b h)

/-- `heapRcDec h v 1`, with the usual cases first: a persistent cell, a shared cell, and a cell without objects. The recursion of
    `heapRcDec` is well-founded, so the kernel cannot evaluate it; it can evaluate these cases. -/
def dec1 (h : Heap) (v : Val) : Option Heap :=
  match v with
  | .ptr a => match h.lookup? a with
    | none => none
    | some o => if o.pers then some h else if 1 < o.rc then some (h.writeCell a { o with rc := o.rc - 1 })
      else if o.rc = 1 ∧ o.objs.isEmpty then some (h.eraseCell a) else heapRcDec h v 1
  | _ => some h

theorem dec1_eq (h : Heap) (v : Val) : dec1 h v = heapRcDec h v 1 := by
  cases v with
  | ptr a =>
    cases hl : h.lookup? a with
    | none => simp [dec1, heapRcDec, heapRcDecAux, hl]
    | some o =>
      by_cases hp : o.pers = true
      · simp [dec1, heapRcDec, heapRcDecAux, hl, hp]
      by_cases h1 : 1 < o.rc
      · have : ¬ o.rc = 0 := by omega
        simp [dec1, heapRcDec, heapRcDecAux, hl, hp, h1, this]
      · by_cases h2 : o.rc = 1 ∧ o.objs.isEmpty
        · obtain ⟨n, hn⟩ : ∃ n, h.cells.length = n + 1 := by
            cases hc : h.cells with
            | nil => simp [Heap.lookup?, hc] at hl
            | cons c r => exact ⟨r.length, rfl⟩
          simp [dec1, heapRcDec, heapRcDecAux, hl, hp, h2.1, List.isEmpty_iff.1 h2.2, hn, heapRcDecList]
        · simp only [dec1, hl, hp, Bool.false_eq_true, h1, h2, ↓reduceIte]
  | _ => simp [dec1, heapRcDec, heapRcDecAux]

end LeanNative.Proofs.Continuity.RtModel
