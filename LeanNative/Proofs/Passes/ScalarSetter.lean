import LeanNative.Semantics.ScalarLayout
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.OmniEvalRename
import LeanNative.Proofs.Passes.ValNormPost
import LeanNative.Transform.FoldScalarInit

namespace LeanNative.Proofs.Passes.ScalarSetter

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm LeanNative.Transform.FoldScalarInit

abbrev Fields := List (ScalarTy × BitVec 64)

def bytes : Fields → Nat
  | [] => 0
  | (s, _) :: rest => s.byteSize + bytes rest

theorem bytes_snoc (pre : Fields) (s : ScalarTy) (w : BitVec 64) :
    bytes (pre ++ [(s,w)]) = bytes pre + s.byteSize := by
  induction pre with
  | nil => simp [bytes]
  | cons f _ ih => cases f; simp [bytes, ih, Nat.add_assoc]

def fresh (h : Heap) (tag : Nat) (os : List Val) (fs : Fields) : Heap :=
  { (h.writeCell h.nextAddr ⟨1, tag, os, fs, false⟩) with nextAddr := h.nextAddr + 1 }

/-- On a fresh object, a successful aligned setter must consume a word of the field
    type and return unit with exactly that field replaced. Offsets count from the first
    field, so the scalars start after one 8-byte slot for each object field. -/
def SetterSpec (ext : ExtOracle) : Prop :=
  ∀ (s : ScalarTy) (fn : String) (h : Heap) (tag : Nat) (os : List Val)
    (pre post : Fields) (old off : BitVec 64) (v : Val) (Q : Val → Heap → Prop),
    shim s = some fn → off.toNat = 8 * os.length + bytes pre → off.toNat % s.byteSize = 0 →
    ext fn [.ptr h.nextAddr, .word .i32 off, v] (fresh h tag os (layoutScalars (pre ++ (s,old)::post))) Q →
    ∃ w, v = .word s w ∧ Q .unit (fresh h tag os (layoutScalars (pre ++ (s,s.clamp w)::post)))

theorem spec_none : SetterSpec (fun _ _ _ _ => False) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact h.elim

/-- A partial oracle for aligned stores to live, uniquely owned objects.
    Lookup uses the supplied address, not the allocator frontier. -/
def model : ExtOracle := fun fn args h Q =>
  ∃ (a : Addr) (off : BitVec 64) (s : ScalarTy) (w : BitVec 64) (tag : Nat)
    (os : List Val) (pre post : Fields) (old : BitVec 64),
    args = [.ptr a, .word .i32 off, .word s w] ∧ shim s = some fn ∧
    off.toNat = 8 * os.length + bytes pre ∧ off.toNat % s.byteSize = 0 ∧
    h.lookup? a = some ⟨1, tag, os, layoutScalars (pre ++ (s,old)::post), false⟩ ∧
    Q .unit (h.writeCell a ⟨1, tag, os, layoutScalars (pre ++ (s,s.clamp w)::post), false⟩)

theorem bytes_append (l r : Fields) : bytes (l ++ r) = bytes l + bytes r := by
  induction l with
  | nil => simp [bytes]
  | cons f l ih => obtain ⟨s, _⟩ := f; simp [bytes, ih, Nat.add_assoc]

theorem bytes_slotBytes (p : ScalarTy × BitVec 64) : bytes (slotBytes p) = p.1.byteSize := by
  obtain ⟨s, _⟩ := p
  cases s <;> simp [slotBytes, byteSlots, bytes, ScalarTy.byteSize]

theorem bytes_layout (l : Fields) : bytes (layoutScalars l) = bytes l := by
  induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨s, _⟩ := p; simp [ScalarLayout.layout_cons, bytes_append, bytes_slotBytes, ih, bytes]

theorem prefix_unique {pre pre' post post' : Fields} (hb : bytes pre = bytes pre')
    (he : pre ++ post = pre' ++ post') : pre = pre' ∧ post = post' := by
  have pos (s : ScalarTy) : 0 < s.byteSize := by cases s <;> decide
  induction pre generalizing pre' with
  | nil =>
    cases pre' with
    | nil => simpa using he
    | cons f fs =>
      obtain ⟨s, _⟩ := f
      simp only [bytes] at hb
      have := pos s
      omega
  | cons f fs ih =>
    cases pre' with
    | nil =>
      obtain ⟨s, _⟩ := f
      simp only [bytes] at hb
      have := pos s
      omega
    | cons g gs =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      cases f
      simp only [bytes, Nat.add_left_cancel_iff] at hb
      obtain ⟨rfl, rfl⟩ := ih hb he
      exact ⟨rfl, rfl⟩

/-- The bytes before and after a field do not depend on how the cell is cut into fields. -/
theorem split_unique {pre pre' post post' : Fields} {x y : ScalarTy × BitVec 64}
    (hb : bytes pre = bytes pre') (hs : x.1 = y.1)
    (he : layoutScalars (pre ++ x :: post) = layoutScalars (pre' ++ y :: post')) :
    layoutScalars pre = layoutScalars pre' ∧ layoutScalars post = layoutScalars post' := by
  simp only [ScalarLayout.layout_append, ScalarLayout.layout_cons] at he
  obtain ⟨hp, he⟩ := prefix_unique (by rw [bytes_layout, bytes_layout, hb]) he
  exact ⟨hp, (prefix_unique (by rw [bytes_slotBytes, bytes_slotBytes, hs]) he).2⟩

theorem write_fresh (h : Heap) (tag : Nat) (os : List Val) (fs gs : Fields) :
    (fresh h tag os fs).writeCell h.nextAddr ⟨1, tag, os, gs, false⟩ = fresh h tag os gs := by
  simp [fresh, Heap.writeCell, List.filter_filter, Bool.and_self]

theorem model_spec : SetterSpec model := by
  intro s fn h tag os pre post old off v Q hs hb _ hc
  obtain ⟨a, off', t, w, tag', os', pre', post', old', ha, hs', hb', _, hl, hQ⟩ := hc
  simp only [List.cons.injEq, Val.ptr.injEq, Val.word.injEq] at ha
  obtain ⟨rfl, ⟨_, rfl⟩, rfl, _⟩ := ha
  simp [fresh, Heap.lookup?, Heap.writeCell] at hl
  obtain ⟨rfl, rfl, he⟩ := hl
  obtain rfl : s = t := by
    have e := hs.trans hs'.symm
    revert e hs; cases s <;> cases t <;> simp [shim]
  obtain ⟨hp, hq⟩ := split_unique (x := (s, old)) (y := (s, old')) (Nat.add_left_cancel (hb.symm.trans hb')) rfl he
  rw [write_fresh, ScalarLayout.layout_append, ScalarLayout.layout_cons, ← hp, ← hq,
    ← ScalarLayout.layout_cons, ← ScalarLayout.layout_append] at hQ
  exact ⟨w, rfl, hQ⟩

/-- Every supported aligned store has a concrete successful execution. -/
theorem model_call (s : ScalarTy) (fn : String) (h : Heap) (tag : Nat) (os : List Val)
    (pre post : Fields) (old off w : BitVec 64) (Q : Val → Heap → Prop) (hs : shim s = some fn)
    (hb : off.toNat = 8 * os.length + bytes pre) (ha : off.toNat % s.byteSize = 0)
    (hQ : Q .unit (fresh h tag os (layoutScalars (pre ++ (s,s.clamp w)::post)))) :
    model fn [.ptr h.nextAddr, .word .i32 off, .word s w]
      (fresh h tag os (layoutScalars (pre ++ (s,old)::post))) Q := by
  refine ⟨_, _, _, _, tag, os, pre, post, old, rfl, hs, hb, ha, ?_, ?_⟩
  · simp [fresh, Heap.lookup?, Heap.writeCell]
  · rw [write_fresh]; exact hQ

theorem model_extNorm (m : Module) : ExtNorm (progOf model m) := by
  intro fn args h Q hc _ hn
  obtain ⟨a, off, s, w, tag, os, pre, post, old, ha, hs, hb, hal, hl, hQ⟩ := hc
  refine ⟨a, off, s, w, tag, os, pre, post, old, ha, hs, hb, hal, hl, hQ, trivial, ?_⟩
  intro c hc v hv
  rcases List.mem_cons.mp hc with rfl | hm
  · exact lookup_objs_norm hn hl v hv
  · exact hn c (List.mem_filter.mp hm).1 v hv

theorem model_extRename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf model m) := by
  intro fn args args' hR hO ρ Q hc H hv
  obtain ⟨a, off, s, w, tag, os, pre, post, old, rfl, hs, hb, hal, hl, hQ⟩ := hc
  obtain ⟨b, hab, rfl⟩ : ∃ b, ρ a = some b ∧ args' = [.ptr b, .word .i32 off, .word s w] := by
    cases args' with
    | nil => cases hv
    | cons v vs =>
      obtain ⟨⟨b, hab, rfl⟩, ht⟩ := hv
      exact ⟨b, hab, congrArg _ (valsRel_noPtr (by simp [NoPtr]) ht)⟩
  obtain ⟨⟨rc, tg, objs, fs, p⟩, hl', hr⟩ := lookup_rel H hab hl
  simp only [ObjRel] at hr
  obtain ⟨rfl, rfl, rfl, hvs, rfl⟩ := hr
  refine ⟨b, off, s, w, tg, objs, pre, post, old, rfl, hs, by rw [valsRel_length hvs]; exact hb, hal, hl',
    ρ, aext_refl ρ, .unit, _, hQ, rfl, ?_⟩
  exact heapRel_write H hab (HeapObj.minRc_new) ⟨rfl, rfl, rfl, hvs, rfl⟩

end LeanNative.Proofs.Passes.ScalarSetter
