import LeanNative.Semantics.HeapAndPrim

/-!
# The byte layout of a constructor's scalar area

Facts about `layoutScalars`: its shape, that laying out twice changes nothing, and that every field written
into it is read back, by offset (`lookup_layout`) and in order (`scalarFields_layout`).
-/

namespace LeanNative.Semantics.ScalarLayout

open LeanNative.IR
open LeanNative.IR.LNIR0

abbrev Slots := List (ScalarTy × BitVec 64)

/-- The slot types a field of type `s` occupies. -/
def slotTys : ScalarTy → List ScalarTy
  | .i16 => List.replicate 2 .i8
  | .i32 => List.replicate 4 .i8
  | .i64 => List.replicate 8 .i8
  | s => [s]

theorem byteSlots_fst : ∀ (n : Nat) (b : BitVec 64), (byteSlots n b).map Prod.fst = List.replicate n .i8
  | 0, _ => rfl
  | n + 1, b => by simp [byteSlots, byteSlots_fst n, List.replicate_succ]

theorem slotBytes_fst (p : ScalarTy × BitVec 64) : (slotBytes p).map Prod.fst = slotTys p.1 := by
  obtain ⟨s, b⟩ := p
  cases s <;> first | rfl | exact byteSlots_fst _ _

@[simp] theorem layout_nil : layoutScalars [] = [] := rfl

@[simp] theorem layout_cons (p : ScalarTy × BitVec 64) (l : Slots) :
    layoutScalars (p :: l) = slotBytes p ++ layoutScalars l := rfl

theorem layout_append (l m : Slots) : layoutScalars (l ++ m) = layoutScalars l ++ layoutScalars m := by
  simp [layoutScalars]

theorem layout_fst (l : Slots) : (layoutScalars l).map Prod.fst = (l.map Prod.fst).flatMap slotTys := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih, slotBytes_fst]

/-- Fields of the same types occupy the same slots. -/
theorem layout_fst_congr {l m : Slots} (h : l.map Prod.fst = m.map Prod.fst) :
    (layoutScalars l).map Prod.fst = (layoutScalars m).map Prod.fst := by
  rw [layout_fst, layout_fst, h]

theorem layout_byteSlots : ∀ (n : Nat) (b : BitVec 64), layoutScalars (byteSlots n b) = byteSlots n b
  | 0, _ => rfl
  | n + 1, b => by simp [byteSlots, layout_byteSlots n, slotBytes]

theorem layout_slotBytes (p : ScalarTy × BitVec 64) : layoutScalars (slotBytes p) = slotBytes p := by
  obtain ⟨s, b⟩ := p
  cases s <;> first | rfl | exact layout_byteSlots _ _

@[simp] theorem layout_idem (l : Slots) : layoutScalars (layoutScalars l) = layoutScalars l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [layout_append, ih, layout_slotBytes]

/-- No slot of a laid-out area is wider than a byte, except `.usize`. -/
theorem mem_layout {p : ScalarTy × BitVec 64} {l : Slots} (h : p ∈ layoutScalars l) :
    p.1 = .i8 ∨ p.1 = .i1 ∨ p.1 = .usize := by
  have : p.1 ∈ (layoutScalars l).map Prod.fst := List.mem_map_of_mem h
  rw [layout_fst, List.mem_flatMap] at this
  obtain ⟨s, -, hs⟩ := this
  cases s <;> simp [slotTys] at hs <;> simp [hs]

/-! ## Reading bytes back -/

theorem getLsbD_clamp (s : ScalarTy) (b : BitVec 64) (i : Nat) :
    (s.clamp b).getLsbD i = (decide (i < s.bits) && b.getLsbD i) := by
  by_cases hi : i < 64
  · have key : s.mask64.getLsbD i = decide (i < s.bits) := by
      revert i; cases s <;> decide
    simp [ScalarTy.clamp, key, Bool.and_comm]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]; simp

theorem clamp_i64 (b : BitVec 64) : ScalarTy.i64.clamp b = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_clamp]
  simp only [ScalarTy.bits, hi, decide_true, Bool.true_and]

theorem readLE_byteSlots : ∀ (n : Nat) (b : BitVec 64) (r : Slots),
    ∃ v, readLE? n (byteSlots n b ++ r) = some v ∧ ∀ i, v.getLsbD i = (decide (i < 8 * n) && b.getLsbD i)
  | 0, _, _ => ⟨0#64, rfl, by simp⟩
  | n + 1, b, r => by
    obtain ⟨v, hv, hb⟩ := readLE_byteSlots n (b >>> 8) r
    refine ⟨_, by simp only [byteSlots, List.cons_append, readLE?, hv, Option.map_some]; rfl, fun i => ?_⟩
    by_cases hi : i < 64
    · rw [BitVec.getLsbD_or, getLsbD_clamp, getLsbD_clamp, BitVec.getLsbD_shiftLeft, hb,
        BitVec.getLsbD_ushiftRight]
      by_cases h8 : i < 8
      · have : i < 8 * (n + 1) := by omega
        simp only [ScalarTy.bits, h8, this, decide_true, Bool.true_and, Bool.not_true,
          Bool.and_false, Bool.false_and, Bool.or_false]
      · have h1 : 8 + (i - 8) = i := by omega
        have h2 : (i - 8 < 8 * n) = (i < 8 * (n + 1)) := propext (by omega)
        simp only [ScalarTy.bits, h8, hi, h1, h2, decide_true, decide_false, Bool.true_and, Bool.not_false,
          Bool.false_and, Bool.false_or]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]; simp

/-- `n = s.byteSize` bytes written little-endian and read back are the value modulo the width of `s`. -/
theorem clamp_readLE {s : ScalarTy} {n : Nat} (hn : s.bits ≤ 8 * n) (b : BitVec 64) (r : Slots) :
    (readLE? n (byteSlots n b ++ r)).map s.clamp = some (s.clamp b) := by
  obtain ⟨v, hv, hb⟩ := readLE_byteSlots n b r
  rw [hv, Option.map_some]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [getLsbD_clamp, getLsbD_clamp, hb]
  by_cases h : i < s.bits
  · have : i < 8 * n := by omega
    simp [h, this]
  · simp [h]

/-- A field is read back from its own slots. -/
theorem lookup_slotBytes (s : ScalarTy) (b : BitVec 64) (r : Slots) :
    lookupScalarAtByte? 0 s (slotBytes (s, b) ++ r) = some (s.clamp b) := by
  cases s
  case i16 => exact clamp_readLE (s := .i16) (n := 2) (by decide) b r
  case i32 => exact clamp_readLE (s := .i32) (n := 4) (by decide) b r
  case i64 => exact clamp_readLE (s := .i64) (n := 8) (by decide) b r
  all_goals rfl

theorem lookup_drop : ∀ (l : Slots) (n off : Nat) (s : ScalarTy) (r : Slots), dropBytes? n l = some r →
    lookupScalarAtByte? (n + off) s l = lookupScalarAtByte? off s r
  | l, 0, off, s, r, h => by simp [dropBytes?] at h; simp [h]
  | [], n + 1, _, _, _, h => by simp [dropBytes?] at h
  | (t, b) :: l, n + 1, off, s, r, h => by
    simp only [dropBytes?] at h
    split at h
    · cases h
    · rename_i hw
      rw [show n + 1 + off = (n + off) + 1 by omega]
      simp only [lookupScalarAtByte?]
      rw [ite_eq_right (by omega), ← lookup_drop l _ off s r h]
      congr 1; omega

theorem drop_byteSlots : ∀ (n : Nat) (b : BitVec 64) (r : Slots), dropBytes? n (byteSlots n b ++ r) = some r
  | 0, _, r => by simp [byteSlots, dropBytes?]
  | n + 1, b, r => by simp [byteSlots, dropBytes?, ScalarTy.byteSize, drop_byteSlots n]

theorem drop_slotBytes (p : ScalarTy × BitVec 64) (r : Slots) :
    dropBytes? p.1.byteSize (slotBytes p ++ r) = some r := by
  obtain ⟨s, b⟩ := p
  cases s
  case i16 => exact drop_byteSlots 2 b r
  case i32 => exact drop_byteSlots 4 b r
  case i64 => exact drop_byteSlots 8 b r
  all_goals simp [slotBytes, dropBytes?, ScalarTy.byteSize]

/-- **Fields are read back in order.** -/
theorem scalarFields_layout : ∀ l : Slots,
    scalarFields? (l.map Prod.fst) (layoutScalars l) = some (l.map fun p => .word p.1 (p.1.clamp p.2))
  | [] => rfl
  | (s, b) :: l => by
    simp [scalarFields?, lookup_slotBytes, drop_slotBytes (s, b), scalarFields_layout l]

/-- Every word read is some word cut to the asked width. -/
theorem lookup_clamped : ∀ {l : Slots} {off : Nat} {s : ScalarTy} {v : BitVec 64},
    lookupScalarAtByte? off s l = some v → ∃ b, v = s.clamp b
  | [], _, _, _, h => by simp [lookupScalarAtByte?] at h
  | (_, b) :: _, 0, _, _, h => by
    simp only [lookupScalarAtByte?] at h
    split at h
    · cases h; exact ⟨b, rfl⟩
    · split at h
      · cases h
      · obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨w, rfl⟩
  | (_, _) :: _, _ + 1, _, _, h => by
    simp only [lookupScalarAtByte?] at h
    split at h
    · cases h
    · exact lookup_clamped h

/-- Consecutive fields are words of the asked types. -/
theorem scalarFields_words : ∀ {ss : List ScalarTy} {l : Slots} {vs : List Val},
    scalarFields? ss l = some vs → ∃ m : Slots, m.map Prod.fst = ss ∧ vs = m.map fun p => .word p.1 (p.1.clamp p.2)
  | [], [], _, h => by cases h; exact ⟨[], rfl, rfl⟩
  | [], _ :: _, _, h => by cases h
  | s :: ss, l, vs, h => by
    simp only [scalarFields?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, hv, _, -, _, hvs, rfl⟩ := h
    obtain ⟨b, rfl⟩ := lookup_clamped hv
    obtain ⟨m, rfl, rfl⟩ := scalarFields_words hvs
    exact ⟨(s, b) :: m, rfl, rfl⟩

theorem scalarFields_length {ss : List ScalarTy} {l : Slots} {vs : List Val}
    (h : scalarFields? ss l = some vs) : vs.length = ss.length := by
  obtain ⟨m, rfl, rfl⟩ := scalarFields_words h
  simp

/-- A read of `s` at offset 0 of bytes only sees the bytes. -/
theorem readLE_append {n : Nat} : ∀ {l : Slots} {v : BitVec 64} (r : Slots), readLE? n l = some v →
    readLE? n (l ++ r) = some v := by
  induction n with
  | zero => intro l v r h; simpa [readLE?] using h
  | succ n ih =>
    intro l v r h
    match l with
    | [] => simp [readLE?] at h
    | (s, b) :: l =>
      cases s <;> simp only [readLE?, List.cons_append, reduceCtorEq, Option.map_eq_some_iff] at h ⊢
      obtain ⟨w, hw, rfl⟩ := h
      exact ⟨w, ih r hw, rfl⟩

/-- Laying out bytes that are already bytes changes no assembled word. -/
theorem readLE_layout {n : Nat} : ∀ {l : Slots} {v : BitVec 64}, readLE? n l = some v →
    readLE? n (layoutScalars l) = some v := by
  induction n with
  | zero => intro l v h; simpa [readLE?] using h
  | succ n ih =>
    intro l v h
    match l with
    | [] => simp [readLE?] at h
    | (s, b) :: l =>
      cases s <;> simp only [readLE?, reduceCtorEq, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      simp [slotBytes, readLE?, ih hw]

/-- **Every read of an area is the same read of its byte layout.** -/
theorem lookup_layout : ∀ {l : Slots} {off : Nat} {s : ScalarTy} {v : BitVec 64},
    lookupScalarAtByte? off s l = some v → lookupScalarAtByte? off s (layoutScalars l) = some v
  | [], _, _, _, h => by simp [lookupScalarAtByte?] at h
  | (t, b) :: l, 0, s, v, h => by
    simp only [lookupScalarAtByte?] at h
    split at h
    · rename_i hs
      have : t = s := by cases t <;> cases s <;> first | rfl | exact absurd hs (by decide)
      subst this; cases h
      exact lookup_slotBytes _ _ _
    · split at h
      · cases h
      · rename_i hts hs1
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
        have hb : t = .i8 := by
          cases s <;> cases t <;> first | rfl | simp [ScalarTy.byteSize, readLE?] at hw
        subst hb
        have := readLE_layout hw
        simp only [layout_cons, slotBytes, List.cons_append, List.nil_append] at this ⊢
        simp [lookupScalarAtByte?, hts, hs1, this]
  | (t, b) :: l, off + 1, s, v, h => by
    simp only [lookupScalarAtByte?] at h
    split at h
    · cases h
    · rename_i hw
      rw [layout_cons, show off + 1 = t.byteSize + (off + 1 - t.byteSize) by omega,
        lookup_drop _ _ _ _ _ (drop_slotBytes (t, b) (layoutScalars l))]
      exact lookup_layout h

end LeanNative.Semantics.ScalarLayout
