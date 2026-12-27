import Rules.Reduce
import Rules.Wide

/-!
# The kernels of `Fold.lean` and `Reduce.lean` on the elements of a Lean array

`summed_total` and `met_joined`: on the bytes of the elements of `xs` the kernels compute `total g i xs` and `joined op g i xs`.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

variable {α β : Type} {n m : Nat} [Word α n] [Word β m] {bits : Bool}

/-! ## The elements as Lean has them -/

/-- The number in the array for the element `x`. -/
def tagged (x : α) : Nat := 2 * (Word.bits x).toNat + 1

def boxed (xs : Array α) : ByteArray := writeWords (zeros (8 * xs.size)) 0 8 (xs.toList.map tagged)

theorem size_boxed (xs : Array α) : (boxed xs).size = 8 * xs.size := by rw [boxed, size_writeWords, size_zeros]

theorem tagged_lt (h : n ≤ 32) (x : α) : tagged x < 2 ^ 64 := by
  have := (Word.bits x).isLt
  have := Nat.pow_le_pow_right (n := 2) (by omega) h
  unfold tagged; omega

theorem read_boxed (h : n ≤ 32) (xs : Array α) {i : Nat} (hi : i < xs.size) : readLE (boxed xs) (8 * i) 8 = tagged xs[i] := by
  have := readLE_writeWords 8 (xs.toList.map tagged) (zeros (8 * xs.size)) 0 i (by simpa using hi) (by simp [size_zeros])
  rw [Nat.zero_add] at this
  rw [boxed, this, List.getElem_map, Array.getElem_toList, Nat.mod_eq_of_lt (tagged_lt h _)]

theorem boxedAt_boxed (h : n ≤ 32) (xs : Array α) {i : Nat} (hi : i < xs.size) :
    boxedAt (boxed xs) i >>> 1 = (Word.bits xs[i]).setWidth 64 := by
  have := (Word.bits xs[i]).isLt
  have := Nat.pow_le_pow_right (n := 2) (by omega) h
  apply BitVec.eq_of_toNat_eq
  rw [boxedAt, read_boxed h xs hi, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tagged_lt h _), BitVec.toNat_setWidth,
    Nat.shiftRight_eq_div_pow, tagged]
  omega

/-! ## The sum -/

theorem summed_list (g : BitVec 64 → BitVec 64) (hn : n ≤ 32) (xs : Array α) :
    summed g (boxed xs) xs.size = xs.toList.foldl (fun a x => a + g ((Word.bits x).setWidth 64)) 0 := by
  have : xs.toList.map (fun x => (Word.bits x).setWidth 64) = (List.range xs.size).map fun i => boxedAt (boxed xs) i >>> 1 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact (boxedAt_boxed hn xs (by simpa using h1)).symm
  have := congrArg (List.foldl (fun a y => a + g y) 0) this
  rw [List.foldl_map, List.foldl_map] at this
  exact this.symm

theorem foldTerm_den (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) (g : Term m .word) (x : BitVec n) :
    ((foldTerm n (g.widen 64 false) bits).den (x.setWidth 64)).setWidth m = g.den (x.setWidth m) := by
  have := x.isLt
  have := Nat.pow_le_pow_right (n := 2) (by omega) hn
  rw [foldTerm, Term.thin_den (by rw [BitVec.toNat_setWidth]; exact Nat.le_trans (Nat.mod_le ..) (by omega)), Term.simp_den,
    ← again (m := 64) nm]
  exact widen_low hm h0 _ g

/-- **The low bits of the kernel's word are the sum.** -/
theorem summed_total (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) (g : Term m .word) (i : Nat) (xs : Array α) :
    (summed (foldTerm n (g.widen 64 false) bits).den (boxed xs) xs.size + BitVec.ofNat 64 i).setWidth m = Word.bits (total g i xs : β) := by
  rw [summed_list _ hn, total, Word.bits_word, ← Array.foldl_toList]
  have main : ∀ (l : List α) (s : BitVec 64) (t : BitVec m), (s + BitVec.ofNat 64 i).setWidth m = t →
      (l.foldl (fun a x => a + (foldTerm n (g.widen 64 false) bits).den ((Word.bits x).setWidth 64)) s + BitVec.ofNat 64 i).setWidth m =
        l.foldl (fun a x => a + g.den ((Word.bits x).setWidth m)) t := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons x l ih =>
      intro s t h
      refine ih _ _ ?_
      rw [BitVec.setWidth_add _ _ hm] at h ⊢
      rw [BitVec.setWidth_add _ _ hm, foldTerm_den hn nm hm h0, ← h]
      show _ = BitVec.setWidth m s + _ + _
      ac_rfl
  refine main _ _ _ ?_
  rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.zero_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, mod_pow hm]

/-! ## The other loops -/

theorem met_list (op : Join) (g : BitVec 64 → BitVec 64) (i : Nat) (hn : n ≤ 32) (xs : Array α) :
    met op g i (boxed xs) xs.size = xs.toList.foldl (fun a x => op.den a (g ((Word.bits x).setWidth 64))) (BitVec.ofNat 64 i) := by
  have : xs.toList.map (fun x => (Word.bits x).setWidth 64) = (List.range xs.size).map fun i => boxedAt (boxed xs) i >>> 1 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact (boxedAt_boxed hn xs (by simpa using h1)).symm
  have := congrArg (List.foldl (fun a y => op.den a (g y)) (BitVec.ofNat 64 i)) this
  rw [List.foldl_map, List.foldl_map] at this
  exact this.symm

theorem joinTerm_den (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) (g : Term m .word) (x : BitVec n) :
    (foldTerm n (g.widen 64 true) bits).den (x.setWidth 64) = (g.den (x.setWidth m)).setWidth 64 := by
  have := x.isLt
  have := Nat.pow_le_pow_right (n := 2) (by omega) hn
  rw [foldTerm, Term.thin_den (by rw [BitVec.toNat_setWidth]; exact Nat.le_trans (Nat.mod_le ..) (by omega)), Term.simp_den,
    ← again (m := 64) nm]
  exact widen_word hm h0 _ g

/-- **The kernel's word is the result, with zeros above.** -/
theorem met_joined (op : Join) (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) (g : Term m .word) (i : Nat) (xs : Array α) :
    met op (foldTerm n (g.widen 64 true) bits).den (i % 2 ^ m) (boxed xs) xs.size = (Word.bits (joined op g i xs : β)).setWidth 64 := by
  rw [met_list op _ _ hn, joined, Word.bits_word, ← Array.foldl_toList]
  have start : BitVec.ofNat 64 (i % 2 ^ m) = (BitVec.ofNat m i).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [start]
  generalize BitVec.ofNat m i = t
  induction xs.toList generalizing t with
  | nil => rfl
  | cons x l ih => rw [List.foldl, List.foldl, joinTerm_den hn nm hm h0, op.den_wide hm]; exact ih _

end Entry
