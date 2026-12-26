import LeanNative.Roadmap.Loop.Mach.VecBytes

/-!
# Buffers of words, loops, and small vectors

Facts about the loop language that a proof of a program needs, and nothing about a machine.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop

/-! ## Bytes -/

theorem setB_oob {b : ByteArray} {i : Nat} (v : UInt8) (h : b.size ≤ i) : setB b i v = b := by
  rw [setB, dite_eq_right (by omega)]

/-- A write changes its own bytes only. -/
theorem getB_writeLE_out (n : Nat) : ∀ (b : ByteArray) (o v j : Nat), j < o ∨ o + n ≤ j →
    getB (writeLE b o n v) j = getB b j := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b o v j h
    rw [writeLE, ih _ _ _ _ (by omega)]
    by_cases ho : o < b.size
    · rw [getB_setB _ _ _ _ ho, ite_eq_right (by omega)]
    · rw [setB_oob _ (by omega)]

theorem readLE_congr {a b : ByteArray} (n : Nat) : ∀ {o : Nat}, (∀ j, o ≤ j → j < o + n → getB a j = getB b j) →
    readLE a o n = readLE b o n := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro o h
    rw [readLE, readLE, h o (Nat.le_refl _) (by omega), ih fun j h1 h2 => h j (by omega) (by omega)]

theorem readLE_writeLE (n : Nat) : ∀ (b : ByteArray) (o v : Nat), o + n ≤ b.size →
    readLE (writeLE b o n v) o n = v % 2 ^ (8 * n) := by
  induction n with
  | zero => intros; simp [readLE, Nat.mod_one]
  | succ n ih =>
    intro b o v h
    rw [writeLE, readLE, ih _ _ _ (by rw [size_setB]; omega), getB_writeLE_out _ _ _ _ _ (by omega),
      getB_setB _ _ _ _ (by omega), ite_eq_left rfl, UInt8.toNat_ofNat', Nat.mod_mod,
      show 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) by rw [Nat.mul_succ, Nat.pow_add]; omega, Nat.mod_mul]

/-! ## Words -/

theorem getB_writeWords_out (n : Nat) : ∀ (l : List Nat) (b : ByteArray) (o j : Nat), j < o ∨ o + n * l.length ≤ j →
    getB (writeWords b o n l) j = getB b j
  | [], _, _, _, _ => rfl
  | v :: l, b, o, j, h => by
    rw [List.length_cons, Nat.mul_succ] at h
    rw [writeWords, getB_writeWords_out n l _ _ _ (by omega), getB_writeLE_out _ _ _ _ _ (by omega)]

theorem readLE_writeWords (n : Nat) : ∀ (l : List Nat) (b : ByteArray) (o i : Nat) (h : i < l.length),
    o + n * l.length ≤ b.size → readLE (writeWords b o n l) (o + n * i) n = l[i] % 2 ^ (8 * n)
  | v :: l, b, o, 0, _, hs => by
    rw [List.length_cons, Nat.mul_succ] at hs
    rw [writeWords, Nat.mul_zero, Nat.add_zero,
      readLE_congr n fun j h1 h2 => getB_writeWords_out n l _ _ j (by omega), readLE_writeLE _ _ _ _ (by omega)]
    rfl
  | v :: l, b, o, i + 1, h, hs => by
    rw [List.length_cons, Nat.mul_succ] at hs
    rw [writeWords, show o + n * (i + 1) = o + n + n * i by rw [Nat.mul_succ]; omega,
      readLE_writeWords n l _ _ i (by simpa using h) (by rw [size_writeLE]; omega)]
    rfl

/-- Slot `i` of `b`: 8 bytes, little-endian. -/
def slotAt (b : ByteArray) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (readLE b (8 * i) 8)

def slotsOf (b : ByteArray) (n : Nat) : List (BitVec 64) := (List.range n).map (slotAt b)

theorem slotsOf_succ (b : ByteArray) (n : Nat) : slotsOf b (n + 1) = slotsOf b n ++ [slotAt b n] := by
  rw [slotsOf, List.range_succ, List.map_append]; rfl

/-- The slots `l` lie in `b` from byte 16 on. Nothing is said about the other bytes. -/
def Has (b : ByteArray) (l : List (BitVec 64)) : Prop := ∀ j (h : j < l.length), readLE b (16 + 8 * j) 8 = l[j].toNat

/-- Slots written behind the last one; those of `z` may be anything. -/
theorem Has.append {b : ByteArray} {l : List (BitVec 64)} (h : Has b l) (m z : List (BitVec 64))
    (hs : 16 + 8 * (l.length + (m ++ z).length) ≤ b.size) :
    Has (writeWords b (16 + 8 * l.length) 8 ((m ++ z).map BitVec.toNat)) (l ++ m) := by
  intro j hj
  by_cases c : j < l.length
  · rw [readLE_congr 8 fun k h1 h2 => getB_writeWords_out 8 _ _ _ k (.inl (by omega)), h j c, List.getElem_append_left c]
  · rw [List.length_append] at hj
    have hk : j - l.length < ((m ++ z).map BitVec.toNat).length := by simp; omega
    have := readLE_writeWords 8 ((m ++ z).map BitVec.toNat) b (16 + 8 * l.length) (j - l.length) hk (by rw [List.length_map]; omega)
    rw [show 16 + 8 * j = 16 + 8 * l.length + 8 * (j - l.length) by omega, this, List.getElem_map,
      List.getElem_append_left (show j - l.length < m.length by omega), List.getElem_append_right (by omega)]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)

theorem Has.write {b : ByteArray} {l : List (BitVec 64)} (h : Has b l) {o n v : Nat} (ho : o + n ≤ 16) : Has (writeLE b o n v) l :=
  fun j hj => (readLE_congr 8 fun k h1 h2 => getB_writeLE_out n _ _ _ k (.inr (by omega))).trans (h j hj)

/-! ## Loops -/

theorem loop_inv {f : Nat → St → St} {d : Nat} (P : Nat → St → Prop) :
    ∀ (n i : Nat) (s : St) (k : Nat), P k s → (∀ j t, j < n → P (k + j) t → P (k + j + 1) (f (i + j * d) t)) →
      P (k + n) (loop f d n i s)
  | 0, _, _, _, h, _ => h
  | n + 1, i, s, k, h, hs => by
    rw [loop, show k + (n + 1) = k + 1 + n by omega]
    refine loop_inv P n _ _ _ (by simpa using hs 0 s (by omega) h) fun j t hj ht => ?_
    have := hs (j + 1) t (by omega) (by rwa [show k + (j + 1) = k + 1 + j by omega])
    rwa [show k + (j + 1) + 1 = k + 1 + j + 1 by omega, show i + (j + 1) * d = i + d + j * d by rw [Nat.succ_mul]; omega] at this

theorem trip_mul {d : Nat} (h : 0 < d) (lo n : Nat) : trip lo (lo + n * d) d = n := by
  rw [trip, ite_eq_right (by omega), show lo + n * d - lo + d - 1 = d - 1 + n * d by omega,
    Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-! ## Lanes -/

theorem pack_lanes {n w : Nat} (m : Vector (BitVec 1) n) (v : Vector (BitVec w) n) :
    ∃ z, (pack m v).toList = keptLanes m v ++ List.replicate z 0 := by
  refine ⟨n - (keptLanes m v).length, ?_⟩
  have h : (keptLanes m v).length ≤ n := by
    simpa [keptLanes] using List.length_filterMap_le (fun i : Fin n => if m[i] == 1#1 then some v[i] else none) (List.finRange n)
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [pack, Vector.getElem_toList, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem_append]
    split
    · rename_i h; rw [List.getElem?_eq_getElem h]; rfl
    · rename_i h; rw [List.getElem?_eq_none (by omega)]; simp

theorem keptLanes_filter {n w : Nat} (p : BitVec w → Bool) (f : Fin n → BitVec w) :
    keptLanes (Vector.ofFn fun i => BitVec.ofBool (p (f i))) (Vector.ofFn f) = ((List.finRange n).map f).filter p := by
  have e : ∀ b, (BitVec.ofBool b == 1#1) = b := by decide
  unfold keptLanes
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filterMap_cons, ih, List.map_cons, List.filter_cons]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, e]
    cases p (f i) <;> rfl

end Entry
