import LeanNative.Roadmap.Loop.Mach.VecBytes

/-!
# Buffers of words, loops, and small vectors

Facts about the loop language that a proof of a program needs, and nothing about a machine.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop

/-! ## Bytes -/

theorem getB_oob {b : ByteArray} {i : Nat} (h : b.size ≤ i) : getB b i = 0 := by
  rw [getB, dite_eq_right (by omega)]

theorem setB_oob {b : ByteArray} {i : Nat} (v : UInt8) (h : b.size ≤ i) : setB b i v = b := by
  rw [setB, dite_eq_right (by omega)]

theorem ext_getB {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i, getB a i = getB b i) : a = b := by
  apply ByteArray.ext
  apply Array.ext hs
  intro i h1 h2
  have := h i
  rwa [getB, getB, dite_eq_left (show i < a.size from h1), dite_eq_left (show i < b.size from h2)] at this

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

theorem writeLE_zero (n : Nat) : ∀ (b : ByteArray) (o : Nat), (∀ j, o ≤ j → getB b j = 0) → writeLE b o n 0 = b := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b o h
    have e : setB b o 0 = b := by
      by_cases ho : o < b.size
      · refine ext_getB (size_setB _ _ _) fun j => ?_
        rw [getB_setB _ _ _ _ ho]
        split
        · rename_i e; rw [e, h o (Nat.le_refl _)]
        · rfl
      · exact setB_oob _ (by omega)
    rw [writeLE, Nat.zero_mod, Nat.zero_div, show UInt8.ofNat 0 = 0 from rfl, e]
    exact ih _ _ fun j hj => h j (by omega)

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

theorem writeWords_append (n : Nat) (m : List Nat) : ∀ (l : List Nat) (b : ByteArray) (o : Nat),
    writeWords b o n (l ++ m) = writeWords (writeWords b o n l) (o + n * l.length) n m
  | [], _, _ => rfl
  | v :: l, b, o => by
    rw [List.cons_append, writeWords, writeWords_append n m l, writeWords, List.length_cons,
      show o + n * (l.length + 1) = o + n + n * l.length by rw [Nat.mul_succ]; omega]

theorem getB_writeWords_out (n : Nat) : ∀ (l : List Nat) (b : ByteArray) (o j : Nat), j < o ∨ o + n * l.length ≤ j →
    getB (writeWords b o n l) j = getB b j
  | [], _, _, _, _ => rfl
  | v :: l, b, o, j, h => by
    rw [List.length_cons, Nat.mul_succ] at h
    rw [writeWords, getB_writeWords_out n l _ _ _ (by omega), getB_writeLE_out _ _ _ _ _ (by omega)]

theorem writeWords_zero (n k : Nat) : ∀ (b : ByteArray) (o : Nat), (∀ j, o ≤ j → getB b j = 0) →
    writeWords b o n (List.replicate k 0) = b := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro b o h
    rw [List.replicate_succ, writeWords, writeLE_zero _ _ _ h]
    exact ih _ _ fun j hj => h j (by omega)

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

/-- `N` bytes: the 32-bit words of `l`, then zeros. -/
def packed (N : Nat) (l : List (BitVec 32)) : ByteArray := writeWords (zeros N) 0 4 (l.map BitVec.toNat)

theorem size_packed (N : Nat) (l : List (BitVec 32)) : (packed N l).size = N := by
  rw [packed, size_writeWords, size_zeros]

theorem packed_rest {N : Nat} {l : List (BitVec 32)} {j : Nat} (h : 4 * l.length ≤ j) : getB (packed N l) j = 0 := by
  rw [packed, getB_writeWords_out _ _ _ _ _ (by rw [List.length_map]; omega), getB_zeros]

/-- Words and zeros written behind the last word. -/
theorem packed_append (N : Nat) (l m : List (BitVec 32)) (z : Nat) :
    writeWords (packed N l) (4 * l.length) 4 ((m ++ List.replicate z 0).map BitVec.toNat) = packed N (l ++ m) := by
  have e : packed N (l ++ m) = writeWords (packed N l) (4 * l.length) 4 (m.map BitVec.toNat) := by
    rw [packed, List.map_append, writeWords_append, List.length_map, Nat.zero_add]; rfl
  rw [List.map_append, writeWords_append, ← e, List.length_map, List.map_replicate]
  exact writeWords_zero _ _ _ _ fun j hj => packed_rest (by rw [List.length_append]; omega)

/-- Word `i` of `b`. -/
def wordAt (b : ByteArray) (i : Nat) : BitVec 32 := BitVec.ofNat 32 (readLE b (4 * i) 4)

def wordsOf (b : ByteArray) (n : Nat) : List (BitVec 32) := (List.range n).map (wordAt b)

theorem wordsOf_succ (b : ByteArray) (n : Nat) : wordsOf b (n + 1) = wordsOf b n ++ [wordAt b n] := by
  rw [wordsOf, List.range_succ, List.map_append]; rfl

theorem wordAt_packed {N : Nat} {l : List (BitVec 32)} (hN : 4 * l.length ≤ N) {i : Nat} (h : i < l.length) :
    wordAt (packed N l) i = l[i] := by
  have := readLE_writeWords 4 (l.map BitVec.toNat) (zeros N) 0 i (by simpa using h) (by simpa using hN)
  rw [Nat.zero_add] at this
  rw [wordAt, packed, this, List.getElem_map]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have := l[i].isLt
  omega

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

theorem trip_mul (lo n : Nat) {d : Nat} (h : 0 < d) : trip lo (lo + n * d) d = n := by
  rw [trip, ite_eq_right (by omega), show lo + n * d - lo + d - 1 = d - 1 + n * d by omega,
    Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-! ## Four lanes -/

theorem four {α : Type} (v : Vector α 4) : v = #v[v[0], v[1], v[2], v[3]] := by
  ext i h
  match i, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem pack_four (m : Vector (BitVec 1) 4) (v : Vector (BitVec 32) 4) :
    ∃ z, (pack m v).toList = keptLanes m v ++ List.replicate z 0 := by
  refine ⟨4 - (keptLanes m v).length, ?_⟩
  have h : (keptLanes m v).length ≤ 4 := by
    simpa [keptLanes] using List.length_filterMap_le (fun i : Fin 4 => if m[i] == 1#1 then some v[i] else none) (List.finRange 4)
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [pack, Vector.getElem_toList, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem_append]
    split
    · rename_i h; rw [List.getElem?_eq_getElem h]; rfl
    · rename_i h; rw [List.getElem?_eq_none (by omega)]; simp

theorem keptLanes_four (p : BitVec 32 → Bool) (v : Vector (BitVec 32) 4) (m : Vector (BitVec 1) 4)
    (h : ∀ i (hi : i < 4), m[i] = BitVec.ofBool (p v[i])) :
    keptLanes m v = [v[0], v[1], v[2], v[3]].filter p := by
  have e : ∀ b, (BitVec.ofBool b == 1#1) = b := by decide
  have g : ∀ l : List (Fin 4), l.filterMap (fun i => if m[i] == 1#1 then some v[i] else none) =
      (l.map fun i => v[i]).filter p := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      have := h i i.2
      rw [List.filterMap_cons, ih, List.map_cons, List.filter_cons, show m[i] = BitVec.ofBool (p v[i]) from this, e]
      cases p v[i] <;> rfl
  exact g _

end Entry
