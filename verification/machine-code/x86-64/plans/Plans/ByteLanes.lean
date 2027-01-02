import Plans.ByteHom

/-!
# A fold in lanes

`runFrom` is the fold of `s ↦ φ s ⋄ g b` over some bytes. `inLanes` joins the values of `m` lanes, each for `L` bytes more than the next one. The
theorems here are about functions only; `Plans.ByteSplit` has the kernel.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop

variable {n : Nat} {h : Hom} {g : BitVec 8 → BitVec n} {b : ByteArray}

/-- The state after `k` bytes from byte `o` on, where it was `s` before. -/
def runFrom (h : Hom) (g : BitVec 8 → BitVec n) (b : ByteArray) (s : BitVec n) (o : Nat) : Nat → BitVec n
  | 0 => s
  | k + 1 => h.join (h.act (runFrom h g b s o k)) (g (byteAt b (o + k)))

theorem runFrom_add (s : BitVec n) (o j : Nat) : ∀ k, runFrom h g b s o (j + k) = runFrom h g b (runFrom h g b s o j) (o + j) k
  | 0 => rfl
  | k + 1 => by rw [← Nat.add_assoc, runFrom, runFrom_add s o j k, runFrom, Nat.add_assoc]

/-- The state before goes through `φ`; the bytes do not see it. -/
theorem runFrom_split (s : BitVec n) (o : Nat) : ∀ k, runFrom h g b s o k = h.join (h.pow k s) (runFrom h g b 0 o k)
  | 0 => (join_zero h s).symm
  | k + 1 => by rw [runFrom, runFrom_split s o k, act_join, join_assoc]; rfl

theorem join_four (h : Hom) (a b c d : BitVec n) : h.join (h.join a b) (h.join c d) = h.join (h.join a c) (h.join b d) := by
  rw [join_assoc, join_assoc, ← join_assoc h b, join_comm h b c, join_assoc h c]

/-- `m` lanes as one: each one goes through `φ` `L` times for each lane behind it. -/
def inLanes (h : Hom) (L : Nat) (f : Nat → BitVec n) : Nat → BitVec n
  | 0 => 0
  | m + 1 => h.join (h.pow L (inLanes h L f m)) (f m)

variable {L : Nat} {f f' : Nat → BitVec n}

theorem inLanes_congr : ∀ m, (∀ i, i < m → f i = f' i) → inLanes h L f m = inLanes h L f' m
  | 0, _ => rfl
  | m + 1, e => by rw [inLanes, inLanes_congr m fun i hi => e i (by omega), e m (by omega), inLanes]

theorem inLanes_run (o : Nat) : ∀ m, inLanes h L (fun i => runFrom h g b 0 (o + i * L) L) m = runFrom h g b 0 o (m * L)
  | 0 => by rw [Nat.zero_mul]; rfl
  | m + 1 => by rw [inLanes, inLanes_run o m, Nat.succ_mul, runFrom_add, runFrom_split (runFrom h g b 0 o (m * L))]

theorem inLanes_join : ∀ m, inLanes h L (fun i => h.join (f i) (f' i)) m = h.join (inLanes h L f m) (inLanes h L f' m)
  | 0 => (join_zero h 0).symm
  | m + 1 => by rw [inLanes, inLanes_join m, pow_join, join_four]; rfl

theorem inLanes_pow (k : Nat) : ∀ m, inLanes h L (fun i => h.pow k (f i)) m = h.pow k (inLanes h L f m)
  | 0 => (pow_zero h k).symm
  | m + 1 => by rw [inLanes, inLanes_pow k m, pow_comm, ← pow_join]; rfl

theorem inLanes_add (m : Nat) : ∀ d, inLanes h L f (m + d) = h.join (h.pow (L * d) (inLanes h L f m)) (inLanes h L (fun i => f (m + i)) d)
  | 0 => (join_zero h _).symm
  | d + 1 => by rw [← Nat.add_assoc, inLanes, inLanes_add m d, pow_join, join_assoc, ← pow_add, ← Nat.mul_succ]; rfl

/-- The first half of the lanes goes onto the second one. -/
theorem inLanes_half (d : Nat) : inLanes h L f (d + d) = inLanes h L (fun i => h.join (h.pow (L * d) (f i)) (f (d + i))) d := by
  rw [inLanes_add, inLanes_join, inLanes_pow]

theorem inLanes_zero : ∀ m, inLanes h L (fun _ => (0 : BitVec n)) m = 0
  | 0 => rfl
  | m + 1 => by rw [inLanes, inLanes_zero m, pow_zero, join_zero]

/-- A value in lane 0 only. -/
theorem inLanes_first (s : BitVec n) (m : Nat) : inLanes h L (fun i => if i = 0 then s else 0) (m + 1) = h.pow (L * m) s := by
  rw [Nat.add_comm, inLanes_add, show inLanes h L (fun i => if 1 + i = 0 then s else 0) m = inLanes h L (fun _ => 0) m from
    inLanes_congr m fun i _ => ite_eq_right (by omega), inLanes_zero, join_zero, inLanes, inLanes, pow_zero, zero_join]; rfl

/-! ## The bytes of one lane -/

theorem readLE_byte (b : ByteArray) : ∀ (k o j : Nat), j < k → readLE b o k / 2 ^ (8 * j) % 256 = (getB b (o + j)).toNat
  | k + 1, o, 0, _ => by
    have := (getB b o).toNat_lt
    show _ = (getB b o).toNat
    rw [readLE, Nat.mul_zero, Nat.pow_zero, Nat.div_one]; omega
  | k + 1, o, j + 1, h => by
    have := (getB b o).toNat_lt
    rw [readLE, show 8 * (j + 1) = 8 + 8 * j by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      show ((getB b o).toNat + 256 * readLE b (o + 1) k) / 2 ^ 8 = readLE b (o + 1) k by omega, readLE_byte b k (o + 1) j (by omega)]
    congr 2; omega

theorem readLE_lt (b : ByteArray) : ∀ (k o : Nat), readLE b o k < 2 ^ (8 * k)
  | 0, _ => Nat.one_pos
  | k + 1, o => by
    have := (getB b o).toNat_lt
    have := readLE_lt b k (o + 1)
    rw [readLE, show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]; omega

theorem readLE_last (b : ByteArray) : ∀ (k o : Nat), readLE b o (k + 1) = readLE b o k + 2 ^ (8 * k) * (getB b (o + k)).toNat
  | 0, o => by simp [readLE]
  | k + 1, o => by
    rw [readLE, readLE_last b k (o + 1), readLE, show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add, show o + 1 + k = o + (k + 1) by omega,
      Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]

/-- The bytes `o` to `o + k` as a word; the first one is the lowest. -/
def wordAt (n : Nat) (b : ByteArray) (o k : Nat) : BitVec n := BitVec.ofNat n (readLE b o k)

theorem wordAt_byte {k j o : Nat} (hj : j < k) (hk : 8 * k ≤ n) :
    (wordAt n b o k >>> (8 * j)) &&& BitVec.ofNat n 255 = (byteAt b (o + j)).setWidth n := by
  have lt := readLE_lt b k o
  have le : 2 ^ (8 * k) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk
  have l8 : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, wordAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt le), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 255 < 2 ^ n by omega), show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    readLE_byte b k o j hj, BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (byteAt b (o + j)).isLt l8)).symm

/-! ## Words whose low bits leave first -/

/-- A step moves the state down by 8 bits, and the byte goes into the low 8: what a reflected CRC does. Then `L` steps on a state are `L` bytes. -/
def lowFirst (n : Nat) (h : Hom) (g : BitVec 8 → BitVec n) : Bool :=
  match h with
  | .mul _ => false
  | .cols cs => decide (8 ≤ n) && cs.drop 8 == (List.range' 0 (n - 8)).map (2 ^ ·) &&
    (List.range 256).all fun v => g (BitVec.ofNat 8 v) == h.act ((BitVec.ofNat 8 v).setWidth n)

theorem colsAt_drop (x : BitVec n) : ∀ (m k : Nat) (cs : List Nat), (∀ i, k ≤ i → i < k + m → x.getLsbD i = false) →
    colsAt x cs k = colsAt x (cs.drop m) (k + m)
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | m + 1, k, c :: cs, e => by
    rw [colsAt, colsAt_drop x m (k + 1) cs fun i h1 h2 => e i (by omega) (by omega), List.drop_succ_cons, show k + 1 + m = k + (m + 1) by omega, onBit,
      e k (by omega) (by omega)]
    exact BitVec.xor_zero

theorem lowFirst_shift (l : lowFirst n h g = true) {y : BitVec n} (hy : y.toNat < 2 ^ (n - 8)) : h.act (y <<< 8) = y := by
  cases h with
  | mul => exact nomatch l
  | cols cs =>
    simp only [lowFirst, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at l
    show colsAt (y <<< 8) cs 0 = y
    rw [colsAt_drop _ 8 0 cs fun i _ hi => by rw [BitVec.getLsbD_shiftLeft]; simp [show i < 8 by omega], l.1.2]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [colsAt_unit _ 8 hi, BitVec.getLsbD_shiftLeft, show i + 8 - 8 = i by omega, decide_eq_false (show ¬ i + 8 < 8 by omega)]
    by_cases c : i < n - 8
    · rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false (by omega), Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem lowFirst_byte (l : lowFirst n h g = true) (v : BitVec 8) : g v = h.act (v.setWidth n) := by
  cases h with
  | mul => exact nomatch l
  | cols cs =>
    simp only [lowFirst, Bool.and_eq_true] at l
    have := eq_of_beq (List.all_eq_true.1 l.2 v.toNat (List.mem_range.2 v.isLt))
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem lowFirst_pow (l : lowFirst n h g = true) (v : BitVec 8) : ∀ k, 8 * k + 8 ≤ n → h.pow k (BitVec.ofNat n (2 ^ (8 * k) * v.toNat)) = v.setWidth n
  | 0, _ => by
    rw [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Hom.pow]; exact BitVec.eq_of_toNat_eq (by simp)
  | k + 1, hk => by
    have v8 := v.isLt
    have lt : 2 ^ (8 * k) * v.toNat < 2 ^ (n - 8) := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left v8 (Nat.two_pow_pos _))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have le : 2 ^ (n - 8) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    have e : BitVec.ofNat n (2 ^ (8 * (k + 1)) * v.toNat) = BitVec.ofNat n (2 ^ (8 * k) * v.toNat) <<< 8 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt le), Nat.shiftLeft_eq,
        show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
      congr 1; ac_rfl
    rw [e, show k + 1 = 1 + k from Nat.add_comm .., pow_add, show h.pow 1 (BitVec.ofNat n (2 ^ (8 * k) * v.toNat) <<< 8) = _ from
      lowFirst_shift l (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt le)]; exact lt)]
    exact lowFirst_pow l v k (by omega)

theorem ofNat_join {a c k : Nat} (ha : a < 2 ^ k) : BitVec.ofNat n (a + 2 ^ k * c) = BitVec.ofNat n a ^^^ BitVec.ofNat n (2 ^ k * c) := by
  rw [← ofNat_xor]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  split
  · rw [decide_eq_false (by omega), Bool.false_and, Bool.xor_false]
  · rw [decide_eq_true (by omega), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))]; simp

/-- **A lane is its own state**: `φ` as often as there are bytes. -/
theorem lowFirst_run (l : lowFirst n h g = true) (o : Nat) : ∀ k, 8 * k ≤ n → h.pow k (wordAt n b o k) = runFrom h g b 0 o k
  | 0, _ => rfl
  | k + 1, hk => by
    have x : h.join = fun a b : BitVec n => a ^^^ b := by
      cases h with
      | mul => exact nomatch l
      | cols => rfl
    have j : h.join (wordAt n b o k) (BitVec.ofNat n (2 ^ (8 * k) * (getB b (o + k)).toNat)) = wordAt n b o (k + 1) := by
      rw [x, wordAt, wordAt, readLE_last, ofNat_join (readLE_lt b k o)]
    rw [← j, Hom.pow, pow_join, lowFirst_run l o k (by omega), runFrom, act_join, lowFirst_byte l]
    exact congrArg (fun z => h.join _ (h.act z)) (lowFirst_pow l (byteAt b (o + k)) k (by omega))

end Entry
