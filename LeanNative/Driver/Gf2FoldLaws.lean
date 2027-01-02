/-! # The theorems behind `Driver.LinearBitFold`

Pure-kernel `Init`-only GF(2) polynomial feedback laws (Slicing-by-8 for arbitrary 32-bit reflected polynomials `P`).
Every runtime definition uses `Nat.fold` and dependent in-bounds indexing (`a[idx]'h`, `t[idx]'h`), avoiding recursion,
`Nat.pow`, `Nat.shiftLeft`, `Nat.shiftRight`, and panicking `!` operations so `Silent.reach?` is `none`. -/

namespace LeanNative.Driver.Gf2FoldLaws

/-! ## 32-bit reflected GF(2) linear shift-XOR step (`bitStep32`, `steps32`, `byteStep32`) -/

def bitStep32 (P c : UInt32) : UInt32 :=
  if (c &&& 1) == 1 then (c >>> 1) ^^^ P else c >>> 1

def steps32 (P : UInt32) (k : Nat) (c : UInt32) : UInt32 :=
  k.fold (fun _ _ x => bitStep32 P x) c

def byteStep32 (P c : UInt32) (b : UInt8) : UInt32 :=
  steps32 P 8 (c ^^^ b.toUInt32)

theorem nat_testBit_one (k : Nat) : (1 : Nat).testBit k = decide (k = 0) := by
  have h1 : (1 : Nat) = 2 ^ 0 := rfl
  rw [h1, Nat.testBit_two_pow]
  cases k <;> rfl

theorem u32_bit0 (z : UInt32) : ((z &&& 1) == 1) = z.toNat.testBit 0 := by
  have hand : (z &&& 1).toNat = if z.toNat.testBit 0 then 1 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [UInt32.toNat_and, Nat.testBit_and]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, nat_testBit_one]
    cases hz : z.toNat.testBit 0 <;> cases hk : decide (k = 0) <;> simp_all [nat_testBit_one]
  cases hz : z.toNat.testBit 0
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hand
    have h0 : z &&& 1 = 0 := UInt32.toNat_inj.mp hand
    rw [h0]; rfl
  · simp only [hz, ↓reduceIte] at hand
    have h1 : z &&& 1 = 1 := UInt32.toNat_inj.mp hand
    rw [h1]; rfl

theorem u32_and1_bne0 (z : UInt32) : ((z &&& 1) != 0) = ((z &&& 1) == 1) := by
  have hand : z &&& 1 = 0 ∨ z &&& 1 = 1 := by
    cases hz : ((z &&& 1) == 1)
    · left
      rw [u32_bit0] at hz
      apply UInt32.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro k
      rw [UInt32.toNat_and, Nat.testBit_and]
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [h1, nat_testBit_one]
      cases hk : decide (k = 0) <;> simp_all
    · right; exact beq_iff_eq.mp hz
  rcases hand with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

theorem bitStep32_bne0 (P c : UInt32) :
    (if ((c &&& 1) != 0) = true then (c >>> 1) ^^^ P else c >>> 1) = bitStep32 P c := by
  rw [u32_and1_bne0]; rfl

theorem bitStep32_eq_zero (P c : UInt32) :
    (if ((c &&& 1) == 0) = true then c >>> 1 else (c >>> 1) ^^^ P) = bitStep32 P c := by
  unfold bitStep32
  have hand : c &&& 1 = 0 ∨ c &&& 1 = 1 := by
    cases hz : ((c &&& 1) == 1)
    · left
      rw [u32_bit0] at hz
      apply UInt32.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro k
      rw [UInt32.toNat_and, Nat.testBit_and]
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [h1, nat_testBit_one]
      cases hk : decide (k = 0) <;> simp_all
    · right; exact beq_iff_eq.mp hz
  rcases hand with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

theorem bitStep32_one_eq (P c : UInt32) :
    (if (1 == (c &&& 1)) = true then (c >>> 1) ^^^ P else c >>> 1) = bitStep32 P c := by
  unfold bitStep32
  have hbeq : (1 == (c &&& 1)) = ((c &&& 1) == 1) := by
    cases h : ((c &&& 1) == 1)
    · apply Bool.eq_false_iff.mpr; intro hc
      have heq : (1 : UInt32) = c &&& 1 := beq_iff_eq.mp hc
      have : ((c &&& 1) == 1) = true := beq_iff_eq.mpr heq.symm
      rw [h] at this; cases this
    · exact beq_iff_eq.mpr (beq_iff_eq.mp h).symm
  rw [hbeq]

theorem u32_ushr_xor (a b s : UInt32) : (a ^^^ b) >>> s = (a >>> s) ^^^ (b >>> s) := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  simp [UInt32.toNat_xor, UInt32.toNat_shiftRight, Nat.testBit_xor, Nat.testBit_shiftRight]

theorem u32_xor_swap (p q r s : UInt32) : (p ^^^ r) ^^^ (q ^^^ s) = (p ^^^ q) ^^^ (r ^^^ s) := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [UInt32.toNat_xor, Nat.testBit_xor]
  cases p.toNat.testBit k <;> cases q.toNat.testBit k <;> cases r.toNat.testBit k <;> cases s.toNat.testBit k <;> rfl

theorem bitStep32_zero (P : UInt32) : bitStep32 P 0 = 0 := rfl

theorem bitStep32_xor (P a b : UInt32) : bitStep32 P (a ^^^ b) = bitStep32 P a ^^^ bitStep32 P b := by
  unfold bitStep32
  rw [u32_bit0 (a ^^^ b), u32_bit0 a, u32_bit0 b, UInt32.toNat_xor, Nat.testBit_xor, u32_ushr_xor]
  cases a.toNat.testBit 0 <;> cases b.toNat.testBit 0
  · simp
  · simp [UInt32.xor_assoc]
  · have hb : (true ^^ false) = true := rfl
    rw [hb, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide)]
    rw [UInt32.xor_assoc, UInt32.xor_comm (b >>> 1) P, ← UInt32.xor_assoc]
  · have hb : (true ^^ true) = false := rfl
    rw [hb, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl]
    rw [u32_xor_swap (a >>> 1) (b >>> 1) P P, UInt32.xor_self, UInt32.xor_zero]

theorem steps32_zero (P : UInt32) (k : Nat) : steps32 P k 0 = 0 := by
  unfold steps32
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.fold_succ, ih, bitStep32_zero]

theorem steps32_xor (P : UInt32) (k : Nat) (a b : UInt32) :
    steps32 P k (a ^^^ b) = steps32 P k a ^^^ steps32 P k b := by
  unfold steps32
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.fold_succ, Nat.fold_succ, Nat.fold_succ, ih, bitStep32_xor]

theorem steps32_add (P : UInt32) (k1 k2 : Nat) (c : UInt32) :
    steps32 P (k1 + k2) c = steps32 P k2 (steps32 P k1 c) := by
  unfold steps32
  induction k2 with
  | zero => rfl
  | succ k2 ih => rw [← Nat.add_assoc, Nat.fold_succ, Nat.fold_succ, ih]

theorem bitStep32_of_even (P x : UInt32) (he : x.toNat.testBit 0 = false) :
    bitStep32 P x = x >>> 1 := by
  unfold bitStep32
  rw [u32_bit0, he]
  rfl

/-- General `k`-bit shift cancellation (`k ≤ 8`): for `y : UInt32` with `y.toNat * 2 ^ k < 2 ^ 32`,
    `steps32 P k (y <<< k.toUInt32) = y`. -/
theorem steps32_shl_k (P y : UInt32) (k : Nat) (hk : k ≤ 8) (hy : y.toNat * 2 ^ k < 4294967296) :
    steps32 P k (y <<< k.toUInt32) = y := by
  induction k with
  | zero =>
    unfold steps32
    show y <<< (0 : UInt32) = y
    apply UInt32.toNat_inj.mp
    simp
  | succ k ih =>
    have hpow_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hy' : y.toNat * 2 ^ k < 4294967296 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow_le) hy
    have h1 : k + 1 = 1 + k := by omega
    rw [h1, steps32_add P 1 k]
    have hs1 : steps32 P 1 (y <<< (1 + k).toUInt32) = y <<< k.toUInt32 := by
      unfold steps32
      rw [Nat.fold_succ, Nat.fold_zero]
      have hsh1 : ((1 + k).toUInt32).toNat % 32 = 1 + k := by
        show (UInt32.ofNat (1 + k)).toNat % 32 = 1 + k
        simp [Nat.mod_eq_of_lt (by omega : 1 + k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 1 + k < 32)]
      have hsh0 : k.toUInt32.toNat % 32 = k := by
        show (UInt32.ofNat k).toNat % 32 = k
        simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 32)]
      have hy1 : y.toNat * 2 ^ (1 + k) < 4294967296 := by rw [← h1]; exact hy
      have hcur_nat : (y <<< (1 + k).toUInt32).toNat = y.toNat * 2 ^ (1 + k) := by
        rw [UInt32.toNat_shiftLeft, hsh1, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt hy1
      have heven : (y <<< (1 + k).toUInt32).toNat.testBit 0 = false := by
        rw [hcur_nat, Nat.pow_add, Nat.pow_one, ← Nat.mul_assoc, Nat.mul_comm y.toNat 2, Nat.mul_assoc]
        simp [Nat.testBit_zero]
      rw [bitStep32_of_even P _ heven]
      apply UInt32.toNat_inj.mp
      have hm1 : (1 : UInt32).toNat % 32 = 1 := rfl
      rw [UInt32.toNat_shiftRight, hcur_nat, hm1, Nat.shiftRight_eq_div_pow, Nat.pow_one,
        UInt32.toNat_shiftLeft, hsh0, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hy']
      rw [Nat.pow_add, Nat.pow_one, ← Nat.mul_assoc, Nat.mul_comm y.toNat 2, Nat.mul_assoc,
        Nat.mul_comm 2 (y.toNat * 2 ^ k), Nat.mul_div_cancel _ (by omega)]
    rw [hs1]
    exact ih (by omega) hy'

theorem steps32_shl8_general (P y : UInt32) (hy : y.toNat < 16777216) :
    steps32 P 8 (y <<< 8) = y := by
  have h8 : (8 : UInt32) = (8 : Nat).toUInt32 := rfl
  rw [h8]
  exact steps32_shl_k P y 8 (Nat.le_refl 8) (by have : (2 ^ 8 : Nat) = 256 := rfl; omega)

theorem steps32_shl8 (P : UInt32) (b : UInt8) : steps32 P 8 (b.toUInt32 <<< 8) = b.toUInt32 := by
  apply steps32_shl8_general
  rw [UInt8.toNat_toUInt32]
  have hb : b.toNat < 256 := b.toBitVec.isLt
  omega

theorem u32_shl8_shl8 (x : UInt32) : (x <<< 8) <<< 8 = x <<< 16 := by
  apply UInt32.toBitVec_inj.mp
  simp [UInt32.toBitVec_shiftLeft]

theorem u32_shl16_shl8 (x : UInt32) : (x <<< 16) <<< 8 = x <<< 24 := by
  apply UInt32.toBitVec_inj.mp
  simp [UInt32.toBitVec_shiftLeft]

theorem steps32_shl16 (P : UInt32) (b : UInt8) : steps32 P 16 (b.toUInt32 <<< 16) = b.toUInt32 := by
  have h16 : (16 : Nat) = 8 + 8 := rfl
  rw [h16, steps32_add, ← u32_shl8_shl8]
  have hlt : (b.toUInt32 <<< 8).toNat < 16777216 := by
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
    have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
    have hb : b.toNat < 256 := b.toBitVec.isLt
    rw [h8, Nat.shiftLeft_eq]
    omega
  rw [steps32_shl8_general P (b.toUInt32 <<< 8) hlt, steps32_shl8]

theorem steps32_shl24 (P : UInt32) (b : UInt8) : steps32 P 24 (b.toUInt32 <<< 24) = b.toUInt32 := by
  have h24 : (24 : Nat) = 8 + 16 := rfl
  rw [h24, steps32_add, ← u32_shl16_shl8]
  have hlt : (b.toUInt32 <<< 16).toNat < 16777216 := by
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
    have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
    have hb : b.toNat < 256 := b.toBitVec.isLt
    rw [h16, Nat.shiftLeft_eq]
    omega
  rw [steps32_shl8_general P (b.toUInt32 <<< 16) hlt, steps32_shl16]

/-- Decompose any `w : UInt32` into its 4 bytes `w0 ^^^ (w1 <<< 8) ^^^ (w2 <<< 16) ^^^ (w3 <<< 24)`. -/
theorem u32_byte_decomp (w : UInt32) :
    w = (w &&& (0xff : UInt32)) ^^^ (((w >>> 8) &&& (0xff : UInt32)) <<< 8) ^^^
        (((w >>> 16) &&& (0xff : UInt32)) <<< 16) ^^^ ((w >>> 24) <<< 24) := by
  let rhs : UInt32 := (w &&& (0xff : UInt32)) ^^^ (((w >>> 8) &&& (0xff : UInt32)) <<< 8) ^^^
        (((w >>> 16) &&& (0xff : UInt32)) <<< 16) ^^^ ((w >>> 24) <<< 24)
  show w = rhs
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 32
  · dsimp only [rhs]
    have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
    have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
    have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
    have hff : (0xff : UInt32).toNat = 2 ^ 8 - 1 := rfl
    have test_shl : ∀ (m s : Nat), (m <<< s % 2 ^ 32).testBit k = (decide (s ≤ k) && m.testBit (k - s)) := by
      intro m s
      rw [Nat.testBit_mod_two_pow]
      simp [hk, Nat.testBit_shiftLeft]
    simp only [UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
      Nat.testBit_xor, h8, h16, h24, test_shl, hff, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases h1 : k < 8
    · have c1 : decide (8 ≤ k) = false := decide_eq_false (by omega)
      have c2 : decide (16 ≤ k) = false := decide_eq_false (by omega)
      have c3 : decide (24 ≤ k) = false := decide_eq_false (by omega)
      simp [h1, c1, c2, c3]
    · by_cases h2 : k < 16
      · have c1 : decide (8 ≤ k) = true := decide_eq_true (by omega)
        have c1b : decide (k - 8 < 8) = true := decide_eq_true (by omega)
        have c1c : 8 + (k - 8) = k := by omega
        have c2 : decide (16 ≤ k) = false := decide_eq_false (by omega)
        have c3 : decide (24 ≤ k) = false := decide_eq_false (by omega)
        simp [h1, c1, c1b, c1c, c2, c3]
      · by_cases h3 : k < 24
        · have c1 : decide (8 ≤ k) = true := decide_eq_true (by omega)
          have c1b : decide (k - 8 < 8) = false := decide_eq_false (by omega)
          have c2 : decide (16 ≤ k) = true := decide_eq_true (by omega)
          have c2b : decide (k - 16 < 8) = true := decide_eq_true (by omega)
          have c2c : 16 + (k - 16) = k := by omega
          have c3 : decide (24 ≤ k) = false := decide_eq_false (by omega)
          simp [h1, c1, c1b, c2, c2b, c2c, c3]
        · have c1 : decide (8 ≤ k) = true := decide_eq_true (by omega)
          have c1b : decide (k - 8 < 8) = false := decide_eq_false (by omega)
          have c2 : decide (16 ≤ k) = true := decide_eq_true (by omega)
          have c2b : decide (k - 16 < 8) = false := decide_eq_false (by omega)
          have c3 : decide (24 ≤ k) = true := decide_eq_true (by omega)
          have c3c : 24 + (k - 24) = k := by omega
          simp [h1, c1, c1b, c2, c2b, c3, c3c]
  · have hltL : w.toNat < 2 ^ k := Nat.lt_of_lt_of_le w.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hltR : rhs.toNat < 2 ^ k := Nat.lt_of_lt_of_le rhs.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hltL, Nat.testBit_lt_two_pow hltR]

theorem u32_low8_eq_toUInt8 (z : UInt32) : (z &&& 0xff) = z.toUInt8.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8]
  have hff : (0xff : UInt32).toNat = 2 ^ 8 - 1 := rfl
  rw [hff, Nat.and_two_pow_sub_one_eq_mod]

/-- Four consecutive byte steps equal `steps32 P 32` on the packed 32-bit little-endian word XOR `c`! -/
theorem four_bytes_eq_steps32 (P c : UInt32) (b0 b1 b2 b3 : UInt8) :
    byteStep32 P (byteStep32 P (byteStep32 P (byteStep32 P c b0) b1) b2) b3 =
      steps32 P 32 (c ^^^ b0.toUInt32 ^^^ (b1.toUInt32 <<< 8) ^^^ (b2.toUInt32 <<< 16) ^^^ (b3.toUInt32 <<< 24)) := by
  unfold byteStep32
  have n16 : 8 + 8 = 16 := rfl
  have n24 : 16 + 8 = 24 := rfl
  have n24b : 8 + 16 = 24 := rfl
  have n32 : 24 + 8 = 32 := rfl
  have n32b : 8 + 24 = 32 := rfl
  have e1 : steps32 P 8 (steps32 P 8 (c ^^^ b0.toUInt32) ^^^ b1.toUInt32) =
      steps32 P 16 (c ^^^ b0.toUInt32 ^^^ (b1.toUInt32 <<< 8)) := by
    rw [steps32_xor, ← steps32_add P 8 8, n16]
    conv => lhs; rhs; rw [← steps32_shl8 P b1]
    rw [← steps32_add P 8 8, n16, ← steps32_xor]
  rw [e1]
  have e2 : steps32 P 8 (steps32 P 16 (c ^^^ b0.toUInt32 ^^^ (b1.toUInt32 <<< 8)) ^^^ b2.toUInt32) =
      steps32 P 24 (c ^^^ b0.toUInt32 ^^^ (b1.toUInt32 <<< 8) ^^^ (b2.toUInt32 <<< 16)) := by
    rw [steps32_xor, ← steps32_add P 16 8, n24]
    conv => lhs; rhs; rw [← steps32_shl16 P b2]
    rw [← steps32_add P 16 8, n24, ← steps32_xor]
  rw [e2]
  rw [steps32_xor, ← steps32_add P 24 8, n32]
  conv => lhs; rhs; rw [← steps32_shl24 P b3]
  rw [← steps32_add P 24 8, n32, ← steps32_xor]

/-- Eight consecutive byte steps equal `steps32 P 64 wLo ^^^ steps32 P 32 wHi`! -/
theorem eight_bytes_eq_steps32 (P c : UInt32) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let wLo := c ^^^ b0.toUInt32 ^^^ (b1.toUInt32 <<< 8) ^^^ (b2.toUInt32 <<< 16) ^^^ (b3.toUInt32 <<< 24)
    let wHi := b4.toUInt32 ^^^ (b5.toUInt32 <<< 8) ^^^ (b6.toUInt32 <<< 16) ^^^ (b7.toUInt32 <<< 24)
    byteStep32 P (byteStep32 P (byteStep32 P (byteStep32 P
      (byteStep32 P (byteStep32 P (byteStep32 P (byteStep32 P c b0) b1) b2) b3) b4) b5) b6) b7 =
      steps32 P 64 wLo ^^^ steps32 P 32 wHi := by
  dsimp only
  rw [four_bytes_eq_steps32 P c b0 b1 b2 b3, four_bytes_eq_steps32]
  have hassoc : ∀ (u x y z v : UInt32), u ^^^ x ^^^ y ^^^ z ^^^ v = u ^^^ (x ^^^ y ^^^ z ^^^ v) := by
    intro u x y z v; simp [UInt32.xor_assoc]
  have n64 : 32 + 32 = 64 := rfl
  rw [hassoc, steps32_xor, ← steps32_add P 32 32, n64]

/-! ## Flat `8 × 256` (`2048`-entry) Slicing-by-8 lookup table and `O(n / 8)` fast runtime -/

def tableInit32 (P : UInt32) : Array UInt32 :=
  (256 : Nat).fold (fun v _ a => a.push (steps32 P 8 v.toUInt32)) (Array.emptyWithCapacity 2048)

def tableStage32 (P : UInt32) (s : Nat) (a : Array UInt32) : Array UInt32 :=
  (256 : Nat).fold (fun v _ b =>
    let prev := if h : 256 * s + v < b.size then b[256 * s + v]'h else 0
    b.push (steps32 P 8 prev)) a

/-- Build flat `2048`-entry Slicing-by-8 table where `T[256 * s + v] = steps32 P (8 * (s + 1)) v.toUInt32` (`0 ≤ s < 8`, `0 ≤ v < 256`). -/
def buildTable32 (P : UInt32) : Array UInt32 :=
  (7 : Nat).fold (fun s _ a => tableStage32 P s a) (tableInit32 P)

theorem fold_push_size32 {α : Type} (m : Nat) (f : (i : Nat) → i < m → Array α → α) (init : Array α) :
    (m.fold (fun i hi a => a.push (f i hi a)) init).size = init.size + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.fold_succ, Array.size_push]
    have ih' := ih (fun i hi a => f i (Nat.lt_succ_of_lt hi) a)
    rw [ih']; omega

theorem tableStage32_size (P : UInt32) (s : Nat) (a : Array UInt32) :
    (tableStage32 P s a).size = a.size + 256 := by
  unfold tableStage32
  exact fold_push_size32 256 _ a

theorem buildTable32_size (P : UInt32) : (buildTable32 P).size = 2048 := by
  unfold buildTable32
  have ht0 : (tableInit32 P).size = 256 := by
    unfold tableInit32; rw [fold_push_size32]; simp
  have hgen : ∀ (k : Nat),
      (k.fold (fun s _ a => tableStage32 P s a) (tableInit32 P)).size = 256 + 256 * k := by
    intro k; induction k with
    | zero => exact ht0
    | succ k ih =>
      rw [Nat.fold_succ, tableStage32_size, ih]; omega
  rw [hgen 7]

theorem fold_push_preserve {α : Type} (m : Nat) (f : (i : Nat) → i < m → Array α → α) (init : Array α)
    (idx : Nat) (hidx : idx < init.size) :
    (m.fold (fun i hi a => a.push (f i hi a)) init)[idx]? = init[idx]? := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.fold_succ]
    let prev := m.fold (fun i hi a => a.push (f i (Nat.lt_succ_of_lt hi) a)) init
    have hlt : idx < prev.size := by
      change idx < (m.fold _ init).size
      rw [fold_push_size32]; omega
    rw [Array.getElem?_push, ite_eq_right (by omega : ¬ idx = prev.size)]
    exact ih (fun i hi a => f i (Nat.lt_succ_of_lt hi) a)

theorem fold_push_new {α : Type} (m : Nat) (f : (i : Nat) → i < m → Array α → α) (init : Array α)
    (j : Nat) (hj : j < m) :
    (m.fold (fun i hi a => a.push (f i hi a)) init)[init.size + j]? =
      some (f j hj (j.fold (fun i hi a => a.push (f i (Nat.lt_trans hi hj) a)) init)) := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ m ih =>
    rw [Nat.fold_succ]
    let prev := m.fold (fun i hi a => a.push (f i (Nat.lt_succ_of_lt hi) a)) init
    have hpsz : prev.size = init.size + m := fold_push_size32 m _ init
    by_cases hlt : j < m
    · rw [Array.getElem?_push, ite_eq_right (by omega : ¬ init.size + j = prev.size)]
      exact ih (fun i hi a => f i (Nat.lt_succ_of_lt hi) a) hlt
    · have heq : j = m := by omega
      subst heq
      rw [Array.getElem?_push, ite_eq_left hpsz.symm]

theorem tableStage32_preserve (P : UInt32) (s : Nat) (a : Array UInt32) (idx : Nat) (hidx : idx < a.size) :
    (tableStage32 P s a)[idx]? = a[idx]? := by
  unfold tableStage32
  exact fold_push_preserve 256 _ a idx hidx

theorem tableStage32_new (P : UInt32) (s : Nat) (a : Array UInt32) (u : Nat) (hu : u < 256)
    (hprev : 256 * s + u < a.size) ( val : UInt32 ) (hval : a[256 * s + u]? = some val) :
    (tableStage32 P s a)[a.size + u]? = some (steps32 P 8 val) := by
  unfold tableStage32
  rw [fold_push_new 256 _ a u hu]
  let mid := u.fold (fun i _ b =>
    let prev := if h : 256 * s + i < b.size then b[256 * s + i]'h else 0
    b.push (steps32 P 8 prev)) a
  have hmid_sz : mid.size = a.size + u := fold_push_size32 u _ a
  have hltM : 256 * s + u < mid.size := by omega
  have hmid_get : mid[256 * s + u]? = some val := by
    dsimp [mid]
    rw [fold_push_preserve u _ a _ hprev]
    exact hval
  rw [Array.getElem?_eq_getElem hltM] at hmid_get
  have hv : mid[256 * s + u]'hltM = val := Option.some.inj hmid_get
  change some (steps32 P 8 (if h : 256 * s + u < mid.size then mid[256 * s + u]'h else 0)) = some (steps32 P 8 val)
  rw [dite_eq_left hltM, hv]

theorem buildTable32_spec (P : UInt32) (s v : Nat) (hs : s < 8) (hv : v < 256) :
    (buildTable32 P)[256 * s + v]'(by rw [buildTable32_size]; omega) =
      steps32 P (8 * (s + 1)) v.toUInt32 := by
  have ht0_sz : (tableInit32 P).size = 256 := by unfold tableInit32; rw [fold_push_size32]; simp
  have ht0_get : ∀ (u : Nat), u < 256 → (tableInit32 P)[u]? = some (steps32 P 8 u.toUInt32) := by
    intro u hu
    unfold tableInit32
    have h := fold_push_new 256 (fun i _ _ => steps32 P 8 i.toUInt32) (Array.emptyWithCapacity 2048) u hu
    have h0 : (Array.emptyWithCapacity 2048 : Array UInt32).size + u = u := Nat.zero_add u
    rw [h0] at h
    exact h
  have hstages : ∀ (k : Nat) (hk : k ≤ 7),
      (k.fold (fun r _ a => tableStage32 P r a) (tableInit32 P)).size = 256 * (k + 1) ∧
      ∀ (r u : Nat), r ≤ k → u < 256 →
        (k.fold (fun r _ a => tableStage32 P r a) (tableInit32 P))[256 * r + u]? =
          some (steps32 P (8 * (r + 1)) u.toUInt32) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨ht0_sz, ?_⟩
      intro r u hr hu
      have hr0 : r = 0 := by omega
      subst hr0
      have hz : 256 * 0 + u = u := by omega
      have h8 : 8 * (0 + 1) = 8 := rfl
      rw [hz, h8]
      exact ht0_get u hu
    | succ k ih =>
      have ⟨hszK, hgetK⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨by rw [Nat.fold_succ, tableStage32_size, hszK]; omega, ?_⟩
      intro r u hr hu
      rw [Nat.fold_succ]
      by_cases hrk : r ≤ k
      · have hlt : 256 * r + u < (k.fold (fun r _ a => tableStage32 P r a) (tableInit32 P)).size := by
          rw [hszK]; omega
        rw [tableStage32_preserve P k _ _ hlt]
        exact hgetK r u hrk hu
      · have hreq : r = k + 1 := by omega
        subst hreq
        have hidx : 256 * (k + 1) + u = (k.fold (fun r _ a => tableStage32 P r a) (tableInit32 P)).size + u := by
          rw [hszK]
        have hprev : 256 * k + u < (k.fold (fun r _ a => tableStage32 P r a) (tableInit32 P)).size := by
          rw [hszK]; omega
        rw [hidx, tableStage32_new P k _ u hu hprev _ (hgetK k u (Nat.le_refl k) hu),
          ← steps32_add P (8 * (k + 1)) 8]
        have hmul : 8 * (k + 1) + 8 = 8 * (k + 1 + 1) := by omega
        rw [hmul]
  have hq : (buildTable32 P)[256 * s + v]? = some (steps32 P (8 * (s + 1)) v.toUInt32) :=
    (hstages 7 (Nat.le_refl 7)).2 s v (by omega) hv
  have hltB : 256 * s + v < (buildTable32 P).size := by rw [buildTable32_size]; omega
  rw [Array.getElem?_eq_getElem hltB] at hq
  exact Option.some.inj hq

theorem mask8_toNat_lt (w : UInt32) : (w &&& 0xff).toNat < 256 := by
  rw [UInt32.toNat_and]
  have hff : (0xff : UInt32).toNat = 2 ^ 8 - 1 := rfl
  rw [hff, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by omega)

theorem shr24_toNat_lt (w : UInt32) : (w >>> 24).toNat < 256 := by
  rw [UInt32.toNat_shiftRight]
  have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
  rw [h24, Nat.shiftRight_eq_div_pow]
  have hw : w.toNat < 2 ^ 32 := w.toBitVec.isLt
  omega

/-- Look up `steps32 P 32 w` via 4 parallel table reads (`s = 3, 2, 1, 0`)! -/
def sliceWord32Hi (tbl : Array UInt32) (ht : tbl.size = 2048) (w : UInt32) : UInt32 :=
  let i0 := (w &&& 0xff).toNat
  let i1 := ((w >>> 8) &&& 0xff).toNat
  let i2 := ((w >>> 16) &&& 0xff).toNat
  let i3 := (w >>> 24).toNat
  have h0 : 768 + i0 < tbl.size := by rw [ht]; have := mask8_toNat_lt w; omega
  have h1 : 512 + i1 < tbl.size := by rw [ht]; have := mask8_toNat_lt (w >>> 8); omega
  have h2 : 256 + i2 < tbl.size := by rw [ht]; have := mask8_toNat_lt (w >>> 16); omega
  have h3 : i3 < tbl.size := by rw [ht]; have := shr24_toNat_lt w; omega
  (tbl[768 + i0]'h0) ^^^ (tbl[512 + i1]'h1) ^^^ (tbl[256 + i2]'h2) ^^^ (tbl[i3]'h3)

/-- Look up `steps32 P 64 w` via 4 parallel table reads (`s = 7, 6, 5, 4`)! -/
def sliceWord32Lo (tbl : Array UInt32) (ht : tbl.size = 2048) (w : UInt32) : UInt32 :=
  let i0 := (w &&& 0xff).toNat
  let i1 := ((w >>> 8) &&& 0xff).toNat
  let i2 := ((w >>> 16) &&& 0xff).toNat
  let i3 := (w >>> 24).toNat
  have h0 : 1792 + i0 < tbl.size := by rw [ht]; have := mask8_toNat_lt w; omega
  have h1 : 1536 + i1 < tbl.size := by rw [ht]; have := mask8_toNat_lt (w >>> 8); omega
  have h2 : 1280 + i2 < tbl.size := by rw [ht]; have := mask8_toNat_lt (w >>> 16); omega
  have h3 : 1024 + i3 < tbl.size := by rw [ht]; have := shr24_toNat_lt w; omega
  (tbl[1792 + i0]'h0) ^^^ (tbl[1536 + i1]'h1) ^^^ (tbl[1280 + i2]'h2) ^^^ (tbl[1024 + i3]'h3)

theorem toNat_toUInt32_of_lt256 {u : UInt32} (_hu : u.toNat < 256) : u.toNat.toUInt32 = u := by
  apply UInt32.toNat_inj.mp
  show (UInt32.ofNat u.toNat).toNat = u.toNat
  simp

theorem shr24_eq_toUInt8_toUInt32 (w : UInt32) : (w >>> 24) = (w >>> 24).toUInt8.toUInt32 := by
  rw [← u32_low8_eq_toUInt8 (w >>> 24)]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  have hff : (0xff : UInt32).toNat = 2 ^ 8 - 1 := rfl
  rw [hff, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (shr24_toNat_lt w)]

/-- Abstracted table specification to prevent kernel `whnf` from unfolding `buildTable32 P` inside `sliceWord32*`. -/
theorem sliceWord32Hi_spec_of_table (P : UInt32) (tbl : Array UInt32) (ht : tbl.size = 2048)
    (hspec : ∀ s v (hs : s < 8) (hv : v < 256), tbl[256 * s + v]'(by omega) = steps32 P (8 * (s + 1)) v.toUInt32)
    (w : UInt32) :
    sliceWord32Hi tbl ht w = steps32 P 32 w := by
  unfold sliceWord32Hi
  dsimp only
  have s0 := hspec 3 (w &&& 0xff).toNat (by omega) (mask8_toNat_lt w)
  have s1 := hspec 2 ((w >>> 8) &&& 0xff).toNat (by omega) (mask8_toNat_lt (w >>> 8))
  have s2 := hspec 1 ((w >>> 16) &&& 0xff).toNat (by omega) (mask8_toNat_lt (w >>> 16))
  have s3 := hspec 0 (w >>> 24).toNat (by omega) (shr24_toNat_lt w)
  have m0 : 256 * 3 = 768 := rfl; have d0 : 8 * (3 + 1) = 32 := rfl
  have m1 : 256 * 2 = 512 := rfl; have d1 : 8 * (2 + 1) = 24 := rfl
  have m2 : 256 * 1 = 256 := rfl; have d2 : 8 * (1 + 1) = 16 := rfl
  have m3 : 256 * 0 + (w >>> 24).toNat = (w >>> 24).toNat := Nat.zero_add _
  have d3 : 8 * (0 + 1) = 8 := rfl
  simp only [m0, d0, toNat_toUInt32_of_lt256 (mask8_toNat_lt w)] at s0
  simp only [m1, d1, toNat_toUInt32_of_lt256 (mask8_toNat_lt (w >>> 8))] at s1
  simp only [m2, d2, toNat_toUInt32_of_lt256 (mask8_toNat_lt (w >>> 16))] at s2
  simp only [m3, d3, toNat_toUInt32_of_lt256 (shr24_toNat_lt w)] at s3
  rw [s0, s1, s2, s3]
  have b1 : steps32 P 24 ((w >>> 8) &&& 0xff) = steps32 P 32 (((w >>> 8) &&& 0xff) <<< 8) := by
    rw [u32_low8_eq_toUInt8 (w >>> 8)]
    conv => lhs; arg 3; rw [← steps32_shl8 P (w >>> 8).toUInt8]
    have a1 : 8 + 24 = 32 := rfl
    rw [← steps32_add P 8 24, a1]
  have b2 : steps32 P 16 ((w >>> 16) &&& 0xff) = steps32 P 32 (((w >>> 16) &&& 0xff) <<< 16) := by
    rw [u32_low8_eq_toUInt8 (w >>> 16)]
    conv => lhs; arg 3; rw [← steps32_shl16 P (w >>> 16).toUInt8]
    have a2 : 16 + 16 = 32 := rfl
    rw [← steps32_add P 16 16, a2]
  have b3 : steps32 P 8 (w >>> 24) = steps32 P 32 ((w >>> 24) <<< 24) := by
    rw [shr24_eq_toUInt8_toUInt32 w]
    conv => lhs; arg 3; rw [← steps32_shl24 P (w >>> 24).toUInt8]
    have a3 : 24 + 8 = 32 := rfl
    rw [← steps32_add P 24 8, a3, ← shr24_eq_toUInt8_toUInt32 w]
  rw [b1, b2, b3, ← steps32_xor, ← steps32_xor, ← steps32_xor]
  exact congrArg (steps32 P 32) (u32_byte_decomp w).symm

theorem sliceWord32Lo_spec_of_table (P : UInt32) (tbl : Array UInt32) (ht : tbl.size = 2048)
    (hspec : ∀ s v (hs : s < 8) (hv : v < 256), tbl[256 * s + v]'(by omega) = steps32 P (8 * (s + 1)) v.toUInt32)
    (w : UInt32) :
    sliceWord32Lo tbl ht w = steps32 P 64 w := by
  unfold sliceWord32Lo
  dsimp only
  have s0 := hspec 7 (w &&& 0xff).toNat (by omega) (mask8_toNat_lt w)
  have s1 := hspec 6 ((w >>> 8) &&& 0xff).toNat (by omega) (mask8_toNat_lt (w >>> 8))
  have s2 := hspec 5 ((w >>> 16) &&& 0xff).toNat (by omega) (mask8_toNat_lt (w >>> 16))
  have s3 := hspec 4 (w >>> 24).toNat (by omega) (shr24_toNat_lt w)
  have m0 : 256 * 7 = 1792 := rfl; have d0 : 8 * (7 + 1) = 64 := rfl
  have m1 : 256 * 6 = 1536 := rfl; have d1 : 8 * (6 + 1) = 56 := rfl
  have m2 : 256 * 5 = 1280 := rfl; have d2 : 8 * (5 + 1) = 48 := rfl
  have m3 : 256 * 4 = 1024 := rfl; have d3 : 8 * (4 + 1) = 40 := rfl
  simp only [m0, d0, toNat_toUInt32_of_lt256 (mask8_toNat_lt w)] at s0
  simp only [m1, d1, toNat_toUInt32_of_lt256 (mask8_toNat_lt (w >>> 8))] at s1
  simp only [m2, d2, toNat_toUInt32_of_lt256 (mask8_toNat_lt (w >>> 16))] at s2
  simp only [m3, d3, toNat_toUInt32_of_lt256 (shr24_toNat_lt w)] at s3
  rw [s0, s1, s2, s3]
  have b1 : steps32 P 56 ((w >>> 8) &&& 0xff) = steps32 P 64 (((w >>> 8) &&& 0xff) <<< 8) := by
    rw [u32_low8_eq_toUInt8 (w >>> 8)]
    conv => lhs; arg 3; rw [← steps32_shl8 P (w >>> 8).toUInt8]
    have a1 : 8 + 56 = 64 := rfl
    rw [← steps32_add P 8 56, a1]
  have b2 : steps32 P 48 ((w >>> 16) &&& 0xff) = steps32 P 64 (((w >>> 16) &&& 0xff) <<< 16) := by
    rw [u32_low8_eq_toUInt8 (w >>> 16)]
    conv => lhs; arg 3; rw [← steps32_shl16 P (w >>> 16).toUInt8]
    have a2 : 16 + 48 = 64 := rfl
    rw [← steps32_add P 16 48, a2]
  have b3 : steps32 P 40 (w >>> 24) = steps32 P 64 ((w >>> 24) <<< 24) := by
    rw [shr24_eq_toUInt8_toUInt32 w]
    conv => lhs; arg 3; rw [← steps32_shl24 P (w >>> 24).toUInt8]
    have a3 : 24 + 40 = 64 := rfl
    rw [← steps32_add P 24 40, a3, ← shr24_eq_toUInt8_toUInt32 w]
  rw [b1, b2, b3, ← steps32_xor, ← steps32_xor, ← steps32_xor]
  exact congrArg (steps32 P 64) (u32_byte_decomp w).symm

theorem sliceWord32Hi_spec (P w : UInt32) :
    sliceWord32Hi (buildTable32 P) (buildTable32_size P) w = steps32 P 32 w :=
  sliceWord32Hi_spec_of_table P (buildTable32 P) (buildTable32_size P) (buildTable32_spec P) w

theorem sliceWord32Lo_spec (P w : UInt32) :
    sliceWord32Lo (buildTable32 P) (buildTable32_size P) w = steps32 P 64 w :=
  sliceWord32Lo_spec_of_table P (buildTable32 P) (buildTable32_size P) (buildTable32_spec P) w

/-- Naive bytewise GF(2) fold over `n` bytes `elem : (i : Nat) → i < n → UInt8`. -/
def slowFold32 (P : UInt32) (n : Nat) (elem : (i : Nat) → i < n → UInt8) (c0 : UInt32) : UInt32 :=
  n.fold (fun i hi c => byteStep32 P c (elem i hi)) c0

def fastChunkStep32 (tbl : Array UInt32) (htsz : tbl.size = 2048)
    (n : Nat) (elem : (i : Nat) → i < n → UInt8) (q : Nat) (hq : q < n / 8) (c : UInt32) : UInt32 :=
  let base := 8 * q
  have h7 : base + 7 < n := by have := hq; have := Nat.div_mul_le_self n 8; omega
  let b0 := elem base (Nat.lt_trans (by omega) h7)
  let b1 := elem (base + 1) (Nat.lt_trans (by omega) h7)
  let b2 := elem (base + 2) (Nat.lt_trans (by omega) h7)
  let b3 := elem (base + 3) (Nat.lt_trans (by omega) h7)
  let b4 := elem (base + 4) (Nat.lt_trans (by omega) h7)
  let b5 := elem (base + 5) (Nat.lt_trans (by omega) h7)
  let b6 := elem (base + 6) (Nat.lt_trans (by omega) h7)
  let b7 := elem (base + 7) h7
  let wLo := c ^^^ b0.toUInt32 ^^^ (b1.toUInt32 <<< 8) ^^^ (b2.toUInt32 <<< 16) ^^^ (b3.toUInt32 <<< 24)
  let wHi := b4.toUInt32 ^^^ (b5.toUInt32 <<< 8) ^^^ (b6.toUInt32 <<< 16) ^^^ (b7.toUInt32 <<< 24)
  sliceWord32Lo tbl htsz wLo ^^^ sliceWord32Hi tbl htsz wHi

def fastRemStep32 (P : UInt32) (n chunks : Nat) (elem : (i : Nat) → i < n → UInt8)
    (r : Nat) (hr : r < n - 8 * chunks) (c : UInt32) : UInt32 :=
  byteStep32 P c (elem (8 * chunks + r) (by have := hr; omega))

/-- Slicing-by-8 `O(n / 8)` GF(2) fold when `n ≥ 4096` (where `8 * n ≥ 32,768 > 16,384` dynamic-polynomial 2048-entry table setup bit steps),
    falling back to bytewise `slowFold32` when `n < 4096`. -/
def fastFold32 (P : UInt32) (n : Nat) (elem : (i : Nat) → i < n → UInt8) (c0 : UInt32) : UInt32 :=
  if n < 4096 then
    slowFold32 P n elem c0
  else
    let tbl := buildTable32 P
    let chunks := n / 8
    let cChunk := chunks.fold (fastChunkStep32 tbl (buildTable32_size P) n elem) c0
    (n - 8 * chunks).fold (fastRemStep32 P n chunks elem) cChunk

/-- Prefix fold over `m` bytes (`m ≤ n`), decoupling dependent bounds from `m` so rewrites on `m` never fail dependent motive checks. -/
def prefixFold32 (P : UInt32) (n : Nat) (elem : (i : Nat) → i < n → UInt8) (m : Nat) (hm : m ≤ n) (c0 : UInt32) : UInt32 :=
  m.fold (fun i hi c => byteStep32 P c (elem i (Nat.lt_of_lt_of_le hi hm))) c0

theorem prefixFold32_zero (P : UInt32) (n : Nat) (elem : (i : Nat) → i < n → UInt8) (hm : 0 ≤ n) (c0 : UInt32) :
    prefixFold32 P n elem 0 hm c0 = c0 := rfl

theorem prefixFold32_succ (P : UInt32) (n : Nat) (elem : (i : Nat) → i < n → UInt8)
    (m : Nat) (hm : m + 1 ≤ n) (c0 : UInt32) :
    prefixFold32 P n elem (m + 1) hm c0 =
      byteStep32 P (prefixFold32 P n elem m (Nat.le_of_succ_le hm) c0) (elem m (Nat.lt_of_succ_le hm)) := by
  unfold prefixFold32
  rw [Nat.fold_succ]

theorem prefixFold32_eq_of_eq (P : UInt32) (n : Nat) (elem : (i : Nat) → i < n → UInt8)
    {m1 m2 : Nat} (heq : m1 = m2) (h1 : m1 ≤ n) (h2 : m2 ≤ n) (c0 : UInt32) :
    prefixFold32 P n elem m1 h1 c0 = prefixFold32 P n elem m2 h2 c0 := by
  subst heq; rfl

theorem prefixFold32_full (P : UInt32) (n : Nat) (elem : (i : Nat) → i < n → UInt8) (c0 : UInt32) :
    prefixFold32 P n elem n (Nat.le_refl n) c0 = slowFold32 P n elem c0 := rfl

theorem fastFold32_of_table (P : UInt32) (tbl : Array UInt32) (htsz : tbl.size = 2048)
    (hspec : ∀ s v (hs : s < 8) (hv : v < 256), tbl[256 * s + v]'(by omega) = steps32 P (8 * (s + 1)) v.toUInt32)
    (n : Nat) (elem : (i : Nat) → i < n → UInt8) (c0 : UInt32) :
    let chunks := n / 8
    let cChunk := chunks.fold (fastChunkStep32 tbl htsz n elem) c0
    (n - 8 * chunks).fold (fastRemStep32 P n chunks elem) cChunk = slowFold32 P n elem c0 := by
  dsimp only
  let chunks := n / 8
  have hchunks_le : 8 * chunks ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n 8
  have hchunk_inv : ∀ (q : Nat) (hq : q ≤ chunks),
      q.fold (fun k hk c =>
        fastChunkStep32 tbl htsz n elem k (Nat.lt_of_lt_of_le hk hq) c) c0 =
      prefixFold32 P n elem (8 * q) (by omega) c0 := by
    intro q hq
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.fold_succ, ih (Nat.le_of_succ_le hq)]
      unfold fastChunkStep32
      dsimp only
      rw [sliceWord32Lo_spec_of_table P tbl htsz hspec,
          sliceWord32Hi_spec_of_table P tbl htsz hspec,
          ← eight_bytes_eq_steps32]
      have h8 : 8 * (q + 1) = (((((((8 * q + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by omega
      rw [prefixFold32_eq_of_eq P n elem h8 (by omega) (by omega)]
      rw [prefixFold32_succ, prefixFold32_succ, prefixFold32_succ, prefixFold32_succ,
          prefixFold32_succ, prefixFold32_succ, prefixFold32_succ, prefixFold32_succ]
  let cChunk := prefixFold32 P n elem (8 * chunks) hchunks_le c0
  have hrem_inv : ∀ (r : Nat) (hr : r ≤ n - 8 * chunks),
      r.fold (fun j hj c =>
        fastRemStep32 P n chunks elem j (Nat.lt_of_lt_of_le hj hr) c) cChunk =
      prefixFold32 P n elem (8 * chunks + r) (by omega) c0 := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Nat.fold_succ, ih (Nat.le_of_succ_le hr)]
      unfold fastRemStep32
      have hadd : 8 * chunks + (r + 1) = (8 * chunks + r) + 1 := by omega
      rw [prefixFold32_eq_of_eq P n elem hadd (by omega) (by omega), prefixFold32_succ]
  have h1 : chunks.fold (fastChunkStep32 tbl htsz n elem) c0 = cChunk :=
    hchunk_inv chunks (Nat.le_refl chunks)
  rw [h1, hrem_inv (n - 8 * chunks) (Nat.le_refl _)]
  have hn : 8 * chunks + (n - 8 * chunks) = n := Nat.add_sub_of_le hchunks_le
  rw [prefixFold32_eq_of_eq P n elem hn (by omega) (Nat.le_refl n), prefixFold32_full]

/-- Universal equivalence theorem: `slowFold32 P n elem c0 = fastFold32 P n elem c0` for EVERY `P`, `n`, `elem`, `c0`! -/
theorem slowFold32_eq_fastFold32 (P : UInt32) (n : Nat) (elem : (i : Nat) → i < n → UInt8) (c0 : UInt32) :
    slowFold32 P n elem c0 = fastFold32 P n elem c0 := by
  unfold fastFold32
  by_cases hlt4096 : n < 4096
  · rw [ite_eq_left hlt4096]
  · rw [ite_eq_right hlt4096]
    exact (fastFold32_of_table P (buildTable32 P) (buildTable32_size P) (buildTable32_spec P) n elem c0).symm

/-- Master parameterized 32-bit bridge theorem for `Driver.LinearBitFold`. -/
theorem fold_to_fastFold32 (P : UInt32) (n : Nat) (elem : (i : Nat) → i < n → UInt8)
    (c0 : UInt32) (step : (i : Nat) → i < n → UInt32 → UInt32)
    (hstep : ∀ i (hi : i < n) c, step i hi c = byteStep32 P c (elem i hi)) :
    n.fold step c0 = fastFold32 P n elem c0 := by
  have h1 : n.fold step c0 = slowFold32 P n elem c0 := by
    unfold slowFold32; congr 1; funext i hi c; exact hstep i hi c
  rw [h1, slowFold32_eq_fastFold32]

theorem list_foldl_eq_fold {α β : Type} (f : β → α → β) (b0 : β) (l : List α) :
    l.foldl f b0 = l.length.fold (fun i hi acc => f acc (l[i]'hi)) b0 := by
  induction l generalizing b0 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (f b0 x)]
    have hshift : ∀ (m : Nat) (hm : m ≤ xs.length),
        m.fold (fun i hi acc => f acc (xs[i]'(Nat.lt_of_lt_of_le hi hm))) (f b0 x) =
          (m + 1).fold (fun i hi acc => f acc ((x :: xs)[i]'(Nat.lt_of_lt_of_le hi (Nat.succ_le_succ hm)))) b0 := by
      intro m hm; induction m with
      | zero => simp [Nat.fold_succ]
      | succ m ihm =>
        rw [Nat.fold_succ, ihm (Nat.le_of_succ_le hm), Nat.fold_succ (m + 1)]
        rfl
    exact hshift xs.length (Nat.le_refl _)

theorem array_foldl_eq_fold {α β : Type} (f : β → α → β) (b0 : β) (a : Array α) :
    a.foldl f b0 = a.size.fold (fun i hi acc => f acc (a[i]'hi)) b0 := by
  rw [← Array.foldl_toList, list_foldl_eq_fold]
  rfl

theorem list_toArray_foldl_eq_fold {β : Type} (f : β → UInt8 → β) (b0 : β) (l : List UInt8) :
    l.foldl f b0 = (l.foldl ByteArray.push ByteArray.empty).size.fold
      (fun i hi acc => f acc ((l.foldl ByteArray.push ByteArray.empty)[i]'hi)) b0 := by
  have hdata : ∀ (xs : List UInt8) (ba : ByteArray), (xs.foldl ByteArray.push ba).data.toList = ba.data.toList ++ xs := by
    intro xs; induction xs with
    | nil => intro ba; simp
    | cons x xs ih =>
      intro ba
      rw [List.foldl_cons, ih (ba.push x)]
      have hp : (ba.push x).data = ba.data.push x := rfl
      rw [hp, Array.toList_push, List.append_assoc, List.singleton_append]
  have heq : (l.foldl ByteArray.push ByteArray.empty).data = l.toArray := by
    apply Array.ext'
    have h0 := hdata l ByteArray.empty
    have he : ByteArray.empty.data.toList = ([] : List UInt8) := rfl
    rw [he, List.nil_append] at h0
    rw [h0, List.toList_toArray]
  rw [← List.foldl_toArray' f b0 l rfl, ← heq, array_foldl_eq_fold]
  rfl

theorem byteArray_foldl_eq_fold {β : Type} (f : β → UInt8 → β) (b0 : β) (ba : ByteArray) :
    ba.foldl f b0 = ba.size.fold (fun i hi acc => f acc (ba[i]'hi)) b0 := by
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [Nat.le_refl, ↓reduceDIte, Nat.sub_zero]
  have hloop : ∀ (rem : Nat) (k : Nat) (hk : k + rem = ba.size) (acc : β),
      (ByteArray.foldlM.loop (m := Id) (fun x1 x2 => pure (f x1 x2)) ba ba.size (Nat.le_refl _) rem k acc).run =
        rem.fold (fun r hr cur => f cur (ba[k + r]'(by omega))) acc := by
    intro rem; induction rem with
    | zero =>
      intro k hk acc
      rw [ByteArray.foldlM.loop.eq_1]
      have hge : ¬ k < ba.size := by omega
      simp [hge]
    | succ rem ih =>
      intro k hk acc
      rw [ByteArray.foldlM.loop.eq_1]
      have hlt : k < ba.size := by omega
      simp only [hlt, ↓reduceDIte]
      change (ByteArray.foldlM.loop (m := Id) (fun x1 x2 => pure (f x1 x2)) ba ba.size (Nat.le_refl _) rem (k + 1) (f acc (ba[k]'hlt))).run = _
      rw [ih (k + 1) (by omega) (f acc (ba[k]'hlt))]
      have hshift : ∀ (m : Nat) (hm : k + 1 + m ≤ ba.size),
          m.fold (fun r hr cur => f cur (ba[k + 1 + r]'(by omega))) (f acc (ba[k]'hlt)) =
            (m + 1).fold (fun r hr cur => f cur (ba[k + r]'(by omega))) acc := by
        intro m hm; induction m with
        | zero => simp [Nat.fold_succ]
        | succ m ihm =>
          rw [Nat.fold_succ, ihm (by omega), Nat.fold_succ (m + 1)]
          congr 2; omega
      exact hshift rem (by omega)
  simpa using hloop ba.size 0 (Nat.zero_add _) b0

end LeanNative.Driver.Gf2FoldLaws
