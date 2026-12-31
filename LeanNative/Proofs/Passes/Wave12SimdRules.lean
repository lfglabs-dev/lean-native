import LeanNative.Transform.SimdLoopSpecialize
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.AiPccJoinProofs
import LeanNative.Proofs.Passes.Wave3SimdSwarRules

/-!
# Wave 12: Certified SWAR Popcount / Trailing-Zeros & 4-Bit `𝔽₂`-Basis Shift-XOR Loop Rules
(`LeanNative.Proofs.Passes.Wave12SimdRules`)
-/

namespace LeanNative.Proofs.Passes.Wave12SimdRules

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Certs.F2Simd
open LeanNative.Transform.SimdLoopSpecialize
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)
open LeanNative.Proofs.Passes.Wave3SimdSwarRules (getLane_and testBit_getLane)
open LeanNative.Proofs.Passes.F2Simd (getLane_lt)

private theorem clamp64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := BitVec.and_allOnes

/-! ## 1. Fast Horner Radix-256 Algebra & Pure-Kernel `popcountSwar64` / `ctzSwar64` Identities -/

/-- Exact 8-bit popcount on a byte `b ∈ [0, 256)`. -/
def popcnt8 (b : Nat) : Nat :=
  (b % 2) + ((b / 2) % 2) + ((b / 4) % 2) + ((b / 8) % 2) +
  ((b / 16) % 2) + ((b / 32) % 2) + ((b / 64) % 2) + ((b / 128) % 2)

/-- Sum of `popcnt8` across all 8 bytes of a 64-bit unsigned integer `n`. -/
def popSum64 (n : Nat) : Nat :=
  popcnt8 (getLane 8 n 0) + popcnt8 (getLane 8 n 1) +
  popcnt8 (getLane 8 n 2) + popcnt8 (getLane 8 n 3) +
  popcnt8 (getLane 8 n 4) + popcnt8 (getLane 8 n 5) +
  popcnt8 (getLane 8 n 6) + popcnt8 (getLane 8 n 7)

/-- Horner radix-256 packing of 8 byte lanes. -/
def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))

private theorem div_mod_256_step {r q : Nat} (hr : r < 256) :
    (r + 256 * q) % 256 = r ∧ (r + 256 * q) / 256 = q := by
  omega

private theorem div_mod_16_step {r q : Nat} (hr : r < 16) :
    (r + 16 * q) / 16 = q := by
  omega

private theorem div_mod_2_step {r q : Nat} (hr : r < 2) :
    (r + 2 * q) / 2 = q := by
  omega

private theorem getLane8_eq_div_mod (n j : Nat) :
    getLane 8 n j = (n / (256 ^ j)) % 256 := by
  unfold getLane laneMask
  rw [Nat.shiftRight_eq_div_pow, show (1 <<< 8) - 1 = 2 ^ 8 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm j 8, Nat.pow_mul]

private theorem getLane8_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    getLane 8 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 0 = b0 ∧
    getLane 8 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 1 = b1 ∧
    getLane 8 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 2 = b2 ∧
    getLane 8 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 3 = b3 ∧
    getLane 8 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 4 = b4 ∧
    getLane 8 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 5 = b5 ∧
    getLane 8 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 6 = b6 ∧
    getLane 8 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 7 = b7 := by
  let n := pack8 b0 b1 b2 b3 b4 b5 b6 b7
  have d0 : n % 256 = b0 := (div_mod_256_step h0).1
  have q0 : n / 256 = b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))) :=
    (div_mod_256_step h0).2
  have q1 : n / 256 ^ 2 = b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7)))) := by
    rw [show 256 ^ 2 = 256 * 256 by rfl, ← Nat.div_div_eq_div_mul, q0, (div_mod_256_step h1).2]
  have q2 : n / 256 ^ 3 = b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))) := by
    rw [show 256 ^ 3 = 256 ^ 2 * 256 by rfl, ← Nat.div_div_eq_div_mul, q1, (div_mod_256_step h2).2]
  have q3 : n / 256 ^ 4 = b4 + 256 * (b5 + 256 * (b6 + 256 * b7)) := by
    rw [show 256 ^ 4 = 256 ^ 3 * 256 by rfl, ← Nat.div_div_eq_div_mul, q2, (div_mod_256_step h3).2]
  have q4 : n / 256 ^ 5 = b5 + 256 * (b6 + 256 * b7) := by
    rw [show 256 ^ 5 = 256 ^ 4 * 256 by rfl, ← Nat.div_div_eq_div_mul, q3, (div_mod_256_step h4).2]
  have q5 : n / 256 ^ 6 = b6 + 256 * b7 := by
    rw [show 256 ^ 6 = 256 ^ 5 * 256 by rfl, ← Nat.div_div_eq_div_mul, q4, (div_mod_256_step h5).2]
  have q6 : n / 256 ^ 7 = b7 := by
    rw [show 256 ^ 7 = 256 ^ 6 * 256 by rfl, ← Nat.div_div_eq_div_mul, q5, (div_mod_256_step h6).2]
  change getLane 8 n 0 = b0 ∧ getLane 8 n 1 = b1 ∧ getLane 8 n 2 = b2 ∧ getLane 8 n 3 = b3 ∧
    getLane 8 n 4 = b4 ∧ getLane 8 n 5 = b5 ∧ getLane 8 n 6 = b6 ∧ getLane 8 n 7 = b7
  simp only [getLane8_eq_div_mod, Nat.pow_zero, Nat.div_one, Nat.pow_one,
    d0, q0, q1, q2, q3, q4, q5, q6,
    (div_mod_256_step h1).1, (div_mod_256_step h2).1, (div_mod_256_step h3).1,
    (div_mod_256_step h4).1, (div_mod_256_step h5).1, (div_mod_256_step h6).1,
    Nat.mod_eq_of_lt h7, and_self]

private theorem nat64_eq_pack8 {n : Nat} (hn : n < 2 ^ 64) :
    n = pack8 (getLane 8 n 0) (getLane 8 n 1) (getLane 8 n 2) (getLane 8 n 3)
              (getLane 8 n 4) (getLane 8 n 5) (getLane 8 n 6) (getLane 8 n 7) := by
  let q1 := n / 256
  let q2 := q1 / 256
  let q3 := q2 / 256
  let q4 := q3 / 256
  let q5 := q4 / 256
  let q6 := q5 / 256
  let q7 := q6 / 256
  have e0 : n = n % 256 + 256 * q1 := by rw [Nat.add_comm]; exact (Nat.div_add_mod n 256).symm
  have e1 : q1 = q1 % 256 + 256 * q2 := by rw [Nat.add_comm]; exact (Nat.div_add_mod q1 256).symm
  have e2 : q2 = q2 % 256 + 256 * q3 := by rw [Nat.add_comm]; exact (Nat.div_add_mod q2 256).symm
  have e3 : q3 = q3 % 256 + 256 * q4 := by rw [Nat.add_comm]; exact (Nat.div_add_mod q3 256).symm
  have e4 : q4 = q4 % 256 + 256 * q5 := by rw [Nat.add_comm]; exact (Nat.div_add_mod q4 256).symm
  have e5 : q5 = q5 % 256 + 256 * q6 := by rw [Nat.add_comm]; exact (Nat.div_add_mod q5 256).symm
  have e6 : q6 = q6 % 256 + 256 * q7 := by rw [Nat.add_comm]; exact (Nat.div_add_mod q6 256).symm
  have hq7 : q7 < 256 := by
    have : q7 = n / 256 ^ 7 := by
      dsimp [q7, q6, q5, q4, q3, q2, q1]
      simp only [Nat.div_div_eq_div_mul]
    rw [this]; omega
  have h7mod : q7 % 256 = q7 := Nat.mod_eq_of_lt hq7
  have l0 : getLane 8 n 0 = n % 256 := by simp [getLane8_eq_div_mod]
  have l1 : getLane 8 n 1 = q1 % 256 := by simp [getLane8_eq_div_mod, q1]
  have l2 : getLane 8 n 2 = q2 % 256 := by
    simp only [getLane8_eq_div_mod, q2, q1, Nat.div_div_eq_div_mul]
  have l3 : getLane 8 n 3 = q3 % 256 := by
    simp only [getLane8_eq_div_mod, q3, q2, q1, Nat.div_div_eq_div_mul]
  have l4 : getLane 8 n 4 = q4 % 256 := by
    simp only [getLane8_eq_div_mod, q4, q3, q2, q1, Nat.div_div_eq_div_mul]
  have l5 : getLane 8 n 5 = q5 % 256 := by
    simp only [getLane8_eq_div_mod, q5, q4, q3, q2, q1, Nat.div_div_eq_div_mul]
  have l6 : getLane 8 n 6 = q6 % 256 := by
    simp only [getLane8_eq_div_mod, q6, q5, q4, q3, q2, q1, Nat.div_div_eq_div_mul]
  have l7 : getLane 8 n 7 = q7 := by
    rw [← h7mod]; simp only [getLane8_eq_div_mod, q7, q6, q5, q4, q3, q2, q1, Nat.div_div_eq_div_mul]
  rw [l0, l1, l2, l3, l4, l5, l6, l7]
  unfold pack8; omega

private theorem shr_and_mask_byte (n sh mask j : Nat)
    (hsh : sh < 8) (hhigh : ∀ r, 8 - sh ≤ r → r < 8 → mask.testBit r = false) :
    getLane 8 (n >>> sh) j &&& mask = (getLane 8 n j >>> sh) &&& mask := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hr : r < 8 - sh
  · have hr8 : r < 8 := by omega
    have hshr8 : sh + r < 8 := by omega
    rw [testBit_getLane 8 (n >>> sh) j r hr8, Nat.testBit_shiftRight,
      testBit_getLane 8 n j (sh + r) hshr8, show sh + (j * 8 + r) = j * 8 + (sh + r) by omega]
  · by_cases hr8 : r < 8
    · rw [hhigh r (by omega) hr8, Bool.and_false, Bool.and_false]
    · have hlt : getLane 8 (n >>> sh) j < 2 ^ r :=
        Nat.lt_of_lt_of_le (getLane_lt 8 _ _) (Nat.pow_le_pow_right (by decide) (by omega))
      have hlt2 : getLane 8 n j < 2 ^ (sh + r) :=
        Nat.lt_of_lt_of_le (getLane_lt 8 _ _) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt, Nat.testBit_lt_two_pow hlt2]

private def swarByte1 (b : Nat) : Nat := b - ((b >>> 1) &&& 0x55)
private def swarByte2 (b : Nat) : Nat := (swarByte1 b &&& 0x33) + ((swarByte1 b >>> 2) &&& 0x33)

private theorem swarByte_table_ok :
    (List.range 256).all (fun b =>
      decide (((b >>> 1) &&& 0x55) ≤ b) &&
      decide (swarByte1 b < 256) &&
      decide (swarByte2 b % 16 ≤ 4) &&
      decide (swarByte2 b / 16 ≤ 4) &&
      decide ((swarByte2 b % 16) + (swarByte2 b / 16) == popcnt8 b) &&
      decide (popcnt8 b ≤ 8)) = true := by
  decide +kernel

private theorem swarByte_props {b : Nat} (hb : b < 256) :
    ((b >>> 1) &&& 0x55) ≤ b ∧
    swarByte1 b < 256 ∧
    swarByte2 b % 16 ≤ 4 ∧
    swarByte2 b / 16 ≤ 4 ∧
    (swarByte2 b % 16) + (swarByte2 b / 16) = popcnt8 b ∧
    popcnt8 b ≤ 8 := by
  have hall := swarByte_table_ok
  simp only [List.all_eq_true, List.mem_range] at hall
  have h := hall b hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem mul_0101_shr56 {c0 c1 c2 c3 c4 c5 c6 c7 : Nat}
    (h0 : c0 ≤ 8) (h1 : c1 ≤ 8) (h2 : c2 ≤ 8) (h3 : c3 ≤ 8)
    (h4 : c4 ≤ 8) (h5 : c5 ≤ 8) (h6 : c6 ≤ 8) (h7 : c7 ≤ 8) :
    ((pack8 c0 c1 c2 c3 c4 c5 c6 c7 * 0x0101010101010101) % (2 ^ 64)) / (2 ^ 56) =
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
  let S := c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7
  let R := c0 + 256 * (c0 + c1 + 256 * (c0 + c1 + c2 + 256 * (c0 + c1 + c2 + c3 +
    256 * (c0 + c1 + c2 + c3 + c4 + 256 * (c0 + c1 + c2 + c3 + c4 + c5 +
    256 * (c0 + c1 + c2 + c3 + c4 + c5 + c6))))))
  let Q := (c1 + c2 + c3 + c4 + c5 + c6 + c7) +
    256 * ((c2 + c3 + c4 + c5 + c6 + c7) +
    256 * ((c3 + c4 + c5 + c6 + c7) +
    256 * ((c4 + c5 + c6 + c7) +
    256 * ((c5 + c6 + c7) +
    256 * ((c6 + c7) + 256 * c7)))))
  have hPoly : pack8 c0 c1 c2 c3 c4 c5 c6 c7 * 0x0101010101010101 =
      (R + (2 ^ 56) * S) + (2 ^ 64) * Q := by
    dsimp [pack8, S, R, Q]; omega
  have hRLt : R < 2 ^ 56 := by dsimp [R]; omega
  have hLowLt : R + (2 ^ 56) * S < 2 ^ 64 := by dsimp [R, S]; omega
  rw [hPoly, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLowLt,
    Nat.add_mul_div_left R S (by decide : 0 < 2 ^ 56), Nat.div_eq_of_lt hRLt, Nat.zero_add]

private theorem add_256_sub {a u q r : Nat} (h1 : u ≤ a) (h2 : r ≤ q) :
    (a + 256 * q) - (u + 256 * r) = (a - u) + 256 * (q - r) := by
  omega

private theorem pack8_le {u0 u1 u2 u3 u4 u5 u6 u7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : u0 ≤ b0) (h1 : u1 ≤ b1) (h2 : u2 ≤ b2) (h3 : u3 ≤ b3)
    (h4 : u4 ≤ b4) (h5 : u5 ≤ b5) (h6 : u6 ≤ b6) (h7 : u7 ≤ b7) :
    pack8 u0 u1 u2 u3 u4 u5 u6 u7 ≤ pack8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  dsimp [pack8]; omega

private theorem pack8_sub {u0 u1 u2 u3 u4 u5 u6 u7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : u0 ≤ b0) (h1 : u1 ≤ b1) (h2 : u2 ≤ b2) (h3 : u3 ≤ b3)
    (h4 : u4 ≤ b4) (h5 : u5 ≤ b5) (h6 : u6 ≤ b6) (h7 : u7 ≤ b7) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 - pack8 u0 u1 u2 u3 u4 u5 u6 u7 =
      pack8 (b0 - u0) (b1 - u1) (b2 - u2) (b3 - u3) (b4 - u4) (b5 - u5) (b6 - u6) (b7 - u7) := by
  have l6 : u6 + 256 * u7 ≤ b6 + 256 * b7 := by omega
  have l5 : u5 + 256 * (u6 + 256 * u7) ≤ b5 + 256 * (b6 + 256 * b7) := by omega
  have l4 : u4 + 256 * (u5 + 256 * (u6 + 256 * u7)) ≤ b4 + 256 * (b5 + 256 * (b6 + 256 * b7)) := by omega
  have l3 : u3 + 256 * (u4 + 256 * (u5 + 256 * (u6 + 256 * u7))) ≤
      b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))) := by omega
  have l2 : u2 + 256 * (u3 + 256 * (u4 + 256 * (u5 + 256 * (u6 + 256 * u7)))) ≤
      b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7)))) := by omega
  have l1 : u1 + 256 * (u2 + 256 * (u3 + 256 * (u4 + 256 * (u5 + 256 * (u6 + 256 * u7))))) ≤
      b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))) := by omega
  unfold pack8
  rw [add_256_sub h0 l1, add_256_sub h1 l2, add_256_sub h2 l3,
    add_256_sub h3 l4, add_256_sub h4 l5, add_256_sub h5 l6, add_256_sub h6 h7]

private theorem pack8_add {a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Nat} :
    pack8 a0 a1 a2 a3 a4 a5 a6 a7 + pack8 c0 c1 c2 c3 c4 c5 c6 c7 =
      pack8 (a0 + c0) (a1 + c1) (a2 + c2) (a3 + c3)
            (a4 + c4) (a5 + c5) (a6 + c6) (a7 + c7) := by
  dsimp [pack8]; omega

private theorem pack8_lt_2pow64 {s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (h0 : s0 < 256) (h1 : s1 < 256) (h2 : s2 < 256) (h3 : s3 < 256)
    (h4 : s4 < 256) (h5 : s5 < 256) (h6 : s6 < 256) (h7 : s7 < 256) :
    pack8 s0 s1 s2 s3 s4 s5 s6 s7 < 2 ^ 64 := by
  dsimp [pack8]; omega

private theorem hm55_high : ∀ r, 8 - 1 ≤ r → r < 8 → (0x55 : Nat).testBit r = false := by
  intro r hr1 hr2
  have hr7 : r = 7 := by omega
  rw [hr7]
  decide

private theorem hm33_high : ∀ r, 8 - 2 ≤ r → r < 8 → (0x33 : Nat).testBit r = false := by
  intro r hr1 hr2
  have h67 : r = 6 ∨ r = 7 := by omega
  rcases h67 with rfl | rfl <;> decide

private theorem mask55_lane {j : Nat} (hj : j < 8) :
    getLane 8 (0x5555555555555555#64 : BitVec 64).toNat j = 0x55 := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | decide | omega

private theorem mask33_lane {j : Nat} (hj : j < 8) :
    getLane 8 (0x3333333333333333#64 : BitVec 64).toNat j = 0x33 := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | decide | omega

private theorem mask0F_lane {j : Nat} (hj : j < 8) :
    getLane 8 (0x0F0F0F0F0F0F0F0F#64 : BitVec 64).toNat j = 2 ^ 4 - 1 := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | decide | omega

private theorem swarByte2_decomp {b : Nat} (hb : b < 256) :
    ∃ lo hi, lo ≤ 4 ∧ hi ≤ 4 ∧ lo + hi = popcnt8 b ∧ swarByte2 b = lo + 16 * hi := by
  obtain ⟨_, _, hlo, hhi, hp, _⟩ := swarByte_props hb
  exact ⟨swarByte2 b % 16, swarByte2 b / 16, hlo, hhi, hp,
    by have := Nat.div_add_mod (swarByte2 b) 16; omega⟩

private theorem pack8_split16 (a0 c0 a1 c1 a2 c2 a3 c3 a4 c4 a5 c5 a6 c6 a7 c7 : Nat) :
    pack8 (a0 + 16 * c0) (a1 + 16 * c1) (a2 + 16 * c2) (a3 + 16 * c3)
      (a4 + 16 * c4) (a5 + 16 * c5) (a6 + 16 * c6) (a7 + 16 * c7) =
    a0 + 16 * pack8 (c0 + 16 * a1) (c1 + 16 * a2) (c2 + 16 * a3)
      (c3 + 16 * a4) (c4 + 16 * a5) (c5 + 16 * a6) (c6 + 16 * a7) c7 := by
  dsimp [pack8]; omega

private theorem pack8_bound16 {a0 c0 a1 c1 a2 c2 a3 c3 a4 c4 a5 c5 a6 c6 a7 c7 : Nat}
    (ha0 : a0 ≤ 4) (hc0 : c0 ≤ 4) (ha1 : a1 ≤ 4) (hc1 : c1 ≤ 4)
    (ha2 : a2 ≤ 4) (hc2 : c2 ≤ 4) (ha3 : a3 ≤ 4) (hc3 : c3 ≤ 4)
    (ha4 : a4 ≤ 4) (hc4 : c4 ≤ 4) (ha5 : a5 ≤ 4) (hc5 : c5 ≤ 4)
    (ha6 : a6 ≤ 4) (hc6 : c6 ≤ 4) (ha7 : a7 ≤ 4) (hc7 : c7 ≤ 4) :
    pack8 (a0 + 16 * c0) (a1 + 16 * c1) (a2 + 16 * c2) (a3 + 16 * c3)
      (a4 + 16 * c4) (a5 + 16 * c5) (a6 + 16 * c6) (a7 + 16 * c7) +
    pack8 (c0 + 16 * a1) (c1 + 16 * a2) (c2 + 16 * a3)
      (c3 + 16 * a4) (c4 + 16 * a5) (c5 + 16 * a6) (c6 + 16 * a7) c7 < 2 ^ 64 := by
  dsimp [pack8]; omega

private theorem pack8_add16 (a0 c0 a1 c1 a2 c2 a3 c3 a4 c4 a5 c5 a6 c6 a7 c7 : Nat) :
    pack8 (a0 + 16 * c0) (a1 + 16 * c1) (a2 + 16 * c2) (a3 + 16 * c3)
      (a4 + 16 * c4) (a5 + 16 * c5) (a6 + 16 * c6) (a7 + 16 * c7) +
    pack8 (c0 + 16 * a1) (c1 + 16 * a2) (c2 + 16 * a3)
      (c3 + 16 * a4) (c4 + 16 * a5) (c5 + 16 * a6) (c6 + 16 * a7) c7 =
    pack8 ((a0 + c0) + 16 * (c0 + a1)) ((a1 + c1) + 16 * (c1 + a2))
      ((a2 + c2) + 16 * (c2 + a3)) ((a3 + c3) + 16 * (c3 + a4))
      ((a4 + c4) + 16 * (c4 + a5)) ((a5 + c5) + 16 * (c5 + a6))
      ((a6 + c6) + 16 * (c6 + a7)) ((a7 + c7) + 16 * c7) := by
  dsimp [pack8]; omega

private theorem popcountSwar64_of_pack8 (x : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (hnEq : x.toNat = pack8 b0 b1 b2 b3 b4 b5 b6 b7)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (hb4 : b4 < 256) (hb5 : b5 < 256) (hb6 : b6 < 256) (hb7 : b7 < 256) :
    popcountSwar64 x =
      BitVec.ofNat 64 (popcnt8 b0 + popcnt8 b1 + popcnt8 b2 + popcnt8 b3 +
                       popcnt8 b4 + popcnt8 b5 + popcnt8 b6 + popcnt8 b7) := by
  obtain ⟨xl0, xl1, xl2, xl3, xl4, xl5, xl6, xl7⟩ :=
    getLane8_pack8 b0 b1 b2 b3 b4 b5 b6 b7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  rw [← hnEq] at xl0 xl1 xl2 xl3 xl4 xl5 xl6 xl7
  obtain ⟨hle0, hs1_0, _, _, _, hpc0⟩ := swarByte_props hb0
  obtain ⟨hle1, hs1_1, _, _, _, hpc1⟩ := swarByte_props hb1
  obtain ⟨hle2, hs1_2, _, _, _, hpc2⟩ := swarByte_props hb2
  obtain ⟨hle3, hs1_3, _, _, _, hpc3⟩ := swarByte_props hb3
  obtain ⟨hle4, hs1_4, _, _, _, hpc4⟩ := swarByte_props hb4
  obtain ⟨hle5, hs1_5, _, _, _, hpc5⟩ := swarByte_props hb5
  obtain ⟨hle6, hs1_6, _, _, _, hpc6⟩ := swarByte_props hb6
  obtain ⟨hle7, hs1_7, _, _, _, hpc7⟩ := swarByte_props hb7
  obtain ⟨lo0, hi0, blo0, bhi0, hp0, dm0⟩ := swarByte2_decomp hb0
  obtain ⟨lo1, hi1, blo1, bhi1, hp1, dm1⟩ := swarByte2_decomp hb1
  obtain ⟨lo2, hi2, blo2, bhi2, hp2, dm2⟩ := swarByte2_decomp hb2
  obtain ⟨lo3, hi3, blo3, bhi3, hp3, dm3⟩ := swarByte2_decomp hb3
  obtain ⟨lo4, hi4, blo4, bhi4, hp4, dm4⟩ := swarByte2_decomp hb4
  obtain ⟨lo5, hi5, blo5, bhi5, hp5, dm5⟩ := swarByte2_decomp hb5
  obtain ⟨lo6, hi6, blo6, bhi6, hp6, dm6⟩ := swarByte2_decomp hb6
  obtain ⟨lo7, hi7, blo7, bhi7, hp7, dm7⟩ := swarByte2_decomp hb7
  let u : BitVec 64 := (x >>> 1) &&& 0x5555555555555555#64
  have huNat : u.toNat = (x.toNat >>> 1) &&& (0x5555555555555555#64 : BitVec 64).toNat := by
    change ((x >>> 1) &&& 0x5555555555555555#64).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have huLane : ∀ j < 8, getLane 8 u.toNat j = (getLane 8 x.toNat j >>> 1) &&& 0x55 := by
    intro j hj; rw [huNat, getLane_and, mask55_lane hj]
    exact shr_and_mask_byte x.toNat 1 0x55 j (by decide) hm55_high
  have huEq := nat64_eq_pack8 u.isLt
  rw [huLane 0 (by decide), huLane 1 (by decide), huLane 2 (by decide), huLane 3 (by decide),
    huLane 4 (by decide), huLane 5 (by decide), huLane 6 (by decide), huLane 7 (by decide),
    xl0, xl1, xl2, xl3, xl4, xl5, xl6, xl7] at huEq
  let x1 : BitVec 64 := x - u
  have hule : u ≤ x := by
    rw [BitVec.le_def]; change u.toNat ≤ x.toNat; rw [huEq, hnEq]
    exact pack8_le hle0 hle1 hle2 hle3 hle4 hle5 hle6 hle7
  have hx1Nat : x1.toNat = pack8 (swarByte1 b0) (swarByte1 b1) (swarByte1 b2) (swarByte1 b3)
      (swarByte1 b4) (swarByte1 b5) (swarByte1 b6) (swarByte1 b7) := by
    change (x - u).toNat = _
    rw [BitVec.toNat_sub_of_le hule, hnEq, huEq]
    exact pack8_sub hle0 hle1 hle2 hle3 hle4 hle5 hle6 hle7
  obtain ⟨hx1_0, hx1_1, hx1_2, hx1_3, hx1_4, hx1_5, hx1_6, hx1_7⟩ :=
    getLane8_pack8 (swarByte1 b0) (swarByte1 b1) (swarByte1 b2) (swarByte1 b3)
      (swarByte1 b4) (swarByte1 b5) (swarByte1 b6) (swarByte1 b7)
      hs1_0 hs1_1 hs1_2 hs1_3 hs1_4 hs1_5 hs1_6 hs1_7
  rw [← hx1Nat] at hx1_0 hx1_1 hx1_2 hx1_3 hx1_4 hx1_5 hx1_6 hx1_7
  let a2 : BitVec 64 := x1 &&& 0x3333333333333333#64
  let c2 : BitVec 64 := (x1 >>> 2) &&& 0x3333333333333333#64
  have ha2Nat : a2.toNat = x1.toNat &&& (0x3333333333333333#64 : BitVec 64).toNat := by
    change (x1 &&& 0x3333333333333333#64).toNat = _; rw [BitVec.toNat_and]
  have hc2Nat : c2.toNat = (x1.toNat >>> 2) &&& (0x3333333333333333#64 : BitVec 64).toNat := by
    change ((x1 >>> 2) &&& 0x3333333333333333#64).toNat = _; rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have ha2Lane : ∀ j < 8, getLane 8 a2.toNat j = getLane 8 x1.toNat j &&& 0x33 := by
    intro j hj; rw [ha2Nat, getLane_and, mask33_lane hj]
  have hc2Lane : ∀ j < 8, getLane 8 c2.toNat j = (getLane 8 x1.toNat j >>> 2) &&& 0x33 := by
    intro j hj; rw [hc2Nat, getLane_and, mask33_lane hj]
    exact shr_and_mask_byte x1.toNat 2 0x33 j (by decide) hm33_high
  have ha2Eq := nat64_eq_pack8 a2.isLt
  rw [ha2Lane 0 (by decide), ha2Lane 1 (by decide), ha2Lane 2 (by decide), ha2Lane 3 (by decide),
    ha2Lane 4 (by decide), ha2Lane 5 (by decide), ha2Lane 6 (by decide), ha2Lane 7 (by decide),
    hx1_0, hx1_1, hx1_2, hx1_3, hx1_4, hx1_5, hx1_6, hx1_7] at ha2Eq
  have hc2Eq := nat64_eq_pack8 c2.isLt
  rw [hc2Lane 0 (by decide), hc2Lane 1 (by decide), hc2Lane 2 (by decide), hc2Lane 3 (by decide),
    hc2Lane 4 (by decide), hc2Lane 5 (by decide), hc2Lane 6 (by decide), hc2Lane 7 (by decide),
    hx1_0, hx1_1, hx1_2, hx1_3, hx1_4, hx1_5, hx1_6, hx1_7] at hc2Eq
  have hs2Lt : ∀ {lo hi}, lo ≤ 4 → hi ≤ 4 → lo + 16 * hi < 256 := by intros; omega
  have ha2c2Eq : a2.toNat + c2.toNat =
      pack8 (lo0 + 16 * hi0) (lo1 + 16 * hi1) (lo2 + 16 * hi2) (lo3 + 16 * hi3)
            (lo4 + 16 * hi4) (lo5 + 16 * hi5) (lo6 + 16 * hi6) (lo7 + 16 * hi7) := by
    rw [ha2Eq, hc2Eq, pack8_add, ← dm0, ← dm1, ← dm2, ← dm3, ← dm4, ← dm5, ← dm6, ← dm7]; rfl
  have ha2c2Lt : a2.toNat + c2.toNat < 2 ^ 64 := by
    rw [ha2c2Eq]
    exact pack8_lt_2pow64 (hs2Lt blo0 bhi0) (hs2Lt blo1 bhi1) (hs2Lt blo2 bhi2) (hs2Lt blo3 bhi3)
      (hs2Lt blo4 bhi4) (hs2Lt blo5 bhi5) (hs2Lt blo6 bhi6) (hs2Lt blo7 bhi7)
  let x2 : BitVec 64 := a2 + c2
  have hx2Nat : x2.toNat = pack8 (lo0 + 16 * hi0) (lo1 + 16 * hi1) (lo2 + 16 * hi2) (lo3 + 16 * hi3)
      (lo4 + 16 * hi4) (lo5 + 16 * hi5) (lo6 + 16 * hi6) (lo7 + 16 * hi7) := by
    change (a2 + c2).toNat = _; rw [BitVec.toNat_add, Nat.mod_eq_of_lt ha2c2Lt, ha2c2Eq]
  have hx2Shr4 : (x2 >>> 4).toNat = pack8 (hi0 + 16 * lo1) (hi1 + 16 * lo2) (hi2 + 16 * lo3)
      (hi3 + 16 * lo4) (hi4 + 16 * lo5) (hi5 + 16 * lo6) (hi6 + 16 * lo7) hi7 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2 ^ 4 = 16 by rfl, hx2Nat,
      pack8_split16, div_mod_16_step (by omega)]
  let d3 : BitVec 64 := x2 + (x2 >>> 4)
  have hd3Pack : d3.toNat =
      pack8 ((lo0 + hi0) + 16 * (hi0 + lo1)) ((lo1 + hi1) + 16 * (hi1 + lo2))
        ((lo2 + hi2) + 16 * (hi2 + lo3)) ((lo3 + hi3) + 16 * (hi3 + lo4))
        ((lo4 + hi4) + 16 * (hi4 + lo5)) ((lo5 + hi5) + 16 * (hi5 + lo6))
        ((lo6 + hi6) + 16 * (hi6 + lo7)) ((lo7 + hi7) + 16 * hi7) := by
    have hd3Lt : x2.toNat + (x2 >>> 4).toNat < 2 ^ 64 := by
      rw [hx2Nat, hx2Shr4]
      exact pack8_bound16 blo0 bhi0 blo1 bhi1 blo2 bhi2 blo3 bhi3 blo4 bhi4 blo5 bhi5 blo6 bhi6 blo7 bhi7
    change (x2 + (x2 >>> 4)).toNat = _
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hd3Lt, hx2Nat, hx2Shr4]
    exact pack8_add16 ..
  obtain ⟨hd3L0, hd3L1, hd3L2, hd3L3, hd3L4, hd3L5, hd3L6, hd3L7⟩ :=
    getLane8_pack8
      ((lo0 + hi0) + 16 * (hi0 + lo1)) ((lo1 + hi1) + 16 * (hi1 + lo2))
      ((lo2 + hi2) + 16 * (hi2 + lo3)) ((lo3 + hi3) + 16 * (hi3 + lo4))
      ((lo4 + hi4) + 16 * (hi4 + lo5)) ((lo5 + hi5) + 16 * (hi5 + lo6))
      ((lo6 + hi6) + 16 * (hi6 + lo7)) ((lo7 + hi7) + 16 * hi7)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  rw [← hd3Pack] at hd3L0 hd3L1 hd3L2 hd3L3 hd3L4 hd3L5 hd3L6 hd3L7
  let x3 : BitVec 64 := d3 &&& 0x0F0F0F0F0F0F0F0F#64
  have hx3Nat : x3.toNat = d3.toNat &&& (0x0F0F0F0F0F0F0F0F#64 : BitVec 64).toNat := by
    change (d3 &&& 0x0F0F0F0F0F0F0F0F#64).toNat = _; rw [BitVec.toNat_and]
  have hx3Lane :
      getLane 8 x3.toNat 0 = popcnt8 b0 ∧ getLane 8 x3.toNat 1 = popcnt8 b1 ∧
      getLane 8 x3.toNat 2 = popcnt8 b2 ∧ getLane 8 x3.toNat 3 = popcnt8 b3 ∧
      getLane 8 x3.toNat 4 = popcnt8 b4 ∧ getLane 8 x3.toNat 5 = popcnt8 b5 ∧
      getLane 8 x3.toNat 6 = popcnt8 b6 ∧ getLane 8 x3.toNat 7 = popcnt8 b7 := by
    have hmod16 : ∀ j < 8, getLane 8 x3.toNat j = getLane 8 d3.toNat j % 16 := by
      intro j hj; rw [hx3Nat, getLane_and, mask0F_lane hj, Nat.and_two_pow_sub_one_eq_mod]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmod16 0 (by decide), hd3L0]; omega
    · rw [hmod16 1 (by decide), hd3L1]; omega
    · rw [hmod16 2 (by decide), hd3L2]; omega
    · rw [hmod16 3 (by decide), hd3L3]; omega
    · rw [hmod16 4 (by decide), hd3L4]; omega
    · rw [hmod16 5 (by decide), hd3L5]; omega
    · rw [hmod16 6 (by decide), hd3L6]; omega
    · rw [hmod16 7 (by decide), hd3L7]; omega
  have hx3Eq := nat64_eq_pack8 x3.isLt
  rw [hx3Lane.1, hx3Lane.2.1, hx3Lane.2.2.1, hx3Lane.2.2.2.1,
    hx3Lane.2.2.2.2.1, hx3Lane.2.2.2.2.2.1, hx3Lane.2.2.2.2.2.2.1, hx3Lane.2.2.2.2.2.2.2] at hx3Eq
  apply BitVec.eq_of_toNat_eq
  change ((x3 * 0x0101010101010101#64) >>> 56).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, hx3Eq, mul_0101_shr56 hpc0 hpc1 hpc2 hpc3 hpc4 hpc5 hpc6 hpc7]
  have hSumLt : popcnt8 b0 + popcnt8 b1 + popcnt8 b2 + popcnt8 b3 +
      popcnt8 b4 + popcnt8 b5 + popcnt8 b6 + popcnt8 b7 < 2 ^ 64 := by omega
  exact (Nat.mod_eq_of_lt hSumLt).symm

/-- **Exact 64-Bit Bit-Sliced SWAR Popcount Theorem** (`0 bv_decide`):
for all `x : BitVec 64`, `popcountSwar64 x` equals `BitVec.ofNat 64 (popSum64 x.toNat)`. -/
theorem popcountSwar64_eq_popSum64 (x : BitVec 64) :
    popcountSwar64 x = BitVec.ofNat 64 (popSum64 x.toNat) :=
  popcountSwar64_of_pack8 x
    (getLane 8 x.toNat 0) (getLane 8 x.toNat 1) (getLane 8 x.toNat 2) (getLane 8 x.toNat 3)
    (getLane 8 x.toNat 4) (getLane 8 x.toNat 5) (getLane 8 x.toNat 6) (getLane 8 x.toNat 7)
    (nat64_eq_pack8 x.isLt)
    (getLane_lt 8 x.toNat 0) (getLane_lt 8 x.toNat 1) (getLane_lt 8 x.toNat 2) (getLane_lt 8 x.toNat 3)
    (getLane_lt 8 x.toNat 4) (getLane_lt 8 x.toNat 5) (getLane_lt 8 x.toNat 6) (getLane_lt 8 x.toNat 7)

theorem popcountSwar64_zero : popcountSwar64 0#64 = 0#64 := by decide +kernel

private theorem byte_kern_ctz_table :
    (List.range 256).all (fun b =>
      decide (((255 - b) &&& b) == 0) &&
      (if 0 < b then decide (popcnt8 (b &&& (b - 1)) + 1 == popcnt8 b) else true) &&
      (if b % 2 == 1 then decide (popcnt8 ((255 - b) &&& (b - 1)) == 0) else true) &&
      (if 0 < b && b % 2 == 0 then
        decide (popcnt8 ((255 - b) &&& (b - 1)) ==
          popcnt8 ((255 - (b / 2)) &&& (b / 2 - 1)) + 1) &&
        decide (popcnt8 ((255 - b) &&& (b - 1)) ==
          popcnt8 ((255 - (b / 2 + 128)) &&& (b / 2 + 128 - 1)) + 1)
       else true)) = true := by
  decide +kernel

private theorem byte_compl_and_self {b : Nat} (hb : b < 256) : (255 - b) &&& b = 0 := by
  have hall := byte_kern_ctz_table
  simp only [List.all_eq_true, List.mem_range] at hall
  have h := hall b hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.1.1

private theorem popcnt8_kernighan {b : Nat} (hb : b < 256) (hpos : 0 < b) :
    popcnt8 (b &&& (b - 1)) + 1 = popcnt8 b := by
  have hall := byte_kern_ctz_table
  simp only [List.all_eq_true, List.mem_range] at hall
  have h := hall b hb
  simp only [Bool.and_eq_true, hpos, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.1.2

private theorem popcnt8_ctz_odd {b : Nat} (hb : b < 256) (hodd : b % 2 = 1) :
    popcnt8 ((255 - b) &&& (b - 1)) = 0 := by
  have hall := byte_kern_ctz_table
  simp only [List.all_eq_true, List.mem_range] at hall
  have h := hall b hb
  simp only [Bool.and_eq_true, hodd, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.2

private theorem popcnt8_ctz_even {b hi : Nat} (hb : b < 256) (hpos : 0 < b)
    (heven : b % 2 = 0) (hhi : hi < 2) :
    popcnt8 ((255 - b) &&& (b - 1)) =
      popcnt8 ((255 - (b / 2 + 128 * hi)) &&& (b / 2 + 128 * hi - 1)) + 1 := by
  have hall := byte_kern_ctz_table
  simp only [List.all_eq_true, List.mem_range] at hall
  have h := hall b hb
  simp only [Bool.and_eq_true, hpos, heven, beq_self_eq_true, decide_true, and_self, ↓reduceIte,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases hi with _ | _ | hi
  · simpa using h.2.1
  · simpa using h.2.2
  · omega

private theorem getLane8_sub1_cases {n b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (hnEq : n = pack8 b0 b1 b2 b3 b4 b5 b6 b7)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    (0 < b0 → n - 1 = pack8 (b0 - 1) b1 b2 b3 b4 b5 b6 b7) ∧
    (b0 = 0 → 0 < b1 → n - 1 = pack8 255 (b1 - 1) b2 b3 b4 b5 b6 b7) ∧
    (b0 = 0 → b1 = 0 → 0 < b2 → n - 1 = pack8 255 255 (b2 - 1) b3 b4 b5 b6 b7) ∧
    (b0 = 0 → b1 = 0 → b2 = 0 → 0 < b3 → n - 1 = pack8 255 255 255 (b3 - 1) b4 b5 b6 b7) ∧
    (b0 = 0 → b1 = 0 → b2 = 0 → b3 = 0 → 0 < b4 → n - 1 = pack8 255 255 255 255 (b4 - 1) b5 b6 b7) ∧
    (b0 = 0 → b1 = 0 → b2 = 0 → b3 = 0 → b4 = 0 → 0 < b5 → n - 1 = pack8 255 255 255 255 255 (b5 - 1) b6 b7) ∧
    (b0 = 0 → b1 = 0 → b2 = 0 → b3 = 0 → b4 = 0 → b5 = 0 → 0 < b6 → n - 1 = pack8 255 255 255 255 255 255 (b6 - 1) b7) ∧
    (b0 = 0 → b1 = 0 → b2 = 0 → b3 = 0 → b4 = 0 → b5 = 0 → b6 = 0 → 0 < b7 → n - 1 = pack8 255 255 255 255 255 255 255 (b7 - 1)) := by
  subst hnEq; dsimp [pack8]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem kernighan_pack8_sum (n b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (hpos : 0 < n)
    (hnEq : n = pack8 b0 b1 b2 b3 b4 b5 b6 b7)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (hb4 : b4 < 256) (hb5 : b5 < 256) (hb6 : b6 < 256) (hb7 : b7 < 256) :
    popcnt8 (b0 &&& getLane 8 (n - 1) 0) + popcnt8 (b1 &&& getLane 8 (n - 1) 1) +
    popcnt8 (b2 &&& getLane 8 (n - 1) 2) + popcnt8 (b3 &&& getLane 8 (n - 1) 3) +
    popcnt8 (b4 &&& getLane 8 (n - 1) 4) + popcnt8 (b5 &&& getLane 8 (n - 1) 5) +
    popcnt8 (b6 &&& getLane 8 (n - 1) 6) + popcnt8 (b7 &&& getLane 8 (n - 1) 7) + 1 =
      popcnt8 b0 + popcnt8 b1 + popcnt8 b2 + popcnt8 b3 +
      popcnt8 b4 + popcnt8 b5 + popcnt8 b6 + popcnt8 b7 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ :=
    getLane8_sub1_cases hnEq hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  have hp0 : popcnt8 0 = 0 := by decide
  by_cases g0 : 0 < b0
  · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
      getLane8_pack8 (b0 - 1) b1 b2 b3 b4 b5 b6 b7 (by omega) hb1 hb2 hb3 hb4 hb5 hb6 hb7
    rw [s0 g0, e0, e1, e2, e3, e4, e5, e6, e7]; simp only [Nat.and_self]
    have hk := popcnt8_kernighan hb0 g0; omega
  · have z0 : b0 = 0 := by omega
    by_cases g1 : 0 < b1
    · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
        getLane8_pack8 255 (b1 - 1) b2 b3 b4 b5 b6 b7 (by decide) (by omega) hb2 hb3 hb4 hb5 hb6 hb7
      rw [s1 z0 g1, z0, e0, e1, e2, e3, e4, e5, e6, e7]; simp only [Nat.zero_and, Nat.and_self, hp0]
      have hk := popcnt8_kernighan hb1 g1; omega
    · have z1 : b1 = 0 := by omega
      by_cases g2 : 0 < b2
      · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
          getLane8_pack8 255 255 (b2 - 1) b3 b4 b5 b6 b7 (by decide) (by decide) (by omega) hb3 hb4 hb5 hb6 hb7
        rw [s2 z0 z1 g2, z0, z1, e0, e1, e2, e3, e4, e5, e6, e7]; simp only [Nat.zero_and, Nat.and_self, hp0]
        have hk := popcnt8_kernighan hb2 g2; omega
      · have z2 : b2 = 0 := by omega
        by_cases g3 : 0 < b3
        · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
            getLane8_pack8 255 255 255 (b3 - 1) b4 b5 b6 b7 (by decide) (by decide) (by decide) (by omega) hb4 hb5 hb6 hb7
          rw [s3 z0 z1 z2 g3, z0, z1, z2, e0, e1, e2, e3, e4, e5, e6, e7]; simp only [Nat.zero_and, Nat.and_self, hp0]
          have hk := popcnt8_kernighan hb3 g3; omega
        · have z3 : b3 = 0 := by omega
          by_cases g4 : 0 < b4
          · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
              getLane8_pack8 255 255 255 255 (b4 - 1) b5 b6 b7 (by decide) (by decide) (by decide) (by decide) (by omega) hb5 hb6 hb7
            rw [s4 z0 z1 z2 z3 g4, z0, z1, z2, z3, e0, e1, e2, e3, e4, e5, e6, e7]; simp only [Nat.zero_and, Nat.and_self, hp0]
            have hk := popcnt8_kernighan hb4 g4; omega
          · have z4 : b4 = 0 := by omega
            by_cases g5 : 0 < b5
            · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
                getLane8_pack8 255 255 255 255 255 (b5 - 1) b6 b7 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hb6 hb7
              rw [s5 z0 z1 z2 z3 z4 g5, z0, z1, z2, z3, z4, e0, e1, e2, e3, e4, e5, e6, e7]; simp only [Nat.zero_and, Nat.and_self, hp0]
              have hk := popcnt8_kernighan hb5 g5; omega
            · have z5 : b5 = 0 := by omega
              by_cases g6 : 0 < b6
              · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
                  getLane8_pack8 255 255 255 255 255 255 (b6 - 1) b7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hb7
                rw [s6 z0 z1 z2 z3 z4 z5 g6, z0, z1, z2, z3, z4, z5, e0, e1, e2, e3, e4, e5, e6, e7]; simp only [Nat.zero_and, Nat.and_self, hp0]
                have hk := popcnt8_kernighan hb6 g6; omega
              · have z6 : b6 = 0 := by omega
                have g7 : 0 < b7 := by dsimp [pack8] at hnEq; omega
                obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
                  getLane8_pack8 255 255 255 255 255 255 255 (b7 - 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
                rw [s7 z0 z1 z2 z3 z4 z5 z6 g7, z0, z1, z2, z3, z4, z5, z6, e0, e1, e2, e3, e4, e5, e6, e7]
                simp only [Nat.zero_and, hp0]
                have hk := popcnt8_kernighan hb7 g7; omega

/-- **Pure-Kernel Kernighan LSB-Clear Step Identity** (`0 bv_decide`):
for every nonzero `x : BitVec 64`, `popcountSwar64 (x &&& (x - 1#64)) + 1#64 = popcountSwar64 x`. -/
theorem popcountSwar64_kernighan_step {x : BitVec 64} (hx : x ≠ 0#64) :
    popcountSwar64 (x &&& (x - 1#64)) + 1#64 = popcountSwar64 x := by
  rw [popcountSwar64_eq_popSum64, popcountSwar64_eq_popSum64]
  have hpos : 0 < x.toNat := by
    cases h0 : x.toNat with
    | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hx
    | succ k => omega
  have hsubNat : (x - 1#64).toNat = x.toNat - 1 := by
    have hle1 : 1#64 ≤ x := by rw [BitVec.le_def]; change 1 ≤ x.toNat; omega
    rw [BitVec.toNat_sub_of_le hle1]; rfl
  have hSumEq : popSum64 ((x &&& (x - 1#64)).toNat) + 1 = popSum64 x.toNat := by
    rw [BitVec.toNat_and, hsubNat]
    unfold popSum64
    simp only [getLane_and]
    exact kernighan_pack8_sum x.toNat
      (getLane 8 x.toNat 0) (getLane 8 x.toNat 1) (getLane 8 x.toNat 2) (getLane 8 x.toNat 3)
      (getLane 8 x.toNat 4) (getLane 8 x.toNat 5) (getLane 8 x.toNat 6) (getLane 8 x.toNat 7)
      hpos (nat64_eq_pack8 x.isLt)
      (getLane_lt 8 x.toNat 0) (getLane_lt 8 x.toNat 1) (getLane_lt 8 x.toNat 2) (getLane_lt 8 x.toNat 3)
      (getLane_lt 8 x.toNat 4) (getLane_lt 8 x.toNat 5) (getLane_lt 8 x.toNat 6) (getLane_lt 8 x.toNat 7)
  rw [← BitVec.ofNat_add, hSumEq]

theorem popSum64_pos_of_ne_zero {x : BitVec 64} (hx : x ≠ 0#64) : 0 < popSum64 x.toNat := by
  have h := popcountSwar64_kernighan_step hx
  rw [popcountSwar64_eq_popSum64, popcountSwar64_eq_popSum64, ← BitVec.ofNat_add] at h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at ht
  have hlt : popSum64 ((x &&& (x - 1#64)).toNat) + 1 < 2 ^ 64 := by
    unfold popSum64
    have := (swarByte_props (getLane_lt 8 ((x &&& (x - 1#64)).toNat) 0)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 ((x &&& (x - 1#64)).toNat) 1)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 ((x &&& (x - 1#64)).toNat) 2)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 ((x &&& (x - 1#64)).toNat) 3)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 ((x &&& (x - 1#64)).toNat) 4)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 ((x &&& (x - 1#64)).toNat) 5)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 ((x &&& (x - 1#64)).toNat) 6)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 ((x &&& (x - 1#64)).toNat) 7)).2.2.2.2.2
    omega
  have hlt2 : popSum64 x.toNat < 2 ^ 64 := by
    unfold popSum64
    have := (swarByte_props (getLane_lt 8 x.toNat 0)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 x.toNat 1)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 x.toNat 2)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 x.toNat 3)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 x.toNat 4)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 x.toNat 5)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 x.toNat 6)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 x.toNat 7)).2.2.2.2.2
    omega
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2] at ht
  omega

theorem popSum64_kernighan_dec {x : BitVec 64} (hx : x ≠ 0#64) :
    popSum64 ((x &&& (x - 1#64)).toNat) + 1 = popSum64 x.toNat := by
  have h := popcountSwar64_kernighan_step hx
  rw [popcountSwar64_eq_popSum64, popcountSwar64_eq_popSum64, ← BitVec.ofNat_add] at h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at ht
  have hBound : ∀ m : Nat, popSum64 m ≤ 64 := fun m => by
    unfold popSum64
    have := (swarByte_props (getLane_lt 8 m 0)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 m 1)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 m 2)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 m 3)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 m 4)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 m 5)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 m 6)).2.2.2.2.2
    have := (swarByte_props (getLane_lt 8 m 7)).2.2.2.2.2
    omega
  have := hBound ((x &&& (x - 1#64)).toNat)
  have := hBound x.toNat
  omega

private def ctzMaskFormula (z0 z1 z2 z3 z4 z5 z6 z7 : Nat) : Nat :=
  if 0 < z0 then popcnt8 ((255 - z0) &&& (z0 - 1))
  else if 0 < z1 then 8 + popcnt8 ((255 - z1) &&& (z1 - 1))
  else if 0 < z2 then 16 + popcnt8 ((255 - z2) &&& (z2 - 1))
  else if 0 < z3 then 24 + popcnt8 ((255 - z3) &&& (z3 - 1))
  else if 0 < z4 then 32 + popcnt8 ((255 - z4) &&& (z4 - 1))
  else if 0 < z5 then 40 + popcnt8 ((255 - z5) &&& (z5 - 1))
  else if 0 < z6 then 48 + popcnt8 ((255 - z6) &&& (z6 - 1))
  else 56 + popcnt8 ((255 - z7) &&& (z7 - 1))

private theorem ctzMask_pack8_helper (z : BitVec 64) (z0 z1 z2 z3 z4 z5 z6 z7 : Nat)
    (hzPos : 0 < z.toNat)
    (hznEq : z.toNat = pack8 z0 z1 z2 z3 z4 z5 z6 z7)
    (hz0 : z0 < 256) (hz1 : z1 < 256) (hz2 : z2 < 256) (hz3 : z3 < 256)
    (hz4 : z4 < 256) (hz5 : z5 < 256) (hz6 : z6 < 256) (hz7 : z7 < 256) :
    popSum64 (((~~~z) &&& (z - 1#64)).toNat) = ctzMaskFormula z0 z1 z2 z3 z4 z5 z6 z7 := by
  have hzNotEq : (2 ^ 64 - 1) - z.toNat =
      pack8 (255 - z0) (255 - z1) (255 - z2) (255 - z3)
            (255 - z4) (255 - z5) (255 - z6) (255 - z7) := by
    rw [hznEq]
    have hMax : 2 ^ 64 - 1 = pack8 255 255 255 255 255 255 255 255 := by decide
    rw [hMax]
    exact pack8_sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ :=
    getLane8_pack8 (255 - z0) (255 - z1) (255 - z2) (255 - z3)
      (255 - z4) (255 - z5) (255 - z6) (255 - z7)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← hzNotEq] at n0 n1 n2 n3 n4 n5 n6 n7
  have hzNot : (~~~z).toNat = (2 ^ 64 - 1) - z.toNat := BitVec.toNat_not
  have hzSub : (z - 1#64).toNat = z.toNat - 1 := by
    have hle1 : 1#64 ≤ z := by rw [BitVec.le_def]; change 1 ≤ z.toNat; omega
    rw [BitVec.toNat_sub_of_le hle1]; rfl
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ :=
    getLane8_sub1_cases hznEq hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  rw [BitVec.toNat_and, hzNot, hzSub]
  unfold popSum64 ctzMaskFormula
  simp only [getLane_and, n0, n1, n2, n3, n4, n5, n6, n7]
  have c1 := byte_compl_and_self hz1; have c2 := byte_compl_and_self hz2
  have c3 := byte_compl_and_self hz3; have c4 := byte_compl_and_self hz4
  have c5 := byte_compl_and_self hz5; have c6 := byte_compl_and_self hz6
  have c7 := byte_compl_and_self hz7
  have hp255 : popcnt8 255 = 8 := by decide
  have hp0 : popcnt8 0 = 0 := by decide
  have h255and : 255 &&& 255 = 255 := by decide
  by_cases g0 : 0 < z0
  · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
      getLane8_pack8 (z0 - 1) z1 z2 z3 z4 z5 z6 z7 (by omega) hz1 hz2 hz3 hz4 hz5 hz6 hz7
    rw [s0 g0, e0, e1, e2, e3, e4, e5, e6, e7, c1, c2, c3, c4, c5, c6, c7, hp0]
    simp only [g0, ↓reduceIte]; omega
  · have zz0 : z0 = 0 := by omega
    by_cases g1 : 0 < z1
    · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
        getLane8_pack8 255 (z1 - 1) z2 z3 z4 z5 z6 z7 (by decide) (by omega) hz2 hz3 hz4 hz5 hz6 hz7
      rw [s1 zz0 g1, zz0, e0, e1, e2, e3, e4, e5, e6, e7, c2, c3, c4, c5, c6, c7]
      simp only [show ¬ (0 < 0) by decide, g1, ↓reduceIte, Nat.sub_zero, h255and, hp255, hp0]; omega
    · have zz1 : z1 = 0 := by omega
      by_cases g2 : 0 < z2
      · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
          getLane8_pack8 255 255 (z2 - 1) z3 z4 z5 z6 z7 (by decide) (by decide) (by omega) hz3 hz4 hz5 hz6 hz7
        rw [s2 zz0 zz1 g2, zz0, zz1, e0, e1, e2, e3, e4, e5, e6, e7, c3, c4, c5, c6, c7]
        simp only [show ¬ (0 < 0) by decide, g2, ↓reduceIte, Nat.sub_zero, h255and, hp255, hp0]; omega
      · have zz2 : z2 = 0 := by omega
        by_cases g3 : 0 < z3
        · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
            getLane8_pack8 255 255 255 (z3 - 1) z4 z5 z6 z7 (by decide) (by decide) (by decide) (by omega) hz4 hz5 hz6 hz7
          rw [s3 zz0 zz1 zz2 g3, zz0, zz1, zz2, e0, e1, e2, e3, e4, e5, e6, e7, c4, c5, c6, c7]
          simp only [show ¬ (0 < 0) by decide, g3, ↓reduceIte, Nat.sub_zero, h255and, hp255, hp0]; omega
        · have zz3 : z3 = 0 := by omega
          by_cases g4 : 0 < z4
          · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
              getLane8_pack8 255 255 255 255 (z4 - 1) z5 z6 z7 (by decide) (by decide) (by decide) (by decide) (by omega) hz5 hz6 hz7
            rw [s4 zz0 zz1 zz2 zz3 g4, zz0, zz1, zz2, zz3, e0, e1, e2, e3, e4, e5, e6, e7, c5, c6, c7]
            simp only [show ¬ (0 < 0) by decide, g4, ↓reduceIte, Nat.sub_zero, h255and, hp255, hp0]; omega
          · have zz4 : z4 = 0 := by omega
            by_cases g5 : 0 < z5
            · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
                getLane8_pack8 255 255 255 255 255 (z5 - 1) z6 z7 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hz6 hz7
              rw [s5 zz0 zz1 zz2 zz3 zz4 g5, zz0, zz1, zz2, zz3, zz4, e0, e1, e2, e3, e4, e5, e6, e7, c6, c7]
              simp only [show ¬ (0 < 0) by decide, g5, ↓reduceIte, Nat.sub_zero, h255and, hp255, hp0]; omega
            · have zz5 : z5 = 0 := by omega
              by_cases g6 : 0 < z6
              · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
                  getLane8_pack8 255 255 255 255 255 255 (z6 - 1) z7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hz7
                rw [s6 zz0 zz1 zz2 zz3 zz4 zz5 g6, zz0, zz1, zz2, zz3, zz4, zz5, e0, e1, e2, e3, e4, e5, e6, e7, c7]
                simp only [show ¬ (0 < 0) by decide, g6, ↓reduceIte, Nat.sub_zero, h255and, hp255, hp0]; omega
              · have zz6 : z6 = 0 := by omega
                have g7 : 0 < z7 := by dsimp [pack8] at hznEq; omega
                obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
                  getLane8_pack8 255 255 255 255 255 255 255 (z7 - 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
                rw [s7 zz0 zz1 zz2 zz3 zz4 zz5 zz6 g7, zz0, zz1, zz2, zz3, zz4, zz5, zz6, e0, e1, e2, e3, e4, e5, e6, e7]
                simp only [show ¬ (0 < 0) by decide, ↓reduceIte, Nat.sub_zero, h255and, hp255]

private theorem evalCtzMask_pack8 {z : BitVec 64} (hzPos : 0 < z.toNat) :
    popSum64 (((~~~z) &&& (z - 1#64)).toNat) =
      ctzMaskFormula (getLane 8 z.toNat 0) (getLane 8 z.toNat 1) (getLane 8 z.toNat 2) (getLane 8 z.toNat 3)
                     (getLane 8 z.toNat 4) (getLane 8 z.toNat 5) (getLane 8 z.toNat 6) (getLane 8 z.toNat 7) :=
  ctzMask_pack8_helper z
    (getLane 8 z.toNat 0) (getLane 8 z.toNat 1) (getLane 8 z.toNat 2) (getLane 8 z.toNat 3)
    (getLane 8 z.toNat 4) (getLane 8 z.toNat 5) (getLane 8 z.toNat 6) (getLane 8 z.toNat 7)
    hzPos (nat64_eq_pack8 z.isLt)
    (getLane_lt 8 z.toNat 0) (getLane_lt 8 z.toNat 1) (getLane_lt 8 z.toNat 2) (getLane_lt 8 z.toNat 3)
    (getLane_lt 8 z.toNat 4) (getLane_lt 8 z.toNat 5) (getLane_lt 8 z.toNat 6) (getLane_lt 8 z.toNat 7)

theorem ctzSwar64_odd_zero {x : BitVec 64} (hodd : x &&& 1#64 ≠ 0#64) :
    ctzSwar64 x = 0#64 := by
  have hpos : 0 < x.toNat := by
    cases h0 : x.toNat with
    | zero =>
      exfalso; apply hodd
      have h0eq : x = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
      rw [h0eq]; rfl
    | succ k => omega
  have hmod : x.toNat % 2 = 1 := by
    have h1 : (x &&& 1#64).toNat = x.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    cases hm : x.toNat % 2 with
    | zero => exfalso; apply hodd; apply BitVec.eq_of_toNat_eq; rw [h1, hm]; rfl
    | succ k => have := Nat.mod_lt x.toNat (by decide : 0 < 2); omega
  have hb0Odd : getLane 8 x.toNat 0 % 2 = 1 := by
    rw [getLane8_eq_div_mod, Nat.pow_zero, Nat.div_one]
    have := Nat.div_add_mod x.toNat 256; omega
  have hb0Pos : 0 < getLane 8 x.toNat 0 := by omega
  unfold ctzSwar64
  rw [popcountSwar64_eq_popSum64, evalCtzMask_pack8 hpos]
  unfold ctzMaskFormula
  simp only [hb0Pos, ↓reduceIte, popcnt8_ctz_odd (getLane_lt 8 x.toNat 0) hb0Odd]

private theorem div2_decomp {b : Nat} (hb : b < 256) :
    ∃ r q, r < 2 ∧ q < 128 ∧ b = r + 2 * q :=
  ⟨b % 2, b / 2, Nat.mod_lt b (by decide), by omega, by have := Nat.div_add_mod b 2; omega⟩

private theorem popcnt8_ctz_even_rq {q hi : Nat} (hq : q < 128) (hpos : 0 < q) (hhi : hi < 2) :
    popcnt8 ((255 - (2 * q)) &&& (2 * q - 1)) =
      popcnt8 ((255 - (q + 128 * hi)) &&& (q + 128 * hi - 1)) + 1 := by
  have hev := popcnt8_ctz_even (b := 2 * q) (hi := hi) (by omega) (by omega) (by omega) hhi
  have hdiv : (2 * q) / 2 = q := by omega
  rw [hdiv] at hev
  exact hev

private theorem popcnt8_ctz_odd_rq {q : Nat} (hq : q < 128) :
    popcnt8 ((255 - (1 + 2 * q)) &&& (1 + 2 * q - 1)) = 0 :=
  popcnt8_ctz_odd (by omega) (by omega)

private theorem ctzFormula_shift1
    {b0 b1 b2 b3 b4 b5 b6 b7 r1 r2 r3 r4 r5 r6 r7 q0 q1 q2 q3 q4 q5 q6 q7 : Nat}
    (br1 : r1 < 2) (br2 : r2 < 2) (br3 : r3 < 2) (br4 : r4 < 2)
    (br5 : r5 < 2) (br6 : r6 < 2) (br7 : r7 < 2)
    (bq0 : q0 < 128) (bq1 : q1 < 128) (bq2 : q2 < 128) (bq3 : q3 < 128)
    (bq4 : q4 < 128) (bq5 : q5 < 128) (bq6 : q6 < 128) (bq7 : q7 < 128)
    (d0 : b0 = 2 * q0) (d1 : b1 = r1 + 2 * q1) (d2 : b2 = r2 + 2 * q2)
    (d3 : b3 = r3 + 2 * q3) (d4 : b4 = r4 + 2 * q4) (d5 : b5 = r5 + 2 * q5)
    (d6 : b6 = r6 + 2 * q6) (d7 : b7 = r7 + 2 * q7)
    (hNonZero : 0 < b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) :
    ctzMaskFormula (q0 + 128 * r1) (q1 + 128 * r2) (q2 + 128 * r3) (q3 + 128 * r4)
      (q4 + 128 * r5) (q5 + 128 * r6) (q6 + 128 * r7) q7 + 1 =
    ctzMaskFormula b0 b1 b2 b3 b4 b5 b6 b7 := by
  unfold ctzMaskFormula
  have h128 : popcnt8 ((255 - 128) &&& (128 - 1)) = 7 := by decide
  by_cases g0 : 0 < b0
  · have hq0Pos : 0 < q0 := by omega
    have hy0Pos : 0 < q0 + 128 * r1 := by omega
    simp only [g0, hy0Pos, ↓reduceIte]
    rw [d0, ← popcnt8_ctz_even_rq bq0 hq0Pos br1]
  · have zz0 : q0 = 0 := by omega
    by_cases g1 : 0 < b1
    · by_cases p1 : r1 = 1
      · have hy0 : q0 + 128 * r1 = 128 := by omega
        have hb1_o : b1 = 1 + 2 * q1 := by omega
        simp only [g0, g1, hy0, show 0 < 128 by decide, ↓reduceIte, h128]
        rw [hb1_o, popcnt8_ctz_odd_rq bq1]
      · have hq1Pos : 0 < q1 := by omega
        have hb1_2 : b1 = 2 * q1 := by omega
        have hy0 : ¬ (0 < q0 + 128 * r1) := by omega
        have hy1Pos : 0 < q1 + 128 * r2 := by omega
        simp only [g0, g1, hy0, hy1Pos, ↓reduceIte]
        rw [Nat.add_assoc, hb1_2, ← popcnt8_ctz_even_rq bq1 hq1Pos br2]
    · have hy0 : ¬ (0 < q0 + 128 * r1) := by omega
      have zz1 : q1 = 0 := by omega
      by_cases g2 : 0 < b2
      · by_cases p2 : r2 = 1
        · have hy1 : q1 + 128 * r2 = 128 := by omega
          have hb2_o : b2 = 1 + 2 * q2 := by omega
          simp only [g0, g1, g2, hy0, hy1, show 0 < 128 by decide, ↓reduceIte, h128]
          rw [hb2_o, popcnt8_ctz_odd_rq bq2]
        · have hq2Pos : 0 < q2 := by omega
          have hb2_2 : b2 = 2 * q2 := by omega
          have hy1 : ¬ (0 < q1 + 128 * r2) := by omega
          have hy2Pos : 0 < q2 + 128 * r3 := by omega
          simp only [g0, g1, g2, hy0, hy1, hy2Pos, ↓reduceIte]
          rw [Nat.add_assoc, hb2_2, ← popcnt8_ctz_even_rq bq2 hq2Pos br3]
      · have hy1 : ¬ (0 < q1 + 128 * r2) := by omega
        have zz2 : q2 = 0 := by omega
        by_cases g3 : 0 < b3
        · by_cases p3 : r3 = 1
          · have hy2 : q2 + 128 * r3 = 128 := by omega
            have hb3_o : b3 = 1 + 2 * q3 := by omega
            simp only [g0, g1, g2, g3, hy0, hy1, hy2, show 0 < 128 by decide, ↓reduceIte, h128]
            rw [hb3_o, popcnt8_ctz_odd_rq bq3]
          · have hq3Pos : 0 < q3 := by omega
            have hb3_2 : b3 = 2 * q3 := by omega
            have hy2 : ¬ (0 < q2 + 128 * r3) := by omega
            have hy3Pos : 0 < q3 + 128 * r4 := by omega
            simp only [g0, g1, g2, g3, hy0, hy1, hy2, hy3Pos, ↓reduceIte]
            rw [Nat.add_assoc, hb3_2, ← popcnt8_ctz_even_rq bq3 hq3Pos br4]
        · have hy2 : ¬ (0 < q2 + 128 * r3) := by omega
          have zz3 : q3 = 0 := by omega
          by_cases g4 : 0 < b4
          · by_cases p4 : r4 = 1
            · have hy3 : q3 + 128 * r4 = 128 := by omega
              have hb4_o : b4 = 1 + 2 * q4 := by omega
              simp only [g0, g1, g2, g3, g4, hy0, hy1, hy2, hy3, show 0 < 128 by decide, ↓reduceIte, h128]
              rw [hb4_o, popcnt8_ctz_odd_rq bq4]
            · have hq4Pos : 0 < q4 := by omega
              have hb4_2 : b4 = 2 * q4 := by omega
              have hy3 : ¬ (0 < q3 + 128 * r4) := by omega
              have hy4Pos : 0 < q4 + 128 * r5 := by omega
              simp only [g0, g1, g2, g3, g4, hy0, hy1, hy2, hy3, hy4Pos, ↓reduceIte]
              rw [Nat.add_assoc, hb4_2, ← popcnt8_ctz_even_rq bq4 hq4Pos br5]
          · have hy3 : ¬ (0 < q3 + 128 * r4) := by omega
            have zz4 : q4 = 0 := by omega
            by_cases g5 : 0 < b5
            · by_cases p5 : r5 = 1
              · have hy4 : q4 + 128 * r5 = 128 := by omega
                have hb5_o : b5 = 1 + 2 * q5 := by omega
                simp only [g0, g1, g2, g3, g4, g5, hy0, hy1, hy2, hy3, hy4, show 0 < 128 by decide, ↓reduceIte, h128]
                rw [hb5_o, popcnt8_ctz_odd_rq bq5]
              · have hq5Pos : 0 < q5 := by omega
                have hb5_2 : b5 = 2 * q5 := by omega
                have hy4 : ¬ (0 < q4 + 128 * r5) := by omega
                have hy5Pos : 0 < q5 + 128 * r6 := by omega
                simp only [g0, g1, g2, g3, g4, g5, hy0, hy1, hy2, hy3, hy4, hy5Pos, ↓reduceIte]
                rw [Nat.add_assoc, hb5_2, ← popcnt8_ctz_even_rq bq5 hq5Pos br6]
            · have hy4 : ¬ (0 < q4 + 128 * r5) := by omega
              have zz5 : q5 = 0 := by omega
              by_cases g6 : 0 < b6
              · by_cases p6 : r6 = 1
                · have hy5 : q5 + 128 * r6 = 128 := by omega
                  have hb6_o : b6 = 1 + 2 * q6 := by omega
                  simp only [g0, g1, g2, g3, g4, g5, g6, hy0, hy1, hy2, hy3, hy4, hy5, show 0 < 128 by decide, ↓reduceIte, h128]
                  rw [hb6_o, popcnt8_ctz_odd_rq bq6]
                · have hq6Pos : 0 < q6 := by omega
                  have hb6_2 : b6 = 2 * q6 := by omega
                  have hy5 : ¬ (0 < q5 + 128 * r6) := by omega
                  have hy6Pos : 0 < q6 + 128 * r7 := by omega
                  simp only [g0, g1, g2, g3, g4, g5, g6, hy0, hy1, hy2, hy3, hy4, hy5, hy6Pos, ↓reduceIte]
                  rw [Nat.add_assoc, hb6_2, ← popcnt8_ctz_even_rq bq6 hq6Pos br7]
              · have hy5 : ¬ (0 < q5 + 128 * r6) := by omega
                have zz6 : q6 = 0 := by omega
                have g7 : 0 < b7 := by omega
                by_cases p7 : r7 = 1
                · have hy6 : q6 + 128 * r7 = 128 := by omega
                  have hb7_o : b7 = 1 + 2 * q7 := by omega
                  simp only [g0, g1, g2, g3, g4, g5, g6, hy0, hy1, hy2, hy3, hy4, hy5, hy6, show 0 < 128 by decide, ↓reduceIte, h128]
                  rw [hb7_o, popcnt8_ctz_odd_rq bq7]
                · have hq7Pos : 0 < q7 := by omega
                  have hb7_2 : b7 = 2 * q7 := by omega
                  have hy6 : ¬ (0 < q6 + 128 * r7) := by omega
                  have hev7 := popcnt8_ctz_even_rq bq7 hq7Pos (hi := 0) (by decide)
                  simp only [Nat.mul_zero, Nat.add_zero] at hev7
                  simp only [g0, g1, g2, g3, g4, g5, g6, hy0, hy1, hy2, hy3, hy4, hy5, hy6, ↓reduceIte]
                  rw [Nat.add_assoc, hb7_2, ← hev7]

private theorem pack8_sum_pos {n b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (hn : 0 < n) (heq : n = pack8 b0 b1 b2 b3 b4 b5 b6 b7) :
    0 < b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 := by
  by_cases hsum : b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 = 0
  · have h0 : b0 = 0 := by omega
    have h1 : b1 = 0 := by omega
    have h2 : b2 = 0 := by omega
    have h3 : b3 = 0 := by omega
    have h4 : b4 = 0 := by omega
    have h5 : b5 = 0 := by omega
    have h6 : b6 = 0 := by omega
    have h7 : b7 = 0 := by omega
    rw [h0, h1, h2, h3, h4, h5, h6, h7, show pack8 0 0 0 0 0 0 0 0 = 0 by rfl] at heq
    omega
  · omega

private theorem ctzSwar64_even_helper (x : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (hpos : 0 < x.toNat) (hmod : x.toNat % 2 = 0)
    (hnEq : x.toNat = pack8 b0 b1 b2 b3 b4 b5 b6 b7)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (hb4 : b4 < 256) (hb5 : b5 < 256) (hb6 : b6 < 256) (hb7 : b7 < 256) :
    x >>> 1 ≠ 0#64 ∧
    popSum64 (((~~~(x >>> 1)) &&& ((x >>> 1) - 1#64)).toNat) + 1 =
      ctzMaskFormula b0 b1 b2 b3 b4 b5 b6 b7 := by
  have hyPos : 0 < (x >>> 1).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hyNe : x >>> 1 ≠ 0#64 := by intro h0; rw [h0] at hyPos; simp at hyPos
  obtain ⟨r0, q0, br0, bq0, d0⟩ := div2_decomp hb0
  obtain ⟨r1, q1, br1, bq1, d1⟩ := div2_decomp hb1
  obtain ⟨r2, q2, br2, bq2, d2⟩ := div2_decomp hb2
  obtain ⟨r3, q3, br3, bq3, d3⟩ := div2_decomp hb3
  obtain ⟨r4, q4, br4, bq4, d4⟩ := div2_decomp hb4
  obtain ⟨r5, q5, br5, bq5, d5⟩ := div2_decomp hb5
  obtain ⟨r6, q6, br6, bq6, d6⟩ := div2_decomp hb6
  obtain ⟨r7, q7, br7, bq7, d7⟩ := div2_decomp hb7
  have hr0 : r0 = 0 := by
    have : x.toNat % 2 = r0 := by rw [hnEq, d0]; dsimp [pack8]; omega
    omega
  have hd0' : b0 = 2 * q0 := by omega
  have hyPack : (x >>> 1).toNat = pack8 (q0 + 128 * r1) (q1 + 128 * r2) (q2 + 128 * r3)
      (q3 + 128 * r4) (q4 + 128 * r5) (q5 + 128 * r6) (q6 + 128 * r7) q7 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 by rfl,
      hnEq, d0, d1, d2, d3, d4, d5, d6, d7]
    have hsplit : ∀ a0 c0 a1 c1 a2 c2 a3 c3 a4 c4 a5 c5 a6 c6 a7 c7 : Nat,
        pack8 (a0 + 2 * c0) (a1 + 2 * c1) (a2 + 2 * c2) (a3 + 2 * c3)
          (a4 + 2 * c4) (a5 + 2 * c5) (a6 + 2 * c6) (a7 + 2 * c7) =
        a0 + 2 * pack8 (c0 + 128 * a1) (c1 + 128 * a2) (c2 + 128 * a3)
          (c3 + 128 * a4) (c4 + 128 * a5) (c5 + 128 * a6) (c6 + 128 * a7) c7 := by
      intros; dsimp [pack8]; omega
    rw [hsplit, div_mod_2_step br0]
  refine ⟨hyNe, ?_⟩
  rw [ctzMask_pack8_helper (x >>> 1)
    (q0 + 128 * r1) (q1 + 128 * r2) (q2 + 128 * r3) (q3 + 128 * r4)
    (q4 + 128 * r5) (q5 + 128 * r6) (q6 + 128 * r7) q7
    hyPos hyPack
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact ctzFormula_shift1 br1 br2 br3 br4 br5 br6 br7
    bq0 bq1 bq2 bq3 bq4 bq5 bq6 bq7
    hd0' d1 d2 d3 d4 d5 d6 d7
    (pack8_sum_pos hpos hnEq)

/-- **Pure-Kernel Trailing-Zeros Shift Step Identity** (`0 bv_decide`):
for every nonzero even `x : BitVec 64` (`x &&& 1#64 = 0#64`), `x >>> 1 ≠ 0#64` and
`ctzSwar64 (x >>> 1) + 1#64 = ctzSwar64 x`. -/
theorem ctzSwar64_even_step {x : BitVec 64} (hx : x ≠ 0#64) (heven : x &&& 1#64 = 0#64) :
    x >>> 1 ≠ 0#64 ∧
    popSum64 (((~~~(x >>> 1)) &&& ((x >>> 1) - 1#64)).toNat) + 1 =
      popSum64 (((~~~x) &&& (x - 1#64)).toNat) ∧
    ctzSwar64 (x >>> 1) + 1#64 = ctzSwar64 x := by
  have hpos : 0 < x.toNat := by
    cases h0 : x.toNat with
    | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hx
    | succ k => omega
  have hmod : x.toNat % 2 = 0 := by
    have h1 := congrArg BitVec.toNat heven
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at h1
    simpa using h1
  obtain ⟨hyNe, hPop⟩ :=
    ctzSwar64_even_helper x
      (getLane 8 x.toNat 0) (getLane 8 x.toNat 1) (getLane 8 x.toNat 2) (getLane 8 x.toNat 3)
      (getLane 8 x.toNat 4) (getLane 8 x.toNat 5) (getLane 8 x.toNat 6) (getLane 8 x.toNat 7)
      hpos hmod (nat64_eq_pack8 x.isLt)
      (getLane_lt 8 x.toNat 0) (getLane_lt 8 x.toNat 1) (getLane_lt 8 x.toNat 2) (getLane_lt 8 x.toNat 3)
      (getLane_lt 8 x.toNat 4) (getLane_lt 8 x.toNat 5) (getLane_lt 8 x.toNat 6) (getLane_lt 8 x.toNat 7)
  rw [← evalCtzMask_pack8 hpos] at hPop
  refine ⟨hyNe, hPop, ?_⟩
  unfold ctzSwar64
  rw [popcountSwar64_eq_popSum64, popcountSwar64_eq_popSum64, ← BitVec.ofNat_add, hPop]

/-! ## 2. Pure-Kernel 4-Bit Parallel `𝔽₂`-Basis Shift-XOR Algebra -/

private theorem clamp_idem (sTy : ScalarTy) (x : BitVec 64) :
    sTy.clamp (sTy.clamp x) = sTy.clamp x := by
  unfold ScalarTy.clamp; rw [BitVec.and_assoc, BitVec.and_self]

private theorem clamp_xor (sTy : ScalarTy) (a b : BitVec 64) :
    sTy.clamp (a ^^^ b) = sTy.clamp a ^^^ sTy.clamp b := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  unfold ScalarTy.clamp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases sTy.mask64.getLsbD i <;> rfl

private theorem clamp_zero (sTy : ScalarTy) : sTy.clamp 0#64 = 0#64 := by
  unfold ScalarTy.clamp; exact BitVec.zero_and

private theorem mask32_getLsbD (j : Nat) :
    (ScalarTy.i32.mask64).getLsbD j = decide (j < 32) := by
  by_cases h32 : j < 32
  · simp only [h32, decide_true]
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | decide | omega
  · simp only [h32, decide_false]
    have hlt : (ScalarTy.i32.mask64).toNat < 2 ^ j :=
      Nat.lt_of_lt_of_le (by decide : (ScalarTy.i32.mask64).toNat < 2 ^ 32)
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.testBit_lt_two_pow hlt

private theorem clamp_ushr (sTy : ScalarTy) (x : BitVec 64) (k : Nat)
    (hs : sTy = .i32 ∨ sTy = .i64) :
    sTy.clamp ((sTy.clamp x) >>> k) = (sTy.clamp x) >>> k := by
  rcases hs with rfl | rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    unfold ScalarTy.clamp
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask32_getLsbD]
    by_cases h32 : i < 32
    · simp [h32]
    · have hk32 : ¬ (k + i < 32) := by omega
      simp [h32, hk32]
  · exact clamp64 _

private theorem lsb_and1_eq (z : BitVec 64) : ((z &&& 1#64) == 1#64) = z.getLsbD 0 := by
  cases hz : z.getLsbD 0
  · apply Bool.eq_false_of_ne_true; intro heq
    have ht : (z &&& 1#64).getLsbD 0 = (1#64 : BitVec 64).getLsbD 0 :=
      congrArg (fun w : BitVec 64 => w.getLsbD 0) (beq_iff_eq.mp heq)
    rw [BitVec.getLsbD_and, hz, Bool.false_and] at ht
    exact absurd ht (by decide)
  · apply beq_iff_eq.mpr
    apply BitVec.eq_of_getLsbD_eq; intro i _
    cases i with
    | zero => rw [BitVec.getLsbD_and, hz]; rfl
    | succ k =>
      have hfalse : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
        have hlt : (1#64 : BitVec 64).toNat < 2 ^ (k + 1) :=
          Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.testBit_lt_two_pow hlt
      rw [BitVec.getLsbD_and, hfalse, Bool.and_false]

private theorem lsb_xor_eq (a b : BitVec 64) :
    (((a ^^^ b) &&& 1#64) == 1#64) = (((a &&& 1#64) == 1#64) != ((b &&& 1#64) == 1#64)) := by
  rw [lsb_and1_eq, lsb_and1_eq, lsb_and1_eq, BitVec.getLsbD_xor]

theorem f2ShiftXorStep_zero (sTy : ScalarTy) (poly : BitVec 64) :
    f2ShiftXorStep sTy poly 0#64 = 0#64 := by
  unfold f2ShiftXorStep
  simp [clamp_zero]

theorem f2ShiftXorStep_clamp (sTy : ScalarTy) (poly s : BitVec 64) :
    f2ShiftXorStep sTy poly (sTy.clamp s) = f2ShiftXorStep sTy poly s := by
  unfold f2ShiftXorStep; rw [clamp_idem]

/-- **`𝔽₂`-Linearity of `f2ShiftXorStep`** across `.i32` and `.i64` (`0 bv_decide`). -/
theorem f2ShiftXorStep_xor (sTy : ScalarTy) (poly a b : BitVec 64) :
    f2ShiftXorStep sTy poly (a ^^^ b) =
      f2ShiftXorStep sTy poly a ^^^ f2ShiftXorStep sTy poly b := by
  unfold f2ShiftXorStep
  dsimp only
  simp only [clamp_xor, BitVec.ushiftRight_xor_distrib, lsb_xor_eq, clamp_idem]
  generalize (sTy.clamp a &&& 1#64 == 1#64) = ba
  generalize (sTy.clamp b &&& 1#64 == 1#64) = bb
  generalize sTy.clamp ((sTy.clamp a) >>> 1) = sa
  generalize sTy.clamp ((sTy.clamp b) >>> 1) = sb
  generalize sTy.clamp poly = cp
  cases ba <;> cases bb
  · rfl
  · change (sa ^^^ sb) ^^^ cp = sa ^^^ (sb ^^^ cp)
    rw [BitVec.xor_assoc]
  · change (sa ^^^ sb) ^^^ cp = (sa ^^^ cp) ^^^ sb
    rw [BitVec.xor_assoc, BitVec.xor_comm sb cp, ← BitVec.xor_assoc]
  · change sa ^^^ sb = (sa ^^^ cp) ^^^ (sb ^^^ cp)
    rw [BitVec.xor_assoc sa cp, BitVec.xor_comm cp (sb ^^^ cp),
      BitVec.xor_assoc sb cp cp, BitVec.xor_self, BitVec.xor_zero]

theorem f2ShiftXorStep4_xor (sTy : ScalarTy) (poly a b : BitVec 64) :
    f2ShiftXorStep4 sTy poly (a ^^^ b) =
      f2ShiftXorStep4 sTy poly a ^^^ f2ShiftXorStep4 sTy poly b := by
  unfold f2ShiftXorStep4
  rw [f2ShiftXorStep_xor, f2ShiftXorStep_xor, f2ShiftXorStep_xor, f2ShiftXorStep_xor]

theorem f2ShiftXorStep4_zero (sTy : ScalarTy) (poly : BitVec 64) :
    f2ShiftXorStep4 sTy poly 0#64 = 0#64 := by
  unfold f2ShiftXorStep4
  rw [f2ShiftXorStep_zero, f2ShiftXorStep_zero, f2ShiftXorStep_zero, f2ShiftXorStep_zero]

private theorem neg_mask_bit_term (sTy : ScalarTy) (c b : BitVec 64)
    (hc : sTy.clamp c = c) (hb : b = 0#64 ∨ b = 1#64) :
    sTy.clamp ((sTy.clamp (-b)) &&& c) = if b = 1#64 then c else 0#64 := by
  rcases hb with rfl | rfl
  · have h0 : (-0#64 : BitVec 64) = 0#64 := by decide
    rw [h0, clamp_zero, BitVec.zero_and, clamp_zero]; simp
  · have hneg1 : (-1#64 : BitVec 64) = BitVec.allOnes 64 := by decide
    rw [hneg1]
    simp only [↓reduceIte]
    rw [← hc]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold ScalarTy.clamp
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi, decide_true]
    cases c.getLsbD i <;> cases sTy.mask64.getLsbD i <;> rfl

private theorem clamp_f2ShiftXorStep (sTy : ScalarTy) (poly z : BitVec 64) :
    sTy.clamp (f2ShiftXorStep sTy poly z) = f2ShiftXorStep sTy poly z := by
  unfold f2ShiftXorStep; dsimp only
  split <;> exact clamp_idem sTy _

private theorem and1_dichotomy (z : BitVec 64) : (z &&& 1#64) = 0#64 ∨ (z &&& 1#64) = 1#64 := by
  cases hz : z.getLsbD 0
  · left; apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [BitVec.getLsbD_zero]
    cases i with
    | zero => rw [BitVec.getLsbD_and, hz, Bool.false_and]
    | succ k =>
      have hfalse : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
        have hlt : (1#64 : BitVec 64).toNat < 2 ^ (k + 1) :=
          Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.testBit_lt_two_pow hlt
      rw [BitVec.getLsbD_and, hfalse, Bool.and_false]
  · right; exact beq_iff_eq.mp ((lsb_and1_eq z).trans hz)

private theorem low4_xor_decomp (w : BitVec 64) :
    w = ((w >>> 4) <<< 4) ^^^
      (((if (w &&& 1#64) = 1#64 then 1#64 else 0#64) ^^^
        (if ((w >>> 1) &&& 1#64) = 1#64 then 2#64 else 0#64)) ^^^
       ((if ((w >>> 2) &&& 1#64) = 1#64 then 4#64 else 0#64) ^^^
        (if ((w >>> 3) &&& 1#64) = 1#64 then 8#64 else 0#64))) := by
  have heq1 : ∀ z : BitVec 64, ((z &&& 1#64) = 1#64) ↔ z.getLsbD 0 = true := fun z => by
    rw [← beq_iff_eq, lsb_and1_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [heq1, BitVec.getLsbD_ushiftRight, Nat.add_zero,
    BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  by_cases h4 : i < 4
  · rcases i with _ | _ | _ | _ | i <;> try omega
    · simp only [show decide (0 < 64) = true by rfl, show (!decide (0 < 4)) = false by rfl,
        Bool.true_and, Bool.false_and]
      cases w.getLsbD 0 <;> cases w.getLsbD 1 <;> cases w.getLsbD 2 <;> cases w.getLsbD 3 <;> decide
    · simp only [show decide (1 < 64) = true by rfl, show (!decide (1 < 4)) = false by rfl,
        Bool.true_and, Bool.false_and]
      cases w.getLsbD 0 <;> cases w.getLsbD 1 <;> cases w.getLsbD 2 <;> cases w.getLsbD 3 <;> decide
    · simp only [show decide (2 < 64) = true by rfl, show (!decide (2 < 4)) = false by rfl,
        Bool.true_and, Bool.false_and]
      cases w.getLsbD 0 <;> cases w.getLsbD 1 <;> cases w.getLsbD 2 <;> cases w.getLsbD 3 <;> decide
    · simp only [show decide (3 < 64) = true by rfl, show (!decide (3 < 4)) = false by rfl,
        Bool.true_and, Bool.false_and]
      cases w.getLsbD 0 <;> cases w.getLsbD 1 <;> cases w.getLsbD 2 <;> cases w.getLsbD 3 <;> decide
  · have hge4 : 4 ≤ i := by omega
    have hz16 : ∀ (v : BitVec 64), v.toNat < 16 → v.getLsbD i = false := fun v hv =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
        (Nat.pow_le_pow_right (n := 2) (by decide) hge4))
    have e0f : (if w.getLsbD 0 = true then (1#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases w.getLsbD 0 <;> exact hz16 _ (by decide)
    have e1f : (if w.getLsbD 1 = true then (2#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases w.getLsbD 1 <;> exact hz16 _ (by decide)
    have e2f : (if w.getLsbD 2 = true then (4#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases w.getLsbD 2 <;> exact hz16 _ (by decide)
    have e3f : (if w.getLsbD 3 = true then (8#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases w.getLsbD 3 <;> exact hz16 _ (by decide)
    rw [e0f, e1f, e2f, e3f]
    simp [h4, hi, show 4 + (i - 4) = i by omega]

private theorem bv_ushr_ushr (w : BitVec 64) (a b : Nat) :
    (w >>> a) >>> b = w >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight, Nat.add_assoc]

/-- **4-Bit `𝔽₂`-Basis Step Identity** (`0 bv_decide`):
for `sTy ∈ {.i32, .i64}` and every `poly s : BitVec 64` with `sc := sTy.clamp s`,
`f2ShiftXorStep4 sTy poly sc` equals the 4-basis XOR decomposition (from which
`f2ShiftXorStep4_select_chain` derives the sequential `PrimOp.select` spine emitted by
`buildF2ShiftXor4Loop`). -/
theorem f2ShiftXorStep4_basis (sTy : ScalarTy) (poly s : BitVec 64)
    (hs : sTy = .i32 ∨ sTy = .i64) :
    let sc := sTy.clamp s
    let c0 := sTy.clamp (f2ShiftXorStep4 sTy poly 1#64)
    let c1 := sTy.clamp (f2ShiftXorStep4 sTy poly 2#64)
    let c2 := sTy.clamp (f2ShiftXorStep4 sTy poly 4#64)
    let c3 := sTy.clamp (f2ShiftXorStep4 sTy poly 8#64)
    let hi := sTy.clamp (sc >>> 4)
    let b0 := sTy.clamp (sc &&& 1#64)
    let b1 := sTy.clamp ((sTy.clamp (sc >>> 1)) &&& 1#64)
    let b2 := sTy.clamp ((sTy.clamp (sc >>> 2)) &&& 1#64)
    let b3 := sTy.clamp ((sTy.clamp (sc >>> 3)) &&& 1#64)
    let t0 := sTy.clamp ((sTy.clamp (-b0)) &&& c0)
    let t1 := sTy.clamp ((sTy.clamp (-b1)) &&& c1)
    let t2 := sTy.clamp ((sTy.clamp (-b2)) &&& c2)
    let t3 := sTy.clamp ((sTy.clamp (-b3)) &&& c3)
    sTy.clamp (hi ^^^ ((t0 ^^^ t1) ^^^ (t2 ^^^ t3))) = f2ShiftXorStep4 sTy poly sc := by
  dsimp only
  let sc := sTy.clamp s
  have hclStep4 : ∀ z, sTy.clamp (f2ShiftXorStep4 sTy poly z) = f2ShiftXorStep4 sTy poly z :=
    fun z => clamp_f2ShiftXorStep sTy poly _
  rw [hclStep4 1#64, hclStep4 2#64, hclStep4 4#64, hclStep4 8#64]
  rw [clamp_ushr sTy s 1 hs, clamp_ushr sTy s 2 hs, clamp_ushr sTy s 3 hs, clamp_ushr sTy s 4 hs]
  have hcl1 : ∀ z : BitVec 64, sTy.clamp (z &&& 1#64) = z &&& 1#64 := by
    intro z; rcases hs with rfl | rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      unfold ScalarTy.clamp
      simp only [BitVec.getLsbD_and, mask32_getLsbD]
      cases i with
      | zero => simp
      | succ k =>
        have hfalse : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
          have hlt : (1#64 : BitVec 64).toNat < 2 ^ (k + 1) :=
            Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          exact Nat.testBit_lt_two_pow hlt
        simp [hfalse]
    · exact clamp64 _
  change sTy.clamp ((sc >>> 4) ^^^
    ((sTy.clamp ((sTy.clamp (-(sTy.clamp (sc &&& 1#64)))) &&& f2ShiftXorStep4 sTy poly 1#64) ^^^
      sTy.clamp ((sTy.clamp (-(sTy.clamp ((sc >>> 1) &&& 1#64)))) &&& f2ShiftXorStep4 sTy poly 2#64)) ^^^
     (sTy.clamp ((sTy.clamp (-(sTy.clamp ((sc >>> 2) &&& 1#64)))) &&& f2ShiftXorStep4 sTy poly 4#64) ^^^
      sTy.clamp ((sTy.clamp (-(sTy.clamp ((sc >>> 3) &&& 1#64)))) &&& f2ShiftXorStep4 sTy poly 8#64)))) =
    f2ShiftXorStep4 sTy poly sc
  rw [hcl1 sc, hcl1 (sc >>> 1), hcl1 (sc >>> 2), hcl1 (sc >>> 3)]
  rw [neg_mask_bit_term sTy _ (sc &&& 1#64) (hclStep4 1#64) (and1_dichotomy sc),
    neg_mask_bit_term sTy _ ((sc >>> 1) &&& 1#64) (hclStep4 2#64) (and1_dichotomy (sc >>> 1)),
    neg_mask_bit_term sTy _ ((sc >>> 2) &&& 1#64) (hclStep4 4#64) (and1_dichotomy (sc >>> 2)),
    neg_mask_bit_term sTy _ ((sc >>> 3) &&& 1#64) (hclStep4 8#64) (and1_dichotomy (sc >>> 3))]
  let hi4 := (sc >>> 4) <<< 4
  let e0 : BitVec 64 := if (sc &&& 1#64) = 1#64 then 1#64 else 0#64
  let e1 : BitVec 64 := if ((sc >>> 1) &&& 1#64) = 1#64 then 2#64 else 0#64
  let e2 : BitVec 64 := if ((sc >>> 2) &&& 1#64) = 1#64 then 4#64 else 0#64
  let e3 : BitVec 64 := if ((sc >>> 3) &&& 1#64) = 1#64 then 8#64 else 0#64
  have hDecomp : sc = hi4 ^^^ ((e0 ^^^ e1) ^^^ (e2 ^^^ e3)) := low4_xor_decomp sc
  have hHiStep4 : f2ShiftXorStep4 sTy poly hi4 = sc >>> 4 := by
    have hclHi4 : sTy.clamp hi4 = hi4 := by
      rcases hs with rfl | rfl
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h32 : i < 32
        · unfold ScalarTy.clamp
          rw [BitVec.getLsbD_and, mask32_getLsbD, decide_eq_true h32, Bool.and_true]
        · have hscFalse : sc.getLsbD i = false := by
            dsimp [sc]; unfold ScalarTy.clamp
            rw [BitVec.getLsbD_and, mask32_getLsbD, decide_eq_false h32, Bool.and_false]
          have hhi4False : hi4.getLsbD i = false := by
            dsimp [hi4]
            rw [BitVec.getLsbD_shiftLeft]
            have hnot : ¬ (i < 4) := by omega
            simp only [hi, decide_true, hnot, decide_false, Bool.not_false, Bool.true_and,
              BitVec.getLsbD_ushiftRight]
            rw [show 4 + (i - 4) = i by omega]
            exact hscFalse
          unfold ScalarTy.clamp; rw [BitVec.getLsbD_and, hhi4False, Bool.false_and]
      · exact clamp64 _
    have hlsb : ∀ k < 4, ((hi4 >>> k) &&& 1#64 == 1#64) = false := by
      intro k hk
      apply beq_eq_false_iff_ne.mpr; intro he
      have ht := congrArg (·.getLsbD 0) he
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        show (1#64 : BitVec 64).getLsbD 0 = true by decide, Bool.and_true] at ht
      dsimp [hi4] at ht
      rw [BitVec.getLsbD_shiftLeft] at ht
      simp [hk] at ht
    have hclSh : ∀ k, sTy.clamp (hi4 >>> k) = hi4 >>> k := fun k => by
      rw [← hclHi4, clamp_ushr sTy hi4 k hs]
    have hs1 : f2ShiftXorStep sTy poly hi4 = hi4 >>> 1 := by
      unfold f2ShiftXorStep; dsimp only
      have h0 := hlsb 0 (by decide); rw [BitVec.ushiftRight_zero] at h0
      simp only [hclHi4, h0, Bool.false_eq_true, ↓reduceIte, hclSh 1]
    have hs2 : f2ShiftXorStep sTy poly (hi4 >>> 1) = hi4 >>> 2 := by
      unfold f2ShiftXorStep; dsimp only
      simp only [hclSh 1, hlsb 1 (by decide), Bool.false_eq_true, ↓reduceIte]
      rw [bv_ushr_ushr, show 1 + 1 = 2 by rfl, hclSh 2]
    have hs3 : f2ShiftXorStep sTy poly (hi4 >>> 2) = hi4 >>> 3 := by
      unfold f2ShiftXorStep; dsimp only
      simp only [hclSh 2, hlsb 2 (by decide), Bool.false_eq_true, ↓reduceIte]
      rw [bv_ushr_ushr, show 2 + 1 = 3 by rfl, hclSh 3]
    have hs4 : f2ShiftXorStep sTy poly (hi4 >>> 3) = hi4 >>> 4 := by
      unfold f2ShiftXorStep; dsimp only
      simp only [hclSh 3, hlsb 3 (by decide), Bool.false_eq_true, ↓reduceIte]
      rw [bv_ushr_ushr, show 3 + 1 = 4 by rfl, hclSh 4]
    unfold f2ShiftXorStep4
    rw [hs1, hs2, hs3, hs4]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp [hi4]
    simp only [BitVec.getLsbD_ushiftRight]
    by_cases hi60 : i < 60
    · have h4 : 4 + i < 64 := by omega
      rw [BitVec.getLsbD_shiftLeft]
      simp [h4, BitVec.getLsbD_ushiftRight]
    · have hge : 64 ≤ 4 + i := by omega
      rw [BitVec.getLsbD_of_ge _ _ hge, BitVec.getLsbD_of_ge _ _ hge]
  have he0Step : (if (sc &&& 1#64) = 1#64 then f2ShiftXorStep4 sTy poly 1#64 else 0#64) =
      f2ShiftXorStep4 sTy poly e0 := by
    by_cases h : (sc &&& 1#64) = 1#64 <;> simp [e0, h, f2ShiftXorStep4_zero]
  have he1Step : (if ((sc >>> 1) &&& 1#64) = 1#64 then f2ShiftXorStep4 sTy poly 2#64 else 0#64) =
      f2ShiftXorStep4 sTy poly e1 := by
    by_cases h : ((sc >>> 1) &&& 1#64) = 1#64 <;> simp [e1, h, f2ShiftXorStep4_zero]
  have he2Step : (if ((sc >>> 2) &&& 1#64) = 1#64 then f2ShiftXorStep4 sTy poly 4#64 else 0#64) =
      f2ShiftXorStep4 sTy poly e2 := by
    by_cases h : ((sc >>> 2) &&& 1#64) = 1#64 <;> simp [e2, h, f2ShiftXorStep4_zero]
  have he3Step : (if ((sc >>> 3) &&& 1#64) = 1#64 then f2ShiftXorStep4 sTy poly 8#64 else 0#64) =
      f2ShiftXorStep4 sTy poly e3 := by
    by_cases h : ((sc >>> 3) &&& 1#64) = 1#64 <;> simp [e3, h, f2ShiftXorStep4_zero]
  rw [he0Step, he1Step, he2Step, he3Step, ← hHiStep4,
    ← f2ShiftXorStep4_xor, ← f2ShiftXorStep4_xor, ← f2ShiftXorStep4_xor, ← f2ShiftXorStep4_xor,
    ← hDecomp, hclStep4 sc]

/-- Chained `PrimOp.select` corollary of `f2ShiftXorStep4_basis` (`0 bv_decide`):
sequential conditional XOR accumulation (`cmov`/`csel` spine, avoiding 4-lane AVX-512 SLP
domain crossings) computes the exact same `f2ShiftXorStep4 sTy poly sc` value. -/
theorem f2ShiftXorStep4_select_chain (sTy : ScalarTy) (poly s : BitVec 64)
    (hs : sTy = .i32 ∨ sTy = .i64) :
    let sc := sTy.clamp s
    let c0 := sTy.clamp (f2ShiftXorStep4 sTy poly 1#64)
    let c1 := sTy.clamp (f2ShiftXorStep4 sTy poly 2#64)
    let c2 := sTy.clamp (f2ShiftXorStep4 sTy poly 4#64)
    let c3 := sTy.clamp (f2ShiftXorStep4 sTy poly 8#64)
    let hi := sTy.clamp (sc >>> 4)
    let b0 := sTy.clamp (sc &&& 1#64)
    let b1 := sTy.clamp ((sTy.clamp (sc >>> 1)) &&& 1#64)
    let b2 := sTy.clamp ((sTy.clamp (sc >>> 2)) &&& 1#64)
    let b3 := sTy.clamp ((sTy.clamp (sc >>> 3)) &&& 1#64)
    let a1 := if sTy.clamp b0 != 0#64 then sTy.clamp (hi ^^^ c0) else sTy.clamp hi
    let a2 := if sTy.clamp b1 != 0#64 then sTy.clamp (a1 ^^^ c1) else sTy.clamp a1
    let a3 := if sTy.clamp b2 != 0#64 then sTy.clamp (a2 ^^^ c2) else sTy.clamp a2
    let a4 := if sTy.clamp b3 != 0#64 then sTy.clamp (a3 ^^^ c3) else sTy.clamp a3
    a4 = f2ShiftXorStep4 sTy poly sc := by
  dsimp only
  rw [← f2ShiftXorStep4_basis sTy poly s hs]
  have hb0 : (sTy.clamp s &&& 1#64) = 0#64 ∨ (sTy.clamp s &&& 1#64) = 1#64 := and1_dichotomy _
  have hb1 : (sTy.clamp (sTy.clamp s >>> 1) &&& 1#64) = 0#64 ∨ (sTy.clamp (sTy.clamp s >>> 1) &&& 1#64) = 1#64 :=
    and1_dichotomy _
  have hb2 : (sTy.clamp (sTy.clamp s >>> 2) &&& 1#64) = 0#64 ∨ (sTy.clamp (sTy.clamp s >>> 2) &&& 1#64) = 1#64 :=
    and1_dichotomy _
  have hb3 : (sTy.clamp (sTy.clamp s >>> 3) &&& 1#64) = 0#64 ∨ (sTy.clamp (sTy.clamp s >>> 3) &&& 1#64) = 1#64 :=
    and1_dichotomy _
  generalize (sTy.clamp s >>> 4) = hi0
  generalize (f2ShiftXorStep4 sTy poly 1#64) = k0
  generalize (f2ShiftXorStep4 sTy poly 2#64) = k1
  generalize (f2ShiftXorStep4 sTy poly 4#64) = k2
  generalize (f2ShiftXorStep4 sTy poly 8#64) = k3
  rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;>
    rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3 <;>
    rcases hs with rfl | rfl
  all_goals
    rw [h0, h1, h2, h3]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold ScalarTy.clamp
    simp only [show (0#64 &&& ScalarTy.i32.mask64) = 0#64 by decide,
      show (0#64 &&& ScalarTy.i64.mask64) = 0#64 by decide,
      show (1#64 &&& ScalarTy.i32.mask64) = 1#64 by decide,
      show (1#64 &&& ScalarTy.i64.mask64) = 1#64 by decide,
      show (-0#64 &&& ScalarTy.i32.mask64) = 0#64 by decide,
      show (-0#64 &&& ScalarTy.i64.mask64) = 0#64 by decide,
      show (-1#64 &&& ScalarTy.i32.mask64) = ScalarTy.i32.mask64 by decide,
      show (-1#64 &&& ScalarTy.i64.mask64) = ScalarTy.i64.mask64 by decide,
      show ((0#64 : BitVec 64) != 0#64) = false by decide,
      show ((1#64 : BitVec 64) != 0#64) = true by decide,
      Bool.false_eq_true, ↓reduceIte,
      BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases hi0.getLsbD i <;> cases k0.getLsbD i <;> cases k1.getLsbD i <;>
      cases k2.getLsbD i <;> cases k3.getLsbD i <;>
      first
      | (cases ScalarTy.i32.mask64.getLsbD i <;> rfl)
      | (cases ScalarTy.i64.mask64.getLsbD i <;> rfl)

/-- **Two-Sided `FALSE_GOAL` Regression**: adding an unconditional constant `^^^ poly` on
both branches (`g(s) = (s >>> 1) ^^^ poly`) breaks `g(a ^^^ b) = g(a) ^^^ g(b)` at `a = 0, b = 0`. -/
theorem false_goal_f2ShiftXor_affineConst_nonLinear_refuted :
    let g := fun (s : BitVec 64) => (s >>> 1) ^^^ 0x82F63B78#64
    f2ShiftXorStep .i32 0x82F63B78#64 (1#64 ^^^ 2#64) =
      (f2ShiftXorStep .i32 0x82F63B78#64 1#64 ^^^ f2ShiftXorStep .i32 0x82F63B78#64 2#64) ∧
    g (0#64 ^^^ 0#64) ≠ (g 0#64 ^^^ g 0#64) := by
  refine ⟨f2ShiftXorStep_xor .i32 0x82F63B78#64 1#64 2#64, by decide⟩

end LeanNative.Proofs.Passes.Wave12SimdRules
