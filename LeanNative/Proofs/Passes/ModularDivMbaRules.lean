import LeanNative.Analysis.ModularDiv
import LeanNative.Analysis.AiPcc
import LeanNative.Proofs.Passes.WordClamp
import LeanNative.Proofs.Passes.Tnum64Proofs
import LeanNative.Transform.CongruenceDag

/-!
# 2-Adic Hensel Inverses, Divisionless Arithmetic & Mixed Boolean-Arithmetic Families
(`LeanNative.Proofs.Passes.ModularDivMbaRules`)

Pure-kernel (`0 sorry`, `0 bv_decide`, `0 native_decide`) parameterized theorem families
unifying modular arithmetic and Mixed Boolean-Arithmetic across `BitVec w`, `ScalarTy.clamp`
(`LNIR0` `WordPeephole`), `IntWidth` `clampWidth` (`CongruenceDag` / `DagLand`), and `Loop.Exp`:

1. **2-Adic Hensel Newton–Raphson Multiplicative Inverse (`inv2Adic_mul_right`)**:
   For every width `w ≤ 512` and odd `d : BitVec w` (`d.toNat % 2 = 1`),
   `d * inv2Adic d = BitVec.ofNat w 1` (and `inv2Adic d * d = BitVec.ofNat w 1`), yielding exact
   unsigned division `x % d = 0 → x / d = x * inv2Adic d`.
2. **Granlund–Montgomery Exact Constant Divisibility (`urem_eq_zero_iff_ror_mul_inv_ule`)**:
   For every `1 ≤ w ≤ 512` and every `d ≠ 0#w`, decomposing `k = ctzWidth d` and `d_odd = d >>> k`:
   `x % d = 0#w ↔ (x.rotateRight k * inv2Adic d_odd).ule (BitVec.allOnes w / d) = true`,
   plus the odd-divisor specialization (`k = 0`) and `Loop.Exp` `optLoopExp_eval` soundness.
3. **Universal Ceil-Reciprocal & Lemire Direct-Remainder Families**:
   `ceilRecip_div_eq`, `lemire_direct_mod_eq`, and `lemire_direct_dvd_iff` for all `(x, d, M, S)`
   satisfying `0 < d ∧ S ≤ M * d ∧ (M * d - S) * x < S`.
4. **Universal Mixed Boolean-Arithmetic (MBA) Carry & Disjoint `Tnum64` Families**:
   `mba_or_add_and : (x ||| y) + (x &&& y) = x + y`,
   `mba_xor_add_shl_and : (x ^^^ y) + ((x &&& y) <<< 1) = x + y`,
   `mba_neg_eq_not_add_one : -x = ~~~x + 1#w`, and `Tnum64.andDisjoint` bridges
   `x + y = x ||| y` and `x ||| y = x ^^^ y`.
5. **Two-Sided `FALSE_GOAL` Refutation Mutants**:
   - `false_goal_even_div_odd_bound_refuted`: `maxVal / d_odd` fails at `(w = 8, d = 2, x = 1)`.
   - `false_goal_mba_shl_i1_poison_refuted`: at `.i1`, `((x & y) << 1)` is `.poison` in LLVM
     two-polarity `VeIRWord`, refuting `.eqExact` MBA shift at width `1`.
   - `false_goal_ceilRecip_over_bound_refuted`: violating `(M * d - S) * x < S` falsifies quotient.
-/

namespace LeanNative.Proofs.Passes.ModularDivMbaRules

open LeanNative.IR
open LeanNative.Analysis
open LeanNative.Analysis.ModularDiv
open LeanNative.Backend.TargetIR
open LeanNative.Backend.VeIRValidator
open LeanNative.Transform.CongruenceDag
open LeanNative.Proofs.Passes.WordClamp

/-! ## 1. Universal `Nat` & `BitVec w` Mixed Boolean-Arithmetic (MBA) Carry Identities -/

private theorem nat_lor_mod_two (a b : Nat) :
    (a ||| b) % 2 = if a % 2 = 1 ∨ b % 2 = 1 then 1 else 0 := by
  have h0 := Nat.testBit_zero (a ||| b)
  rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero] at h0
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have h0' : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases h0' with hc | hc <;>
    simp_all

private theorem nat_land_mod_two (a b : Nat) :
    (a &&& b) % 2 = if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0 := by
  have h0 := Nat.testBit_zero (a &&& b)
  rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have h0' : (a &&& b) % 2 = 0 ∨ (a &&& b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases h0' with hc | hc <;>
    simp_all

private theorem nat_lxor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h0 := Nat.testBit_zero (a ^^^ b)
  rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero] at h0
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have h0' : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases h0' with hc | hc <;>
    simp_all

private theorem nat_div2_testBit (x i : Nat) : (x / 2).testBit i = x.testBit (i + 1) := by
  have h1 : x / 2 = x >>> 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [h1, Nat.testBit_shiftRight, Nat.add_comm 1 i]

private theorem nat_bitwise_div_two (a b : Nat) :
    (a ||| b) / 2 = (a / 2) ||| (b / 2) ∧
      (a &&& b) / 2 = (a / 2) &&& (b / 2) ∧
      (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, Nat.eq_of_testBit_eq fun i => ?_,
    Nat.eq_of_testBit_eq fun i => ?_⟩
  · rw [nat_div2_testBit, Nat.testBit_or, Nat.testBit_or, nat_div2_testBit, nat_div2_testBit]
  · rw [nat_div2_testBit, Nat.testBit_and, Nat.testBit_and, nat_div2_testBit, nat_div2_testBit]
  · rw [nat_div2_testBit, Nat.testBit_xor, Nat.testBit_xor, nat_div2_testBit, nat_div2_testBit]

/-- Universal `Nat` MBA identity: `(a ||| b) + (a &&& b) = a + b`. -/
theorem nat_or_add_and : ∀ a b : Nat, (a ||| b) + (a &&& b) = a + b := by
  intro a b
  have hmain : ∀ s a b : Nat, a + b ≤ s → (a ||| b) + (a &&& b) = a + b := by
    intro s
    induction s with
    | zero =>
      intro a b hs
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      rfl
    | succ s ih =>
      intro a b hs
      by_cases h0 : a = 0 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h0; rfl
      · have hlt : a / 2 + b / 2 ≤ s := by omega
        have hrec := ih (a / 2) (b / 2) hlt
        have h2rec : 2 * ((a / 2) ||| (b / 2)) + 2 * ((a / 2) &&& (b / 2)) =
            2 * (a / 2) + 2 * (b / 2) := by
          rw [← Nat.mul_add, hrec, Nat.mul_add]
        obtain ⟨hor, hand, _⟩ := nat_bitwise_div_two a b
        have hm_or := nat_lor_mod_two a b
        have hm_and := nat_land_mod_two a b
        have h1 : a ||| b = 2 * ((a / 2) ||| (b / 2)) + (a ||| b) % 2 := by
          rw [← hor]; exact (Nat.div_add_mod (a ||| b) 2).symm
        have h2 : a &&& b = 2 * ((a / 2) &&& (b / 2)) + (a &&& b) % 2 := by
          rw [← hand]; exact (Nat.div_add_mod (a &&& b) 2).symm
        have ha0 := Nat.div_add_mod a 2
        have hb0 := Nat.div_add_mod b 2
        have hmSum : (a ||| b) % 2 + (a &&& b) % 2 = a % 2 + b % 2 := by
          rw [hm_or, hm_and]
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
        omega
  exact hmain (a + b) a b (Nat.le_refl _)

/-- Universal `Nat` MBA carry identity: `(a ^^^ b) + 2 * (a &&& b) = a + b`. -/
theorem nat_xor_add_two_mul_and : ∀ a b : Nat, (a ^^^ b) + 2 * (a &&& b) = a + b := by
  intro a b
  have hmain : ∀ s a b : Nat, a + b ≤ s → (a ^^^ b) + 2 * (a &&& b) = a + b := by
    intro s
    induction s with
    | zero =>
      intro a b hs
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      rfl
    | succ s ih =>
      intro a b hs
      by_cases h0 : a = 0 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h0; rfl
      · have hlt : a / 2 + b / 2 ≤ s := by omega
        have hrec := ih (a / 2) (b / 2) hlt
        have h2rec : 2 * ((a / 2) ^^^ (b / 2)) + 4 * ((a / 2) &&& (b / 2)) =
            2 * (a / 2) + 2 * (b / 2) := by
          have : 2 * ((a / 2) ^^^ (b / 2)) + 2 * (2 * ((a / 2) &&& (b / 2))) =
              2 * (a / 2 + b / 2) := by rw [← Nat.mul_add, hrec]
          omega
        obtain ⟨_, hand, hxor⟩ := nat_bitwise_div_two a b
        have hm_xor := nat_lxor_mod_two a b
        have hm_and := nat_land_mod_two a b
        have h1 : a ^^^ b = 2 * ((a / 2) ^^^ (b / 2)) + (a ^^^ b) % 2 := by
          rw [← hxor]; exact (Nat.div_add_mod (a ^^^ b) 2).symm
        have h2 : a &&& b = 2 * ((a / 2) &&& (b / 2)) + (a &&& b) % 2 := by
          rw [← hand]; exact (Nat.div_add_mod (a &&& b) 2).symm
        have ha0 := Nat.div_add_mod a 2
        have hb0 := Nat.div_add_mod b 2
        have hmSum : (a ^^^ b) % 2 + 2 * ((a &&& b) % 2) = a % 2 + b % 2 := by
          rw [hm_xor, hm_and]
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
        omega
  exact hmain (a + b) a b (Nat.le_refl _)

/-- Width-parametric MBA OR/AND decomposition: `(x ||| y) + (x &&& y) = x + y` for all `w`. -/
theorem mba_or_add_and {w : Nat} (x y : BitVec w) : (x ||| y) + (x &&& y) = x + y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_and, nat_or_add_and, BitVec.toNat_add]

/-- Width-parametric MBA XOR/carry decomposition: `(x ^^^ y) + ((x &&& y) <<< 1) = x + y` for all `w`. -/
theorem mba_xor_add_shl_and {w : Nat} (x y : BitVec w) :
    (x ^^^ y) + ((x &&& y) <<< 1) = x + y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_and,
    Nat.shiftLeft_eq, Nat.pow_one, Nat.add_mod_mod, Nat.mul_comm _ 2,
    nat_xor_add_two_mul_and, BitVec.toNat_add]

/-- Width-parametric two's-complement negation: `-x = ~~~x + 1` for all `w`. -/
theorem mba_neg_eq_not_add_one {w : Nat} (x : BitVec w) : -x = ~~~x + BitVec.ofNat w 1 :=
  BitVec.neg_eq_not_add x

/-- Under `Tnum64.andDisjoint`, addition equals bitwise OR (`x + y = x ||| y`). -/
theorem mba_disjoint_add_eq_or {ta tb : Tnum64} {x y : BitVec 64}
    (hx : ta.mem x) (hy : tb.mem y) (hd : ta.andDisjoint tb = true) :
    x + y = (x ||| y) := by
  rw [← mba_or_add_and x y, Tnum64Proofs.and_eq_zero_of_disjoint hx hy hd, BitVec.add_zero]

/-- Under `Tnum64.andDisjoint`, bitwise OR equals bitwise XOR (`x ||| y = x ^^^ y`). -/
theorem mba_disjoint_or_eq_xor {ta tb : Tnum64} {x y : BitVec 64}
    (hx : ta.mem x) (hy : tb.mem y) (hd : ta.andDisjoint tb = true) :
    (x ||| y) = (x ^^^ y) := by
  have hz := Tnum64Proofs.and_eq_zero_of_disjoint hx hy hd
  rw [← mba_disjoint_add_eq_or hx hy hd, ← mba_xor_add_shl_and x y, hz]
  simp

/-- Clamped `ScalarTy` bridge: `(s.clamp (x ||| y)) + (s.clamp (x &&& y))` clamps to `s.clamp (x + y)`. -/
theorem clamp_mba_or_add_and (s : ScalarTy) (x y : BitVec 64) :
    s.clamp (s.clamp (x ||| y) + s.clamp (x &&& y)) = s.clamp (x + y) := by
  rw [clamp_add, mba_or_add_and]

/-! ## 2. 2-Adic Hensel Multiplicative Inverse (`w ≤ 512`) -/

private theorem int_ring_newton (D X : Int) :
    1 - D * (X * (2 - D * X)) = (1 - D * X) * (1 - D * X) := by
  have h1 : X * (2 - D * X) = X * 2 - X * (D * X) := Int.mul_sub X 2 (D * X)
  have h2 : D * (X * 2 - X * (D * X)) = D * (X * 2) - D * (X * (D * X)) :=
    Int.mul_sub D (X * 2) (X * (D * X))
  have h3 : (1 - D * X) * (1 - D * X) = (1 - D * X) * 1 - (1 - D * X) * (D * X) :=
    Int.mul_sub (1 - D * X) 1 (D * X)
  have h4 : (1 - D * X) * (D * X) = 1 * (D * X) - (D * X) * (D * X) :=
    Int.sub_mul 1 (D * X) (D * X)
  have h5 : D * (X * 2) = (D * X) * 2 := (Int.mul_assoc D X 2).symm
  have h6 : D * (X * (D * X)) = (D * X) * (D * X) := (Int.mul_assoc D X (D * X)).symm
  rw [h1, h2, h3, h4, h5, h6]
  omega

private theorem nat_div_mod_toInt (m M : Nat) :
    ((m % M : Nat) : Int) = (m : Int) + ((M : Nat) : Int) * (-((m / M : Nat) : Int)) := by
  have hdiv : M * (m / M) + m % M = m := Nat.div_add_mod m M
  have hcast : (((M * (m / M) + m % M : Nat) : Int)) = (m : Int) := congrArg Nat.cast hdiv
  rw [Int.natCast_add, Int.natCast_mul] at hcast
  rw [Int.mul_neg]
  omega

private theorem bitvec_toInt_mul {w : Nat} (a b : BitVec w) :
    ∃ k : Int, ((a * b).toNat : Int) =
      (a.toNat : Int) * (b.toNat : Int) + ((2 ^ w : Nat) : Int) * k := by
  rw [BitVec.toNat_mul]
  obtain ⟨k, hk⟩ : ∃ k : Int, (((a.toNat * b.toNat) % 2 ^ w : Nat) : Int) =
      (((a.toNat * b.toNat : Nat) : Int)) + ((2 ^ w : Nat) : Int) * k :=
    ⟨_, nat_div_mod_toInt (a.toNat * b.toNat) (2 ^ w)⟩
  refine ⟨k, ?_⟩
  rw [hk, Int.natCast_mul]

private theorem bitvec_toInt_sub {w : Nat} (a b : BitVec w) :
    ∃ k : Int, ((a - b).toNat : Int) =
      (a.toNat : Int) - (b.toNat : Int) + ((2 ^ w : Nat) : Int) * k := by
  rw [BitVec.toNat_sub]
  have hb : b.toNat ≤ 2 ^ w := Nat.le_of_lt b.isLt
  have hcast0 : (((2 ^ w - b.toNat + a.toNat : Nat) : Int)) =
      ((2 ^ w : Nat) : Int) - (b.toNat : Int) + (a.toNat : Int) := by
    rw [Int.natCast_add, Int.ofNat_sub hb]
  have hdm := nat_div_mod_toInt (2 ^ w - b.toNat + a.toNat) (2 ^ w)
  refine ⟨1 + (-(((2 ^ w - b.toNat + a.toNat) / 2 ^ w : Nat) : Int)), ?_⟩
  rw [hdm, hcast0, Int.mul_add, Int.mul_one]
  omega

private theorem bitvec_toInt_ofNat {w : Nat} (n : Nat) :
    ∃ k : Int, ((BitVec.ofNat w n).toNat : Int) = (n : Int) + ((2 ^ w : Nat) : Int) * k := by
  rw [BitVec.toNat_ofNat]
  exact ⟨_, nat_div_mod_toInt n (2 ^ w)⟩

private theorem int_step_mod_w (W D X k2 km1 ks km2 : Int) :
    1 - D * (X * (2 + W * k2 - (D * X + W * km1) + W * ks) + W * km2) =
      1 - D * (X * (2 - D * X)) + W * (-(D * (X * (k2 - km1 + ks) + km2))) := by
  have e1 : 2 + W * k2 - (D * X + W * km1) + W * ks = (2 - D * X) + W * (k2 - km1 + ks) := by
    rw [Int.mul_add, Int.mul_sub]
    omega
  rw [e1]
  generalize k2 - km1 + ks = K
  have r1 : X * ((2 - D * X) + W * K) = X * (2 - D * X) + W * (X * K) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm X W, Int.mul_assoc]
  rw [r1]
  have e2 : X * (2 - D * X) + W * (X * K) + W * km2 = X * (2 - D * X) + W * (X * K + km2) := by
    rw [Int.mul_add, Int.add_assoc]
  rw [e2]
  generalize X * K + km2 = M
  have r2 : D * (X * (2 - D * X) + W * M) = D * (X * (2 - D * X)) + W * (D * M) := by
    rw [Int.mul_add, ← Int.mul_assoc D W M, Int.mul_comm D W, Int.mul_assoc W D M]
  rw [r2, Int.mul_neg]
  omega

private theorem int_sq_binom (P W u v : Int) :
    (P * u + W * v) * (P * u + W * v) =
      (P * P) * (u * u) + W * (2 * P * u * v + W * (v * v)) := by
  have a1 : (P * u + W * v) * (P * u + W * v) =
      (P * u) * (P * u) + ((P * u) * (W * v) + ((W * v) * (P * u) + (W * v) * (W * v))) := by
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    omega
  have a2 : (P * u) * (P * u) = (P * P) * (u * u) := by
    rw [Int.mul_assoc, ← Int.mul_assoc u P u, Int.mul_comm u P, Int.mul_assoc, Int.mul_assoc]
  have a3 : (P * u) * (W * v) = W * (P * u * v) := by
    rw [← Int.mul_assoc, Int.mul_comm (P * u) W, Int.mul_assoc, Int.mul_assoc]
  have a4 : (W * v) * (P * u) = W * (P * u * v) := by
    rw [Int.mul_comm (W * v) (P * u), a3]
  have a5 : (W * v) * (W * v) = W * (W * (v * v)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v W v, Int.mul_comm v W, Int.mul_assoc]
  have a6 : 2 * P * u * v = P * u * v + P * u * v := by
    have h2 : (2 : Int) * P = P + P := by omega
    rw [h2, Int.add_mul, Int.add_mul]
  rw [a1, a2, a3, a4, a5, a6, Int.mul_add, Int.mul_add]
  omega

private theorem inv2AdicIter_lifting {w : Nat} (d : BitVec w) (hodd : d.toNat % 2 = 1) :
    ∀ n : Nat, ∃ u v : Int,
      1 - (d.toNat : Int) * ((inv2AdicIter d n).toNat : Int) =
        ((2 ^ (2 ^ n) : Nat) : Int) * u + ((2 ^ w : Nat) : Int) * v
  | 0 => by
    simp only [inv2AdicIter]
    obtain ⟨k1, hk1⟩ := bitvec_toInt_ofNat (w := w) 1
    refine ⟨-((d.toNat / 2 : Nat) : Int), -(d.toNat : Int) * k1, ?_⟩
    rw [hk1, Int.mul_add]
    have hd : 2 * (d.toNat / 2) + 1 = d.toNat := by
      have h0 := Nat.div_add_mod d.toNat 2; omega
    have hcast : (d.toNat : Int) = 2 * ((d.toNat / 2 : Nat) : Int) + 1 := by
      have hc := congrArg (Nat.cast (R := Int)) hd.symm
      simpa [Int.natCast_add, Int.natCast_mul] using hc
    have hassoc : (d.toNat : Int) * (((2 ^ w : Nat) : Int) * k1) =
        ((2 ^ w : Nat) : Int) * ((d.toNat : Int) * k1) := by
      rw [← Int.mul_assoc, Int.mul_comm (d.toNat : Int), Int.mul_assoc]
    have hneg : ((2 ^ w : Nat) : Int) * (-(d.toNat : Int) * k1) =
        -(((2 ^ w : Nat) : Int) * ((d.toNat : Int) * k1)) := by
      rw [Int.neg_mul, Int.mul_neg]
    simp only [Nat.pow_zero, Nat.pow_one]
    rw [hassoc, hneg]
    omega
  | n + 1 => by
    obtain ⟨u, v, ih⟩ := inv2AdicIter_lifting d hodd n
    simp only [inv2AdicIter, newtonStep]
    obtain ⟨k2, hk2⟩ := bitvec_toInt_ofNat (w := w) 2
    have hk2' : ((BitVec.ofNat w 2).toNat : Int) = 2 + ((2 ^ w : Nat) : Int) * k2 := hk2
    obtain ⟨km1, hkm1⟩ := bitvec_toInt_mul d (inv2AdicIter d n)
    obtain ⟨ks, hks⟩ := bitvec_toInt_sub (BitVec.ofNat w 2) (d * inv2AdicIter d n)
    obtain ⟨km2, hkm2⟩ := bitvec_toInt_mul (inv2AdicIter d n) (BitVec.ofNat w 2 - d * inv2AdicIter d n)
    have hstep := int_step_mod_w ((2 ^ w : Nat) : Int) (d.toNat : Int)
      ((inv2AdicIter d n).toNat : Int) k2 km1 ks km2
    rw [hkm2, hks, hk2', hkm1, hstep, int_ring_newton, ih, int_sq_binom]
    have hpow : ((2 ^ (2 ^ (n + 1)) : Nat) : Int) =
        ((2 ^ (2 ^ n) : Nat) : Int) * ((2 ^ (2 ^ n) : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
      exact Int.natCast_mul _ _
    have hWdist : ∀ a b c : Int,
        ((2 ^ w : Nat) : Int) * (a + b + (-c)) =
          ((2 ^ w : Nat) : Int) * (a + b) + ((2 ^ w : Nat) : Int) * (-c) :=
      fun a b c => Int.mul_add _ (a + b) (-c)
    refine ⟨u * u,
      2 * ((2 ^ (2 ^ n) : Nat) : Int) * u * v + ((2 ^ w : Nat) : Int) * (v * v) +
        (-( (d.toNat : Int) * (((inv2AdicIter d n).toNat : Int) * (k2 - km1 + ks) + km2) )), ?_⟩
    rw [hpow, hWdist, Int.add_assoc]

/-- **2-Adic Hensel Inverse Soundness**: For any width `w ≤ 512` and odd `d : BitVec w`,
    `d * inv2Adic d = 1`. -/
theorem inv2Adic_mul_right {w : Nat} (hw : w ≤ 512) (d : BitVec w) (hodd : d.toNat % 2 = 1) :
    d * inv2Adic d = BitVec.ofNat w 1 := by
  obtain ⟨u, v, hl⟩ := inv2AdicIter_lifting d hodd 9
  have h512 : 2 ^ 9 = 512 := by decide
  rw [h512] at hl
  obtain ⟨k, hk⟩ : 2 ^ w ∣ 2 ^ 512 := Nat.pow_dvd_pow 2 hw
  obtain ⟨km, hkm⟩ := bitvec_toInt_mul d (inv2Adic d)
  have hdivW : ∃ z : Int, ((d * inv2Adic d).toNat : Int) = 1 + ((2 ^ w : Nat) : Int) * z := by
    refine ⟨km - ((k : Int) * u + v), ?_⟩
    have hkI : ((2 ^ 512 : Nat) : Int) = ((2 ^ w : Nat) : Int) * (k : Int) := by
      rw [hk, Int.natCast_mul]
    rw [hkI, Int.mul_assoc] at hl
    have hl' : 1 - (d.toNat : Int) * ((inv2Adic d).toNat : Int) =
        ((2 ^ w : Nat) : Int) * ((k : Int) * u) + ((2 ^ w : Nat) : Int) * v := hl
    rw [hkm, Int.mul_sub, Int.mul_add]
    omega
  obtain ⟨z, hz⟩ := hdivW
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have hlt : (d * inv2Adic d).toNat < 2 ^ w := (d * inv2Adic d).isLt
  have hpos : 1 < 2 ^ w := by
    rcases w with _ | w'
    · have := d.isLt; simp at this; omega
    · exact Nat.one_lt_pow (Nat.succ_ne_zero w') (by decide)
  rw [Nat.mod_eq_of_lt hpos]
  have hWpos : (0 : Int) ≤ ((2 ^ w : Nat) : Int) := Int.natCast_nonneg _
  have hltI : (((d * inv2Adic d).toNat : Int)) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.mpr hlt
  have hgeI : (0 : Int) ≤ (((d * inv2Adic d).toNat : Int)) := Int.natCast_nonneg _
  have hz0 : z = 0 := by
    rcases Int.lt_trichotomy z 0 with hneg | hzero | hgt
    · exfalso
      have h1 : z ≤ -1 := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 hWpos
      rw [Int.mul_neg, Int.mul_one] at h2
      omega
    · exact hzero
    · exfalso
      have h1 : (1 : Int) ≤ z := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 hWpos
      rw [Int.mul_one] at h2
      omega
  subst hz0
  rw [Int.mul_zero, Int.add_zero] at hz
  exact Int.ofNat.inj hz

theorem inv2Adic_mul_left {w : Nat} (hw : w ≤ 512) (d : BitVec w) (hodd : d.toNat % 2 = 1) :
    inv2Adic d * d = BitVec.ofNat w 1 := by
  rw [BitVec.mul_comm, inv2Adic_mul_right hw d hodd]

/-! ## 3. Granlund–Montgomery Exact Constant Divisibility & Exact Division -/

/-- Modular bijection inequality: when `o * inv ≡ 1 (mod W)` and `y, T < W`,
    `(y * inv) % W ≤ T / o ↔ (o ∣ y ∧ y ≤ T)`. -/
theorem mul_inv_le_iff {W o inv y T : Nat}
    (ho : 0 < o) (hinv : (o * inv) % W = 1 % W) (hy : y < W) (hT : T < W) :
    (y * inv) % W ≤ T / o ↔ (o ∣ y ∧ y ≤ T) := by
  by_cases hW1 : 1 < W
  · constructor
    · intro hle
      let q := (y * inv) % W
      have hqo_le : q * o ≤ T := Nat.mul_le_of_le_div o q T hle
      have hqo_lt : q * o < W := Nat.lt_of_le_of_lt hqo_le hT
      have hmod : (q * o) % W = y := by
        have h1 : (q * o) % W = ((y * inv) * o) % W := Nat.mod_mul_mod (y * inv) o W
        rw [h1, Nat.mul_assoc, Nat.mul_comm inv o, Nat.mul_mod y (o * inv) W, hinv,
          Nat.mod_eq_of_lt hW1, Nat.mul_one, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy]
      rw [Nat.mod_eq_of_lt hqo_lt] at hmod
      rw [← hmod]
      exact ⟨⟨q, Nat.mul_comm q o⟩, hqo_le⟩
    · rintro ⟨⟨q, rfl⟩, hle⟩
      have hq_le : q ≤ T / o := (Nat.le_div_iff_mul_le ho).mpr (by rwa [Nat.mul_comm])
      have hq_lt : q < W := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left q ho) hy
      have hmod : ((o * q) * inv) % W = q := by
        rw [Nat.mul_comm o q, Nat.mul_assoc, Nat.mul_mod q (o * inv) W, hinv,
          Nat.mod_eq_of_lt hW1, Nat.mul_one, Nat.mod_eq_of_lt hq_lt, Nat.mod_eq_of_lt hq_lt]
      rw [hmod]
      exact hq_le
  · have hW_eq : W = 1 := by omega
    subst hW_eq
    have hy0 : y = 0 := by omega
    have hT0 : T = 0 := by omega
    subst hy0; subst hT0
    simp [Nat.zero_div]

/-- Rotate-right divisibility decomposition: for `x < P * B` and `r = x / P + (x % P) * B`,
    `(o ∣ r ∧ r ≤ B - 1) ↔ x % (P * o) = 0`. -/
theorem ror_divisible_core {P B o x : Nat}
    (hP : 0 < P) (hB : 0 < B) (_ho : 0 < o) (hx : x < P * B) :
    (o ∣ (x / P + (x % P) * B) ∧ x / P + (x % P) * B ≤ B - 1) ↔ x % (P * o) = 0 := by
  have hdiv_lt : x / P < B := (Nat.div_lt_iff_lt_mul hP).mpr (by rwa [Nat.mul_comm])
  constructor
  · rintro ⟨⟨q, hq⟩, hle⟩
    have hrem0 : x % P = 0 := by
      rcases Nat.eq_zero_or_pos (x % P) with hz | hpos
      · exact hz
      · have hgeB : 1 * B ≤ (x % P) * B := Nat.mul_le_mul_right B hpos
        rw [Nat.one_mul] at hgeB
        have hle2 : B ≤ B - 1 := Nat.le_trans hgeB (Nat.le_trans (Nat.le_add_left _ _) hle)
        omega
    rw [hrem0, Nat.zero_mul, Nat.add_zero] at hq
    have hx_eq : x = (P * o) * q := by
      have h1 := (Nat.div_add_mod x P).symm
      rw [hrem0, Nat.add_zero, hq, ← Nat.mul_assoc] at h1
      exact h1
    rw [hx_eq, Nat.mul_mod_right]
  · intro hmod
    have hdvd : P * o ∣ x := Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨q, rfl⟩ := hdvd
    have hdiv_lt' : (P * o * q) / P < B := hdiv_lt
    have h1 : (P * o * q) % P = 0 := by
      rw [Nat.mul_assoc, Nat.mul_mod_right]
    have h2 : (P * o * q) / P = o * q := by
      rw [Nat.mul_assoc, Nat.mul_div_right _ hP]
    rw [h2] at hdiv_lt'
    rw [h1, h2, Nat.zero_mul, Nat.add_zero]
    exact ⟨⟨q, rfl⟩, by omega⟩

/-- Exact unsigned division by odd `d` when `x % d = 0`: `x / d = x * inv2Adic d`. -/
theorem udiv_eq_mul_inv2Adic {w : Nat} (hw : w ≤ 512) (x d : BitVec w)
    (hodd : d.toNat % 2 = 1) (hdvd : x % d = 0#w) :
    x / d = x * inv2Adic d := by
  have hmod : x.toNat % d.toNat = 0 := by
    have h := congrArg BitVec.toNat hdvd
    simpa [BitVec.toNat_umod] using h
  have hx_eq : x = BitVec.ofNat w (x.toNat / d.toNat) * d := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod,
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod), Nat.mod_eq_of_lt x.isLt]
  calc
    x / d = BitVec.ofNat w (x.toNat / d.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
    _ = BitVec.ofNat w (x.toNat / d.toNat) * (d * inv2Adic d) := by
      rw [inv2Adic_mul_right hw d hodd, BitVec.mul_one]
    _ = x * inv2Adic d := by
      rw [← BitVec.mul_assoc, ← hx_eq]

/-- **Odd-Divisor Exact Divisibility (`BitVec w`, `w ≤ 512`)**:
    For odd `d`, `x % d = 0#w ↔ (x * inv2Adic d).ule (BitVec.allOnes w / d) = true`. -/
theorem urem_eq_zero_iff_mul_inv_ule_of_odd {w : Nat} (hw : w ≤ 512) (x d : BitVec w)
    (hodd : d.toNat % 2 = 1) :
    (x % d = 0#w) ↔ ((x * inv2Adic d).ule (BitVec.allOnes w / d) = true) := by
  have hd_pos : 0 < d.toNat := by omega
  have hw_pos : 0 < w := by
    rcases w with _ | w'
    · have := d.isLt; simp at this; omega
    · omega
  have hW1 : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
  have hinv : (d.toNat * (inv2Adic d).toNat) % 2 ^ w = 1 % 2 ^ w := by
    have h := congrArg BitVec.toNat (inv2Adic_mul_right hw d hodd)
    rwa [BitVec.toNat_mul, BitVec.toNat_ofNat] at h
  have hall : (BitVec.allOnes w).toNat = 2 ^ w - 1 := BitVec.toNat_allOnes
  have hiff := mul_inv_le_iff (W := 2 ^ w) (o := d.toNat) (inv := (inv2Adic d).toNat)
    (y := x.toNat) (T := 2 ^ w - 1) hd_pos hinv x.isLt (by omega)
  simp only [BitVec.ule, BitVec.toNat_mul, BitVec.toNat_udiv, hall, decide_eq_true_eq]
  rw [hiff]
  constructor
  · intro h
    have hm : x.toNat % d.toNat = 0 := by
      have ht := congrArg BitVec.toNat h
      simpa [BitVec.toNat_umod] using ht
    exact ⟨Nat.dvd_of_mod_eq_zero hm, by have := x.isLt; omega⟩
  · rintro ⟨hdvd, _⟩
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_umod, Nat.mod_eq_zero_of_dvd hdvd]

private theorem bitvec_rotateRight_zero {w : Nat} (x : BitVec w) : x.rotateRight 0 = x := by
  unfold BitVec.rotateRight BitVec.rotateRightAux
  simp only [Nat.zero_mod, Nat.sub_zero, BitVec.ushiftRight_zero]
  have hshl0 : x <<< w = 0#w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod_left]
    rfl
  rw [hshl0, BitVec.or_zero]

private theorem bitvec_rotateRight_of_lt {w : Nat} (x : BitVec w) {k : Nat} (hk : k < w) :
    x.rotateRight k = (x >>> k) ||| (x <<< (w - k)) := by
  unfold BitVec.rotateRight BitVec.rotateRightAux
  rw [Nat.mod_eq_of_lt hk]

private theorem ctzBounded_spec :
    ∀ (fuel n : Nat), 0 < n → n < 2 ^ fuel →
      ctzBounded fuel n < fuel ∧ 2 ^ ctzBounded fuel n ∣ n ∧ (n / 2 ^ ctzBounded fuel n) % 2 = 1
  | 0, n, hn0, hlt => by simp at hlt; omega
  | fuel + 1, n, hn0, hlt => by
    simp only [ctzBounded]
    split
    · rename_i heven
      simp only [beq_iff_eq] at heven
      have hpos2 : 0 < n / 2 := by omega
      have hlt2 : n / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hlt; omega
      obtain ⟨hk, hdvd, hodd⟩ := ctzBounded_spec fuel (n / 2) hpos2 hlt2
      have hpow1 : 2 ^ (1 + ctzBounded fuel (n / 2)) = 2 * 2 ^ ctzBounded fuel (n / 2) := by
        rw [Nat.add_comm 1, Nat.pow_succ']
      refine ⟨by omega, ?_, ?_⟩
      · obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, ?_⟩
        have hn := (Nat.div_add_mod n 2).symm
        rw [heven, Nat.add_zero, hq] at hn
        rw [hpow1, Nat.mul_assoc]
        exact hn
      · rw [hpow1, ← Nat.div_div_eq_div_mul]
        exact hodd
    · rename_i hnot
      simp only [beq_iff_eq] at hnot
      exact ⟨by omega, ⟨n, by simp⟩, by simp; omega⟩

/-- **Granlund–Montgomery Exact Constant Divisibility (`BitVec w`, `1 ≤ w ≤ 512`, ANY `d ≠ 0`)**:
    `x % d = 0#w ↔ (x.rotateRight (ctzWidth d) * inv2Adic (d >>> ctzWidth d)).ule (allOnes / d)`. -/
theorem urem_eq_zero_iff_ror_mul_inv_ule {w : Nat} (hw : w ≤ 512) (x d : BitVec w)
    (hd : d ≠ 0#w) :
    (x % d = 0#w) ↔
      ((x.rotateRight (ctzWidth d) * inv2Adic (d >>> ctzWidth d)).ule
        (BitVec.allOnes w / d) = true) := by
  have hd_pos : 0 < d.toNat := by
    rcases Nat.eq_zero_or_pos d.toNat with h0 | hp
    · exfalso; exact hd (BitVec.eq_of_toNat_eq (by simpa using h0))
    · exact hp
  have hcz : ctzWidth d = ctzBounded w d.toNat := by
    simp [ctzWidth, hd]
  obtain ⟨hk_lt, hdvd2, hodd⟩ := ctzBounded_spec w d.toNat hd_pos d.isLt
  rw [← hcz] at hk_lt hdvd2 hodd
  let k := ctzWidth d
  have hdOdd_toNat : (d >>> k).toNat = d.toNat / 2 ^ k := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hdOdd_odd : (d >>> k).toNat % 2 = 1 := by rw [hdOdd_toNat]; exact hodd
  have hdOdd_pos : 0 < (d >>> k).toNat := by omega
  have hd_decomp : d.toNat = 2 ^ k * (d >>> k).toNat := by
    rw [hdOdd_toNat]; exact (Nat.mul_div_cancel' hdvd2).symm
  have hP_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hB_pos : 0 < 2 ^ (w - k) := Nat.two_pow_pos (w - k)
  have hPB : 2 ^ k * 2 ^ (w - k) = 2 ^ w := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk_lt)]
  have hror_toNat : (x.rotateRight k).toNat = x.toNat / 2 ^ k + (x.toNat % 2 ^ k) * 2 ^ (w - k) := by
    by_cases hk0 : k = 0
    · change (x.rotateRight (ctzWidth d)).toNat =
        x.toNat / 2 ^ (ctzWidth d) + (x.toNat % 2 ^ (ctzWidth d)) * 2 ^ (w - ctzWidth d)
      have hk0' : ctzWidth d = 0 := hk0
      rw [hk0', bitvec_rotateRight_zero]
      simp [Nat.mod_one]
    · rw [bitvec_rotateRight_of_lt x hk_lt]
      have hhi : (x.toNat % 2 ^ k) * 2 ^ (w - k) < 2 ^ w := by
        have h1 : x.toNat % 2 ^ k ≤ 2 ^ k - 1 := by
          have := Nat.mod_lt x.toNat hP_pos; omega
        calc (x.toNat % 2 ^ k) * 2 ^ (w - k)
          _ ≤ (2 ^ k - 1) * 2 ^ (w - k) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ w - 2 ^ (w - k) := by rw [Nat.sub_mul, hPB, Nat.one_mul]
          _ < 2 ^ w := by omega
      have hshl : (x <<< (w - k)).toNat = (x.toNat % 2 ^ k) * 2 ^ (w - k) := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have hdecomp : x.toNat * 2 ^ (w - k) =
            (x.toNat / 2 ^ k) * 2 ^ w + (x.toNat % 2 ^ k) * 2 ^ (w - k) := by
          calc x.toNat * 2 ^ (w - k)
            _ = (2 ^ k * (x.toNat / 2 ^ k) + x.toNat % 2 ^ k) * 2 ^ (w - k) := by
              rw [Nat.div_add_mod]
            _ = (x.toNat / 2 ^ k) * (2 ^ k * 2 ^ (w - k)) + (x.toNat % 2 ^ k) * 2 ^ (w - k) := by
              rw [Nat.add_mul, Nat.mul_comm (2 ^ k) (x.toNat / 2 ^ k), Nat.mul_assoc]
            _ = _ := by rw [hPB]
        rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hhi]
      have hlshr : (x >>> k).toNat = x.toNat / 2 ^ k := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hdisj : ((x >>> k) &&& (x <<< (w - k))) = 0#w := by
        apply BitVec.eq_of_getLsbD_eq; intro i
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_zero]
        by_cases hi : i < w - k
        · simp [hi]
        · rcases Decidable.em (i < w) with hiw | hiw
          · have hfalse : x.getLsbD (k + i) = false := BitVec.getLsbD_of_ge x (k + i) (by omega)
            simp [hiw, hfalse]
          · simp [hiw]
      have hor_eq_add : (x >>> k) ||| (x <<< (w - k)) = (x >>> k) + (x <<< (w - k)) := by
        rw [← mba_or_add_and (x >>> k) (x <<< (w - k)), hdisj, BitVec.add_zero]
      rw [hor_eq_add, BitVec.toNat_add, hlshr, hshl]
      have hsum_lt : x.toNat / 2 ^ k + (x.toNat % 2 ^ k) * 2 ^ (w - k) < 2 ^ w := by
        have hltB : x.toNat / 2 ^ k < 2 ^ (w - k) :=
          (Nat.div_lt_iff_lt_mul hP_pos).mpr (by rw [Nat.mul_comm, hPB]; exact x.isLt)
        have h1 : x.toNat % 2 ^ k ≤ 2 ^ k - 1 := by
          have := Nat.mod_lt x.toNat hP_pos; omega
        have h2 : (x.toNat % 2 ^ k) * 2 ^ (w - k) ≤ 2 ^ w - 2 ^ (w - k) := by
          calc (x.toNat % 2 ^ k) * 2 ^ (w - k)
            _ ≤ (2 ^ k - 1) * 2 ^ (w - k) := Nat.mul_le_mul_right _ h1
            _ = 2 ^ w - 2 ^ (w - k) := by rw [Nat.sub_mul, hPB, Nat.one_mul]
        omega
      exact Nat.mod_eq_of_lt hsum_lt
  have hinv : ((d >>> k).toNat * (inv2Adic (d >>> k)).toNat) % 2 ^ w = 1 % 2 ^ w := by
    have h := congrArg BitVec.toNat (inv2Adic_mul_right hw (d >>> k) hdOdd_odd)
    rwa [BitVec.toNat_mul, BitVec.toNat_ofNat] at h
  have hdiv_bnd : (2 ^ w - 1) / d.toNat = (2 ^ (w - k) - 1) / (d >>> k).toNat := by
    rw [hd_decomp, ← Nat.div_div_eq_div_mul]
    congr 1
    have hdecompW : 2 ^ w - 1 = 2 ^ k * (2 ^ (w - k) - 1) + (2 ^ k - 1) := by
      rw [Nat.mul_sub, Nat.mul_one, hPB]
      have hle : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hk_lt)
      omega
    rw [hdecompW, Nat.mul_add_div hP_pos]
    have hrem : (2 ^ k - 1) / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    omega
  have hmul_iff := mul_inv_le_iff (W := 2 ^ w) (o := (d >>> k).toNat)
    (inv := (inv2Adic (d >>> k)).toNat) (y := (x.rotateRight k).toNat)
    (T := 2 ^ (w - k) - 1) hdOdd_pos hinv (x.rotateRight k).isLt
    (by
      have hle : 2 ^ (w - k) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.sub_le w k)
      omega)
  have hror_iff := ror_divisible_core hP_pos hB_pos hdOdd_pos (hPB.symm ▸ x.isLt)
  simp only [BitVec.ule, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_allOnes,
    decide_eq_true_eq]
  change (x % d = 0#w) ↔
    ((x.rotateRight k).toNat * (inv2Adic (d >>> k)).toNat) % 2 ^ w ≤ (2 ^ w - 1) / d.toNat
  rw [hdiv_bnd, hmul_iff, hror_toNat, hror_iff, ← hd_decomp]
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simpa [BitVec.toNat_umod] using ht
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_umod, h]

/-- `LNIR0` (`ScalarTy.clamp`) bridge for `WordPeephole`:
    for odd `d` (`(s.clamp d).toNat % 2 = 1`), `(x % d == 0) = ((x * oddInv64 s d) ≤ oddDivBound64 s d)`. -/
theorem clamp_urem_eq_zero_iff_oddInv_ule {s : ScalarTy} {x d : BitVec 64}
    (hodd : (s.clamp d).toNat % 2 = 1) :
    (s.clamp (s.clamp x % s.clamp d) == 0#64) =
      (s.clamp (x * oddInv64 s d)).ule (oddDivBound64 s d) := by
  have hbits_le : s.bits ≤ 512 := Nat.le_trans (ScalarTy.bits_le_64 s) (by decide)
  let xW : BitVec s.bits := BitVec.ofNat s.bits (s.clamp x).toNat
  let dW : BitVec s.bits := BitVec.ofNat s.bits (s.clamp d).toNat
  have hxW : xW.toNat = (s.clamp x).toNat := by
    change (BitVec.ofNat s.bits (s.clamp x).toNat).toNat = (s.clamp x).toNat
    rw [BitVec.toNat_ofNat, clamp_toNat, Nat.mod_mod]
  have hdW : dW.toNat = (s.clamp d).toNat := by
    change (BitVec.ofNat s.bits (s.clamp d).toNat).toNat = (s.clamp d).toNat
    rw [BitVec.toNat_ofNat, clamp_toNat, Nat.mod_mod]
  have hdW_odd : dW.toNat % 2 = 1 := by rwa [hdW]
  have hcore := urem_eq_zero_iff_mul_inv_ule_of_odd hbits_le xW dW hdW_odd
  have hlhs : (s.clamp (s.clamp x % s.clamp d) == 0#64) = true ↔ (xW % dW = 0#s.bits) := by
    simp only [beq_iff_eq]
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      rw [clamp_toNat, BitVec.toNat_umod, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.mod_le _ _)
          (by rw [clamp_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)))] at ht
      simp only [BitVec.toNat_umod, hxW, hdW, BitVec.toNat_ofNat, Nat.zero_mod]
      simpa using ht
    · intro h
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_umod, hxW, hdW, BitVec.toNat_ofNat, Nat.zero_mod] at ht
      rw [clamp_toNat, BitVec.toNat_umod, ht, Nat.zero_mod]
      rfl
  have hrhs : (s.clamp (x * oddInv64 s d)).ule (oddDivBound64 s d) =
      (xW * inv2Adic dW).ule (BitVec.allOnes s.bits / dW) := by
    have hcl_inv : s.clamp (oddInv64 s d) = oddInv64 s d := by
      unfold oddInv64; exact clamp_idem s _
    have hinv_toNat : (oddInv64 s d).toNat = (inv2Adic dW).toNat := by
      unfold oddInv64
      dsimp only
      change (s.clamp (BitVec.ofNat 64 (inv2Adic dW).toNat)).toNat = (inv2Adic dW).toNat
      rw [clamp_toNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (pow_dvd s),
        Nat.mod_eq_of_lt (inv2Adic dW).isLt]
    have hprod : (s.clamp (x * oddInv64 s d)).toNat = (xW * inv2Adic dW).toNat := by
      rw [← clamp_mul, clamp_toNat, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (pow_dvd s),
        hcl_inv, hinv_toNat, ← hxW, BitVec.toNat_mul]
    have hbnd : (oddDivBound64 s d).toNat = (BitVec.allOnes s.bits / dW).toNat := by
      unfold oddDivBound64
      rw [clamp_toNat, BitVec.toNat_udiv, BitVec.toNat_udiv, mask64_toNat,
        BitVec.toNat_allOnes, hdW]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by
        have := Nat.two_pow_pos s.bits; omega))
    simp only [BitVec.ule, hprod, hbnd]
  rw [hrhs]
  cases h1 : (s.clamp (s.clamp x % s.clamp d) == 0#64) <;>
    cases h2 : (xW * inv2Adic dW).ule (BitVec.allOnes s.bits / dW) <;>
    simp_all

/-- `Loop.Exp` Consumer #2 Soundness: `optLoopExp` preserves `Exp.eval` across all environments and widths! -/
theorem loopRotateRight_eval {w : IntWidth} (env : LeanNative.Loop.Env)
    (e : LeanNative.Loop.Exp w) (k : Nat) (hk : k < w.bits) :
    (loopRotateRight e k).eval env = (e.eval env).rotateRight k := by
  unfold loopRotateRight
  by_cases hk0 : k = 0
  · subst hk0; simp [bitvec_rotateRight_zero]
  · have hcond : (k == 0 || decide (w.bits ≤ k)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    simp only [ge_iff_le, hcond, Bool.false_eq_true, ↓reduceIte,
      LeanNative.Loop.Exp.eval, LeanNative.Loop.BinOp.eval]
    have h1 : (BitVec.ofNat w.bits k).toNat % w.bits = k := by
      have hpow : k < 2 ^ w.bits := Nat.lt_trans hk Nat.lt_two_pow_self
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt hk]
    have h2 : (BitVec.ofNat w.bits (w.bits - k)).toNat % w.bits = w.bits - k := by
      have hlt : w.bits - k < w.bits := by omega
      have hpow : w.bits - k < 2 ^ w.bits := Nat.lt_trans hlt Nat.lt_two_pow_self
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt hlt]
    rw [h1, h2, bitvec_rotateRight_of_lt _ hk]

theorem intWidth_bits_le_512 (w : IntWidth) : w.bits ≤ 512 := by
  cases w <;> decide

private theorem optLoopCmp_eval (env : LeanNative.Loop.Env) {w : IntWidth}
    (op : LeanNative.Loop.CmpOp) (a' b' : LeanNative.Loop.Exp w) :
    (optLoopCmp op a' b').eval env = (LeanNative.Loop.Exp.cmp op a' b').eval env := by
  unfold optLoopCmp
  match op, a', b' with
  | .eq, .bin .urem x (.lit d), .lit z =>
    dsimp only
    by_cases hg : (d != 0#w.bits && z == 0#w.bits && decide (1 < w.bits)) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hg h)]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hg
      obtain ⟨⟨hd0, rfl⟩, _⟩ := hg
      have hk_lt : ctzWidth d < w.bits := by
        have hd_pos : 0 < d.toNat := by
          rcases Nat.eq_zero_or_pos d.toNat with h0 | hp
          · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hd0
          · exact hp
        simpa [ctzWidth, hd0] using (ctzBounded_spec w.bits d.toNat hd_pos d.isLt).1
      simp only [LeanNative.Loop.Exp.eval, LeanNative.Loop.CmpOp.eval, LeanNative.Loop.BinOp.eval,
        loopRotateRight_eval env x (ctzWidth d) hk_lt]
      congr 1
      have hiff := urem_eq_zero_iff_ror_mul_inv_ule (intWidth_bits_le_512 w) (x.eval env) d hd0
      cases h1 : ((x.eval env).rotateRight (ctzWidth d) * inv2Adic (d >>> ctzWidth d)).ule
          (BitVec.allOnes w.bits / d) <;>
        cases h2 : (x.eval env % d == 0#w.bits) <;>
        simp_all
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hg)]
  | .ne, .bin .urem x (.lit d), .lit z =>
    dsimp only
    by_cases hg : (d != 0#w.bits && z == 0#w.bits && decide (1 < w.bits)) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hg h)]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hg
      obtain ⟨⟨hd0, rfl⟩, _⟩ := hg
      have hk_lt : ctzWidth d < w.bits := by
        have hd_pos : 0 < d.toNat := by
          rcases Nat.eq_zero_or_pos d.toNat with h0 | hp
          · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hd0
          · exact hp
        simpa [ctzWidth, hd0] using (ctzBounded_spec w.bits d.toNat hd_pos d.isLt).1
      simp only [LeanNative.Loop.Exp.eval, LeanNative.Loop.CmpOp.eval, LeanNative.Loop.BinOp.eval,
        loopRotateRight_eval env x (ctzWidth d) hk_lt]
      congr 1
      have hiff := urem_eq_zero_iff_ror_mul_inv_ule (intWidth_bits_le_512 w) (x.eval env) d hd0
      have hult_not_ule : ∀ u v : BitVec w.bits, v.ult u = !(u.ule v) := by
        intro u v; simp only [BitVec.ult, BitVec.ule]
        by_cases hlt : v.toNat < u.toNat
        · simp [hlt, Nat.not_le_of_gt hlt]
        · simp [hlt, Nat.le_of_not_lt hlt]
      have hbne_eq : (x.eval env % d != 0#w.bits) = !(x.eval env % d == 0#w.bits) := rfl
      rw [hult_not_ule, hbne_eq]
      cases h1 : ((x.eval env).rotateRight (ctzWidth d) * inv2Adic (d >>> ctzWidth d)).ule
          (BitVec.allOnes w.bits / d) <;>
        cases h2 : (x.eval env % d == 0#w.bits) <;>
        simp_all
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hg)]
  | .ult, _, _ | .ule, _, _ | .slt, _, _ | .sle, _, _ => rfl
  | .eq, .lit _, _ | .eq, .var _, _ | .eq, .cmp _ _ _, _ | .eq, .sel _ _ _, _
  | .eq, .conv _ _ _, _ | .eq, .popcount _, _ => rfl
  | .eq, .bin .add _ _, _ | .eq, .bin .sub _ _, _ | .eq, .bin .mul _ _, _
  | .eq, .bin .udiv _ _, _ | .eq, .bin .and_ _ _, _ | .eq, .bin .or_ _ _, _
  | .eq, .bin .xor _ _, _ | .eq, .bin .shl _ _, _ | .eq, .bin .lshr _ _, _
  | .eq, .bin .ashr _ _, _ => rfl
  | .eq, .bin .urem _ (.var _), _ | .eq, .bin .urem _ (.bin _ _ _), _
  | .eq, .bin .urem _ (.cmp _ _ _), _ | .eq, .bin .urem _ (.sel _ _ _), _
  | .eq, .bin .urem _ (.conv _ _ _), _ | .eq, .bin .urem _ (.popcount _), _ => rfl
  | .eq, .bin .urem _ (.lit _), .var _ | .eq, .bin .urem _ (.lit _), .bin _ _ _
  | .eq, .bin .urem _ (.lit _), .cmp _ _ _ | .eq, .bin .urem _ (.lit _), .sel _ _ _
  | .eq, .bin .urem _ (.lit _), .conv _ _ _ | .eq, .bin .urem _ (.lit _), .popcount _ => rfl
  | .ne, .lit _, _ | .ne, .var _, _ | .ne, .cmp _ _ _, _ | .ne, .sel _ _ _, _
  | .ne, .conv _ _ _, _ | .ne, .popcount _, _ => rfl
  | .ne, .bin .add _ _, _ | .ne, .bin .sub _ _, _ | .ne, .bin .mul _ _, _
  | .ne, .bin .udiv _ _, _ | .ne, .bin .and_ _ _, _ | .ne, .bin .or_ _ _, _
  | .ne, .bin .xor _ _, _ | .ne, .bin .shl _ _, _ | .ne, .bin .lshr _ _, _
  | .ne, .bin .ashr _ _, _ => rfl
  | .ne, .bin .urem _ (.var _), _ | .ne, .bin .urem _ (.bin _ _ _), _
  | .ne, .bin .urem _ (.cmp _ _ _), _ | .ne, .bin .urem _ (.sel _ _ _), _
  | .ne, .bin .urem _ (.conv _ _ _), _ | .ne, .bin .urem _ (.popcount _), _ => rfl
  | .ne, .bin .urem _ (.lit _), .var _ | .ne, .bin .urem _ (.lit _), .bin _ _ _
  | .ne, .bin .urem _ (.lit _), .cmp _ _ _ | .ne, .bin .urem _ (.lit _), .sel _ _ _
  | .ne, .bin .urem _ (.lit _), .conv _ _ _ | .ne, .bin .urem _ (.lit _), .popcount _ => rfl

theorem optLoopExp_eval (env : LeanNative.Loop.Env) :
    ∀ {w : IntWidth} (e : LeanNative.Loop.Exp w), (optLoopExp e).eval env = e.eval env
  | _, .lit _ => rfl
  | _, .var _ => rfl
  | _, .bin op a b => by
    simp only [optLoopExp, LeanNative.Loop.Exp.eval, optLoopExp_eval env a, optLoopExp_eval env b]
  | _, .sel c a b => by
    simp only [optLoopExp, LeanNative.Loop.Exp.eval, optLoopExp_eval env c,
      optLoopExp_eval env a, optLoopExp_eval env b]
  | _, .conv sg w' a => by
    simp only [optLoopExp, LeanNative.Loop.Exp.eval, optLoopExp_eval env a]
  | _, .popcount a => by
    unfold optLoopExp LeanNative.Loop.Exp.eval
    rw [optLoopExp_eval env a]
  | _, .cmp op a b => by
    unfold optLoopExp
    rw [optLoopCmp_eval env op (optLoopExp a) (optLoopExp b)]
    simp only [LeanNative.Loop.Exp.eval, optLoopExp_eval env a, optLoopExp_eval env b]
    rfl

/-! ## 4. Universal Ceil-Reciprocal (Barrett) & Lemire Direct-Remainder Theorem Family -/

private theorem ceilRecip_rem_lt {x d M S : Nat}
    (hd : 0 < d) (hlo : S ≤ M * d) (hhi : (M * d - S) * x < S) :
    (x / d) * (M * d - S) + (x % d) * M < S ∧
      ((x / d) * (M * d - S) + (x % d) * M) * d = (x % d) * S + x * (M * d - S) ∧
      x * M = ((x / d) * (M * d - S) + (x % d) * M) + S * (x / d) := by
  let q := x / d
  let r := x % d
  let e := M * d - S
  have hr_lt : r < d := Nat.mod_lt x hd
  have hMd : M * d = S + e := by omega
  have hid : (q * e + r * M) * d = r * S + x * e := by
    calc (q * e + r * M) * d
      _ = q * d * e + r * (M * d) := by
        rw [Nat.add_mul, Nat.mul_assoc q e d, Nat.mul_comm e d, ← Nat.mul_assoc q d e,
          Nat.mul_assoc r M d]
      _ = q * d * e + r * (S + e) := by rw [hMd]
      _ = (d * q + r) * e + r * S := by
        rw [Nat.add_mul, Nat.mul_comm q d, Nat.mul_add]
        omega
      _ = r * S + x * e := by
        rw [Nat.div_add_mod x d, Nat.add_comm]
  have hxM : x * M = (q * e + r * M) + S * q := by
    calc x * M
      _ = (d * q + r) * M := by rw [Nat.div_add_mod x d]
      _ = q * (M * d) + r * M := by
        rw [Nat.add_mul, Nat.mul_comm d q, Nat.mul_assoc, Nat.mul_comm d M]
      _ = q * (S + e) + r * M := by rw [hMd]
      _ = (q * e + r * M) + S * q := by rw [Nat.mul_add, Nat.mul_comm q S]; omega
  refine ⟨?_, hid, hxM⟩
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  rw [hid]
  have hrS : r * S ≤ (d - 1) * S := Nat.mul_le_mul_right S (by omega)
  have hdS : (d - 1) * S + S = S * d := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm d S]
    have : S ≤ S * d := Nat.le_mul_of_pos_right S hd
    omega
  have hhi' : x * e < S := by rw [Nat.mul_comm]; exact hhi
  have hsum : r * S + x * e < (d - 1) * S + S := Nat.add_lt_add_of_le_of_lt hrS hhi'
  rwa [hdS] at hsum

/-- **Universal Ceil-Reciprocal Division (`Barrett / Granlund–Montgomery`)**:
    Whenever `0 < d`, `S ≤ M * d`, and `(M * d - S) * x < S`, `(x * M) / S = x / d`. -/
theorem ceilRecip_div_eq {x d M S : Nat}
    (hd : 0 < d) (hlo : S ≤ M * d) (hhi : (M * d - S) * x < S) :
    (x * M) / S = x / d := by
  obtain ⟨hlt, _, hxM⟩ := ceilRecip_rem_lt hd hlo hhi
  have hS0 : 0 < S := by omega
  rw [hxM, Nat.add_mul_div_left _ _ hS0, Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- **Lemire Direct Remainder (`2019`)**:
    Whenever `0 < d`, `S ≤ M * d`, and `(M * d - S) * x < S`,
    `(((x * M) % S) * d) / S = x % d` (computing the remainder directly without subtracting `q * d`). -/
theorem lemire_direct_mod_eq {x d M S : Nat}
    (hd : 0 < d) (hlo : S ≤ M * d) (hhi : (M * d - S) * x < S) :
    (((x * M) % S) * d) / S = x % d := by
  obtain ⟨hlt, hid, hxM⟩ := ceilRecip_rem_lt hd hlo hhi
  have hS0 : 0 < S := by omega
  have hmodS : (x * M) % S = (x / d) * (M * d - S) + (x % d) * M := by
    rw [hxM, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmodS, hid, Nat.mul_comm (x % d) S, Nat.add_comm (S * (x % d)),
    Nat.add_mul_div_left _ _ hS0, Nat.mul_comm x (M * d - S), Nat.div_eq_of_lt hhi, Nat.zero_add]

/-- **Lemire 1-Comparison Direct Divisibility (`2019`)**:
    Whenever `0 < d`, `S < M * d` (e.g. `M = S / d + 1`), and `(M * d - S) * x < S`,
    `x % d = 0 ↔ (x * M) % S < M`. -/
theorem lemire_direct_dvd_iff {x d M S : Nat}
    (hd : 0 < d) (hlo : S < M * d) (hhi : (M * d - S) * x < S) :
    x % d = 0 ↔ (x * M) % S < M := by
  obtain ⟨hlt, hid, hxM⟩ := ceilRecip_rem_lt hd (Nat.le_of_lt hlo) hhi
  have hmodS : (x * M) % S = (x / d) * (M * d - S) + (x % d) * M := by
    rw [hxM, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmodS]
  constructor
  · intro hr0
    rw [hr0, Nat.zero_mul, Nat.add_zero] at hid ⊢
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [hid, Nat.zero_mul, Nat.zero_add, Nat.mul_comm x (M * d - S)]
    exact Nat.lt_trans hhi hlo
  · intro hltM
    rcases Nat.eq_zero_or_pos (x % d) with hr0 | hrpos
    · exact hr0
    · have : M ≤ (x % d) * M := Nat.le_mul_of_pos_left M hrpos
      omega

/-! ## 5. Two-Sided `FALSE_GOAL` Refutation Mutants -/

/-- **`FALSE_GOAL` Refutation #1**: Using `maxVal / d_odd` instead of `maxVal / d` in
    Granlund–Montgomery divisibility is unsound for even divisors (`w = 8, d = 2, x = 1`:
    `1 % 2 ≠ 0`, yet `ror(1, 1) * inv2Adic(1) = 128 ≤ 255 / 1 = 255`). -/
theorem false_goal_even_div_odd_bound_refuted :
    let x : BitVec 8 := 1#8
    let d : BitVec 8 := 2#8
    let k := ctzWidth d
    let dOdd := d >>> k
    x % d ≠ 0#8 ∧ ((x.rotateRight k * inv2Adic dOdd).ule (BitVec.allOnes 8 / dOdd) = true) := by
  decide

/-- **`FALSE_GOAL` Refutation #2**: At `.i1` in two-polarity `VeIRWord`, `(x ^ y) + ((x & y) << 1)`
    poisons on `<< 1` (`1 ≥ width 1`), whereas `x + y` is defined, so `checkDagStep` must reject
    `.mba .xorAddShlAnd` at `.i1`. -/
theorem false_goal_mba_shl_i1_poison_refuted :
    let dag : Dag := ⟨.i1, #[⟨.var 0, 0, 0⟩, ⟨.var 1, 0, 0⟩, ⟨.const 1, 0, 0⟩,
      ⟨.bxor, 0, 1⟩, ⟨.band, 0, 1⟩, ⟨.shl, 4, 2⟩, ⟨.add, 3, 5⟩, ⟨.add, 0, 1⟩]⟩
    let env : Nat → VeIRWord := fun _ => .bits .i1 1#64
    evalDag env dag 6 = .poison ∧
      evalDag env dag 7 = .bits .i1 0#64 ∧
      checkDagStep dag [] #[] (.mba .xorAddShlAnd 6 7) = none := by
  decide

/-- **`FALSE_GOAL` Refutation #3**: Omitting the error-accumulation guard `(M * d - S) * x < S` in
    `ceilRecip_div_eq` falsifies division (`d = 3, S = 8, M = 3, x = 8`: `(3*3 - 8)*8 = 8 ≮ 8`,
    `(8 * 3) / 8 = 3 ≠ 8 / 3 = 2`). -/
theorem false_goal_ceilRecip_over_bound_refuted :
    let x := 8; let d := 3; let S := 8; let M := 3
    0 < d ∧ S ≤ M * d ∧ ¬ ((M * d - S) * x < S) ∧ (x * M) / S ≠ x / d := by
  decide

end LeanNative.Proofs.Passes.ModularDivMbaRules
