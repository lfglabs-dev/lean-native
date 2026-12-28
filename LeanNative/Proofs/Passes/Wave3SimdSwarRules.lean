import LeanNative.Proofs.Passes.F2SimdProofs
import LeanNative.Proofs.SimdLoweringProofs
import LeanNative.Dataflow.LowerSimd
import LeanNative.Roadmap.Loop.Mach.VecBytes
import LeanNative.Proofs.Passes.WordPeepholeRules2

/-!
# Wave 3: Universal AND-Nibble SIMD Classification, Symbolic `F_2[x]` Prefix-XOR, `deltaSwap` Transpose, Harley–Seal CSA & Borrow-Free SWAR
(`LeanNative.Proofs.Passes.Wave3SimdSwarRules`)

Pure-kernel (`0 sorry`, `0 bv_decide`, `0 native_decide`) parameterized theorem families and
multi-subsystem compiler bridges across `LeanNative.Certs.F2Simd`, `LeanNative.Backend.SimdChoose`,
`LeanNative.Backend.SimdLower`, `LeanNative.Dataflow.LowerSimd`, and `LeanNative.Roadmap.Loop.Mach`:

1. **Langdale–Lemire Universal AND-Nibble `vpshufb` / `tbl` Byte Classification**:
   - `andNibbleClassify128_eq_mapLanes` & `andNibbleClassify256_eq_mapLanes`: proves for all
     128-bit `(loTbl, hiTbl)` and all 128/256-bit vectors `x` that two `vpshufb`s + `vpand` (with
     `dupLut256` in 256-bit mode) equal per-byte `mapLanes 8 N (andNibbleByte loTbl hiTbl) x`.
   - `execCheckedNibbleClassify_sound` & `jsonNibbleGate_accepts`: certifies `Dataflow.LowerSimd`'s
     cost-gated (`SimdChoose.preferNibbleLut`) parallel byte classifier and 7-bitplane JSON
     structural/whitespace tables.
2. **Symbolic `F_2[x]` Carryless Prefix-XOR, Gray Inverse & Involutive `deltaSwap` Bit-Transpose**:
   - `clmulNat_allOnes_eq_prefixXor`: width-parametric symbolic proof for **all** `w : Nat` and
     `x : Nat` that `clmulNat w x (laneMask w) &&& laneMask w = prefixXor w x`.
   - `prefixXor_grayDiff_inv`: proves `prefixXor w (grayDiff w x) = x` for all `w` and `x < 2 ^ w`.
   - `deltaSwap_isF2Linear`, `deltaSwap_involutive` (for all `(shift, mask, x)` with disjoint
     shifted masks `mask &&& (mask <<< shift) = 0`), `transpose8x8_eq_ref` (via 64-basis
     `checkF2LinearBasis_sound`), and `transpose8x8_involutive`.
3. **Width-Parametric Harley–Seal `3 → 2` CSA, Borrow-Free SWAR Zero-Byte Masks & Lowering Bridges**:
   - `csa_bit_conserve`, `csa_popcnt_conserve`, `csa_toNat_exact`, and `csa_add_eq` for all `w` and
     `a b c : BitVec w`, plus `simdLower_runCsa_sound` executing 5 `LLVMInstr.vbin` ops through
     `LLVMAst.Eval.execInstrsBy` across all portable SIMD shapes (`v2i64..v32i8`).
   - `swarZeroByteMask64_bit_exact`, `swarZeroByteMask64_msb_iff`, `swarEqByteMask64_msb_iff`, and
     `simdLower_runSwarZeroByte_sound` executing `<N x i64>` LLVM vector instructions through
     `execInstrsBy`.
   - `mach_laneAt_eq_getLane` & `mach_wide_rep_getLane` connecting `Certs.F2Simd.getLane` directly
     to `Loop.Mach.laneAt` and `Loop.Mach.rep`.
4. **Six Two-Sided `FALSE_GOAL` Regressions**:
   - `false_goal_mycroft_per_lane_borrow_refuted` (`x = 0x0100#64` cross-byte borrow),
   - `false_goal_undup_vpshufb256_high_lane_refuted` (AVX2 high 128-bit lane zeroing without `dupLut256`),
   - `false_goal_single_bitplane_nibble_non_rect_refuted` (rectangle closure on `{0x12, 0x34}`),
   - `false_goal_overlapping_deltaSwap_not_involutive` (`shift = 1, mask = 3`),
   - `false_goal_lnir_i1_csa_shl_mask_refuted` (`LNIR0` `.shl .i1` shift-mask zeroing),
   - `false_goal_width_overflow_deltaSwap_not_involutive` (`shift = 1, mask = 1 <<< 63` wraparound).
-/

namespace LeanNative.Proofs.Passes.Wave3SimdSwarRules

open LeanNative.IR
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.SimdChoose
open LeanNative.Backend.SimdLower
open LeanNative.Certs.F2Simd
open LeanNative.Proofs.Passes.F2Simd
open LeanNative.Proofs.SimdLowering
open LeanNative.Semantics.Wave2Specs

/-! ## Section 1: Packed-Lane Extensionality & Universal AND-Nibble `vpshufb` Classification -/

theorem testBit_laneMask (w j : Nat) : (laneMask w).testBit j = decide (j < w) := by
  simp [laneMask, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem getLane_and (w a b i : Nat) :
    getLane w (a &&& b) i = getLane w a i &&& getLane w b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [getLane, Nat.testBit_and, Nat.testBit_shiftRight]
  cases a.testBit (i * w + j) <;> cases b.testBit (i * w + j) <;> cases (laneMask w).testBit j <;> rfl

theorem testBit_getLane (w x i r : Nat) (hr : r < w) :
    (getLane w x i).testBit r = x.testBit (i * w + r) := by
  simp [getLane, Nat.testBit_and, Nat.testBit_shiftRight, testBit_laneMask, hr]

theorem packLanes_congr (w : Nat) :
    ∀ (n : Nat) (f₁ f₂ : Nat → Nat), (∀ i < n, f₁ i = f₂ i) → packLanes w n f₁ = packLanes w n f₂
  | 0, _, _, _ => rfl
  | n + 1, f₁, f₂, h => by
    rw [packLanes, packLanes, h 0 (Nat.zero_lt_succ _),
      packLanes_congr w n _ _ fun i hi => h (i + 1) (Nat.succ_lt_succ hi)]

theorem packLanes_lt (w : Nat) :
    ∀ (n : Nat) (f : Nat → Nat), (∀ i < n, f i < 2 ^ w) → packLanes w n f < 2 ^ (w * n)
  | 0, _, _ => by simp [packLanes]
  | n + 1, f, hf => by
    have h0 : f 0 < 2 ^ w := hf 0 (Nat.zero_lt_succ _)
    have hrec : packLanes w n (fun i => f (i + 1)) < 2 ^ (w * n) :=
      packLanes_lt w n _ fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)
    have hsh : packLanes w n (fun i => f (i + 1)) <<< w < 2 ^ (w * (n + 1)) := by
      rw [Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hrec (Nat.two_pow_pos w)
    have h0' : f 0 < 2 ^ (w * (n + 1)) :=
      Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_succ]; omega))
    rw [packLanes]
    exact Nat.xor_lt_two_pow h0' hsh

theorem eq_of_lt_of_getLane_eq {w : Nat} (hw : 0 < w) {n a b : Nat}
    (ha : a < 2 ^ (w * n)) (hb : b < 2 ^ (w * n))
    (hl : ∀ i < n, getLane w a i = getLane w b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro m
  let i := m / w
  let r := m % w
  have hr : r < w := Nat.mod_lt m hw
  have hm : i * w + r = m := by
    dsimp [i, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod m w
  by_cases hi : i < n
  · rw [← hm, ← testBit_getLane w a i r hr, ← testBit_getLane w b i r hr, hl i hi]
  · have hge : w * n ≤ m := by
      have h1 : n ≤ i := Nat.le_of_not_lt hi
      have h2 : w * n ≤ w * i := Nat.mul_le_mul_left w h1
      have h3 : w * i = i * w := Nat.mul_comm w i
      omega
    have haFalse : a.testBit m = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    have hbFalse : b.testBit m = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))
    rw [haFalse, hbFalse]

theorem shufbByte_lt (data ctrl i : Nat) : shufbByte data ctrl i < 2 ^ 8 := by
  dsimp only [shufbByte]
  split
  · exact getLane_lt 8 data _
  · decide

theorem andNibbleByte_lt (loTbl hiTbl b : Nat) : andNibbleByte loTbl hiTbl b < 2 ^ 8 := by
  unfold andNibbleByte
  exact Nat.and_lt_two_pow _ (getLane_lt 8 hiTbl _)

theorem getLane_dupLut256 (tbl : Nat) {idx : Nat} (hidx : idx < 32) :
    getLane 8 (dupLut256 tbl) idx = getLane 8 tbl (idx % 16) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 8
  · rw [testBit_getLane 8 _ _ r hr, testBit_getLane 8 _ _ r hr]
    unfold dupLut256
    simp only [Nat.testBit_xor, Nat.testBit_and, testBit_laneMask, Nat.testBit_shiftLeft]
    by_cases h16 : idx < 16
    · have hmod : idx % 16 = idx := Nat.mod_eq_of_lt h16
      have hlt128 : idx * 8 + r < 128 := by omega
      have hnot : ¬ (128 ≤ idx * 8 + r) := by omega
      simp [hmod, hlt128, hnot]
    · have hmod : idx % 16 = idx - 16 := by omega
      have hnot128 : ¬ (idx * 8 + r < 128) := by omega
      have hge128 : 128 ≤ idx * 8 + r := by omega
      have hsub : idx * 8 + r - 128 = (idx - 16) * 8 + r := by omega
      have hsubLt : (idx - 16) * 8 + r < 128 := by omega
      simp [hmod, hnot128, hge128, hsub, hsubLt]
  · have h1 : (getLane 8 (dupLut256 tbl) idx).testBit r = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (getLane_lt 8 _ _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : (getLane 8 tbl (idx % 16)).testBit r = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (getLane_lt 8 _ _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

private theorem nibbleMask_nonneg_ctrl {c : Nat} (hc : c < 16) :
    c &&& 0x80 = 0 ∧ c &&& 0x0F = c := by
  have h0F : 0x0F = 2 ^ 4 - 1 := by decide
  refine ⟨?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j < 4
    · have : (0x80 : Nat).testBit j = false := by
        rcases j with _ | _ | _ | _ | j <;> first | decide | omega
      simp [this]
    · have hc2 : c < 2 ^ 4 := hc
      have : c.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc2 (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
      simp [this]
  · rw [h0F, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hc

private theorem nibble_lt_16 (v : Nat) : v &&& 0x0F < 16 := by
  rw [show (0x0F : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- Universal 128-bit (`16`-byte `pshufb` / NEON `tbl`) AND-nibble byte classification equals
per-lane `andNibbleByte` across all 16 bytes for every `(loTbl, hiTbl)` and every vector `x`. -/
theorem andNibbleClassify128_eq_mapLanes (loTbl hiTbl x : Nat) :
    andNibbleClassify128 loTbl hiTbl x = mapLanes 8 16 (andNibbleByte loTbl hiTbl) x := by
  have hL : andNibbleClassify128 loTbl hiTbl x < 2 ^ (8 * 16) := by
    unfold andNibbleClassify128 pshufb128
    exact Nat.and_lt_two_pow _ (packLanes_lt 8 16 _ fun i _ => shufbByte_lt ..)
  have hR : mapLanes 8 16 (andNibbleByte loTbl hiTbl) x < 2 ^ (8 * 16) :=
    packLanes_lt 8 16 _ fun i _ => andNibbleByte_lt ..
  refine eq_of_lt_of_getLane_eq (by decide) hL hR fun i hi => ?_
  unfold andNibbleClassify128 pshufb128
  rw [getLane_and, getLane_packLanes 8 16 _ i hi (fun _ _ => shufbByte_lt ..),
    getLane_packLanes 8 16 _ i hi (fun _ _ => shufbByte_lt ..),
    getLane_mapLanes x (fun _ _ => andNibbleByte_lt ..) hi]
  have hrep : getLane 8 (repeatByte 16 0x0F) i = 0x0F := by
    unfold repeatByte
    exact getLane_packLanes 8 16 _ i hi (fun _ _ => by decide)
  have hclo : getLane 8 (x &&& repeatByte 16 0x0F) i = getLane 8 x i &&& 0x0F := by
    rw [getLane_and, hrep]
  have hchi : getLane 8 (mapLanes 8 16 (fun b => (b >>> 4) &&& 0x0F) x) i =
      (getLane 8 x i >>> 4) &&& 0x0F :=
    getLane_mapLanes x (fun b _ => Nat.lt_trans (nibble_lt_16 _) (by decide)) hi
  obtain ⟨hlo80, hlo0F⟩ := nibbleMask_nonneg_ctrl (nibble_lt_16 (getLane 8 x i))
  obtain ⟨hhi80, hhi0F⟩ := nibbleMask_nonneg_ctrl (nibble_lt_16 (getLane 8 x i >>> 4))
  have hdiv : i / 16 * 16 = 0 := by rw [Nat.div_eq_of_lt hi]
  simp [shufbByte, hclo, hchi, hlo80, hlo0F, hhi80, hhi0F, hdiv, andNibbleByte]

/-- Universal 256-bit (`32`-byte AVX2 `vpshufb`) AND-nibble byte classification with `dupLut256`
equals per-lane `andNibbleByte` across all 32 bytes for every `(loTbl, hiTbl)` and every `x`. -/
theorem andNibbleClassify256_eq_mapLanes (loTbl hiTbl x : Nat) :
    andNibbleClassify256 loTbl hiTbl x = mapLanes 8 32 (andNibbleByte loTbl hiTbl) x := by
  have hL : andNibbleClassify256 loTbl hiTbl x < 2 ^ (8 * 32) := by
    unfold andNibbleClassify256 pshufb256
    exact Nat.and_lt_two_pow _ (packLanes_lt 8 32 _ fun i _ => shufbByte_lt ..)
  have hR : mapLanes 8 32 (andNibbleByte loTbl hiTbl) x < 2 ^ (8 * 32) :=
    packLanes_lt 8 32 _ fun i _ => andNibbleByte_lt ..
  refine eq_of_lt_of_getLane_eq (by decide) hL hR fun i hi => ?_
  unfold andNibbleClassify256 pshufb256
  rw [getLane_and, getLane_packLanes 8 32 _ i hi (fun _ _ => shufbByte_lt ..),
    getLane_packLanes 8 32 _ i hi (fun _ _ => shufbByte_lt ..),
    getLane_mapLanes x (fun _ _ => andNibbleByte_lt ..) hi]
  have hrep : getLane 8 (repeatByte 32 0x0F) i = 0x0F := by
    unfold repeatByte
    exact getLane_packLanes 8 32 _ i hi (fun _ _ => by decide)
  have hclo : getLane 8 (x &&& repeatByte 32 0x0F) i = getLane 8 x i &&& 0x0F := by
    rw [getLane_and, hrep]
  have hchi : getLane 8 (mapLanes 8 32 (fun b => (b >>> 4) &&& 0x0F) x) i =
      (getLane 8 x i >>> 4) &&& 0x0F :=
    getLane_mapLanes x (fun b _ => Nat.lt_trans (nibble_lt_16 _) (by decide)) hi
  have hlo16 := nibble_lt_16 (getLane 8 x i)
  have hhi16 := nibble_lt_16 (getLane 8 x i >>> 4)
  obtain ⟨hlo80, hlo0F⟩ := nibbleMask_nonneg_ctrl hlo16
  obtain ⟨hhi80, hhi0F⟩ := nibbleMask_nonneg_ctrl hhi16
  have hidxLo : i / 16 * 16 + (getLane 8 x i &&& 0x0F) < 32 := by omega
  have hidxHi : i / 16 * 16 + ((getLane 8 x i >>> 4) &&& 0x0F) < 32 := by omega
  have hmodLo : (i / 16 * 16 + (getLane 8 x i &&& 0x0F)) % 16 = getLane 8 x i &&& 0x0F := by omega
  have hmodHi : (i / 16 * 16 + ((getLane 8 x i >>> 4) &&& 0x0F)) % 16 =
      (getLane 8 x i >>> 4) &&& 0x0F := by omega
  simp only [shufbByte, hclo, hchi, hlo80, hlo0F, hhi80, hhi0F, ↓reduceIte]
  rw [getLane_dupLut256 loTbl hidxLo, getLane_dupLut256 hiTbl hidxHi, hmodLo, hmodHi]
  rfl

theorem mapLanes_comp {w : Nat} (n : Nat) {f g : Nat → Nat} (x : Nat)
    (hf : ∀ b < 2 ^ w, f b < 2 ^ w) :
    mapLanes w n g (mapLanes w n f x) = mapLanes w n (fun b => g (f b)) x := by
  unfold mapLanes
  refine packLanes_congr w n _ _ fun i hi => ?_
  rw [getLane_packLanes w n _ i hi (fun _ _ => hf _ (getLane_lt ..))]

/-- `Dataflow.LowerSimd` Consumer #2: `execCheckedNibbleClassify` always equals exact per-byte
`targetPred` classification across all 16 or 32 bytes (whether accepted by the cost+basis gate or
falling back). -/
theorem execCheckedNibbleClassify_sound (use256 : Bool) (numRanges vectorBlocks : Nat)
    (loTbl hiTbl : Nat) (targetPred : Nat → Bool) (x : Nat) :
    LeanNative.Dataflow.execCheckedNibbleClassify use256 numRanges vectorBlocks loTbl hiTbl targetPred x =
      mapLanes 8 (if use256 then 32 else 16) (fun b => if targetPred b then 1 else 0) x := by
  unfold LeanNative.Dataflow.execCheckedNibbleClassify
  by_cases hg : (preferNibbleLut numRanges vectorBlocks &&
      LeanNative.Dataflow.f2NibblePredCert loTbl hiTbl targetPred) = true
  · simp only [hg, ↓reduceIte]
    have hcert : LeanNative.Dataflow.f2NibblePredCert loTbl hiTbl targetPred = true :=
      (Bool.and_eq_true_iff.mp hg).2
    cases use256
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [andNibbleClassify128_eq_mapLanes, mapLanes_comp 16 x (fun _ _ => andNibbleByte_lt ..)]
      exact checkUniformSimdLanes_sound hcert 16 x
    · simp only [↓reduceIte]
      rw [andNibbleClassify256_eq_mapLanes, mapLanes_comp 32 x (fun _ _ => andNibbleByte_lt ..)]
      exact checkUniformSimdLanes_sound hcert 32 x
  · simp [hg]

/-- Synthesized 7-bitplane Langdale–Lemire JSON structural + whitespace tables pass both the
256-byte uniform lane basis check and the hardware cost threshold (`numRanges = 6 ≥ 3`, `blocks = 8 ≥ 2`). -/
theorem jsonNibbleGate_accepts :
    preferNibbleLut 6 8 = true ∧
      LeanNative.Dataflow.f2NibblePredCert jsonLoTbl128 jsonHiTbl128 isJsonStructOrWs = true :=
  ⟨by decide, by decide +kernel⟩

/-! ## Section 2: Symbolic `F_2[x]` Carryless Prefix-XOR, Gray Inverse & Involutive `deltaSwap` -/

theorem testBit_prefixXor :
    ∀ (w x i : Nat), (prefixXor w x).testBit i = (decide (i < w) && prefixXorBit x i)
  | 0, _, _ => by simp [prefixXor]
  | w + 1, x, i => by
    rw [prefixXor, Nat.testBit_xor, testBit_prefixXor w x i]
    rcases Nat.lt_trichotomy i w with hlt | rfl | hgt
    · have hlt' : i < w + 1 := by omega
      have hne : w ≠ i := by omega
      cases prefixXorBit x w <;>
        simp [hlt, hlt', Nat.one_shiftLeft, hne]
    · have hnot : ¬ (i < i) := Nat.lt_irrefl i
      have hlt' : i < i + 1 := Nat.lt_succ_self i
      cases prefixXorBit x i <;>
        simp [hnot, hlt', Nat.one_shiftLeft]
    · have hnot1 : ¬ (i < w) := by omega
      have hnot2 : ¬ (i < w + 1) := by omega
      have hne : w ≠ i := by omega
      cases prefixXorBit x w <;>
        simp [hnot1, hnot2, Nat.one_shiftLeft, hne]

private theorem laneMask_succ_shr1 (w : Nat) : laneMask (w + 1) >>> 1 = laneMask w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, testBit_laneMask, testBit_laneMask]
  by_cases hi : i < w <;> simp [hi, show (1 + i < w + 1) ↔ i < w by omega]

private theorem testBit_clmulHorner_allOnes :
    ∀ (w x i : Nat), i < w → (clmulHorner w x (laneMask w)).testBit i = prefixXorBit x i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | w + 1, x, 0, _ => by
    have h0 : (laneMask (w + 1)).testBit 0 = true := by
      rw [testBit_laneMask]; simp
    simp [clmulHorner, h0, prefixXorBit]
  | w + 1, x, i + 1, hi => by
    have h0 : (laneMask (w + 1)).testBit 0 = true := by
      rw [testBit_laneMask]; simp
    have hle1 : 1 ≤ i + 1 := by omega
    have hsub1 : i + 1 - 1 = i := by omega
    simp only [clmulHorner, h0, ↓reduceIte, laneMask_succ_shr1, Nat.testBit_xor,
      Nat.testBit_shiftLeft, hle1, hsub1, decide_true, Bool.true_and]
    rw [testBit_clmulHorner_allOnes w x i (by omega), prefixXorBit, Bool.xor_comm]

private theorem clmulNat_low_pub (n a b : Nat) :
    clmulNat (n + 1) a b =
      (if b.testBit 0 then a else 0) ^^^ (clmulNat n a (b >>> 1) <<< 1) := by
  induction n with
  | zero => simp [clmulNat]
  | succ n ih =>
    rw [clmulNat, ih, clmulNat, xor_shiftLeft, Nat.xor_assoc,
      Nat.testBit_shiftRight, Nat.add_comm 1 n]
    by_cases h : b.testBit (n + 1) = true <;> simp [h, Nat.shiftLeft_add]

theorem clmulNat_eq_clmulHorner (n a b : Nat) : clmulNat n a b = clmulHorner n a b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [clmulNat_low_pub, ih, clmulHorner]

/-- **Universal `F_2[x]` Carryless Prefix-XOR Theorem** (all widths `w : Nat`, all `x : Nat`):
multiplying `x` by all-ones `2^w - 1` in `F_2[x]` modulo `X^w` computes the cumulative prefix-XOR
`prefixXor w x` (`vpclmulqdq(quoteMask, -1)` in SIMD string/JSON lexers). -/
theorem clmulNat_allOnes_eq_prefixXor (w x : Nat) :
    clmulNat w x (laneMask w) &&& laneMask w = prefixXor w x := by
  rw [clmulNat_eq_clmulHorner]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_laneMask, testBit_prefixXor]
  by_cases hi : i < w
  · simp [hi, testBit_clmulHorner_allOnes w x i hi]
  · simp [hi]

private theorem prefixXorBit_grayDiff (w x : Nat) :
    ∀ (i : Nat), i < w → prefixXorBit (grayDiff w x) i = x.testBit i
  | 0, h0 => by
    rw [prefixXorBit, grayDiff, Nat.testBit_and, testBit_laneMask, Nat.testBit_xor,
      Nat.testBit_shiftLeft]
    simp [h0]
  | i + 1, hi => by
    rw [prefixXorBit, prefixXorBit_grayDiff w x i (by omega)]
    simp only [grayDiff, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
      testBit_laneMask, hi, decide_true, Bool.and_true, show 1 ≤ i + 1 by omega,
      show i + 1 - 1 = i by omega]
    cases x.testBit i <;> cases x.testBit (i + 1) <;> rfl

/-- Cumulative prefix-XOR is the exact left inverse of binary-reflected Gray encoding at every width `w`. -/
theorem prefixXor_grayDiff_inv (w x : Nat) (hx : x < 2 ^ w) :
    prefixXor w (grayDiff w x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_prefixXor]
  by_cases hi : i < w
  · simp [hi, prefixXorBit_grayDiff w x i hi]
  · have hfalse : x.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, hfalse]

theorem deltaSwap_isF2Linear (shift mask : Nat) : IsF2Linear (deltaSwap shift mask) := by
  refine ⟨by simp [deltaSwap], fun x y => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [deltaSwap, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases h : shift ≤ i <;> simp only [h]
  · cases x.testBit i <;> cases y.testBit i <;>
      cases x.testBit (shift + i) <;> cases y.testBit (shift + i) <;>
      cases x.testBit (shift + (i - shift)) <;> cases y.testBit (shift + (i - shift)) <;>
      cases x.testBit (i - shift) <;> cases y.testBit (i - shift) <;>
      cases mask.testBit i <;> cases mask.testBit (i - shift) <;> rfl
  · cases x.testBit i <;> cases y.testBit i <;>
      cases x.testBit (shift + i) <;> cases y.testBit (shift + i) <;>
      cases mask.testBit i <;> rfl

theorem testBit_deltaSwap {shift mask : Nat} (hdisj : mask &&& (mask <<< shift) = 0)
    (x i : Nat) :
    (deltaSwap shift mask x).testBit i =
      if mask.testBit i then x.testBit (shift + i)
      else if decide (shift ≤ i) && mask.testBit (i - shift) then x.testBit (i - shift)
      else x.testBit i := by
  have hd : ∀ k, (mask.testBit k && (mask <<< shift).testBit k) = false := fun k => by
    have := congrArg (·.testBit k) hdisj
    simpa [Nat.testBit_and] using this
  have hdi := hd i
  rw [Nat.testBit_shiftLeft] at hdi
  unfold deltaSwap
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases hmi : mask.testBit i = true
  · have hshFalse : (if shift ≤ i then mask.testBit (i - shift) else false) = false := by
      simpa [hmi] using hdi
    by_cases hs : shift ≤ i
    · have hmSub : mask.testBit (i - shift) = false := by simpa [hs] using hshFalse
      simp only [hmi, hs, hmSub, ↓reduceIte, Bool.and_true, Bool.and_false, Bool.xor_false]
      cases x.testBit i <;> cases x.testBit (shift + i) <;> rfl
    · simp only [hmi, hs, ↓reduceIte, Bool.and_true]
      cases x.testBit i <;> cases x.testBit (shift + i) <;> rfl
  · have hmiF : mask.testBit i = false := Bool.eq_false_iff.mpr hmi
    by_cases hs : shift ≤ i
    · by_cases hmSub : mask.testBit (i - shift) = true
      · have hadd : shift + (i - shift) = i := by omega
        simp only [hmiF, hs, hmSub, hadd, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
          Bool.and_true, Bool.xor_false, decide_true]
        cases x.testBit i <;> cases x.testBit (i - shift) <;> rfl
      · have hmSubF : mask.testBit (i - shift) = false := Bool.eq_false_iff.mpr hmSub
        simp [hmiF, hs, hmSubF]
    · simp [hmiF, hs]

/-- **Universal `deltaSwap` Involution Theorem**: for every `(shift, mask)` with disjoint shifted
masks `mask &&& (mask <<< shift) = 0`, `deltaSwap shift mask` is an exact involution on all `x : Nat`. -/
theorem deltaSwap_involutive {shift mask : Nat} (hdisj : mask &&& (mask <<< shift) = 0) (x : Nat) :
    deltaSwap shift mask (deltaSwap shift mask x) = x := by
  have hd : ∀ k, (mask.testBit k && (mask <<< shift).testBit k) = false := fun k => by
    have := congrArg (·.testBit k) hdisj
    simpa [Nat.testBit_and] using this
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_deltaSwap hdisj]
  by_cases hmi : mask.testBit i = true
  · simp only [hmi, ↓reduceIte, testBit_deltaSwap hdisj _ (shift + i)]
    have hdNext := hd (shift + i)
    rw [Nat.testBit_shiftLeft] at hdNext
    have hle : shift ≤ shift + i := Nat.le_add_right shift i
    have hsub : shift + i - shift = i := Nat.add_sub_cancel_left shift i
    have hmNextF : mask.testBit (shift + i) = false := by
      simpa [hle, hsub, hmi] using hdNext
    simp [hmNextF, hle, hsub, hmi]
  · have hmiF : mask.testBit i = false := Bool.eq_false_iff.mpr hmi
    simp only [hmiF, Bool.false_eq_true, ↓reduceIte]
    by_cases hcond : (decide (shift ≤ i) && mask.testBit (i - shift)) = true
    · obtain ⟨hs, hmSub⟩ : shift ≤ i ∧ mask.testBit (i - shift) = true := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
      have hadd : shift + (i - shift) = i := by omega
      simp [hs, hmSub, testBit_deltaSwap hdisj _ (i - shift), hadd]
    · simp [hcond, testBit_deltaSwap hdisj _ i, hmiF]

theorem transpose8x8_isF2Linear : IsF2Linear transpose8x8 := by
  have h1 := deltaSwap_isF2Linear 7 0x00AA00AA00AA00AA
  have h2 := deltaSwap_isF2Linear 14 0x0000CCCC0000CCCC
  have h3 := deltaSwap_isF2Linear 28 0x00000000F0F0F0F0
  refine ⟨by simp [transpose8x8, h1.1, h2.1, h3.1], fun a b => ?_⟩
  simp [transpose8x8, h1.2, h2.2, h3.2]

private theorem foldl_transpose_step :
    ∀ (l : List Nat) (x acc : Nat),
      l.foldl (fun a idx => if x.testBit (8 * (idx % 8) + idx / 8) then a ^^^ (1 <<< idx) else a) acc =
        acc ^^^ l.foldl (fun a idx => if x.testBit (8 * (idx % 8) + idx / 8) then a ^^^ (1 <<< idx) else a) 0
  | [], _, acc => by simp
  | idx :: rest, x, acc => by
    simp only [List.foldl_cons, Nat.zero_xor]
    split
    · rw [foldl_transpose_step rest x (acc ^^^ (1 <<< idx)),
        foldl_transpose_step rest x (1 <<< idx), Nat.xor_assoc]
    · exact foldl_transpose_step rest x acc

private theorem foldl_transpose_xor :
    ∀ (l : List Nat) (x y : Nat),
      l.foldl (fun a j => if (x ^^^ y).testBit (8 * (j % 8) + j / 8) then a ^^^ (1 <<< j) else a) 0 =
        l.foldl (fun a j => if x.testBit (8 * (j % 8) + j / 8) then a ^^^ (1 <<< j) else a) 0 ^^^
          l.foldl (fun a j => if y.testBit (8 * (j % 8) + j / 8) then a ^^^ (1 <<< j) else a) 0
  | [], _, _ => by simp
  | idx :: rest, x, y => by
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, Nat.testBit_xor]
    cases hx : x.testBit (8 * (idx % 8) + idx / 8) <;>
      cases hy : y.testBit (8 * (idx % 8) + idx / 8)
    · simp only [Bool.false_xor, Bool.false_eq_true, ite_false]
      exact foldl_transpose_xor rest x y
    · simp only [Bool.false_xor, Bool.false_eq_true, ite_false, ite_true, Nat.zero_xor]
      rw [foldl_transpose_step rest (x ^^^ y) (1 <<< idx),
        foldl_transpose_step rest y (1 <<< idx), foldl_transpose_xor rest x y,
        xor_left_comm]
    · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Nat.zero_xor]
      rw [foldl_transpose_step rest (x ^^^ y) (1 <<< idx),
        foldl_transpose_step rest x (1 <<< idx), foldl_transpose_xor rest x y,
        Nat.xor_assoc]
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Nat.zero_xor]
      rw [foldl_transpose_step rest x (1 <<< idx),
        foldl_transpose_step rest y (1 <<< idx),
        Nat.xor_assoc (1 <<< idx), xor_left_comm _ (1 <<< idx), xor_xor_cancel,
        foldl_transpose_xor rest x y]

theorem transpose8x8Ref_isF2Linear : IsF2Linear transpose8x8Ref := by
  refine ⟨?_, fun x y => foldl_transpose_xor (List.range 64) x y⟩
  unfold transpose8x8Ref
  have : ∀ l : List Nat,
      l.foldl (fun a idx => if (0 : Nat).testBit (8 * (idx % 8) + idx / 8) then a ^^^ (1 <<< idx) else a) 0 = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ rest ih => simpa using ih
  exact this (List.range 64)

/-- 3-pass SWAR `deltaSwap` `8×8` bit-matrix transpose equals the `(r, c) ↦ (c, r)` coordinate
specification on all 64-bit words (certified in 64 `F_2`-basis steps). -/
theorem transpose8x8_eq_ref : ∀ x, x < 2 ^ 64 → transpose8x8 x = transpose8x8Ref x :=
  checkF2LinearBasis_sound transpose8x8_isF2Linear transpose8x8Ref_isF2Linear (by decide +kernel)

theorem isF2Linear_comp {f g : Nat → Nat} (hf : IsF2Linear f) (hg : IsF2Linear g) :
    IsF2Linear (fun x => f (g x)) :=
  ⟨by dsimp only; rw [hg.1, hf.1], fun a b => by dsimp only; rw [hg.2, hf.2]⟩

theorem isF2Linear_id : IsF2Linear (fun x => x) := ⟨rfl, fun _ _ => rfl⟩

/-- `transpose8x8` is an exact involution on all 64-bit bit-matrices (`transpose8x8 (transpose8x8 x) = x`). -/
theorem transpose8x8_involutive : ∀ x, x < 2 ^ 64 → transpose8x8 (transpose8x8 x) = x :=
  checkF2LinearBasis_sound (isF2Linear_comp transpose8x8_isF2Linear transpose8x8_isF2Linear)
    isF2Linear_id (by decide +kernel)

/-! ## Section 3: Width-Parametric Harley–Seal `3 → 2` CSA, Borrow-Free SWAR & Lowering Bridges -/

/-- Exact 1-bit full-adder weight conservation at bit `i` across every bit-vector width `w`. -/
theorem csa_bit_conserve {w : Nat} (a b c : BitVec w) (i : Nat) :
    (a.getLsbD i).toNat + (b.getLsbD i).toNat + (c.getLsbD i).toNat =
      ((csaSum a b c).getLsbD i).toNat + 2 * ((csaCarry a b c).getLsbD i).toNat := by
  unfold csaSum csaCarry
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem foldl_popcnt_shift {w : Nat} (x : BitVec w) :
    ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun s i => s + (x.getLsbD i).toNat) acc =
        acc + l.foldl (fun s i => s + (x.getLsbD i).toNat) 0
  | [], acc => by simp
  | i :: rest, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_popcnt_shift x rest (acc + (x.getLsbD i).toNat),
      foldl_popcnt_shift x rest (x.getLsbD i).toNat, Nat.add_assoc]

private theorem foldl_csa_popcnt {w : Nat} (a b c : BitVec w) :
    ∀ (l : List Nat),
      l.foldl (fun s i => s + (a.getLsbD i).toNat) 0 +
        l.foldl (fun s i => s + (b.getLsbD i).toNat) 0 +
        l.foldl (fun s i => s + (c.getLsbD i).toNat) 0 =
      l.foldl (fun s i => s + ((csaSum a b c).getLsbD i).toNat) 0 +
        2 * l.foldl (fun s i => s + ((csaCarry a b c).getLsbD i).toNat) 0
  | [] => rfl
  | i :: rest => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_popcnt_shift a rest, foldl_popcnt_shift b rest, foldl_popcnt_shift c rest,
      foldl_popcnt_shift (csaSum a b c) rest, foldl_popcnt_shift (csaCarry a b c) rest]
    have hbit := csa_bit_conserve a b c i
    have hih := foldl_csa_popcnt a b c rest
    omega

/-- **Harley–Seal `3 → 2` CSA Popcount Conservation Theorem** (all widths `w : Nat`):
`popcnt(a) + popcnt(b) + popcnt(c) = popcnt(csaSum a b c) + 2 * popcnt(csaCarry a b c)`. -/
theorem csa_popcnt_conserve {w : Nat} (a b c : BitVec w) :
    bvPopcnt a + bvPopcnt b + bvPopcnt c =
      bvPopcnt (csaSum a b c) + 2 * bvPopcnt (csaCarry a b c) :=
  foldl_csa_popcnt a b c (List.range w)

private theorem mod_two_pow_succ_testBit (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + (n.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  by_cases h : (n / 2 ^ k) % 2 = 0
  · simp [h]
  · have h1 : (n / 2 ^ k) % 2 = 1 := by omega
    simp [h1]

private theorem csa_mod_two_pow {w : Nat} (a b c : BitVec w) :
    ∀ k : Nat,
      a.toNat % 2 ^ k + b.toNat % 2 ^ k + c.toNat % 2 ^ k =
        (csaSum a b c).toNat % 2 ^ k + 2 * ((csaCarry a b c).toNat % 2 ^ k)
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [mod_two_pow_succ_testBit a.toNat k, mod_two_pow_succ_testBit b.toNat k,
      mod_two_pow_succ_testBit c.toNat k, mod_two_pow_succ_testBit (csaSum a b c).toNat k,
      mod_two_pow_succ_testBit (csaCarry a b c).toNat k]
    have ih := csa_mod_two_pow a b c k
    have hbit := csa_bit_conserve a b c k
    simp only [BitVec.getLsbD] at hbit
    have hmul :
        (a.toNat.testBit k).toNat * 2 ^ k + (b.toNat.testBit k).toNat * 2 ^ k +
            (c.toNat.testBit k).toNat * 2 ^ k =
          ((csaSum a b c).toNat.testBit k).toNat * 2 ^ k +
            2 * (((csaCarry a b c).toNat.testBit k).toNat * 2 ^ k) := by
      have h1 := congrArg (· * 2 ^ k) hbit
      simp only [Nat.add_mul, Nat.mul_assoc] at h1
      exact h1
    omega

/-- **Exact Untruncated Natural-Number Harley–Seal CSA Identity** (all widths `w : Nat`):
`a.toNat + b.toNat + c.toNat = (csaSum a b c).toNat + 2 * (csaCarry a b c).toNat`. -/
theorem csa_toNat_exact {w : Nat} (a b c : BitVec w) :
    a.toNat + b.toNat + c.toNat = (csaSum a b c).toNat + 2 * (csaCarry a b c).toNat := by
  have h := csa_mod_two_pow a b c w
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt c.isLt,
    Nat.mod_eq_of_lt (csaSum a b c).isLt, Nat.mod_eq_of_lt (csaCarry a b c).isLt] at h
  exact h

/-- **Modular `BitVec w` Harley–Seal CSA Addition Identity** (all widths `w : Nat`):
`a + b + c = csaSum a b c + ((csaCarry a b c) <<< 1)`. -/
theorem csa_add_eq {w : Nat} (a b c : BitVec w) :
    a + b + c = csaSum a b c + ((csaCarry a b c) <<< 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  have h := csa_toNat_exact a b c
  rw [Nat.mod_add_mod, Nat.add_mod_mod,
    show (csaCarry a b c).toNat * 2 = 2 * (csaCarry a b c).toNat by omega, ← h]

/-! ### Borrow-Free SWAR Exact Per-Lane Zero-Byte & Byte-Equality Proofs -/

private theorem swarMask7F_getLsbD (k r : Nat) (hk : k < 8) (hr : r < 8) :
    swarMask7F.getLsbD (8 * k + r) = decide (r < 7) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> try omega
  all_goals
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> first | decide | omega

private theorem swar_carry_byte_boundary (u : BitVec 64) (hu : u = u &&& swarMask7F) (k : Nat) (hk : k < 8) :
    BitVec.carry (8 * k) u swarMask7F false = false := by
  cases k with
  | zero => exact BitVec.carry_zero
  | succ j =>
    have hidx : 8 * (j + 1) = (8 * j + 7) + 1 := by omega
    rw [hidx, BitVec.carry_succ]
    have hm : swarMask7F.getLsbD (8 * j + 7) = false := by
      rw [swarMask7F_getLsbD j 7 (by omega) (by decide)]; decide
    have hu7 : u.getLsbD (8 * j + 7) = false := by
      rw [hu, BitVec.getLsbD_and, hm, Bool.and_false]
    rw [hu7, hm]
    cases BitVec.carry (8 * j + 7) u swarMask7F false <;> rfl

private theorem swar_carry_step (u : BitVec 64) (k r : Nat) (hk : k < 8) (hr : r < 7) :
    BitVec.carry (8 * k + (r + 1)) u swarMask7F false =
      (u.getLsbD (8 * k + r) || BitVec.carry (8 * k + r) u swarMask7F false) := by
  rw [show 8 * k + (r + 1) = (8 * k + r) + 1 by omega, BitVec.carry_succ]
  have hm : swarMask7F.getLsbD (8 * k + r) = true := by
    rw [swarMask7F_getLsbD k r hk (by omega)]; simp [hr]
  rw [hm]
  cases u.getLsbD (8 * k + r) <;> cases BitVec.carry (8 * k + r) u swarMask7F false <;> rfl

private theorem extractByte64_getLsbD (x : BitVec 64) (k r : Nat) (_hk : k < 8) (hr : r < 8) :
    (extractByte64 x k).getLsbD r = x.getLsbD (8 * k + r) := by
  unfold extractByte64
  rw [BitVec.getLsbD_ofNat]
  simp only [hr, decide_true, Bool.true_and, BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
  rw [← BitVec.getLsbD]

private theorem extractByte64_eq_zero_iff (x : BitVec 64) (k : Nat) (hk : k < 8) :
    extractByte64 x k = 0#8 ↔
      (x.getLsbD (8 * k + 0) || x.getLsbD (8 * k + 1) || x.getLsbD (8 * k + 2) ||
       x.getLsbD (8 * k + 3) || x.getLsbD (8 * k + 4) || x.getLsbD (8 * k + 5) ||
       x.getLsbD (8 * k + 6) || x.getLsbD (8 * k + 7)) = false := by
  constructor
  · intro h0
    have hb : ∀ r < 8, x.getLsbD (8 * k + r) = false := fun r hr => by
      rw [← extractByte64_getLsbD x k r hk hr, h0, BitVec.getLsbD_zero]
    rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
    rfl
  · intro hall
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    rw [extractByte64_getLsbD x k r hk hr, BitVec.getLsbD_zero]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> try omega
    all_goals simp only [Bool.or_eq_false_iff] at hall; simp_all

/-- **Exact Per-Bit SWAR Zero-Byte Theorem**: for every byte `k < 8` and bit offset `r < 8`,
`(swarZeroByteMask64 x).getLsbD (8 * k + r)` is `true` iff `r = 7` AND byte `k` of `x` is `0#8`
(zero cross-lane borrow contamination on all 64-bit inputs!). -/
theorem swarZeroByteMask64_bit_exact (x : BitVec 64) {k r : Nat} (hk : k < 8) (hr : r < 8) :
    (swarZeroByteMask64 x).getLsbD (8 * k + r) =
      (decide (r = 7) && decide (extractByte64 x k = 0#8)) := by
  have hidx : 8 * k + r < 64 := by omega
  unfold swarZeroByteMask64
  rw [BitVec.getLsbD_not]
  simp only [hidx, decide_true, Bool.true_and, BitVec.getLsbD_or]
  by_cases hr7 : r < 7
  · have hm : swarMask7F.getLsbD (8 * k + r) = true := by
      rw [swarMask7F_getLsbD k r hk hr]; simp [hr7]
    have hnot7 : decide (r = 7) = false := by simp [show r ≠ 7 by omega]
    simp [hm, hnot7]
  · have r_eq : r = 7 := by omega
    subst r_eq
    have hm7 : swarMask7F.getLsbD (8 * k + 7) = false := by
      rw [swarMask7F_getLsbD k 7 hk (by decide)]; decide
    let u : BitVec 64 := x &&& swarMask7F
    have hu : u = u &&& swarMask7F := by simp [u, BitVec.and_assoc]
    have huBit : ∀ j < 7, u.getLsbD (8 * k + j) = x.getLsbD (8 * k + j) := fun j hj => by
      simp only [u, BitVec.getLsbD_and, swarMask7F_getLsbD k j hk (by omega), hj, decide_true, Bool.and_true]
    have hu7 : u.getLsbD (8 * k + 7) = false := by
      simp [u, BitVec.getLsbD_and, hm7]
    have hc7 : BitVec.carry (8 * k + 7) u swarMask7F false =
        (x.getLsbD (8 * k + 0) || x.getLsbD (8 * k + 1) || x.getLsbD (8 * k + 2) ||
         x.getLsbD (8 * k + 3) || x.getLsbD (8 * k + 4) || x.getLsbD (8 * k + 5) ||
         x.getLsbD (8 * k + 6)) := by
      rw [swar_carry_step u k 6 hk (by decide), swar_carry_step u k 5 hk (by decide),
        swar_carry_step u k 4 hk (by decide), swar_carry_step u k 3 hk (by decide),
        swar_carry_step u k 2 hk (by decide), swar_carry_step u k 1 hk (by decide),
        swar_carry_step u k 0 hk (by decide),
        show 8 * k + 0 = 8 * k by omega, swar_carry_byte_boundary u hu k hk,
        Bool.or_false, ← show 8 * k + 0 = 8 * k by omega,
        huBit 0 (by decide), huBit 1 (by decide), huBit 2 (by decide), huBit 3 (by decide),
        huBit 4 (by decide), huBit 5 (by decide), huBit 6 (by decide)]
      ac_rfl
    change (!((((u + swarMask7F).getLsbD (8 * k + 7) || x.getLsbD (8 * k + 7)) ||
        swarMask7F.getLsbD (8 * k + 7)))) = (decide (7 = 7) && decide (extractByte64 x k = 0#8))
    rw [BitVec.getLsbD_add hidx, hu7, hm7, Bool.false_xor, Bool.false_xor, Bool.or_false, hc7]
    by_cases hz : extractByte64 x k = 0#8
    · have hfalse := (extractByte64_eq_zero_iff x k hk).mp hz
      rw [hfalse]; simp [hz]
    · have htrue : (x.getLsbD (8 * k + 0) || x.getLsbD (8 * k + 1) || x.getLsbD (8 * k + 2) ||
          x.getLsbD (8 * k + 3) || x.getLsbD (8 * k + 4) || x.getLsbD (8 * k + 5) ||
          x.getLsbD (8 * k + 6) || x.getLsbD (8 * k + 7)) = true := by
        cases h : (x.getLsbD (8 * k + 0) || x.getLsbD (8 * k + 1) || x.getLsbD (8 * k + 2) ||
          x.getLsbD (8 * k + 3) || x.getLsbD (8 * k + 4) || x.getLsbD (8 * k + 5) ||
          x.getLsbD (8 * k + 6) || x.getLsbD (8 * k + 7))
        · exact absurd ((extractByte64_eq_zero_iff x k hk).mpr h) hz
        · rfl
      rw [htrue]; simp [hz]

theorem swarZeroByteMask64_msb_iff (x : BitVec 64) {k : Nat} (hk : k < 8) :
    (swarZeroByteMask64 x).getLsbD (8 * k + 7) = true ↔ extractByte64 x k = 0#8 := by
  rw [swarZeroByteMask64_bit_exact x hk (by decide)]
  simp

private theorem repeatByte64_all :
    (List.range 256).all (fun t =>
      (List.range 8).all fun k =>
        extractByte64 (repeatByte64 (BitVec.ofNat 8 t)) k == BitVec.ofNat 8 t) = true := by
  decide +kernel

private theorem extractByte64_repeatByte64 (target : BitVec 8) {k : Nat} (hk : k < 8) :
    extractByte64 (repeatByte64 target) k = target := by
  have hall := repeatByte64_all
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hall
  have h1 := hall target.toNat target.isLt k hk
  simpa [BitVec.ofNat_toNat] using h1

private theorem extractByte64_xor (x y : BitVec 64) {k : Nat} (hk : k < 8) :
    extractByte64 (x ^^^ y) k = extractByte64 x k ^^^ extractByte64 y k := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  rw [BitVec.getLsbD_xor, extractByte64_getLsbD _ k r hk hr,
    extractByte64_getLsbD _ k r hk hr, extractByte64_getLsbD _ k r hk hr, BitVec.getLsbD_xor]

/-- **Exact Per-Lane SWAR Byte-Equality Theorem**: bit `8 * k + 7` of `swarEqByteMask64 x target`
is `true` iff byte `k` of `x` equals `target`, across all 8 bytes simultaneously. -/
theorem swarEqByteMask64_msb_iff (x : BitVec 64) (target : BitVec 8) {k : Nat} (hk : k < 8) :
    (swarEqByteMask64 x target).getLsbD (8 * k + 7) = true ↔ extractByte64 x k = target := by
  unfold swarEqByteMask64
  rw [swarZeroByteMask64_msb_iff _ hk, extractByte64_xor x _ hk, extractByte64_repeatByte64 target hk]
  constructor
  · intro h
    have := congrArg (· ^^^ target) h
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using this
  · intro h; rw [h, BitVec.xor_self]

/-! ### `SimdLower` LLVM Vector Lowering Proofs (`runCsa` & `runSwarZeroByte`) -/

private def zipWith3 {α β γ δ : Type} (f : α → β → γ → δ) : List α → List β → List γ → List δ
  | x :: xs, y :: ys, z :: zs => f x y z :: zipWith3 f xs ys zs
  | _, _, _ => []

private theorem zipWith_zipWith_eq {α : Type} (f : α → α → α) (g : α → α → α) :
    ∀ (xs ys zs : List α),
      List.zipWith g (List.zipWith f xs ys) zs = zipWith3 (fun x y z => g (f x y) z) xs ys zs
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => rfl
  | x :: xs, y :: ys, z :: zs => by
    simp [zipWith3, zipWith_zipWith_eq f g xs ys zs]

private theorem zipWith_pair_zipWith {α : Type} (f₁ f₂ g h : α → α → α) :
    ∀ (xs ys zs : List α),
      List.zipWith h (List.zipWith f₁ xs ys) (List.zipWith g (List.zipWith f₂ xs ys) zs) =
        zipWith3 (fun x y z => h (f₁ x y) (g (f₂ x y) z)) xs ys zs
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => rfl
  | x :: xs, y :: ys, z :: zs => by
    simp [zipWith3, zipWith_pair_zipWith f₁ f₂ g h xs ys zs]

private theorem zipWith3_clamped {g : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64} {t : ScalarTy}
    (hg : ∀ a b c, t.clamp (g a b c) = g a b c) :
    ∀ (xs ys zs : List (BitVec 64)) (u : BitVec 64), u ∈ zipWith3 g xs ys zs → t.clamp u = u
  | x :: xs, y :: ys, z :: zs, u, hu => by
    rcases List.mem_cons.mp hu with rfl | hm
    · exact hg x y z
    · exact zipWith3_clamped hg xs ys zs u hm
  | [], _, _, _, hu | _ :: _, [], _, _, hu | _ :: _, _ :: _, [], _, hu => by
    simp [zipWith3] at hu

/-- `SimdLower` Consumer #1A: `<N x iW>` Harley–Seal `3 → 2` CSA (`csaInstrs`) executes 5 real
`LLVMInstr.vbin` instructions through `LLVMAst.Eval.execInstrsBy` across every portable shape,
producing clamped lane-wise `(csaSum, csaCarry)` in `(outReg, carryReg)`. -/
theorem simdLower_runCsa_sound {s : VecShape} (hs : s ∈ portableShapes)
    (xs ys zs : List (BitVec 64)) :
    runCsa s.elem s.lanes xs ys zs =
      some (zipWith3 (fun x y z => s.elem.clamp (x ^^^ y ^^^ z)) xs ys zs,
            zipWith3 (fun x y z => s.elem.clamp ((x &&& y) ||| ((x ^^^ y) &&& z))) xs ys zs) := by
  obtain ⟨w, hw, hwb⟩ := elemWidth_of_portable hs
  let st0 := triInitial w xs ys zs
  have h0a : lookupReg st0 aReg = some (vecVal w xs) := by simp [st0, triInitial, lookupReg]
  have h0b : lookupReg st0 bReg = some (vecVal w ys) := by
    have : (bReg == aReg) = false := by decide
    simp [st0, triInitial, lookupReg, List.lookup_cons, this]
  have h0c : lookupReg st0 cReg = some (vecVal w zs) := by
    have h1 : (cReg == aReg) = false := by decide
    have h2 : (cReg == bReg) = false := by decide
    simp [st0, triInitial, lookupReg, List.lookup_cons, h1, h2]
  have s1 := step_vbin st0 csaXorReg .xor s.lanes w _ _ _ _ _
    (evalTyped_vecReg h0a s.lanes) (evalTyped_vecReg h0b s.lanes)
    (vecPoison_lanes id w xs) (vecPoison_lanes id w ys)
    (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .bxor s.elem) (lanewiseLane .bxor hw) xs ys)
  let xys := List.zipWith (laneFn .bxor s.elem) xs ys
  let st1 := bindReg st0 csaXorReg (vecVal w xys)
  have h1x : lookupReg st1 csaXorReg = some (vecVal w xys) := lookup_bind_self ..
  have h1c : lookupReg st1 cReg = some (vecVal w zs) := by
    rw [lookup_bind_ne (by decide)]; exact h0c
  have h1a : lookupReg st1 aReg = some (vecVal w xs) := by
    rw [lookup_bind_ne (by decide)]; exact h0a
  have h1b : lookupReg st1 bReg = some (vecVal w ys) := by
    rw [lookup_bind_ne (by decide)]; exact h0b
  have s2 := step_vbin st1 outReg .xor s.lanes w _ _ _ _ _
    (evalTyped_vecReg h1x s.lanes) (evalTyped_vecReg h1c s.lanes)
    (vecPoison_lanes id w xys) (vecPoison_lanes id w zs)
    (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .bxor s.elem) (lanewiseLane .bxor hw) xys zs)
  let sums := List.zipWith (laneFn .bxor s.elem) xys zs
  let st2 := bindReg st1 outReg (vecVal w sums)
  have h2a : lookupReg st2 aReg = some (vecVal w xs) := by rw [lookup_bind_ne (by decide)]; exact h1a
  have h2b : lookupReg st2 bReg = some (vecVal w ys) := by rw [lookup_bind_ne (by decide)]; exact h1b
  have h2c : lookupReg st2 cReg = some (vecVal w zs) := by rw [lookup_bind_ne (by decide)]; exact h1c
  have h2x : lookupReg st2 csaXorReg = some (vecVal w xys) := by rw [lookup_bind_ne (by decide)]; exact h1x
  have h2out : lookupReg st2 outReg = some (vecVal w sums) := lookup_bind_self ..
  have s3 := step_vbin st2 csaAnd1Reg .and_ s.lanes w _ _ _ _ _
    (evalTyped_vecReg h2a s.lanes) (evalTyped_vecReg h2b s.lanes)
    (vecPoison_lanes id w xs) (vecPoison_lanes id w ys)
    (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .band s.elem) (lanewiseLane .band hw) xs ys)
  let ab := List.zipWith (laneFn .band s.elem) xs ys
  let st3 := bindReg st2 csaAnd1Reg (vecVal w ab)
  have h3x : lookupReg st3 csaXorReg = some (vecVal w xys) := by rw [lookup_bind_ne (by decide)]; exact h2x
  have h3c : lookupReg st3 cReg = some (vecVal w zs) := by rw [lookup_bind_ne (by decide)]; exact h2c
  have h3ab : lookupReg st3 csaAnd1Reg = some (vecVal w ab) := lookup_bind_self ..
  have h3out : lookupReg st3 outReg = some (vecVal w sums) := by rw [lookup_bind_ne (by decide)]; exact h2out
  have s4 := step_vbin st3 csaAnd2Reg .and_ s.lanes w _ _ _ _ _
    (evalTyped_vecReg h3x s.lanes) (evalTyped_vecReg h3c s.lanes)
    (vecPoison_lanes id w xys) (vecPoison_lanes id w zs)
    (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .band s.elem) (lanewiseLane .band hw) xys zs)
  let xyc := List.zipWith (laneFn .band s.elem) xys zs
  let st4 := bindReg st3 csaAnd2Reg (vecVal w xyc)
  have h4ab : lookupReg st4 csaAnd1Reg = some (vecVal w ab) := by rw [lookup_bind_ne (by decide)]; exact h3ab
  have h4xyc : lookupReg st4 csaAnd2Reg = some (vecVal w xyc) := lookup_bind_self ..
  have h4out : lookupReg st4 outReg = some (vecVal w sums) := by rw [lookup_bind_ne (by decide)]; exact h3out
  have s5 := step_vbin st4 carryReg .or_ s.lanes w _ _ _ _ _
    (evalTyped_vecReg h4ab s.lanes) (evalTyped_vecReg h4xyc s.lanes)
    (vecPoison_lanes id w ab) (vecPoison_lanes id w xyc)
    (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .bor s.elem) (lanewiseLane .bor hw) ab xyc)
  let carries := List.zipWith (laneFn .bor s.elem) ab xyc
  let st5 := bindReg st4 carryReg (vecVal w carries)
  have h5out : lookupReg st5 outReg = some (vecVal w sums) := by rw [lookup_bind_ne (by decide)]; exact h4out
  have h5car : lookupReg st5 carryReg = some (vecVal w carries) := lookup_bind_self ..
  have hrun : runSeq st0 (csaInstrs w s.lanes) = some st5 := by
    change stepInstrBy noCall st0 _ = .inr st1 at s1
    change stepInstrBy noCall st1 _ = .inr st2 at s2
    change stepInstrBy noCall st2 _ = .inr st3 at s3
    change stepInstrBy noCall st3 _ = .inr st4 at s4
    change stepInstrBy noCall st4 _ = .inr st5 at s5
    dsimp [csaInstrs]
    rw [runSeq_cons _ s1, runSeq_cons _ s2, runSeq_cons _ s3, runSeq_cons _ s4, runSeq_cons _ s5]
    rfl
  have hSumsEq : sums = zipWith3 (fun x y z => s.elem.clamp (x ^^^ y ^^^ z)) xs ys zs := by
    dsimp [sums, xys]
    rw [zipWith_zipWith_eq]
    have hfn : (fun x y z => laneFn .bxor s.elem (laneFn .bxor s.elem x y) z) =
        (fun x y z => s.elem.clamp (x ^^^ y ^^^ z)) := by
      funext x y z
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [laneFn, ScalarTy.clamp, BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> cases s.elem.mask64.getLsbD i <;> rfl
    rw [hfn]
  have hCarriesEq : carries =
      zipWith3 (fun x y z => s.elem.clamp ((x &&& y) ||| ((x ^^^ y) &&& z))) xs ys zs := by
    dsimp [carries, ab, xyc, xys]
    rw [zipWith_pair_zipWith]
    have hfn : (fun x y z =>
        laneFn .bor s.elem (laneFn .band s.elem x y) (laneFn .band s.elem (laneFn .bxor s.elem x y) z)) =
        (fun x y z => s.elem.clamp ((x &&& y) ||| ((x ^^^ y) &&& z))) := by
      funext x y z
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [laneFn, ScalarTy.clamp, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> cases s.elem.mask64.getLsbD i <;> rfl
    rw [hfn]
  have hrOut := readVec_of hwb h5out (by
    rw [hSumsEq]
    exact zipWith3_clamped (fun a b c => clamp_clamp s.elem _) xs ys zs)
  have hrCar : readCarryVec s.elem st5 = some carries := by
    simp [readCarryVec, h5car, lanesOfVal_vecVal hwb carries (by
      rw [hCarriesEq]
      exact zipWith3_clamped (fun a b c => clamp_clamp s.elem _) xs ys zs)]
  unfold runCsa
  change ((elemWidth s.elem).bind fun w' =>
    (runSeq (triInitial w' xs ys zs) (csaInstrs w' s.lanes)).bind fun st' =>
      (readVec s.elem st').bind fun s_1 =>
        (readCarryVec s.elem st').bind fun c => some (s_1, c)) = _
  rw [hw]; dsimp only [Option.bind]
  change ((runSeq st0 (csaInstrs w s.lanes)).bind fun st' =>
    (readVec s.elem st').bind fun s_1 =>
      (readCarryVec s.elem st').bind fun c => some (s_1, c)) = _
  rw [hrun]; dsimp only [Option.bind]
  rw [hrOut, hrCar]; dsimp only [Option.bind]
  rw [hSumsEq, hCarriesEq]

private theorem zipWith3_getD {α : Type} (d : α) (g : α → α → α → α) :
    ∀ (xs ys zs : List α) (i : Nat),
      i < xs.length → i < ys.length → i < zs.length →
      (zipWith3 g xs ys zs).getD i d = g (xs.getD i d) (ys.getD i d) (zs.getD i d)
  | _ :: _, _ :: _, _ :: _, 0, _, _, _ => rfl
  | _ :: xs, _ :: ys, _ :: zs, i + 1, hx, hy, hz =>
    zipWith3_getD d g xs ys zs i (Nat.lt_of_succ_lt_succ hx)
      (Nat.lt_of_succ_lt_succ hy) (Nat.lt_of_succ_lt_succ hz)
  | [], _, _, _, hx, _, _ => absurd hx (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, hy, _ => absurd hy (Nat.not_lt_zero _)
  | _ :: _, _ :: _, [], _, _, _, hz => absurd hz (Nat.not_lt_zero _)

/-- End-to-end composition of `simdLower_runCsa_sound` (LLVM vector execution of `csaInstrs`) with
`csa_popcnt_conserve` and `csa_toNat_exact` at exact element bit-width `s.elem.bits` on every lane. -/
theorem simdLower_runCsa_popcnt_toNat_conserve {s : VecShape} (hs : s ∈ portableShapes)
    (xs ys zs sums carries : List (BitVec 64))
    (hrun : runCsa s.elem s.lanes xs ys zs = some (sums, carries))
    {i : Nat} (hix : i < xs.length) (hiy : i < ys.length) (hiz : i < zs.length) :
    let a := (xs.getD i 0#64).setWidth s.elem.bits
    let b := (ys.getD i 0#64).setWidth s.elem.bits
    let c := (zs.getD i 0#64).setWidth s.elem.bits
    let sm := (sums.getD i 0#64).setWidth s.elem.bits
    let cr := (carries.getD i 0#64).setWidth s.elem.bits
    bvPopcnt a + bvPopcnt b + bvPopcnt c = bvPopcnt sm + 2 * bvPopcnt cr ∧
      a.toNat + b.toNat + c.toNat = sm.toNat + 2 * cr.toNat := by
  obtain ⟨w, hw, hwb⟩ := elemWidth_of_portable hs
  rw [simdLower_runCsa_sound hs xs ys zs] at hrun
  injection hrun with hpair
  injection hpair with hsums hcars
  subst hsums hcars
  rw [zipWith3_getD 0#64 _ xs ys zs i hix hiy hiz,
    zipWith3_getD 0#64 _ xs ys zs i hix hiy hiz]
  have hclSet : ∀ v : BitVec 64, (s.elem.clamp v).setWidth s.elem.bits = v.setWidth s.elem.bits := by
    intro v; rw [← hwb]; exact setWidth_clamp hw v
  dsimp only
  rw [hclSet, hclSet]
  have hsmEq : ((xs.getD i 0#64) ^^^ (ys.getD i 0#64) ^^^ (zs.getD i 0#64)).setWidth s.elem.bits =
      csaSum ((xs.getD i 0#64).setWidth s.elem.bits) ((ys.getD i 0#64).setWidth s.elem.bits)
        ((zs.getD i 0#64).setWidth s.elem.bits) := by
    simp [csaSum, BitVec.setWidth_xor]
  have hcrEq : (((xs.getD i 0#64) &&& (ys.getD i 0#64)) |||
        (((xs.getD i 0#64) ^^^ (ys.getD i 0#64)) &&& (zs.getD i 0#64))).setWidth s.elem.bits =
      csaCarry ((xs.getD i 0#64).setWidth s.elem.bits) ((ys.getD i 0#64).setWidth s.elem.bits)
        ((zs.getD i 0#64).setWidth s.elem.bits) := by
    simp [csaCarry, BitVec.setWidth_or, BitVec.setWidth_and, BitVec.setWidth_xor]
  rw [hsmEq, hcrEq]
  exact ⟨csa_popcnt_conserve .., csa_toNat_exact ..⟩

/-- `SimdLower` Consumer #1C (`SimdChoose.preferHarleySealCsa` in `BuildExe` closure):
cost-gated 3-operand vector lowering (`lowerTriAddInstrs`, selecting `csaFoldAddInstrs` when
`vectorBlocks ≥ 8` and `twoAddInstrs` otherwise) executes through `LLVMAst.Eval.execInstrsBy` across
every portable shape to `s.elem.clamp (x + y + z)` (certified via `csa_add_eq`). -/
theorem simdLower_runLowerTriAdd_sound (vectorBlocks : Nat) {s : VecShape} (hs : s ∈ portableShapes)
    (xs ys zs : List (BitVec 64)) :
    runLowerTriAdd vectorBlocks s.elem s.lanes xs ys zs =
      some (zipWith3 (fun x y z => s.elem.clamp (x + y + z)) xs ys zs) := by
  obtain ⟨w, hw, hwb⟩ := elemWidth_of_portable hs
  have hle := (elemWidth_le hw).1
  let st0 := triInitial w xs ys zs
  have h0a : lookupReg st0 aReg = some (vecVal w xs) := by simp [st0, triInitial, lookupReg]
  have h0b : lookupReg st0 bReg = some (vecVal w ys) := by
    have : (bReg == aReg) = false := by decide
    simp [st0, triInitial, lookupReg, List.lookup_cons, this]
  have h0c : lookupReg st0 cReg = some (vecVal w zs) := by
    have h1 : (cReg == aReg) = false := by decide
    have h2 : (cReg == bReg) = false := by decide
    simp [st0, triInitial, lookupReg, List.lookup_cons, h1, h2]
  have hclampAdd : ∀ u v : BitVec 64,
      s.elem.clamp (s.elem.clamp u + v) = s.elem.clamp (u + v) := fun u v => by
    rw [clamp_eq_setWidth hw (s.elem.clamp u + v), clamp_eq_setWidth hw (u + v),
      BitVec.setWidth_add _ _ hle, setWidth_clamp hw u, ← BitVec.setWidth_add _ _ hle]
  have hclampAddR : ∀ u v : BitVec 64,
      s.elem.clamp (u + s.elem.clamp v) = s.elem.clamp (u + v) := fun u v => by
    rw [BitVec.add_comm u (s.elem.clamp v), hclampAdd v u, BitVec.add_comm v u]
  unfold runLowerTriAdd lowerTriAddInstrs
  change ((elemWidth s.elem).bind fun w' =>
    (runSeq (triInitial w' xs ys zs)
      (if preferHarleySealCsa vectorBlocks then csaFoldAddInstrs w' s.lanes
       else twoAddInstrs w' s.lanes)).bind fun st' =>
      readVec s.elem st') = _
  rw [hw]; dsimp only [Option.bind]
  by_cases hgate : preferHarleySealCsa vectorBlocks = true
  · simp only [hgate, ↓reduceIte]
    have s1 := step_vbin st0 csaXorReg .xor s.lanes w _ _ _ _ _
      (evalTyped_vecReg h0a s.lanes) (evalTyped_vecReg h0b s.lanes)
      (vecPoison_lanes id w xs) (vecPoison_lanes id w ys)
      (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .bxor s.elem) (lanewiseLane .bxor hw) xs ys)
    let xys := List.zipWith (laneFn .bxor s.elem) xs ys
    let st1 := bindReg st0 csaXorReg (vecVal w xys)
    have h1x : lookupReg st1 csaXorReg = some (vecVal w xys) := lookup_bind_self ..
    have h1c : lookupReg st1 cReg = some (vecVal w zs) := by rw [lookup_bind_ne (by decide)]; exact h0c
    have h1a : lookupReg st1 aReg = some (vecVal w xs) := by rw [lookup_bind_ne (by decide)]; exact h0a
    have h1b : lookupReg st1 bReg = some (vecVal w ys) := by rw [lookup_bind_ne (by decide)]; exact h0b
    have s2 := step_vbin st1 csaSumTmpReg .xor s.lanes w _ _ _ _ _
      (evalTyped_vecReg h1x s.lanes) (evalTyped_vecReg h1c s.lanes)
      (vecPoison_lanes id w xys) (vecPoison_lanes id w zs)
      (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .bxor s.elem) (lanewiseLane .bxor hw) xys zs)
    let sums := List.zipWith (laneFn .bxor s.elem) xys zs
    let st2 := bindReg st1 csaSumTmpReg (vecVal w sums)
    have h2a : lookupReg st2 aReg = some (vecVal w xs) := by rw [lookup_bind_ne (by decide)]; exact h1a
    have h2b : lookupReg st2 bReg = some (vecVal w ys) := by rw [lookup_bind_ne (by decide)]; exact h1b
    have h2c : lookupReg st2 cReg = some (vecVal w zs) := by rw [lookup_bind_ne (by decide)]; exact h1c
    have h2x : lookupReg st2 csaXorReg = some (vecVal w xys) := by rw [lookup_bind_ne (by decide)]; exact h1x
    have h2sum : lookupReg st2 csaSumTmpReg = some (vecVal w sums) := lookup_bind_self ..
    have s3 := step_vbin st2 csaAnd1Reg .and_ s.lanes w _ _ _ _ _
      (evalTyped_vecReg h2a s.lanes) (evalTyped_vecReg h2b s.lanes)
      (vecPoison_lanes id w xs) (vecPoison_lanes id w ys)
      (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .band s.elem) (lanewiseLane .band hw) xs ys)
    let ab := List.zipWith (laneFn .band s.elem) xs ys
    let st3 := bindReg st2 csaAnd1Reg (vecVal w ab)
    have h3x : lookupReg st3 csaXorReg = some (vecVal w xys) := by rw [lookup_bind_ne (by decide)]; exact h2x
    have h3c : lookupReg st3 cReg = some (vecVal w zs) := by rw [lookup_bind_ne (by decide)]; exact h2c
    have h3ab : lookupReg st3 csaAnd1Reg = some (vecVal w ab) := lookup_bind_self ..
    have h3sum : lookupReg st3 csaSumTmpReg = some (vecVal w sums) := by rw [lookup_bind_ne (by decide)]; exact h2sum
    have s4 := step_vbin st3 csaAnd2Reg .and_ s.lanes w _ _ _ _ _
      (evalTyped_vecReg h3x s.lanes) (evalTyped_vecReg h3c s.lanes)
      (vecPoison_lanes id w xys) (vecPoison_lanes id w zs)
      (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .band s.elem) (lanewiseLane .band hw) xys zs)
    let xyc := List.zipWith (laneFn .band s.elem) xys zs
    let st4 := bindReg st3 csaAnd2Reg (vecVal w xyc)
    have h4ab : lookupReg st4 csaAnd1Reg = some (vecVal w ab) := by rw [lookup_bind_ne (by decide)]; exact h3ab
    have h4xyc : lookupReg st4 csaAnd2Reg = some (vecVal w xyc) := lookup_bind_self ..
    have h4sum : lookupReg st4 csaSumTmpReg = some (vecVal w sums) := by rw [lookup_bind_ne (by decide)]; exact h3sum
    have s5 := step_vbin st4 carryReg .or_ s.lanes w _ _ _ _ _
      (evalTyped_vecReg h4ab s.lanes) (evalTyped_vecReg h4xyc s.lanes)
      (vecPoison_lanes id w ab) (vecPoison_lanes id w xyc)
      (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .bor s.elem) (lanewiseLane .bor hw) ab xyc)
    let carries := List.zipWith (laneFn .bor s.elem) ab xyc
    let st5 := bindReg st4 carryReg (vecVal w carries)
    have h5car : lookupReg st5 carryReg = some (vecVal w carries) := lookup_bind_self ..
    have h5sum : lookupReg st5 csaSumTmpReg = some (vecVal w sums) := by rw [lookup_bind_ne (by decide)]; exact h4sum
    have s6 := step_vbin st5 csaDblReg .add s.lanes w _ _ _ _ _
      (evalTyped_vecReg h5car s.lanes) (evalTyped_vecReg h5car s.lanes)
      (vecPoison_lanes id w carries) (vecPoison_lanes id w carries)
      (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .add s.elem) (lanewiseLane .add hw) carries carries)
    let dbls := List.zipWith (laneFn .add s.elem) carries carries
    let st6 := bindReg st5 csaDblReg (vecVal w dbls)
    have h6dbl : lookupReg st6 csaDblReg = some (vecVal w dbls) := lookup_bind_self ..
    have h6sum : lookupReg st6 csaSumTmpReg = some (vecVal w sums) := by rw [lookup_bind_ne (by decide)]; exact h5sum
    have s7 := step_vbin st6 outReg .add s.lanes w _ _ _ _ _
      (evalTyped_vecReg h6sum s.lanes) (evalTyped_vecReg h6dbl s.lanes)
      (vecPoison_lanes id w sums) (vecPoison_lanes id w dbls)
      (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .add s.elem) (lanewiseLane .add hw) sums dbls)
    let finals := List.zipWith (laneFn .add s.elem) sums dbls
    let st7 := bindReg st6 outReg (vecVal w finals)
    have hrun : runSeq st0 (csaFoldAddInstrs w s.lanes) = some st7 := by
      change stepInstrBy noCall st0 _ = .inr st1 at s1
      change stepInstrBy noCall st1 _ = .inr st2 at s2
      change stepInstrBy noCall st2 _ = .inr st3 at s3
      change stepInstrBy noCall st3 _ = .inr st4 at s4
      change stepInstrBy noCall st4 _ = .inr st5 at s5
      change stepInstrBy noCall st5 _ = .inr st6 at s6
      change stepInstrBy noCall st6 _ = .inr st7 at s7
      dsimp [csaFoldAddInstrs]
      rw [runSeq_cons _ s1, runSeq_cons _ s2, runSeq_cons _ s3, runSeq_cons _ s4,
        runSeq_cons _ s5, runSeq_cons _ s6, runSeq_cons _ s7]
      rfl
    have hSumsEq : sums = zipWith3 (fun x y z => s.elem.clamp (x ^^^ y ^^^ z)) xs ys zs := by
      dsimp [sums, xys]; rw [zipWith_zipWith_eq]
      congr 1; funext x y z
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [laneFn, ScalarTy.clamp, BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> cases s.elem.mask64.getLsbD i <;> rfl
    have hCarriesEq : carries =
        zipWith3 (fun x y z => s.elem.clamp ((x &&& y) ||| ((x ^^^ y) &&& z))) xs ys zs := by
      dsimp [carries, ab, xyc, xys]; rw [zipWith_pair_zipWith]
      congr 1; funext x y z
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [laneFn, ScalarTy.clamp, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> cases s.elem.mask64.getLsbD i <;> rfl
    have hFinalsEq : finals = zipWith3 (fun x y z => s.elem.clamp (x + y + z)) xs ys zs := by
      dsimp [finals, dbls]
      rw [hSumsEq, hCarriesEq]
      have hzip3 : ∀ (f₁ f₂ : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
          (l₁ l₂ l₃ : List (BitVec 64)),
          List.zipWith (laneFn .add s.elem) (zipWith3 f₁ l₁ l₂ l₃)
            (List.zipWith (laneFn .add s.elem) (zipWith3 f₂ l₁ l₂ l₃) (zipWith3 f₂ l₁ l₂ l₃)) =
          zipWith3 (fun x y z => laneFn .add s.elem (f₁ x y z) (laneFn .add s.elem (f₂ x y z) (f₂ x y z))) l₁ l₂ l₃ := by
        intro f₁ f₂ l₁ l₂ l₃
        induction l₁ generalizing l₂ l₃ with
        | nil => rfl
        | cons x rx ih =>
          cases l₂ with
          | nil => rfl
          | cons y ry =>
            cases l₃ with
            | nil => rfl
            | cons z rz =>
              dsimp only [zipWith3, List.zipWith]
              rw [ih ry rz]
      rw [hzip3]
      congr 1; funext x y z
      dsimp only [laneFn]
      have hdbl : ∀ u : BitVec 64, u + u = u <<< 1 := fun u => by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
        omega
      rw [clamp_eq_setWidth hw, clamp_eq_setWidth hw (x + y + z),
        BitVec.setWidth_add _ _ hle, setWidth_clamp hw, setWidth_clamp hw,
        BitVec.setWidth_add _ _ hle, setWidth_clamp hw,
        ← BitVec.setWidth_add _ _ hle, ← BitVec.setWidth_add _ _ hle,
        hdbl, ← csaCarry, ← csaSum, ← csa_add_eq x y z]
    change ((runSeq st0 (csaFoldAddInstrs w s.lanes)).bind fun st' => readVec s.elem st') = _
    rw [hrun]; dsimp only [Option.bind]
    rw [readVec_of hwb (lookup_bind_self st6 outReg (vecVal w finals)) (by
      rw [hFinalsEq]; exact zipWith3_clamped (fun a b c => clamp_clamp s.elem _) xs ys zs), hFinalsEq]
  · simp only [hgate, Bool.false_eq_true, ↓reduceIte]
    have s1 := step_vbin st0 twoAddMidReg .add s.lanes w _ _ _ _ _
      (evalTyped_vecReg h0a s.lanes) (evalTyped_vecReg h0b s.lanes)
      (vecPoison_lanes id w xs) (vecPoison_lanes id w ys)
      (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .add s.elem) (lanewiseLane .add hw) xs ys)
    let mids := List.zipWith (laneFn .add s.elem) xs ys
    let st1 := bindReg st0 twoAddMidReg (vecVal w mids)
    have h1m : lookupReg st1 twoAddMidReg = some (vecVal w mids) := lookup_bind_self ..
    have h1c : lookupReg st1 cReg = some (vecVal w zs) := by rw [lookup_bind_ne (by decide)]; exact h0c
    have s2 := step_vbin st1 outReg .add s.lanes w _ _ _ _ _
      (evalTyped_vecReg h1m s.lanes) (evalTyped_vecReg h1c s.lanes)
      (vecPoison_lanes id w mids) (vecPoison_lanes id w zs)
      (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .add s.elem) (lanewiseLane .add hw) mids zs)
    let finals := List.zipWith (laneFn .add s.elem) mids zs
    let st2 := bindReg st1 outReg (vecVal w finals)
    have hrun : runSeq st0 (twoAddInstrs w s.lanes) = some st2 := by
      change stepInstrBy noCall st0 _ = .inr st1 at s1
      change stepInstrBy noCall st1 _ = .inr st2 at s2
      dsimp [twoAddInstrs]
      rw [runSeq_cons _ s1, runSeq_cons _ s2]; rfl
    have hFinalsEq : finals = zipWith3 (fun x y z => s.elem.clamp (x + y + z)) xs ys zs := by
      dsimp [finals, mids]; rw [zipWith_zipWith_eq]
      congr 1; funext x y z; exact hclampAdd (x + y) z
    change ((runSeq st0 (twoAddInstrs w s.lanes)).bind fun st' => readVec s.elem st') = _
    rw [hrun]; dsimp only [Option.bind]
    rw [readVec_of hwb (lookup_bind_self st1 outReg (vecVal w finals)) (by
      rw [hFinalsEq]; exact zipWith3_clamped (fun a b c => clamp_clamp s.elem _) xs ys zs), hFinalsEq]

private theorem tmpName_ne_short (k : Nat) {r : RegName} (hr : r.length ≤ 15) : tmpName k ≠ r := by
  intro heq
  have h1 := congrArg String.length heq
  have h2 := tmpName_length k
  omega

private theorem splatAt_custom_run (tmpIdx : Nat) (dst : RegName) (_hdst : dst ≠ tmpName tmpIdx)
    (st : ExecState) (w : IntWidth) (n : Nat) (hn : 0 < n) (m : BitVec 64)
    (rest : List LLVMInstr) :
    runSeq st (splatInstrsAt tmpIdx dst w n m ++ rest) =
      runSeq (bindReg (bindReg st (tmpName tmpIdx)
          (LLVMVal.agg ((List.replicate n (LLVMVal.bits w (BitVec.ofNat w.bits 0))).set 0
            (laneVal w m))))
        dst (vecVal w (List.replicate n m))) rest := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := step_insert st (tmpName tmpIdx) (n + 1) w .constZero (laneOp w m)
    (List.replicate (n + 1) (LLVMVal.bits w (BitVec.ofNat w.bits 0))) 0 (by decide)
    (by simp only [evalTypedOperand]; exact zeroOf_vec _ _)
  simp only [show ¬ n + 1 ≤ 0 by omega, ite_false] at h1
  have hv : evalTypedOperand st (.int w) (laneOp w m) = laneVal w m := rfl
  rw [hv] at h1
  have hl : evalTypedOperand (bindReg st (tmpName tmpIdx)
      (LLVMVal.agg ((List.replicate (n + 1) (LLVMVal.bits w (BitVec.ofNat w.bits 0))).set 0
        (laneVal w m)))) (.vec (n + 1) (.int w)) (.reg (tmpName tmpIdx)) =
      LLVMVal.agg (laneVal w m :: List.replicate n (LLVMVal.bits w (BitVec.ofNat w.bits 0))) := by
    rw [evalTyped_reg, lookup_bind_self, replicate_set_zero]; rfl
  have h2 := step_shuffle _ dst (n + 1) (n + 1) (.int w) _ _ _ _
    (List.replicate (n + 1) 0) hl hl
  have hmap : (List.replicate (n + 1) 0).map (fun i =>
      ((laneVal w m :: List.replicate n (LLVMVal.bits w (BitVec.ofNat w.bits 0))) ++
        (laneVal w m :: List.replicate n (LLVMVal.bits w (BitVec.ofNat w.bits 0)))).getD i
          .poison) = (List.replicate (n + 1) m).map (laneVal w) := by
    simp [List.map_replicate]
  rw [hmap] at h2
  rw [splatInstrsAt, List.cons_append, runSeq_cons _ h1, List.cons_append, runSeq_cons _ h2]
  rfl

private theorem swarZeroCore_run (srcReg : RegName) (hsrcLen : srcReg.length ≤ 15)
    (hsrcSp : splatReg ≠ srcReg) (hsrc1s : swarOnesReg ≠ srcReg)
    (hsrcLo : swarLowReg ≠ srcReg) (hsrcAd : swarAddReg ≠ srcReg)
    (stBase : ExecState) (n : Nat) (hn : 0 < n) (xs : List (BitVec 64)) (hlen : xs.length = n)
    (hBaseSrc : lookupReg stBase srcReg = some (vecVal .i64 xs)) :
    (runSeq stBase
      (splatInstrsAt 0 splatReg .i64 n 0x7F7F7F7F7F7F7F7F#64 ++
       splatInstrsAt 1 swarOnesReg .i64 n 0xFFFFFFFFFFFFFFFF#64 ++
       [ .vbin swarLowReg .and_ n .i64 (.reg srcReg) (.reg splatReg)
       , .vbin swarAddReg .add n .i64 (.reg swarLowReg) (.reg splatReg)
       , .vbin swarOr1Reg .or_ n .i64 (.reg swarAddReg) (.reg srcReg)
       , .vbin swarOr2Reg .or_ n .i64 (.reg swarOr1Reg) (.reg splatReg)
       , .vbin outReg .xor n .i64 (.reg swarOr2Reg) (.reg swarOnesReg) ])).bind
      (readVec .i64) = some (xs.map swarZeroByteMask64) := by
  have hw : elemWidth .i64 = some .i64 := rfl
  have hclamp64 : ∀ v : BitVec 64, ScalarTy.i64.clamp v = v := fun v => BitVec.and_allOnes
  have ht0_src : tmpName 0 ≠ srcReg := tmpName_ne_short 0 hsrcLen
  have ht1_src : tmpName 1 ≠ srcReg := tmpName_ne_short 1 hsrcLen
  have ht0_sp : tmpName 0 ≠ splatReg := tmpName_ne_short 0 (by decide)
  have ht1_sp : tmpName 1 ≠ splatReg := tmpName_ne_short 1 (by decide)
  have ht1_1s : swarOnesReg ≠ tmpName 1 := (tmpName_ne_short 1 (by decide)).symm
  rw [List.append_assoc, splatAt_custom_run 0 splatReg (Ne.symm ht0_sp) _ .i64 n hn 0x7F7F7F7F7F7F7F7F#64,
    splatAt_custom_run 1 swarOnesReg ht1_1s _ .i64 n hn 0xFFFFFFFFFFFFFFFF#64]
  generalize hst0 : bindReg (bindReg (bindReg (bindReg stBase (tmpName 0) _)
    splatReg (vecVal .i64 (List.replicate n 0x7F7F7F7F7F7F7F7F#64))) (tmpName 1) _)
    swarOnesReg (vecVal .i64 (List.replicate n 0xFFFFFFFFFFFFFFFF#64)) = st0
  have h0_1s : lookupReg st0 swarOnesReg = some (vecVal .i64 (List.replicate n 0xFFFFFFFFFFFFFFFF#64)) := by
    rw [← hst0]; exact lookup_bind_self ..
  have h0_sp : lookupReg st0 splatReg = some (vecVal .i64 (List.replicate n swarMask7F)) := by
    rw [← hst0, lookup_bind_ne (by decide), lookup_bind_ne ht1_sp]
    exact lookup_bind_self ..
  have h0_src : lookupReg st0 srcReg = some (vecVal .i64 xs) := by
    rw [← hst0, lookup_bind_ne hsrc1s, lookup_bind_ne ht1_src,
      lookup_bind_ne hsrcSp, lookup_bind_ne ht0_src]
    exact hBaseSrc
  let lo := xs.map (fun x => x &&& swarMask7F)
  have hband := seqOpt_zip _ (laneVal .i64) (laneVal .i64) (laneVal .i64) (laneFn .band .i64)
    (lanewiseLane .band hw) xs (List.replicate n swarMask7F)
  rw [← hlen, zipWith_replicate_right, hlen] at hband
  have hloEq : xs.map (laneFn .band .i64 · swarMask7F) = lo := by
    apply List.map_congr_left; intro x _; simp [laneFn, hclamp64]
  rw [hloEq] at hband
  have s1 := step_vbin st0 swarLowReg .and_ n .i64 _ _ _ _ _
    (evalTyped_vecReg h0_src n) (evalTyped_vecReg h0_sp n)
    (vecPoison_lanes id .i64 xs) (vecPoison_lanes id .i64 _) hband
  let st1 := bindReg st0 swarLowReg (vecVal .i64 lo)
  have h1_lo : lookupReg st1 swarLowReg = some (vecVal .i64 lo) := lookup_bind_self ..
  have h1_sp : lookupReg st1 splatReg = some (vecVal .i64 (List.replicate n swarMask7F)) := by
    rw [lookup_bind_ne (by decide)]; exact h0_sp
  have h1_src : lookupReg st1 srcReg = some (vecVal .i64 xs) := by rw [lookup_bind_ne hsrcLo]; exact h0_src
  have h1_1s : lookupReg st1 swarOnesReg = some (vecVal .i64 (List.replicate n 0xFFFFFFFFFFFFFFFF#64)) := by
    rw [lookup_bind_ne (by decide)]; exact h0_1s
  let ad := xs.map (fun x => (x &&& swarMask7F) + swarMask7F)
  have hlenLo : lo.length = n := by simp [lo, hlen]
  have hadd := seqOpt_zip _ (laneVal .i64) (laneVal .i64) (laneVal .i64) (laneFn .add .i64)
    (lanewiseLane .add hw) lo (List.replicate n swarMask7F)
  rw [← hlenLo, zipWith_replicate_right, hlenLo] at hadd
  have hadEq : lo.map (laneFn .add .i64 · swarMask7F) = ad := by
    simp [lo, ad, laneFn, hclamp64]
  rw [hadEq] at hadd
  have s2 := step_vbin st1 swarAddReg .add n .i64 _ _ _ _ _
    (evalTyped_vecReg h1_lo n) (evalTyped_vecReg h1_sp n)
    (vecPoison_lanes id .i64 lo) (vecPoison_lanes id .i64 _) hadd
  let st2 := bindReg st1 swarAddReg (vecVal .i64 ad)
  have h2_ad : lookupReg st2 swarAddReg = some (vecVal .i64 ad) := lookup_bind_self ..
  have h2_src : lookupReg st2 srcReg = some (vecVal .i64 xs) := by rw [lookup_bind_ne hsrcAd]; exact h1_src
  have h2_sp : lookupReg st2 splatReg = some (vecVal .i64 (List.replicate n swarMask7F)) := by
    rw [lookup_bind_ne (by decide)]; exact h1_sp
  have h2_1s : lookupReg st2 swarOnesReg = some (vecVal .i64 (List.replicate n 0xFFFFFFFFFFFFFFFF#64)) := by
    rw [lookup_bind_ne (by decide)]; exact h1_1s
  let or1 := xs.map (fun x => ((x &&& swarMask7F) + swarMask7F) ||| x)
  have hor1 := seqOpt_zip _ (laneVal .i64) (laneVal .i64) (laneVal .i64) (laneFn .bor .i64)
    (lanewiseLane .bor hw) ad xs
  have hor1Eq : List.zipWith (laneFn .bor .i64) ad xs = or1 := by
    have haux : ∀ l : List (BitVec 64),
        List.zipWith (laneFn .bor .i64) (l.map (fun x => (x &&& swarMask7F) + swarMask7F)) l =
          l.map (fun x => ((x &&& swarMask7F) + swarMask7F) ||| x) := by
      intro l; induction l with
      | nil => rfl
      | cons x rest ih => simp [laneFn, hclamp64, ih]
    exact haux xs
  rw [hor1Eq] at hor1
  have s3 := step_vbin st2 swarOr1Reg .or_ n .i64 _ _ _ _ _
    (evalTyped_vecReg h2_ad n) (evalTyped_vecReg h2_src n)
    (vecPoison_lanes id .i64 ad) (vecPoison_lanes id .i64 xs) hor1
  let st3 := bindReg st2 swarOr1Reg (vecVal .i64 or1)
  have h3_or1 : lookupReg st3 swarOr1Reg = some (vecVal .i64 or1) := lookup_bind_self ..
  have h3_sp : lookupReg st3 splatReg = some (vecVal .i64 (List.replicate n swarMask7F)) := by
    rw [lookup_bind_ne (by decide)]; exact h2_sp
  have h3_1s : lookupReg st3 swarOnesReg = some (vecVal .i64 (List.replicate n 0xFFFFFFFFFFFFFFFF#64)) := by
    rw [lookup_bind_ne (by decide)]; exact h2_1s
  let or2 := xs.map (fun x => (((x &&& swarMask7F) + swarMask7F) ||| x) ||| swarMask7F)
  have hlenOr1 : or1.length = n := by simp [or1, hlen]
  have hor2 := seqOpt_zip _ (laneVal .i64) (laneVal .i64) (laneVal .i64) (laneFn .bor .i64)
    (lanewiseLane .bor hw) or1 (List.replicate n swarMask7F)
  rw [← hlenOr1, zipWith_replicate_right, hlenOr1] at hor2
  have hor2Eq : or1.map (laneFn .bor .i64 · swarMask7F) = or2 := by
    simp [or1, or2, laneFn, hclamp64]
  rw [hor2Eq] at hor2
  have s4 := step_vbin st3 swarOr2Reg .or_ n .i64 _ _ _ _ _
    (evalTyped_vecReg h3_or1 n) (evalTyped_vecReg h3_sp n)
    (vecPoison_lanes id .i64 or1) (vecPoison_lanes id .i64 _) hor2
  let st4 := bindReg st3 swarOr2Reg (vecVal .i64 or2)
  have h4_or2 : lookupReg st4 swarOr2Reg = some (vecVal .i64 or2) := lookup_bind_self ..
  have h4_1s : lookupReg st4 swarOnesReg = some (vecVal .i64 (List.replicate n 0xFFFFFFFFFFFFFFFF#64)) := by
    rw [lookup_bind_ne (by decide)]; exact h3_1s
  let res := xs.map swarZeroByteMask64
  have hlenOr2 : or2.length = n := by simp [or2, hlen]
  have hxor := seqOpt_zip _ (laneVal .i64) (laneVal .i64) (laneVal .i64) (laneFn .bxor .i64)
    (lanewiseLane .bxor hw) or2 (List.replicate n 0xFFFFFFFFFFFFFFFF#64)
  rw [← hlenOr2, zipWith_replicate_right, hlenOr2] at hxor
  have hxorEq : or2.map (laneFn .bxor .i64 · 0xFFFFFFFFFFFFFFFF#64) = res := by
    dsimp [or2, res]
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Function.comp, laneFn, hclamp64, swarZeroByteMask64, BitVec.getLsbD_xor,
      BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    have h1 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD i = true := by
      have := BitVec.getElem_allOnes (v := 64) (i := i) hi
      rw [BitVec.getLsbD_eq_getElem hi]; exact this
    rw [h1, Bool.xor_true]
  rw [hxorEq] at hxor
  have s5 := step_vbin st4 outReg .xor n .i64 _ _ _ _ _
    (evalTyped_vecReg h4_or2 n) (evalTyped_vecReg h4_1s n)
    (vecPoison_lanes id .i64 or2) (vecPoison_lanes id .i64 _) hxor
  let st5 := bindReg st4 outReg (vecVal .i64 res)
  change stepInstrBy noCall st0 _ = .inr st1 at s1
  change stepInstrBy noCall st1 _ = .inr st2 at s2
  change stepInstrBy noCall st2 _ = .inr st3 at s3
  change stepInstrBy noCall st3 _ = .inr st4 at s4
  change stepInstrBy noCall st4 _ = .inr st5 at s5
  rw [runSeq_cons _ s1, runSeq_cons _ s2, runSeq_cons _ s3, runSeq_cons _ s4, runSeq_cons _ s5, runSeq_nil]
  dsimp only [Option.bind]
  exact readVec_of (w := .i64) (st := st5) rfl (lookup_bind_self st4 outReg (vecVal .i64 res))
    (fun z _ => hclamp64 z)

/-- `SimdLower` Consumer #1B: `<N x i64>` borrow-free SWAR zero-byte detector (`swarZeroByteInstrs`)
executes through `LLVMAst.Eval.execInstrsBy` and computes `xs.map swarZeroByteMask64`. -/
theorem simdLower_runSwarZeroByte_sound (n : Nat) (hn : 0 < n) (xs : List (BitVec 64))
    (hlen : xs.length = n) :
    runSwarZeroByte n xs = some (xs.map swarZeroByteMask64) :=
  swarZeroCore_run aReg (by decide) (by decide) (by decide) (by decide) (by decide)
    (unaryInitial .i64 xs) n hn xs hlen (unaryInitial_a .i64 xs)

/-- `SimdLower` Consumer #1D: `<N x i64>` borrow-free SWAR byte-equality detector (`swarEqByteInstrs`)
executes 12 strictly distinct-SSA vector instructions through `execInstrsBy` and computes
`xs.map (swarEqByteMask64 · target)`. -/
theorem simdLower_runSwarEqByte_sound (n : Nat) (hn : 0 < n) (target : BitVec 8)
    (xs : List (BitVec 64)) (hlen : xs.length = n) :
    runSwarEqByte n target xs = some (xs.map (swarEqByteMask64 · target)) := by
  have hw : elemWidth .i64 = some .i64 := rfl
  have hclamp64 : ∀ v : BitVec 64, ScalarTy.i64.clamp v = v := fun v => BitVec.and_allOnes
  have ht2_tgt : swarTargetReg ≠ tmpName 2 := (tmpName_ne_short 2 (by decide)).symm
  have ht2_a : tmpName 2 ≠ aReg := tmpName_ne_short 2 (by decide)
  unfold runSwarEqByte swarEqByteInstrs
  change ((runSeq (unaryInitial .i64 xs)
    (splatInstrsAt 2 swarTargetReg .i64 n (repeatByte64 target) ++
      (.vbin swarXorReg .xor n .i64 (.reg aReg) (.reg swarTargetReg) ::
       (splatInstrsAt 0 splatReg .i64 n 0x7F7F7F7F7F7F7F7F#64 ++
        splatInstrsAt 1 swarOnesReg .i64 n 0xFFFFFFFFFFFFFFFF#64 ++
        [ .vbin swarLowReg .and_ n .i64 (.reg swarXorReg) (.reg splatReg)
        , .vbin swarAddReg .add n .i64 (.reg swarLowReg) (.reg splatReg)
        , .vbin swarOr1Reg .or_ n .i64 (.reg swarAddReg) (.reg swarXorReg)
        , .vbin swarOr2Reg .or_ n .i64 (.reg swarOr1Reg) (.reg splatReg)
        , .vbin outReg .xor n .i64 (.reg swarOr2Reg) (.reg swarOnesReg) ])))).bind
    (readVec .i64)) = _
  rw [splatAt_custom_run 2 swarTargetReg ht2_tgt _ .i64 n hn (repeatByte64 target)]
  generalize hstP : bindReg (bindReg (unaryInitial .i64 xs) (tmpName 2) _)
    swarTargetReg (vecVal .i64 (List.replicate n (repeatByte64 target))) = stP
  have hP_tgt : lookupReg stP swarTargetReg = some (vecVal .i64 (List.replicate n (repeatByte64 target))) := by
    rw [← hstP]; exact lookup_bind_self ..
  have hP_a : lookupReg stP aReg = some (vecVal .i64 xs) := by
    rw [← hstP, lookup_bind_ne (by decide), lookup_bind_ne ht2_a]
    exact unaryInitial_a .i64 xs
  let xored := xs.map (fun x => x ^^^ repeatByte64 target)
  have hxorP := seqOpt_zip _ (laneVal .i64) (laneVal .i64) (laneVal .i64) (laneFn .bxor .i64)
    (lanewiseLane .bxor hw) xs (List.replicate n (repeatByte64 target))
  rw [← hlen, zipWith_replicate_right, hlen] at hxorP
  have hxEq : xs.map (laneFn .bxor .i64 · (repeatByte64 target)) = xored := by
    apply List.map_congr_left; intro x _; simp [laneFn, hclamp64]
  rw [hxEq] at hxorP
  have s0 := step_vbin stP swarXorReg .xor n .i64 _ _ _ _ _
    (evalTyped_vecReg hP_a n) (evalTyped_vecReg hP_tgt n)
    (vecPoison_lanes id .i64 xs) (vecPoison_lanes id .i64 _) hxorP
  let stBase := bindReg stP swarXorReg (vecVal .i64 xored)
  change stepInstrBy noCall stP _ = .inr stBase at s0
  rw [runSeq_cons _ s0]
  have hlenX : xored.length = n := by simp [xored, hlen]
  have hCore := swarZeroCore_run swarXorReg (by decide) (by decide) (by decide) (by decide) (by decide)
    stBase n hn xored hlenX (lookup_bind_self ..)
  rw [hCore]
  simp [xored, List.map_map, Function.comp, swarEqByteMask64]

/-- `SimdLower` Consumer #1E: `<N x i8>` nibble decomposition (`nibbleDecompInstrs`) executes 6
strictly distinct-SSA `<N x i8>` LLVM vector instructions through `execInstrsBy` to produce
`(xs.map (· &&& 0x0F#64), xs.map (fun x => (x &&& 0xFF#64) >>> 4))`. -/
theorem simdLower_runNibbleDecomp_sound (n : Nat) (hn : 0 < n) (xs : List (BitVec 64))
    (hlen : xs.length = n) :
    runNibbleDecomp n xs =
      some (xs.map (fun x => x &&& 0x0F#64), xs.map (fun x => (x &&& 0xFF#64) >>> 4)) := by
  have hw : elemWidth .i8 = some .i8 := rfl
  have ht0_a : tmpName 0 ≠ aReg := tmpName_ne_short 0 (by decide)
  have ht1_a : tmpName 1 ≠ aReg := tmpName_ne_short 1 (by decide)
  have ht0_sp : tmpName 0 ≠ splatReg := tmpName_ne_short 0 (by decide)
  have ht1_sp : tmpName 1 ≠ splatReg := tmpName_ne_short 1 (by decide)
  have ht1_sh : nibbleShiftReg ≠ tmpName 1 := (tmpName_ne_short 1 (by decide)).symm
  unfold runNibbleDecomp nibbleDecompInstrs
  change ((runSeq (unaryInitial .i8 xs)
    (splatInstrsAt 0 splatReg .i8 n 0x0F#64 ++
     (splatInstrsAt 1 nibbleShiftReg .i8 n 4#64 ++
      [ .vbin outReg .and_ n .i8 (.reg aReg) (.reg splatReg)
      , .vbin carryReg .lshr n .i8 (.reg aReg) (.reg nibbleShiftReg) ]))).bind fun st' =>
    (readVec .i8 st').bind fun lo =>
      (readCarryVec .i8 st').bind fun hi => some (lo, hi)) = _
  rw [splatAt_custom_run 0 splatReg (Ne.symm ht0_sp) _ .i8 n hn 0x0F#64,
    splatAt_custom_run 1 nibbleShiftReg ht1_sh _ .i8 n hn 4#64]
  generalize hst0 : bindReg (bindReg (bindReg (bindReg (unaryInitial .i8 xs) (tmpName 0) _)
    splatReg (vecVal .i8 (List.replicate n 0x0F#64))) (tmpName 1) _)
    nibbleShiftReg (vecVal .i8 (List.replicate n 4#64)) = st0
  have h0_sh : lookupReg st0 nibbleShiftReg = some (vecVal .i8 (List.replicate n 4#64)) := by
    rw [← hst0]; exact lookup_bind_self ..
  have h0_sp : lookupReg st0 splatReg = some (vecVal .i8 (List.replicate n 0x0F#64)) := by
    rw [← hst0, lookup_bind_ne (by decide), lookup_bind_ne ht1_sp]
    exact lookup_bind_self ..
  have h0_a : lookupReg st0 aReg = some (vecVal .i8 xs) := by
    rw [← hst0, lookup_bind_ne (by decide), lookup_bind_ne ht1_a,
      lookup_bind_ne (by decide), lookup_bind_ne ht0_a]
    exact unaryInitial_a .i8 xs
  let los := xs.map (fun x => x &&& 0x0F#64)
  have hband := seqOpt_zip _ (laneVal .i8) (laneVal .i8) (laneVal .i8) (laneFn .band .i8)
    (lanewiseLane .band hw) xs (List.replicate n 0x0F#64)
  rw [← hlen, zipWith_replicate_right, hlen] at hband
  have hloClamp : ∀ x : BitVec 64, ScalarTy.i8.clamp (x &&& 0x0F#64) = x &&& 0x0F#64 := fun x => by
    change (x &&& 0x0F#64) &&& 0xFF#64 = x &&& 0x0F#64
    rw [BitVec.and_assoc, show (0x0F#64 &&& 0xFF#64 : BitVec 64) = 0x0F#64 by decide]
  have hloEq : xs.map (laneFn .band .i8 · 0x0F#64) = los := by
    apply List.map_congr_left; intro x _; exact hloClamp x
  rw [hloEq] at hband
  have s1 := step_vbin st0 outReg .and_ n .i8 _ _ _ _ _
    (evalTyped_vecReg h0_a n) (evalTyped_vecReg h0_sp n)
    (vecPoison_lanes id .i8 xs) (vecPoison_lanes id .i8 _) hband
  let st1 := bindReg st0 outReg (vecVal .i8 los)
  have h1_out : lookupReg st1 outReg = some (vecVal .i8 los) := lookup_bind_self ..
  have h1_a : lookupReg st1 aReg = some (vecVal .i8 xs) := by rw [lookup_bind_ne (by decide)]; exact h0_a
  have h1_sh : lookupReg st1 nibbleShiftReg = some (vecVal .i8 (List.replicate n 4#64)) := by
    rw [lookup_bind_ne (by decide)]; exact h0_sh
  let his := xs.map (fun x => (x &&& 0xFF#64) >>> 4)
  have hlshr1 : ∀ a b : BitVec 64,
      vbinLane? .lshr .i8 (laneVal .i8 a) (laneVal .i8 (laneFn .band .i8 b ScalarTy.i8.shiftMask64)) =
        some (laneVal .i8 (shiftFn .lshr .i8 a b)) :=
    shiftLane .lshr hw
  have h4eq : laneFn .band .i8 4#64 ScalarTy.i8.shiftMask64 = 4#64 := by decide
  have hlshr4 : ∀ a : BitVec 64,
      vbinLane? .lshr .i8 (laneVal .i8 a) (laneVal .i8 4#64) =
        some (laneVal .i8 (shiftFn .lshr .i8 a 4#64)) := fun a => by
    have := hlshr1 a 4#64; rwa [h4eq] at this
  have hlshr := seqOpt_zip _ (laneVal .i8) (fun _ : Unit => laneVal .i8 4#64) (laneVal .i8)
    (fun a _ => shiftFn .lshr .i8 a 4#64) (fun a _ => hlshr4 a) xs (List.replicate n ())
  have hrep4 : (List.replicate n ()).map (fun _ => laneVal .i8 4#64) =
      (List.replicate n 4#64).map (laneVal .i8) := by simp [List.map_replicate]
  rw [hrep4, ← hlen, zipWith_replicate_right, hlen] at hlshr
  have hhiClamp : ∀ x : BitVec 64, ScalarTy.i8.clamp ((x &&& 0xFF#64) >>> 4) = (x &&& 0xFF#64) >>> 4 := by
    intro x
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (((x &&& 0xFF#64) >>> 4) &&& 0xFF#64).getLsbD i = ((x &&& 0xFF#64) >>> 4).getLsbD i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases h8 : i < 8
    · have : (0xFF#64 : BitVec 64).getLsbD i = true := by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | decide | omega
      simp [this]
    · have : (0xFF#64 : BitVec 64).getLsbD (4 + i) = false := by
        rw [show (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) by decide,
          mask_bits 8 (by decide)]
        simp; omega
      simp [this]
  have hhiEq : xs.map (fun a => shiftFn .lshr .i8 a 4#64) = his := by
    apply List.map_congr_left; intro x _
    change ScalarTy.i8.clamp ((x &&& 0xFF#64) >>> (4#64 &&& 7#64).toNat) = (x &&& 0xFF#64) >>> 4
    rw [show (4#64 &&& 7#64 : BitVec 64).toNat = 4 by decide]
    exact hhiClamp x
  rw [hhiEq] at hlshr
  have s2 := step_vbin st1 carryReg .lshr n .i8 _ _ _ _ _
    (evalTyped_vecReg h1_a n) (evalTyped_vecReg h1_sh n)
    (vecPoison_lanes id .i8 xs) (vecPoison_lanes id .i8 _) hlshr
  let st2 := bindReg st1 carryReg (vecVal .i8 his)
  have h2_out : lookupReg st2 outReg = some (vecVal .i8 los) := by
    rw [lookup_bind_ne (by decide)]; exact h1_out
  have h2_car : lookupReg st2 carryReg = some (vecVal .i8 his) := lookup_bind_self ..
  change stepInstrBy noCall st0 _ = .inr st1 at s1
  change stepInstrBy noCall st1 _ = .inr st2 at s2
  rw [runSeq_cons _ s1, runSeq_cons _ s2, runSeq_nil]
  dsimp only [Option.bind]
  rw [readVec_of (w := .i8) (st := st2) rfl h2_out (by
    intro z hz; obtain ⟨x, -, rfl⟩ := List.mem_map.mp hz; exact hloClamp x)]
  have hrCar : readCarryVec .i8 st2 = some his := by
    simp [readCarryVec, h2_car, lanesOfVal_vecVal (t := .i8) (w := .i8) rfl his (by
      intro z hz; obtain ⟨x, -, rfl⟩ := List.mem_map.mp hz; exact hhiClamp x)]
  rw [hrCar]

/-! ### SSA Destination-Register `Nodup` Certificates for All Wave 3 Lowered Vector Emitters -/

theorem swarZeroByteInstrs_defs_nodup (n : Nat) :
    (instrDefs (swarZeroByteInstrs n)).Nodup := by
  dsimp only [instrDefs, swarZeroByteInstrs, splatInstrsAt, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, instrDefReg?, List.cons_append, List.nil_append]
  decide

theorem swarEqByteInstrs_defs_nodup (n : Nat) (target : BitVec 8) :
    (instrDefs (swarEqByteInstrs n target)).Nodup := by
  dsimp only [instrDefs, swarEqByteInstrs, splatInstrsAt, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, instrDefReg?, List.cons_append, List.nil_append]
  decide

theorem csaInstrs_defs_nodup (w : IntWidth) (n : Nat) :
    (instrDefs (csaInstrs w n)).Nodup := by
  dsimp only [instrDefs, csaInstrs, List.filterMap_cons, List.filterMap_nil, instrDefReg?]
  decide

theorem lowerTriAddInstrs_defs_nodup (vectorBlocks : Nat) (w : IntWidth) (n : Nat) :
    (instrDefs (lowerTriAddInstrs vectorBlocks w n)).Nodup := by
  unfold lowerTriAddInstrs
  split <;>
    (dsimp only [instrDefs, csaFoldAddInstrs, twoAddInstrs, List.filterMap_cons,
      List.filterMap_nil, instrDefReg?]; decide)

theorem nibbleDecompInstrs_defs_nodup (n : Nat) :
    (instrDefs (nibbleDecompInstrs n)).Nodup := by
  dsimp only [instrDefs, nibbleDecompInstrs, splatInstrsAt, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, instrDefReg?, List.cons_append, List.nil_append]
  decide

/-! ### Full `<16 x i8>` Table-Lookup + Bitplane-`AND` + `!= 0 -> 1` `LLVMInstr` Lowering (`nibbleClassifyInstrs`) -/

private def partialVec (m : Nat) (laneAt : Nat → BitVec 64) (j : Nat) : List LLVMVal :=
  (List.range m).map fun i => if i < j then laneVal .i8 (laneAt i) else LLVMVal.bits .i8 (BitVec.ofNat 8 0)

private theorem partialVec_zero (m : Nat) (laneAt : Nat → BitVec 64) :
    partialVec m laneAt 0 = List.replicate m (LLVMVal.bits .i8 (BitVec.ofNat IntWidth.i8.bits 0)) := by
  apply List.ext_getElem
  · simp [partialVec]
  · intro i _ _; simp [partialVec]; rfl

private theorem partialVec_set (m : Nat) (laneAt : Nat → BitVec 64) {j : Nat} (_hj : j < m) :
    (partialVec m laneAt j).set j (laneVal .i8 (laneAt j)) = partialVec m laneAt (j + 1) := by
  apply List.ext_getElem
  · simp [partialVec]
  · intro i h1 h2
    have him : i < m := by simpa [partialVec] using h2
    rw [List.getElem_set]
    simp only [partialVec, List.getElem_map, List.getElem_range]
    by_cases hij : j = i
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      by_cases hlt : i < j
      · have hlt1 : i < j + 1 := by omega
        simp [hlt, hlt1]
      · have hnot1 : ¬ (i < j + 1) := by omega
        simp [hlt, hnot1]

private theorem partialVec_done (m : Nat) (laneAt : Nat → BitVec 64) :
    LLVMVal.agg (partialVec m laneAt m) = vecVal .i8 ((List.range m).map laneAt) := by
  unfold partialVec vecVal
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  have him : i < m := List.mem_range.mp hi
  simp [him]

private theorem constVec16Go_run (baseTmp tbl : Nat) (dst : RegName) (hdstLen : dst.length ≤ 15) :
    ∀ (count j : Nat) (prev : Operand) (st : ExecState) (rest : List LLVMInstr),
      0 < count → j + count = 16 →
      evalTypedOperand st (.vec 16 (.int .i8)) prev =
        LLVMVal.agg (partialVec 16 (fun i => BitVec.ofNat 64 (getLane 8 tbl i)) j) →
      ∃ st',
        runSeq st (constVec16Go baseTmp tbl dst prev j count ++ rest) = runSeq st' rest ∧
        lookupReg st' dst =
          some (vecVal .i8 ((List.range 16).map fun i => BitVec.ofNat 64 (getLane 8 tbl i))) ∧
        ∀ r, r ≠ dst → (∀ k, j ≤ k → k < 15 → r ≠ tmpName (baseTmp + k)) →
          lookupReg st' r = lookupReg st r
  | 0, _, _, _, _, hpos, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | 1, j, prev, st, rest, _, hjc, hprev => by
    have hj15 : j = 15 := by omega
    subst hj15
    have hs := step_insert st dst 16 .i8 prev
      (laneOp .i8 (BitVec.ofNat 64 ((tbl >>> (15 * 8)) &&& ((1 <<< 8) - 1))))
      (partialVec 16 (fun i => BitVec.ofNat 64 (getLane 8 tbl i)) 15) 15 (by decide) hprev
    simp only [show ¬ (16 ≤ 15) by decide, ↓reduceIte] at hs
    have helem : evalTypedOperand st (.int .i8)
        (laneOp .i8 (BitVec.ofNat 64 ((tbl >>> (15 * 8)) &&& ((1 <<< 8) - 1)))) =
        laneVal .i8 (BitVec.ofNat 64 (getLane 8 tbl 15)) := rfl
    rw [helem, partialVec_set 16 _ (by decide), partialVec_done 16] at hs
    refine ⟨bindReg st dst (vecVal .i8 ((List.range 16).map fun i => BitVec.ofNat 64 (getLane 8 tbl i))),
      ?_, lookup_bind_self .., fun r hr _ => lookup_bind_ne (Ne.symm hr) ..⟩
    dsimp only [constVec16Go, List.singleton_append]
    exact runSeq_cons rest hs
  | rem + 2, j, prev, st, rest, _, hjc, hprev => by
    have hjLt : j < 15 := by omega
    have hj16 : j < 16 := by omega
    let rJ := tmpName (baseTmp + j)
    have hs := step_insert st rJ 16 .i8 prev
      (laneOp .i8 (BitVec.ofNat 64 ((tbl >>> (j * 8)) &&& ((1 <<< 8) - 1))))
      (partialVec 16 (fun i => BitVec.ofNat 64 (getLane 8 tbl i)) j) j
      (Nat.lt_trans hj16 (by decide)) hprev
    simp only [show ¬ (16 ≤ j) by omega, ↓reduceIte] at hs
    have helem : evalTypedOperand st (.int .i8)
        (laneOp .i8 (BitVec.ofNat 64 ((tbl >>> (j * 8)) &&& ((1 <<< 8) - 1)))) =
        laneVal .i8 (BitVec.ofNat 64 (getLane 8 tbl j)) := rfl
    rw [helem, partialVec_set 16 _ hj16] at hs
    let st1 := bindReg st rJ (LLVMVal.agg (partialVec 16 (fun i => BitVec.ofNat 64 (getLane 8 tbl i)) (j + 1)))
    have hprev1 : evalTypedOperand st1 (.vec 16 (.int .i8)) (.reg rJ) =
        LLVMVal.agg (partialVec 16 (fun i => BitVec.ofNat 64 (getLane 8 tbl i)) (j + 1)) := by
      rw [evalTyped_reg, lookup_bind_self]; rfl
    obtain ⟨st', hrun, hdst, hother⟩ :=
      constVec16Go_run baseTmp tbl dst hdstLen (rem + 1) (j + 1) (.reg rJ) st1 rest
        (by omega) (by omega) hprev1
    refine ⟨st', ?_, hdst, ?_⟩
    · dsimp only [constVec16Go, List.cons_append]
      rw [runSeq_cons _ hs]; exact hrun
    · intro r hr hno
      rw [hother r hr (fun k hk1 hk2 => hno k (by omega) hk2)]
      exact lookup_bind_ne (Ne.symm (hno j (Nat.le_refl j) hjLt)) ..

private theorem constVec16Instrs_run (baseTmp tbl : Nat) (dst : RegName) (hdstLen : dst.length ≤ 15)
    (st : ExecState) (rest : List LLVMInstr) :
    ∃ st',
      runSeq st (constVec16Instrs baseTmp dst tbl ++ rest) = runSeq st' rest ∧
      lookupReg st' dst =
        some (vecVal .i8 ((List.range 16).map fun i => BitVec.ofNat 64 (getLane 8 tbl i))) ∧
      ∀ r, r ≠ dst → (∀ k < 15, r ≠ tmpName (baseTmp + k)) → lookupReg st' r = lookupReg st r := by
  have hz : evalTypedOperand st (.vec 16 (.int .i8)) .constZero =
      LLVMVal.agg (partialVec 16 (fun i => BitVec.ofNat 64 (getLane 8 tbl i)) 0) := by
    rw [partialVec_zero]; exact zeroOf_vec 16 .i8
  obtain ⟨st', hrun, hdst, hother⟩ :=
    constVec16Go_run baseTmp tbl dst hdstLen 16 0 .constZero st rest (by decide) rfl hz
  exact ⟨st', hrun, hdst, fun r hr hno => hother r hr fun k _ hk => hno k hk⟩

private theorem step_extract_reg_i8 (st : ExecState) (d : RegName) (n : Nat)
    (vecOp : Operand) (idxReg : RegName) (vs : List LLVMVal) (iv : BitVec 8)
    (hidx : lookupReg st idxReg = some (.bits .i8 iv))
    (hv : evalTypedOperand st (.vec n (.int .i8)) vecOp = LLVMVal.agg vs)
    (hbound : iv.toNat < n) :
    stepInstrBy noCall st (.extractelement d n (.int .i8) vecOp .i8 (.reg idxReg)) =
      .inr (bindReg st d (vs.getD iv.toNat .poison)) := by
  have hnot : ¬ (n ≤ iv.toNat) := by omega
  simp only [stepInstrBy, evalOperand, hidx, Option.getD_some, dite_true,
    Bool.false_eq_true, ↓reduceIte, hv, isPoison_agg, toList_agg]
  split
  · rename_i hle; exact absurd hle hnot
  · rfl

private theorem dynLut16Go_run (baseTmp n : Nat) (hn64 : n < 2 ^ 64)
    (tblReg idxVecReg dst : RegName)
    (htblLen : tblReg.length ≤ 15) (hidxLen : idxVecReg.length ≤ 15) (_hdstLen : dst.length ≤ 15)
    (_htblDst : dst ≠ tblReg) (_hidxDst : dst ≠ idxVecReg)
    (tblLanes idxLanes : List (BitVec 64))
    (htbl16 : tblLanes.length = 16) (hidxN : idxLanes.length = n)
    (hNib : ∀ i < n, (idxLanes.getD i 0#64).toNat < 16) :
    let outAt (i : Nat) : BitVec 64 := tblLanes.getD (idxLanes.getD i 0#64).toNat 0#64
    ∀ (count j : Nat) (prev : Operand) (st : ExecState) (rest : List LLVMInstr),
      0 < count → j + count = n →
      lookupReg st tblReg = some (vecVal .i8 tblLanes) →
      lookupReg st idxVecReg = some (vecVal .i8 idxLanes) →
      (prev = .constZero ∨ ∃ p < j, prev = .reg (tmpName (baseTmp + 3 * p + 2))) →
      evalTypedOperand st (.vec n (.int .i8)) prev = LLVMVal.agg (partialVec n outAt j) →
      ∃ st',
        runSeq st (dynLut16Go baseTmp n tblReg idxVecReg dst prev j count ++ rest) = runSeq st' rest ∧
        lookupReg st' dst = some (vecVal .i8 ((List.range n).map outAt)) ∧
        ∀ r, r ≠ dst → (∀ t, 3 * j ≤ t → t < 3 * n → r ≠ tmpName (baseTmp + t)) →
          lookupReg st' r = lookupReg st r := by
  intro outAt count
  induction count with
  | zero => intro _ _ _ _ hpos; exact absurd hpos (Nat.lt_irrefl 0)
  | succ rem ih =>
    intro j prev st rest _ hjc htbl hidx hprevShape hprevVal
    have hjN : j < n := by omega
    have hj64 : j < 2 ^ 64 := Nat.lt_trans hjN hn64
    let rIdx := tmpName (baseTmp + 3 * j)
    let rVal := tmpName (baseTmp + 3 * j + 1)
    have hs1 := step_extract st rIdx n .i8 (.reg idxVecReg) (idxLanes.map (laneVal .i8)) j hj64
      (evalTyped_vecReg hidx n)
    simp only [show ¬ (n ≤ j) by omega, ↓reduceIte] at hs1
    have hgetIdx : (idxLanes.map (laneVal .i8)).getD j .poison = laneVal .i8 (idxLanes.getD j 0#64) := by
      have hjLen : j < idxLanes.length := by omega
      simp [List.getD_eq_getElem?_getD, hjLen]
    rw [hgetIdx] at hs1
    let st1 := bindReg st rIdx (laneVal .i8 (idxLanes.getD j 0#64))
    have h1_rIdx : lookupReg st1 rIdx =
        some (.bits .i8 (BitVec.ofNat 8 (idxLanes.getD j 0#64).toNat)) := lookup_bind_self ..
    have h1_tbl : lookupReg st1 tblReg = some (vecVal .i8 tblLanes) := by
      rw [lookup_bind_ne (tmpName_ne_short _ htblLen)]; exact htbl
    have h1_idx : lookupReg st1 idxVecReg = some (vecVal .i8 idxLanes) := by
      rw [lookup_bind_ne (tmpName_ne_short _ hidxLen)]; exact hidx
    have hNibJ : (idxLanes.getD j 0#64).toNat < 16 := hNib j hjN
    have hbvToNat : (BitVec.ofNat 8 (idxLanes.getD j 0#64).toNat).toNat =
        (idxLanes.getD j 0#64).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hNibJ (by decide))]
    have hs2 := step_extract_reg_i8 st1 rVal 16 (.reg tblReg) rIdx (tblLanes.map (laneVal .i8))
      (BitVec.ofNat 8 (idxLanes.getD j 0#64).toNat) h1_rIdx (evalTyped_vecReg h1_tbl 16)
      (by rw [hbvToNat]; exact hNibJ)
    rw [hbvToNat] at hs2
    have hgetTbl : (tblLanes.map (laneVal .i8)).getD (idxLanes.getD j 0#64).toNat .poison =
        laneVal .i8 (outAt j) := by
      let k := (idxLanes.getD j 0#64).toNat
      have htLen : k < tblLanes.length := by dsimp [k]; omega
      change (tblLanes.map (laneVal .i8)).getD k .poison = laneVal .i8 (tblLanes.getD k 0#64)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem htLen]
      rfl
    rw [hgetTbl] at hs2
    let st2 := bindReg st1 rVal (laneVal .i8 (outAt j))
    have h2_prev : evalTypedOperand st2 (.vec n (.int .i8)) prev =
        LLVMVal.agg (partialVec n outAt j) := by
      rcases hprevShape with rfl | ⟨p, hp, rfl⟩
      · exact hprevVal
      · rw [evalTyped_reg,
          lookup_bind_ne (fun h => absurd (tmpName_inj h) (by omega)),
          lookup_bind_ne (fun h => absurd (tmpName_inj h) (by omega))]
        exact hprevVal
    have h2_rVal : evalTypedOperand st2 (.int .i8) (.reg rVal) = laneVal .i8 (outAt j) := by
      rw [evalTyped_reg, lookup_bind_self]; rfl
    cases rem with
    | zero =>
      have hjLast : j + 1 = n := by omega
      have hs3 := step_insert st2 dst n .i8 prev (.reg rVal) (partialVec n outAt j) j hj64 h2_prev
      simp only [show ¬ (n ≤ j) by omega, ↓reduceIte] at hs3
      rw [h2_rVal, partialVec_set n outAt hjN, hjLast, partialVec_done n outAt] at hs3
      refine ⟨bindReg st2 dst (vecVal .i8 ((List.range n).map outAt)), ?_, lookup_bind_self .., ?_⟩
      · dsimp only [dynLut16Go, List.cons_append, List.nil_append]
        rw [runSeq_cons _ hs1, runSeq_cons _ hs2, runSeq_cons _ hs3]
      · intro r hr hno
        dsimp only [st2, st1, rVal, rIdx]
        rw [show baseTmp + 3 * j + 1 = baseTmp + (3 * j + 1) by omega,
          lookup_bind_ne (Ne.symm hr),
          lookup_bind_ne (Ne.symm (hno (3 * j + 1) (by omega) (by omega))),
          lookup_bind_ne (Ne.symm (hno (3 * j) (by omega) (by omega)))]
    | succ rem' =>
      let rVec := tmpName (baseTmp + 3 * j + 2)
      have hs3 := step_insert st2 rVec n .i8 prev (.reg rVal) (partialVec n outAt j) j hj64 h2_prev
      simp only [show ¬ (n ≤ j) by omega, ↓reduceIte] at hs3
      rw [h2_rVal, partialVec_set n outAt hjN] at hs3
      let st3 := bindReg st2 rVec (LLVMVal.agg (partialVec n outAt (j + 1)))
      have h3_tbl : lookupReg st3 tblReg = some (vecVal .i8 tblLanes) := by
        rw [lookup_bind_ne (tmpName_ne_short _ htblLen),
          lookup_bind_ne (tmpName_ne_short _ htblLen)]; exact h1_tbl
      have h3_idx : lookupReg st3 idxVecReg = some (vecVal .i8 idxLanes) := by
        rw [lookup_bind_ne (tmpName_ne_short _ hidxLen),
          lookup_bind_ne (tmpName_ne_short _ hidxLen)]; exact h1_idx
      have h3_prev : evalTypedOperand st3 (.vec n (.int .i8)) (.reg rVec) =
          LLVMVal.agg (partialVec n outAt (j + 1)) := by
        rw [evalTyped_reg, lookup_bind_self]; rfl
      obtain ⟨st', hrun, hdst, hother⟩ :=
        ih (j + 1) (.reg rVec) st3 rest (by omega) (by omega) h3_tbl h3_idx
          (.inr ⟨j, Nat.lt_succ_self j, rfl⟩) h3_prev
      refine ⟨st', ?_, hdst, ?_⟩
      · dsimp only [dynLut16Go, List.cons_append]
        rw [runSeq_cons _ hs1, runSeq_cons _ hs2, runSeq_cons _ hs3]; exact hrun
      · intro r hr hno
        rw [hother r hr (fun t ht1 ht2 => hno t (by omega) ht2)]
        dsimp only [st3, st2, st1, rVec, rVal, rIdx]
        rw [show baseTmp + 3 * j + 2 = baseTmp + (3 * j + 2) by omega,
          show baseTmp + 3 * j + 1 = baseTmp + (3 * j + 1) by omega,
          lookup_bind_ne (Ne.symm (hno (3 * j + 2) (by omega) (by omega))),
          lookup_bind_ne (Ne.symm (hno (3 * j + 1) (by omega) (by omega))),
          lookup_bind_ne (Ne.symm (hno (3 * j) (by omega) (by omega)))]

private def byteCollapse64 (raw : BitVec 64) : BitVec 64 :=
  let r4 := raw ||| (raw >>> 4)
  let r2 := r4 ||| (r4 >>> 2)
  let r1 := r2 ||| (r2 >>> 1)
  r1 &&& 1#64

private theorem byteCollapse64_check :
    checkBoundedUnary 256
      (fun b => (byteCollapse64 (BitVec.ofNat 64 b)).toNat)
      (fun b => if b != 0 then 1 else 0) = true := by
  decide +kernel

private theorem byteCollapse64_eq {raw : BitVec 64} (h : raw.toNat < 256) :
    byteCollapse64 raw = if raw.toNat != 0 then 1#64 else 0#64 := by
  have h1 := checkBoundedUnary_sound byteCollapse64_check raw.toNat h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
  apply BitVec.eq_of_toNat_eq
  rw [h1]
  cases raw.toNat != 0 <;> rfl

/-- **`SimdLower` Full `<n x i8>` AND-Nibble Classifier Soundness (`simdLower_runNibbleClassify_sound`)**:
executing `nibbleClassifyInstrs n loTbl hiTbl` through `LLVMAst.Eval.execInstrsBy` (`runNibbleClassify`,
with BOTH `<16 x i8>` lookup tables, dynamic lane `extractelement`, bitplane `AND`, and `!= 0 -> 1`
collapse inside the emitted `LLVMInstr`s) produces the exact `0/1` byte-classification vector. -/
theorem simdLower_runNibbleClassify_sound (n loTbl hiTbl : Nat)
    (hn : 0 < n) (hn64 : n < 2 ^ 64) (xs : List (BitVec 64)) (hlen : xs.length = n) :
    runNibbleClassify n loTbl hiTbl xs =
      some (xs.map fun x => if andNibbleByte loTbl hiTbl (x.toNat &&& 0xFF) != 0 then 1#64 else 0#64) := by
  have hw : elemWidth .i8 = some .i8 := rfl
  have hclampByte : ∀ (b : Nat), b < 256 → ScalarTy.i8.clamp (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by
    intro b hb
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 b &&& 0xFF#64).toNat = (BitVec.ofNat 64 b).toNat
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide)),
      show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
  unfold runNibbleClassify nibbleClassifyInstrs
  simp only [List.append_assoc]
  change ((runSeq (unaryInitial .i8 xs) _).bind (readVec .i8)) = _
  rw [splatAt_custom_run 0 splatReg (tmpName_ne_short 0 (by decide)).symm _ .i8 n hn 0x0F#64,
    splatAt_custom_run 1 nibbleShiftReg (tmpName_ne_short 1 (by decide)).symm _ .i8 n hn 4#64,
    splatAt_custom_run 2 nibSh2Reg (tmpName_ne_short 2 (by decide)).symm _ .i8 n hn 2#64,
    splatAt_custom_run 3 nibOneReg (tmpName_ne_short 3 (by decide)).symm _ .i8 n hn 1#64]
  generalize hstS : bindReg (bindReg (bindReg (bindReg (bindReg (bindReg (bindReg (bindReg
    (unaryInitial .i8 xs) (tmpName 0) _) splatReg _) (tmpName 1) _) nibbleShiftReg _)
    (tmpName 2) _) nibSh2Reg _) (tmpName 3) _) nibOneReg _ = stS
  have hS_a : lookupReg stS aReg = some (vecVal .i8 xs) := by
    rw [← hstS]
    repeat (rw [lookup_bind_ne (by first | decide | exact tmpName_ne_short _ (by decide))])
    exact unaryInitial_a .i8 xs
  have hS_sp : lookupReg stS splatReg = some (vecVal .i8 (List.replicate n 0x0F#64)) := by
    rw [← hstS]
    rw [lookup_bind_ne (by decide), lookup_bind_ne (tmpName_ne_short 3 (by decide)),
      lookup_bind_ne (by decide), lookup_bind_ne (tmpName_ne_short 2 (by decide)),
      lookup_bind_ne (by decide), lookup_bind_ne (tmpName_ne_short 1 (by decide))]
    exact lookup_bind_self ..
  have hS_sh4 : lookupReg stS nibbleShiftReg = some (vecVal .i8 (List.replicate n 4#64)) := by
    rw [← hstS]
    rw [lookup_bind_ne (by decide), lookup_bind_ne (tmpName_ne_short 3 (by decide)),
      lookup_bind_ne (by decide), lookup_bind_ne (tmpName_ne_short 2 (by decide))]
    exact lookup_bind_self ..
  have hS_sh2 : lookupReg stS nibSh2Reg = some (vecVal .i8 (List.replicate n 2#64)) := by
    rw [← hstS]
    rw [lookup_bind_ne (by decide), lookup_bind_ne (tmpName_ne_short 3 (by decide))]
    exact lookup_bind_self ..
  have hS_one : lookupReg stS nibOneReg = some (vecVal .i8 (List.replicate n 1#64)) := by
    rw [← hstS]; exact lookup_bind_self ..
  obtain ⟨stT1, hrunT1, hT1_lo, hT1_other⟩ :=
    constVec16Instrs_run 10 loTbl nibLoTblReg (by decide) stS _
  rw [hrunT1]
  obtain ⟨stT2, hrunT2, hT2_hi, hT2_other⟩ :=
    constVec16Instrs_run 30 hiTbl nibHiTblReg (by decide) stT1 _
  rw [hrunT2]
  have keepT : ∀ r, r.length ≤ 15 → r ≠ nibLoTblReg → r ≠ nibHiTblReg → lookupReg stT2 r = lookupReg stS r := by
    intro r hr h1 h2
    rw [hT2_other r h2 (fun k _ => (tmpName_ne_short _ hr).symm),
      hT1_other r h1 (fun k _ => (tmpName_ne_short _ hr).symm)]
  have hT2_lo : lookupReg stT2 nibLoTblReg =
      some (vecVal .i8 ((List.range 16).map fun i => BitVec.ofNat 64 (getLane 8 loTbl i))) := by
    rw [hT2_other nibLoTblReg (by decide) (fun k _ => (tmpName_ne_short _ (by decide)).symm)]
    exact hT1_lo
  have hT2_a : lookupReg stT2 aReg = some (vecVal .i8 xs) := by
    rw [keepT aReg (by decide) (by decide) (by decide)]; exact hS_a
  have hT2_sp : lookupReg stT2 splatReg = some (vecVal .i8 (List.replicate n 0x0F#64)) := by
    rw [keepT splatReg (by decide) (by decide) (by decide)]; exact hS_sp
  have hT2_sh4 : lookupReg stT2 nibbleShiftReg = some (vecVal .i8 (List.replicate n 4#64)) := by
    rw [keepT nibbleShiftReg (by decide) (by decide) (by decide)]; exact hS_sh4
  have hT2_sh2 : lookupReg stT2 nibSh2Reg = some (vecVal .i8 (List.replicate n 2#64)) := by
    rw [keepT nibSh2Reg (by decide) (by decide) (by decide)]; exact hS_sh2
  have hT2_one : lookupReg stT2 nibOneReg = some (vecVal .i8 (List.replicate n 1#64)) := by
    rw [keepT nibOneReg (by decide) (by decide) (by decide)]; exact hS_one
  let los := xs.map (fun x => x &&& 0x0F#64)
  have hbandLo := seqOpt_zip _ (laneVal .i8) (laneVal .i8) (laneVal .i8) (laneFn .band .i8)
    (lanewiseLane .band hw) xs (List.replicate n 0x0F#64)
  rw [← hlen, zipWith_replicate_right, hlen] at hbandLo
  have hloEq : xs.map (laneFn .band .i8 · 0x0F#64) = los := by
    apply List.map_congr_left; intro x _
    change (x &&& 0x0F#64) &&& 0xFF#64 = x &&& 0x0F#64
    rw [BitVec.and_assoc, show (0x0F#64 &&& 0xFF#64 : BitVec 64) = 0x0F#64 by decide]
  rw [hloEq] at hbandLo
  have sLo := step_vbin stT2 nibLoVecReg .and_ n .i8 _ _ _ _ _
    (evalTyped_vecReg hT2_a n) (evalTyped_vecReg hT2_sp n)
    (vecPoison_lanes id .i8 xs) (vecPoison_lanes id .i8 _) hbandLo
  let stN1 := bindReg stT2 nibLoVecReg (vecVal .i8 los)
  let his := xs.map (fun x => (x &&& 0xFF#64) >>> 4)
  have hlshr1 : ∀ a b : BitVec 64,
      vbinLane? .lshr .i8 (laneVal .i8 a) (laneVal .i8 (laneFn .band .i8 b ScalarTy.i8.shiftMask64)) =
        some (laneVal .i8 (shiftFn .lshr .i8 a b)) :=
    shiftLane .lshr hw
  have hshrConst : ∀ (amt : BitVec 64) (k : Nat),
      laneFn .band .i8 amt ScalarTy.i8.shiftMask64 = amt →
      (amt &&& 7#64).toNat = k →
      ∀ (ys : List (BitVec 64)), ys.length = n →
      seqOpt (List.zipWith (vbinLane? .lshr .i8) (ys.map (laneVal .i8))
        ((List.replicate n amt).map (laneVal .i8))) =
        some ((ys.map fun a => (a &&& 0xFF#64) >>> k).map (laneVal .i8)) := by
    intro amt k hmask hk ys hysLen
    have hl1 : ∀ a : BitVec 64,
        vbinLane? .lshr .i8 (laneVal .i8 a) (laneVal .i8 amt) =
          some (laneVal .i8 (shiftFn .lshr .i8 a amt)) := fun a => by
      have := hlshr1 a amt; rwa [hmask] at this
    have hz := seqOpt_zip _ (laneVal .i8) (fun _ : Unit => laneVal .i8 amt) (laneVal .i8)
      (fun a _ => shiftFn .lshr .i8 a amt) (fun a _ => hl1 a) ys (List.replicate n ())
    have hrep : (List.replicate n ()).map (fun _ => laneVal .i8 amt) =
        (List.replicate n amt).map (laneVal .i8) := by simp [List.map_replicate]
    rw [hrep, ← hysLen, zipWith_replicate_right, hysLen] at hz
    have hmap : ys.map (fun a => shiftFn .lshr .i8 a amt) = ys.map (fun a => (a &&& 0xFF#64) >>> k) := by
      apply List.map_congr_left; intro a _
      change ScalarTy.i8.clamp ((a &&& 0xFF#64) >>> (amt &&& 7#64).toNat) = (a &&& 0xFF#64) >>> k
      rw [hk]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      change (((a &&& 0xFF#64) >>> k) &&& 0xFF#64).getLsbD i = ((a &&& 0xFF#64) >>> k).getLsbD i
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
      by_cases h8 : i < 8
      · have : (0xFF#64 : BitVec 64).getLsbD i = true := by
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | decide | omega
        simp [this]
      · have : (0xFF#64 : BitVec 64).getLsbD (k + i) = false := by
          rw [show (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) by decide,
            mask_bits 8 (by decide)]
          simp; omega
        simp [this]
    rwa [hmap] at hz
  have hN1_a : lookupReg stN1 aReg = some (vecVal .i8 xs) := by
    rw [lookup_bind_ne (by decide)]; exact hT2_a
  have hN1_sh4 : lookupReg stN1 nibbleShiftReg = some (vecVal .i8 (List.replicate n 4#64)) := by
    rw [lookup_bind_ne (by decide)]; exact hT2_sh4
  have sHi := step_vbin stN1 nibHiVecReg .lshr n .i8 _ _ _ _ _
    (evalTyped_vecReg hN1_a n) (evalTyped_vecReg hN1_sh4 n)
    (vecPoison_lanes id .i8 xs) (vecPoison_lanes id .i8 _)
    (hshrConst 4#64 4 (by decide) (by decide) xs hlen)
  let stN2 := bindReg stN1 nibHiVecReg (vecVal .i8 his)
  change stepInstrBy noCall stT2 _ = .inr stN1 at sLo
  change stepInstrBy noCall stN1 _ = .inr stN2 at sHi
  rw [List.cons_append, runSeq_cons _ sLo, List.cons_append, runSeq_cons _ sHi, List.nil_append]
  let loTblLanes := (List.range 16).map fun i => BitVec.ofNat 64 (getLane 8 loTbl i)
  let hiTblLanes := (List.range 16).map fun i => BitVec.ofNat 64 (getLane 8 hiTbl i)
  have hlosNib : ∀ i < n, (los.getD i 0#64).toNat < 16 := by
    intro i hi
    have h1 : i < xs.length := by omega
    simp only [los, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h1, Option.map_some, Option.getD_some, BitVec.toNat_and]
    exact nibble_lt_16 _
  have hhisNib : ∀ i < n, (his.getD i 0#64).toNat < 16 := by
    intro i hi
    have h1 : i < xs.length := by omega
    simp only [his, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h1, Option.map_some, Option.getD_some,
      BitVec.toNat_ushiftRight, BitVec.toNat_and]
    have : (xs[i].toNat &&& (0xFF#64 : BitVec 64).toNat) < 256 := by
      rw [show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hN2_loTbl : lookupReg stN2 nibLoTblReg = some (vecVal .i8 loTblLanes) := by
    rw [lookup_bind_ne (by decide), lookup_bind_ne (by decide)]; exact hT2_lo
  have hN2_hiTbl : lookupReg stN2 nibHiTblReg = some (vecVal .i8 hiTblLanes) := by
    rw [lookup_bind_ne (by decide), lookup_bind_ne (by decide)]; exact hT2_hi
  have hN2_loVec : lookupReg stN2 nibLoVecReg = some (vecVal .i8 los) := by
    rw [lookup_bind_ne (by decide)]; exact lookup_bind_self ..
  have hN2_hiVec : lookupReg stN2 nibHiVecReg = some (vecVal .i8 his) := lookup_bind_self ..
  obtain ⟨stL1, hrunL1, hL1_out, hL1_other⟩ :=
    dynLut16Go_run 100 n hn64 nibLoTblReg nibLoVecReg nibLoOutReg
      (by decide) (by decide) (by decide) (by decide) (by decide)
      loTblLanes los (by simp [loTblLanes]) (by simp [los, hlen]) hlosNib
      n 0 .constZero stN2 _ hn (Nat.zero_add n) hN2_loTbl hN2_loVec (.inl rfl)
      (by rw [partialVec_zero]; exact zeroOf_vec n .i8)
  rw [show dynLut16Instrs 100 n nibLoTblReg nibLoVecReg nibLoOutReg =
      dynLut16Go 100 n nibLoTblReg nibLoVecReg nibLoOutReg .constZero 0 n from rfl, hrunL1]
  have hL1_hiTbl : lookupReg stL1 nibHiTblReg = some (vecVal .i8 hiTblLanes) := by
    rw [hL1_other nibHiTblReg (by decide) (fun _ _ _ => (tmpName_ne_short _ (by decide)).symm)]
    exact hN2_hiTbl
  have hL1_hiVec : lookupReg stL1 nibHiVecReg = some (vecVal .i8 his) := by
    rw [hL1_other nibHiVecReg (by decide) (fun _ _ _ => (tmpName_ne_short _ (by decide)).symm)]
    exact hN2_hiVec
  obtain ⟨stL2, hrunL2, hL2_out, hL2_other⟩ :=
    dynLut16Go_run 200 n hn64 nibHiTblReg nibHiVecReg nibHiOutReg
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hiTblLanes his (by simp [hiTblLanes]) (by simp [his, hlen]) hhisNib
      n 0 .constZero stL1 _ hn (Nat.zero_add n) hL1_hiTbl hL1_hiVec (.inl rfl)
      (by rw [partialVec_zero]; exact zeroOf_vec n .i8)
  rw [show dynLut16Instrs 200 n nibHiTblReg nibHiVecReg nibHiOutReg =
      dynLut16Go 200 n nibHiTblReg nibHiVecReg nibHiOutReg .constZero 0 n from rfl, hrunL2]
  have hL2_loOut : lookupReg stL2 nibLoOutReg =
      some (vecVal .i8 ((List.range n).map fun i => loTblLanes.getD (los.getD i 0#64).toNat 0#64)) := by
    rw [hL2_other nibLoOutReg (by decide) (fun _ _ _ => (tmpName_ne_short _ (by decide)).symm)]
    exact hL1_out
  have keepL : ∀ r, r.length ≤ 15 → r ≠ nibLoOutReg → r ≠ nibHiOutReg →
      r ≠ nibLoVecReg → r ≠ nibHiVecReg → lookupReg stL2 r = lookupReg stT2 r := by
    intro r hr h1 h2 h3 h4
    rw [hL2_other r h2 (fun _ _ _ => (tmpName_ne_short _ hr).symm),
      hL1_other r h1 (fun _ _ _ => (tmpName_ne_short _ hr).symm),
      lookup_bind_ne (Ne.symm h4), lookup_bind_ne (Ne.symm h3)]
  have hL2_sh4 : lookupReg stL2 nibbleShiftReg = some (vecVal .i8 (List.replicate n 4#64)) := by
    rw [keepL nibbleShiftReg (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hT2_sh4
  have hL2_sh2 : lookupReg stL2 nibSh2Reg = some (vecVal .i8 (List.replicate n 2#64)) := by
    rw [keepL nibSh2Reg (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hT2_sh2
  have hL2_one : lookupReg stL2 nibOneReg = some (vecVal .i8 (List.replicate n 1#64)) := by
    rw [keepL nibOneReg (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hT2_one
  let loLookups := xs.map fun x => BitVec.ofNat 64 (getLane 8 loTbl ((x.toNat &&& 0xFF) &&& 0x0F))
  let hiLookups := xs.map fun x => BitVec.ofNat 64 (getLane 8 hiTbl (((x.toNat &&& 0xFF) >>> 4) &&& 0x0F))
  have hloMapEq : ((List.range n).map fun i => loTblLanes.getD (los.getD i 0#64).toNat 0#64) = loLookups := by
    apply List.ext_getElem
    · simp [loLookups, hlen]
    · intro i h1 h2
      have hin : i < n := by simpa using h1
      have hix : i < xs.length := by omega
      have hnibLt : (xs[i] &&& 0x0F#64).toNat < 16 := nibble_lt_16 _
      have hlosI : (los.getD i 0#64).toNat = (xs[i] &&& 0x0F#64).toNat := by
        simp [los, List.getD_eq_getElem?_getD, hix]
      simp only [List.getElem_map, List.getElem_range, loLookups]
      rw [hlosI]
      simp only [loTblLanes, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hnibLt, Option.map_some, Option.getD_some]
      rw [BitVec.toNat_and]
      have : (0x0F#64 : BitVec 64).toNat = 0xFF &&& 0x0F := rfl
      rw [this, ← Nat.and_assoc]
  have hhiMapEq : ((List.range n).map fun i => hiTblLanes.getD (his.getD i 0#64).toNat 0#64) = hiLookups := by
    apply List.ext_getElem
    · simp [hiLookups, hlen]
    · intro i h1 h2
      have hin : i < n := by simpa using h1
      have hix : i < xs.length := by omega
      have hhisI : (his.getD i 0#64).toNat = ((xs[i] &&& 0xFF#64) >>> 4).toNat := by
        simp [his, List.getD_eq_getElem?_getD, hix]
      have hvalEq : ((xs[i] &&& 0xFF#64) >>> 4).toNat = ((xs[i].toNat &&& 0xFF) >>> 4) &&& 0x0F := by
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_and]
        have hlt256 : (xs[i].toNat &&& 0xFF) < 256 := by
          rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by decide)
        have hshrLt : ((xs[i].toNat &&& 0xFF) >>> 4) < 16 := by
          rw [Nat.shiftRight_eq_div_pow]; omega
        change (xs[i].toNat &&& 0xFF) >>> 4 = ((xs[i].toNat &&& 0xFF) >>> 4) &&& (2 ^ 4 - 1)
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hshrLt]
      have hnibLt : (((xs[i].toNat &&& 0xFF) >>> 4) &&& 0x0F) < 16 := by
        rw [show (0x0F : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by decide)
      simp only [List.getElem_map, List.getElem_range, hiLookups]
      rw [hhisI, hvalEq]
      simp only [hiTblLanes, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hnibLt, Option.map_some, Option.getD_some]
  rw [hloMapEq] at hL2_loOut
  rw [hhiMapEq] at hL2_out
  let raws := xs.map fun x => BitVec.ofNat 64 (andNibbleByte loTbl hiTbl (x.toNat &&& 0xFF))
  have hrawAnd := seqOpt_zip _ (laneVal .i8) (laneVal .i8) (laneVal .i8) (laneFn .band .i8)
    (lanewiseLane .band hw) loLookups hiLookups
  have hrawZip : List.zipWith (laneFn .band .i8) loLookups hiLookups = raws := by
    apply List.ext_getElem
    · simp [loLookups, hiLookups, raws]
    · intro i h1 h2
      have hix : i < xs.length := by simpa [raws] using h2
      simp only [List.getElem_zipWith, loLookups, hiLookups, raws, List.getElem_map, laneFn]
      have h1lt : getLane 8 loTbl ((xs[i].toNat &&& 0xFF) &&& 0x0F) < 256 := getLane_lt 8 loTbl _
      have h2lt : getLane 8 hiTbl (((xs[i].toNat &&& 0xFF) >>> 4) &&& 0x0F) < 256 := getLane_lt 8 hiTbl _
      have h256_64 : 256 < 2 ^ 64 := by decide
      have handEq : BitVec.ofNat 64 (getLane 8 loTbl ((xs[i].toNat &&& 0xFF) &&& 0x0F)) &&&
          BitVec.ofNat 64 (getLane 8 hiTbl (((xs[i].toNat &&& 0xFF) >>> 4) &&& 0x0F)) =
          BitVec.ofNat 64 (andNibbleByte loTbl hiTbl (xs[i].toNat &&& 0xFF)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans h1lt h256_64),
          Nat.mod_eq_of_lt (Nat.lt_trans h2lt h256_64),
          Nat.mod_eq_of_lt (Nat.lt_trans (andNibbleByte_lt loTbl hiTbl _) h256_64)]
        rfl
      rw [handEq]
      exact hclampByte _ (andNibbleByte_lt loTbl hiTbl _)
  rw [hrawZip] at hrawAnd
  have sRaw := step_vbin stL2 nibRawReg .and_ n .i8 _ _ _ _ _
    (evalTyped_vecReg hL2_loOut n) (evalTyped_vecReg hL2_out n)
    (vecPoison_lanes id .i8 loLookups) (vecPoison_lanes id .i8 hiLookups) hrawAnd
  let stC0 := bindReg stL2 nibRawReg (vecVal .i8 raws)
  have hrawsLen : raws.length = n := by simp [raws, hlen]
  have hrawsLt : ∀ r ∈ raws, r.toNat < 256 := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (andNibbleByte_lt ..) (by decide))]
    exact andNibbleByte_lt ..
  have hrawsClamp : ∀ r ∈ raws, r &&& 0xFF#64 = r := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
    exact hclampByte _ (andNibbleByte_lt ..)
  -- Step 300: `raw >>> 4`
  have hC0_raw : lookupReg stC0 nibRawReg = some (vecVal .i8 raws) := lookup_bind_self ..
  have hC0_sh4 : lookupReg stC0 nibbleShiftReg = some (vecVal .i8 (List.replicate n 4#64)) := by
    rw [lookup_bind_ne (by decide)]; exact hL2_sh4
  have sC0 := step_vbin stC0 (tmpName 300) .lshr n .i8 _ _ _ _ _
    (evalTyped_vecReg hC0_raw n) (evalTyped_vecReg hC0_sh4 n)
    (vecPoison_lanes id .i8 raws) (vecPoison_lanes id .i8 _)
    (hshrConst 4#64 4 (by decide) (by decide) raws hrawsLen)
  let r300 := raws.map fun a => (a &&& 0xFF#64) >>> 4
  let stC1 := bindReg stC0 (tmpName 300) (vecVal .i8 r300)
  -- Step 301: `r4 = raw ||| (raw >>> 4)`
  have hC1_raw : lookupReg stC1 nibRawReg = some (vecVal .i8 raws) := by
    rw [lookup_bind_ne (tmpName_ne_short 300 (by decide))]; exact hC0_raw
  have hC1_300 : lookupReg stC1 (tmpName 300) = some (vecVal .i8 r300) := lookup_bind_self ..
  have hor1 := seqOpt_zip _ (laneVal .i8) (laneVal .i8) (laneVal .i8) (laneFn .bor .i8)
    (lanewiseLane .bor hw) raws r300
  let r4s : List (BitVec 64) := raws.map fun (r : BitVec 64) => r ||| (r >>> 4)
  have hr4Eq : List.zipWith (laneFn .bor .i8) raws r300 = r4s := by
    apply List.ext_getElem
    · simp [r300, r4s]
    · intro i h1 h2
      have hir : i < raws.length := by simpa [r4s] using h2
      have hcl : raws[i] &&& 0xFF#64 = raws[i] := hrawsClamp raws[i] (List.getElem_mem hir)
      simp only [List.getElem_zipWith, r300, r4s, List.getElem_map, laneFn, hcl]
      change (raws[i] ||| (raws[i] >>> 4)) &&& 0xFF#64 = raws[i] ||| (raws[i] >>> 4)
      apply BitVec.eq_of_getLsbD_eq; intro j _
      have hjRaw : raws[i].getLsbD j = ((raws[i] &&& 0xFF#64).getLsbD j) := by rw [hcl]
      have hjShr : (raws[i] >>> 4).getLsbD j = ((raws[i] &&& 0xFF#64).getLsbD (4 + j)) := by
        rw [hcl, BitVec.getLsbD_ushiftRight]
      rw [BitVec.getLsbD_and, BitVec.getLsbD_or, hjRaw, hjShr, BitVec.getLsbD_and, BitVec.getLsbD_and]
      by_cases h8 : j < 8
      · have : (0xFF#64 : BitVec 64).getLsbD j = true := by
          rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | decide | omega
        simp [this]
      · have h0a : (0xFF#64 : BitVec 64).getLsbD j = false := by
          rw [show (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) by decide, mask_bits 8 (by decide)]
          simp; omega
        have h0b : (0xFF#64 : BitVec 64).getLsbD (4 + j) = false := by
          rw [show (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) by decide, mask_bits 8 (by decide)]
          simp; omega
        simp [h0a, h0b]
  rw [hr4Eq] at hor1
  have sC1 := step_vbin stC1 (tmpName 301) .or_ n .i8 _ _ _ _ _
    (evalTyped_vecReg hC1_raw n) (evalTyped_vecReg hC1_300 n)
    (vecPoison_lanes id .i8 raws) (vecPoison_lanes id .i8 r300) hor1
  let stC2 := bindReg stC1 (tmpName 301) (vecVal .i8 r4s)
  have hr4sClamp : ∀ r ∈ r4s, r &&& 0xFF#64 = r := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    have hcl := hrawsClamp u hu
    apply BitVec.eq_of_getLsbD_eq; intro j _
    by_cases h8 : j < 8
    · have : (0xFF#64 : BitVec 64).getLsbD j = true := by
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | decide | omega
      simp [BitVec.getLsbD_and, this]
    · have h0a : u.getLsbD j = false := by
        rw [← hcl, BitVec.getLsbD_and,
          show (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) by decide, mask_bits 8 (by decide)]
        simp; omega
      have h0b : (u >>> 4).getLsbD j = false := by
        rw [BitVec.getLsbD_ushiftRight, ← hcl, BitVec.getLsbD_and,
          show (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) by decide, mask_bits 8 (by decide)]
        simp; omega
      simp [BitVec.getLsbD_and, BitVec.getLsbD_or, h0a, h0b]
  -- Step 302: `r4 >>> 2`
  have hC2_301 : lookupReg stC2 (tmpName 301) = some (vecVal .i8 r4s) := lookup_bind_self ..
  have hC2_sh2 : lookupReg stC2 nibSh2Reg = some (vecVal .i8 (List.replicate n 2#64)) := by
    rw [lookup_bind_ne (tmpName_ne_short 301 (by decide)),
      lookup_bind_ne (tmpName_ne_short 300 (by decide)), lookup_bind_ne (by decide)]; exact hL2_sh2
  have sC2 := step_vbin stC2 (tmpName 302) .lshr n .i8 _ _ _ _ _
    (evalTyped_vecReg hC2_301 n) (evalTyped_vecReg hC2_sh2 n)
    (vecPoison_lanes id .i8 r4s) (vecPoison_lanes id .i8 _)
    (hshrConst 2#64 2 (by decide) (by decide) r4s (by simp [r4s, hrawsLen]))
  let r302 := r4s.map fun a => (a &&& 0xFF#64) >>> 2
  let stC3 := bindReg stC2 (tmpName 302) (vecVal .i8 r302)
  -- Step 303: `r2 = r4 ||| (r4 >>> 2)`
  have hC3_301 : lookupReg stC3 (tmpName 301) = some (vecVal .i8 r4s) := by
    rw [lookup_bind_ne (fun h => absurd (tmpName_inj h) (by decide))]; exact hC2_301
  have hC3_302 : lookupReg stC3 (tmpName 302) = some (vecVal .i8 r302) := lookup_bind_self ..
  have hor2 := seqOpt_zip _ (laneVal .i8) (laneVal .i8) (laneVal .i8) (laneFn .bor .i8)
    (lanewiseLane .bor hw) r4s r302
  let r2s : List (BitVec 64) := r4s.map fun (r : BitVec 64) => r ||| (r >>> 2)
  have hr2sClamp : ∀ r ∈ r2s, r &&& 0xFF#64 = r := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    have hcl := hr4sClamp u hu
    apply BitVec.eq_of_getLsbD_eq; intro j _
    by_cases h8 : j < 8
    · have : (0xFF#64 : BitVec 64).getLsbD j = true := by
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | decide | omega
      simp [BitVec.getLsbD_and, this]
    · have h0a : u.getLsbD j = false := by
        rw [← hcl, BitVec.getLsbD_and,
          show (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) by decide, mask_bits 8 (by decide)]
        simp; omega
      have h0b : (u >>> 2).getLsbD j = false := by
        rw [BitVec.getLsbD_ushiftRight, ← hcl, BitVec.getLsbD_and,
          show (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) by decide, mask_bits 8 (by decide)]
        simp; omega
      simp [BitVec.getLsbD_and, BitVec.getLsbD_or, h0a, h0b]
  have hr2Eq : List.zipWith (laneFn .bor .i8) r4s r302 = r2s := by
    apply List.ext_getElem
    · simp [r302, r2s]
    · intro i h1 h2
      have hir : i < r4s.length := by simpa [r2s] using h2
      have hcl : r4s[i] &&& 0xFF#64 = r4s[i] := hr4sClamp r4s[i] (List.getElem_mem hir)
      simp only [List.getElem_zipWith, r302, r2s, List.getElem_map, laneFn, hcl]
      exact hr2sClamp (r4s[i] ||| (r4s[i] >>> 2)) (List.mem_map_of_mem (List.getElem_mem hir))
  rw [hr2Eq] at hor2
  have sC3 := step_vbin stC3 (tmpName 303) .or_ n .i8 _ _ _ _ _
    (evalTyped_vecReg hC3_301 n) (evalTyped_vecReg hC3_302 n)
    (vecPoison_lanes id .i8 r4s) (vecPoison_lanes id .i8 r302) hor2
  let stC4 := bindReg stC3 (tmpName 303) (vecVal .i8 r2s)
  -- Step 304: `r2 >>> 1`
  have hC4_303 : lookupReg stC4 (tmpName 303) = some (vecVal .i8 r2s) := lookup_bind_self ..
  have hC4_one : lookupReg stC4 nibOneReg = some (vecVal .i8 (List.replicate n 1#64)) := by
    rw [lookup_bind_ne (tmpName_ne_short 303 (by decide)),
      lookup_bind_ne (tmpName_ne_short 302 (by decide)),
      lookup_bind_ne (tmpName_ne_short 301 (by decide)),
      lookup_bind_ne (tmpName_ne_short 300 (by decide)), lookup_bind_ne (by decide)]; exact hL2_one
  have sC4 := step_vbin stC4 (tmpName 304) .lshr n .i8 _ _ _ _ _
    (evalTyped_vecReg hC4_303 n) (evalTyped_vecReg hC4_one n)
    (vecPoison_lanes id .i8 r2s) (vecPoison_lanes id .i8 _)
    (hshrConst 1#64 1 (by decide) (by decide) r2s (by simp [r2s, r4s, hrawsLen]))
  let r304 := r2s.map fun a => (a &&& 0xFF#64) >>> 1
  let stC5 := bindReg stC4 (tmpName 304) (vecVal .i8 r304)
  -- Step 305: `r1 = r2 ||| (r2 >>> 1)`
  have hC5_303 : lookupReg stC5 (tmpName 303) = some (vecVal .i8 r2s) := by
    rw [lookup_bind_ne (fun h => absurd (tmpName_inj h) (by decide))]; exact hC4_303
  have hC5_304 : lookupReg stC5 (tmpName 304) = some (vecVal .i8 r304) := lookup_bind_self ..
  have hor3 := seqOpt_zip _ (laneVal .i8) (laneVal .i8) (laneVal .i8) (laneFn .bor .i8)
    (lanewiseLane .bor hw) r2s r304
  let r1s : List (BitVec 64) := r2s.map fun (r : BitVec 64) => (r ||| (r >>> 1)) &&& 0xFF#64
  have hr1Eq : List.zipWith (laneFn .bor .i8) r2s r304 = r1s := by
    apply List.ext_getElem
    · simp [r304, r1s]
    · intro i h1 h2
      have hir : i < r2s.length := by simpa [r1s] using h2
      have hcl : r2s[i] &&& 0xFF#64 = r2s[i] := hr2sClamp r2s[i] (List.getElem_mem hir)
      simp only [List.getElem_zipWith, r304, r1s, List.getElem_map, laneFn, hcl]; rfl
  rw [hr1Eq] at hor3
  have sC5 := step_vbin stC5 (tmpName 305) .or_ n .i8 _ _ _ _ _
    (evalTyped_vecReg hC5_303 n) (evalTyped_vecReg hC5_304 n)
    (vecPoison_lanes id .i8 r2s) (vecPoison_lanes id .i8 r304) hor3
  let stC6 := bindReg stC5 (tmpName 305) (vecVal .i8 r1s)
  -- Final step: `outReg = r1 &&& 1`
  have hC6_305 : lookupReg stC6 (tmpName 305) = some (vecVal .i8 r1s) := lookup_bind_self ..
  have hC6_one : lookupReg stC6 nibOneReg = some (vecVal .i8 (List.replicate n 1#64)) := by
    rw [lookup_bind_ne (tmpName_ne_short 305 (by decide)),
      lookup_bind_ne (tmpName_ne_short 304 (by decide))]; exact hC4_one
  have hand1 := seqOpt_zip _ (laneVal .i8) (laneVal .i8) (laneVal .i8) (laneFn .band .i8)
    (lanewiseLane .band hw) r1s (List.replicate n 1#64)
  have hr1sLen : r1s.length = n := by simp [r1s, r2s, r4s, hrawsLen]
  rw [← hr1sLen, zipWith_replicate_right, hr1sLen] at hand1
  let finals := xs.map fun x => if andNibbleByte loTbl hiTbl (x.toNat &&& 0xFF) != 0 then 1#64 else 0#64
  have hFinalsEq : r1s.map (laneFn .band .i8 · 1#64) = finals := by
    simp only [r1s, r2s, r4s, raws, List.map_map, finals]
    apply List.map_congr_left; intro x _
    dsimp only [Function.comp]
    let raw := BitVec.ofNat 64 (andNibbleByte loTbl hiTbl (x.toNat &&& 0xFF))
    have hrawLt : raw.toNat < 256 := by
      dsimp only [raw]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (andNibbleByte_lt ..) (by decide))]
      exact andNibbleByte_lt ..
    have hmask1 : ∀ u : BitVec 64, laneFn .band .i8 (u &&& 0xFF#64) 1#64 = u &&& 1#64 := by
      intro u
      change ((u &&& 0xFF#64) &&& 1#64) &&& 0xFF#64 = u &&& 1#64
      rw [BitVec.and_assoc, BitVec.and_assoc,
        show (0xFF#64 &&& (1#64 &&& 0xFF#64) : BitVec 64) = 1#64 by decide]
    rw [hmask1]
    have hbc := byteCollapse64_eq hrawLt
    have htoNat : raw.toNat = andNibbleByte loTbl hiTbl (x.toNat &&& 0xFF) := by
      dsimp only [raw]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (andNibbleByte_lt ..) (by decide))]
    rwa [htoNat] at hbc
  rw [hFinalsEq] at hand1
  have sC6 := step_vbin stC6 outReg .and_ n .i8 _ _ _ _ _
    (evalTyped_vecReg hC6_305 n) (evalTyped_vecReg hC6_one n)
    (vecPoison_lanes id .i8 r1s) (vecPoison_lanes id .i8 _) hand1
  let stFinal := bindReg stC6 outReg (vecVal .i8 finals)
  change stepInstrBy noCall stL2 _ = .inr stC0 at sRaw
  change stepInstrBy noCall stC0 _ = .inr stC1 at sC0
  change stepInstrBy noCall stC1 _ = .inr stC2 at sC1
  change stepInstrBy noCall stC2 _ = .inr stC3 at sC2
  change stepInstrBy noCall stC3 _ = .inr stC4 at sC3
  change stepInstrBy noCall stC4 _ = .inr stC5 at sC4
  change stepInstrBy noCall stC5 _ = .inr stC6 at sC5
  change stepInstrBy noCall stC6 _ = .inr stFinal at sC6
  rw [runSeq_cons _ sRaw, runSeq_cons _ sC0, runSeq_cons _ sC1, runSeq_cons _ sC2,
    runSeq_cons _ sC3, runSeq_cons _ sC4, runSeq_cons _ sC5, runSeq_cons _ sC6, runSeq_nil]
  dsimp only [Option.bind]
  refine readVec_of (w := .i8) (st := stFinal) rfl (lookup_bind_self ..) ?_
  intro z hz
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hz
  split <;> decide

private def nibRegTag (r : RegName) : Nat :=
  if 17 ≤ r.length then r.length
  else if r == splatReg then 1
  else if r == nibbleShiftReg then 2
  else if r == nibSh2Reg then 3
  else if r == nibOneReg then 4
  else if r == nibLoTblReg then 5
  else if r == nibHiTblReg then 6
  else if r == nibLoVecReg then 7
  else if r == nibHiVecReg then 8
  else if r == nibLoOutReg then 9
  else if r == nibHiOutReg then 10
  else if r == nibRawReg then 11
  else if r == outReg then 12
  else 0

private theorem nibRegTag_tmpName (k : Nat) : nibRegTag (tmpName k) = 17 + k := by
  unfold nibRegTag
  rw [tmpName_length]
  have : 17 ≤ 16 + (k + 1) := by omega
  simp only [this, ↓reduceIte]
  omega

private def constVec16Tags (baseTmp dstTag : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | _, 1 => [dstTag]
  | j, rem + 2 => (17 + (baseTmp + j)) :: constVec16Tags baseTmp dstTag (j + 1) (rem + 1)

private theorem map_tag_constVec16Go (baseTmp tbl : Nat) (dst : RegName) :
    ∀ (count j : Nat) (prev : Operand),
      (instrDefs (constVec16Go baseTmp tbl dst prev j count)).map nibRegTag =
        constVec16Tags baseTmp (nibRegTag dst) j count
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | rem + 2, j, prev => by
    simp only [constVec16Go, instrDefs, List.filterMap_cons, instrDefReg?, List.map_cons,
      nibRegTag_tmpName, constVec16Tags]
    exact congrArg _ (map_tag_constVec16Go baseTmp tbl dst (rem + 1) (j + 1) _)

private def dynLut16Tags (baseTmp dstTag : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | j, 1 => [17 + (baseTmp + 3 * j), 17 + (baseTmp + 3 * j + 1), dstTag]
  | j, rem + 2 =>
    (17 + (baseTmp + 3 * j)) :: (17 + (baseTmp + 3 * j + 1)) :: (17 + (baseTmp + 3 * j + 2)) ::
      dynLut16Tags baseTmp dstTag (j + 1) (rem + 1)

private theorem map_tag_dynLut16Go (baseTmp n : Nat) (tblReg idxVecReg dst : RegName) :
    ∀ (count j : Nat) (prev : Operand),
      (instrDefs (dynLut16Go baseTmp n tblReg idxVecReg dst prev j count)).map nibRegTag =
        dynLut16Tags baseTmp (nibRegTag dst) j count
  | 0, _, _ => rfl
  | 1, _, _ => by
    simp [dynLut16Go, instrDefs, instrDefReg?, nibRegTag_tmpName, dynLut16Tags]
  | rem + 2, j, prev => by
    simp only [dynLut16Go, instrDefs, List.filterMap_cons, instrDefReg?, List.map_cons,
      nibRegTag_tmpName, dynLut16Tags]
    exact congrArg _ (congrArg _ (congrArg _
      (map_tag_dynLut16Go baseTmp n tblReg idxVecReg dst (rem + 1) (j + 1) _)))

private def nibbleClassifyTags (n : Nat) : List Nat :=
  [17, 1, 18, 2, 19, 3, 20, 4] ++
  constVec16Tags 10 5 0 16 ++
  constVec16Tags 30 6 0 16 ++
  [7, 8] ++
  dynLut16Tags 100 9 0 n ++
  dynLut16Tags 200 10 0 n ++
  [11, 317, 318, 319, 320, 321, 322, 12]

private theorem map_tag_nibbleClassifyInstrs (n loTbl hiTbl : Nat) :
    (instrDefs (nibbleClassifyInstrs n loTbl hiTbl)).map nibRegTag = nibbleClassifyTags n := by
  have h1 : (instrDefs (splatInstrsAt 0 splatReg .i8 n 0x0F#64)).map nibRegTag = [17, 1] := by
    simp [splatInstrsAt, instrDefs, instrDefReg?, nibRegTag_tmpName]; decide
  have h2 : (instrDefs (splatInstrsAt 1 nibbleShiftReg .i8 n 4#64)).map nibRegTag = [18, 2] := by
    simp [splatInstrsAt, instrDefs, instrDefReg?, nibRegTag_tmpName]; decide
  have h3 : (instrDefs (splatInstrsAt 2 nibSh2Reg .i8 n 2#64)).map nibRegTag = [19, 3] := by
    simp [splatInstrsAt, instrDefs, instrDefReg?, nibRegTag_tmpName]; decide
  have h4 : (instrDefs (splatInstrsAt 3 nibOneReg .i8 n 1#64)).map nibRegTag = [20, 4] := by
    simp [splatInstrsAt, instrDefs, instrDefReg?, nibRegTag_tmpName]; decide
  have hLoT : nibRegTag nibLoTblReg = 5 := by decide
  have hHiT : nibRegTag nibHiTblReg = 6 := by decide
  have hLoO : nibRegTag nibLoOutReg = 9 := by decide
  have hHiO : nibRegTag nibHiOutReg = 10 := by decide
  have hMid : (instrDefs [ LLVMInstr.vbin nibLoVecReg .and_ n .i8 (.reg aReg) (.reg splatReg)
      , .vbin nibHiVecReg .lshr n .i8 (.reg aReg) (.reg nibbleShiftReg) ]).map nibRegTag = [7, 8] :=
    rfl
  have hTail : (instrDefs [ LLVMInstr.vbin nibRawReg .and_ n .i8 (.reg nibLoOutReg) (.reg nibHiOutReg)
      , .vbin (tmpName 300) .lshr n .i8 (.reg nibRawReg) (.reg nibbleShiftReg)
      , .vbin (tmpName 301) .or_ n .i8 (.reg nibRawReg) (.reg (tmpName 300))
      , .vbin (tmpName 302) .lshr n .i8 (.reg (tmpName 301)) (.reg nibSh2Reg)
      , .vbin (tmpName 303) .or_ n .i8 (.reg (tmpName 301)) (.reg (tmpName 302))
      , .vbin (tmpName 304) .lshr n .i8 (.reg (tmpName 303)) (.reg nibOneReg)
      , .vbin (tmpName 305) .or_ n .i8 (.reg (tmpName 303)) (.reg (tmpName 304))
      , .vbin outReg .and_ n .i8 (.reg (tmpName 305)) (.reg nibOneReg) ]).map nibRegTag =
      [11, 317, 318, 319, 320, 321, 322, 12] := by
    simp [instrDefs, instrDefReg?, nibRegTag_tmpName]
    exact ⟨by decide, by decide⟩
  have hDefsApp : ∀ a b : List LLVMInstr, (instrDefs (a ++ b)).map nibRegTag =
      (instrDefs a).map nibRegTag ++ (instrDefs b).map nibRegTag := by
    intro a b; simp [instrDefs, List.filterMap_append, List.map_append]
  unfold nibbleClassifyInstrs
  simp only [hDefsApp, h1, h2, h3, h4, constVec16Instrs, map_tag_constVec16Go, hLoT, hHiT,
    hMid, dynLut16Instrs, map_tag_dynLut16Go, hLoO, hHiO, hTail, nibbleClassifyTags, List.append_assoc]
  rfl

private theorem constVec16Tags_mem {baseTmp dstTag : Nat} :
    ∀ {count j t : Nat}, t ∈ constVec16Tags baseTmp dstTag j count →
      t = dstTag ∨ (17 + baseTmp + j ≤ t ∧ t < 17 + baseTmp + j + count)
  | 0, _, _, h => absurd h List.not_mem_nil
  | 1, _, _, h => by simp [constVec16Tags] at h; exact .inl h
  | rem + 2, j, t, h => by
    simp only [constVec16Tags, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact .inr ⟨by omega, by omega⟩
    · rcases constVec16Tags_mem hrest with rfl | ⟨h1, h2⟩
      · exact .inl rfl
      · exact .inr ⟨by omega, by omega⟩

private theorem constVec16Tags_nodup {baseTmp dstTag : Nat} :
    ∀ (count j : Nat), dstTag < 17 + baseTmp + j → (constVec16Tags baseTmp dstTag j count).Nodup
  | 0, _, _ => List.nodup_nil
  | 1, _, _ => by simp [constVec16Tags]
  | rem + 2, j, hdst => by
    simp only [constVec16Tags, List.nodup_cons]
    refine ⟨fun hm => ?_, constVec16Tags_nodup (rem + 1) (j + 1) (by omega)⟩
    rcases constVec16Tags_mem hm with h1 | ⟨h1, _⟩ <;> omega

private theorem dynLut16Tags_mem {baseTmp dstTag : Nat} :
    ∀ {count j t : Nat}, t ∈ dynLut16Tags baseTmp dstTag j count →
      t = dstTag ∨ (17 + baseTmp + 3 * j ≤ t ∧ t < 17 + baseTmp + 3 * (j + count))
  | 0, _, _, h => absurd h List.not_mem_nil
  | 1, j, t, h => by
    simp only [dynLut16Tags, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact .inr ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · exact .inl rfl
  | rem + 2, j, t, h => by
    simp only [dynLut16Tags, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | hrest
    · exact .inr ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · rcases dynLut16Tags_mem hrest with rfl | ⟨h1, h2⟩
      · exact .inl rfl
      · exact .inr ⟨by omega, by omega⟩

private theorem dynLut16Tags_nodup {baseTmp dstTag : Nat} :
    ∀ (count j : Nat), dstTag < 17 + baseTmp + 3 * j → (dynLut16Tags baseTmp dstTag j count).Nodup
  | 0, _, _ => List.nodup_nil
  | 1, j, hdst => by
    simp [dynLut16Tags]
    omega
  | rem + 2, j, hdst => by
    simp only [dynLut16Tags, List.nodup_cons, List.mem_cons]
    refine ⟨?_, ?_, ?_, dynLut16Tags_nodup (rem + 1) (j + 1) (by omega)⟩
    · rintro (h | h | hm)
      · omega
      · omega
      · rcases dynLut16Tags_mem hm with h | ⟨h, _⟩ <;> omega
    · rintro (h | hm)
      · omega
      · rcases dynLut16Tags_mem hm with h | ⟨h, _⟩ <;> omega
    · intro hm
      rcases dynLut16Tags_mem hm with h | ⟨h, _⟩ <;> omega

private theorem nodup_of_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h =>
    let ⟨hnot, htail⟩ := List.nodup_cons.mp h
    List.nodup_cons.mpr ⟨fun hm => hnot (List.mem_map_of_mem hm), nodup_of_map f htail⟩

private theorem nodup_append_of_bounds {a b : List Nat}
    (ha : a.Nodup) (hb : b.Nodup) (hdisj : ∀ x ∈ a, ∀ y ∈ b, x ≠ y) : (a ++ b).Nodup :=
  List.nodup_append.mpr ⟨ha, hb, hdisj⟩

theorem nibbleClassifyInstrs_defs_nodup (n loTbl hiTbl : Nat) (hn : n ≤ 32) :
    (instrDefs (nibbleClassifyInstrs n loTbl hiTbl)).Nodup := by
  apply nodup_of_map nibRegTag
  rw [map_tag_nibbleClassifyInstrs]
  unfold nibbleClassifyTags
  have b1 : ∀ x ∈ ([17, 1, 18, 2, 19, 3, 20, 4] : List Nat), (1 ≤ x ∧ x ≤ 4) ∨ (17 ≤ x ∧ x ≤ 20) := by decide
  have b4 : ∀ x ∈ ([7, 8] : List Nat), x = 7 ∨ x = 8 := by decide
  have b7 : ∀ x ∈ ([11, 317, 318, 319, 320, 321, 322, 12] : List Nat),
      x = 11 ∨ x = 12 ∨ (317 ≤ x ∧ x ≤ 322) := by decide
  have n1 : ([17, 1, 18, 2, 19, 3, 20, 4] : List Nat).Nodup := by decide
  have n2 : (constVec16Tags 10 5 0 16).Nodup := constVec16Tags_nodup 16 0 (by decide)
  have n3 : (constVec16Tags 30 6 0 16).Nodup := constVec16Tags_nodup 16 0 (by decide)
  have n4 : ([7, 8] : List Nat).Nodup := by decide
  have n5 : (dynLut16Tags 100 9 0 n).Nodup := dynLut16Tags_nodup n 0 (by decide)
  have n6 : (dynLut16Tags 200 10 0 n).Nodup := dynLut16Tags_nodup n 0 (by decide)
  have n7 : ([11, 317, 318, 319, 320, 321, 322, 12] : List Nat).Nodup := by decide
  have n12 := nodup_append_of_bounds n1 n2 fun x hx y hy => by
    rcases b1 x hx with _ | _ <;> rcases constVec16Tags_mem hy with rfl | _ <;> omega
  have n13 := nodup_append_of_bounds n12 n3 fun x hx y hy => by
    rcases List.mem_append.mp hx with hx1 | hx2
    · rcases b1 x hx1 with _ | _ <;> rcases constVec16Tags_mem hy with rfl | _ <;> omega
    · rcases constVec16Tags_mem hx2 with rfl | _ <;> rcases constVec16Tags_mem hy with rfl | _ <;> omega
  have n14 := nodup_append_of_bounds n13 n4 fun x hx y hy => by
    rcases List.mem_append.mp hx with hx12 | hx3
    · rcases List.mem_append.mp hx12 with hx1 | hx2
      · rcases b1 x hx1 with _ | _ <;> rcases b4 y hy with rfl | rfl <;> omega
      · rcases constVec16Tags_mem hx2 with rfl | _ <;> rcases b4 y hy with rfl | rfl <;> omega
    · rcases constVec16Tags_mem hx3 with rfl | _ <;> rcases b4 y hy with rfl | rfl <;> omega
  have n15 := nodup_append_of_bounds n14 n5 fun x hx y hy => by
    rcases List.mem_append.mp hx with hx13 | hx4
    · rcases List.mem_append.mp hx13 with hx12 | hx3
      · rcases List.mem_append.mp hx12 with hx1 | hx2
        · rcases b1 x hx1 with _ | _ <;> rcases dynLut16Tags_mem hy with rfl | _ <;> omega
        · rcases constVec16Tags_mem hx2 with rfl | _ <;> rcases dynLut16Tags_mem hy with rfl | _ <;> omega
      · rcases constVec16Tags_mem hx3 with rfl | _ <;> rcases dynLut16Tags_mem hy with rfl | _ <;> omega
    · rcases b4 x hx4 with rfl | rfl <;> rcases dynLut16Tags_mem hy with rfl | _ <;> omega
  have n16 := nodup_append_of_bounds n15 n6 fun x hx y hy => by
    rcases List.mem_append.mp hx with hx14 | hx5
    · rcases List.mem_append.mp hx14 with hx13 | hx4
      · rcases List.mem_append.mp hx13 with hx12 | hx3
        · rcases List.mem_append.mp hx12 with hx1 | hx2
          · rcases b1 x hx1 with _ | _ <;> rcases dynLut16Tags_mem hy with rfl | _ <;> omega
          · rcases constVec16Tags_mem hx2 with rfl | _ <;> rcases dynLut16Tags_mem hy with rfl | _ <;> omega
        · rcases constVec16Tags_mem hx3 with rfl | _ <;> rcases dynLut16Tags_mem hy with rfl | _ <;> omega
      · rcases b4 x hx4 with rfl | rfl <;> rcases dynLut16Tags_mem hy with rfl | _ <;> omega
    · rcases dynLut16Tags_mem hx5 with rfl | _ <;> rcases dynLut16Tags_mem hy with rfl | _ <;> omega
  exact nodup_append_of_bounds n16 n7 fun x hx y hy => by
    rcases List.mem_append.mp hx with hx15 | hx6
    · rcases List.mem_append.mp hx15 with hx14 | hx5
      · rcases List.mem_append.mp hx14 with hx13 | hx4
        · rcases List.mem_append.mp hx13 with hx12 | hx3
          · rcases List.mem_append.mp hx12 with hx1 | hx2
            · rcases b1 x hx1 with _ | _ <;> rcases b7 y hy with rfl | rfl | _ <;> omega
            · rcases constVec16Tags_mem hx2 with rfl | _ <;> rcases b7 y hy with rfl | rfl | _ <;> omega
          · rcases constVec16Tags_mem hx3 with rfl | _ <;> rcases b7 y hy with rfl | rfl | _ <;> omega
        · rcases b4 x hx4 with rfl | rfl <;> rcases b7 y hy with rfl | rfl | _ <;> omega
      · rcases dynLut16Tags_mem hx5 with rfl | _ <;> rcases b7 y hy with rfl | rfl | _ <;> omega
    · rcases dynLut16Tags_mem hx6 with rfl | _ <;> rcases b7 y hy with rfl | rfl | _ <;> omega

/-! ### `Dataflow.LowerSimd` Plan-to-`df` Rejection & `LLVMInstr`-Emitting `Lowered.simd` Proofs -/

/-- Any non-matching `df` (including `df = .ret 0`) is rejected fail-closed to `.sequential df`
by all three Wave-3 SIMD lowerers (`lowerSwarZeroSimd`, `lowerNibbleClassifySimd`, `lowerTriAddSimd`). -/
theorem lowerSwarZeroSimd_rejects_mismatch (df : LeanNative.IR.LNIR0.Code)
    (h : LeanNative.Dataflow.HardwareProfile) (requested : Nat)
    (hmis : LeanNative.Dataflow.matchSwarZeroRef? df = none) :
    LeanNative.Dataflow.lowerSwarZeroSimd df h requested = .sequential df := by
  simp [LeanNative.Dataflow.lowerSwarZeroSimd, hmis]

theorem lowerNibbleClassifySimd_rejects_mismatch (df : LeanNative.IR.LNIR0.Code) (use256 : Bool)
    (hmis : LeanNative.Dataflow.matchNibbleClassifyRef? df = none) :
    LeanNative.Dataflow.lowerNibbleClassifySimd df use256 = .sequential df := by
  simp [LeanNative.Dataflow.lowerNibbleClassifySimd, hmis]

theorem lowerTriAddSimd_rejects_mismatch (df : LeanNative.IR.LNIR0.Code)
    (h : LeanNative.Dataflow.HardwareProfile) (requested : Nat)
    (hmis : LeanNative.Dataflow.matchTriAddRef? df = none) :
    LeanNative.Dataflow.lowerTriAddSimd df h requested = .sequential df := by
  simp [LeanNative.Dataflow.lowerTriAddSimd, hmis]

section ExactEqRefl
deriving instance ReflBEq for ScalarTy, LNIRType, LeanNative.IR.LNIR0.Lit,
  LeanNative.IR.LNIR0.PrimOp, LeanNative.IR.LNIR0.Param, LeanNative.IR.LNIR0.GuardCond

private theorem code_exactEq_refl (c : LeanNative.IR.LNIR0.Code) :
    LeanNative.IR.LNIR0.Code.exactEq c c = true := by
  induction c using LeanNative.IR.LNIR0.Code.rec
    (motive_2 := fun xs => LeanNative.IR.LNIR0.Code.exactEqAltList xs xs = true)
    (motive_3 := fun x => LeanNative.IR.LNIR0.Code.exactEqOpt x x = true)
    (motive_4 := fun a => LeanNative.IR.LNIR0.Code.exactEqAlt a a = true) <;>
    simp_all [LeanNative.IR.LNIR0.Code.exactEq, LeanNative.IR.LNIR0.Code.exactEqAltList,
      LeanNative.IR.LNIR0.Code.exactEqOpt, LeanNative.IR.LNIR0.Code.exactEqAlt]
end ExactEqRefl

private theorem bind_readVec_do (t : ScalarTy) (m : Option ExecState) :
    (do let st ← m; let l ← readVec t st; pure (l.map UInt64.ofBitVec)) =
      Option.map (List.map UInt64.ofBitVec) (do let st ← m; readVec t st) := by
  cases m with
  | none => rfl
  | some st =>
    have h1 : (do let st' ← some st; let l ← readVec t st'; pure (l.map UInt64.ofBitVec)) =
        (do let l ← readVec t st; pure (l.map UInt64.ofBitVec)) := by simp
    have h2 : (do let st' ← some st; readVec t st') = readVec t st := by simp
    rw [h1, h2]
    cases readVec t st <;> simp

private theorem f2LaneCert_identityRoute :
    LeanNative.Dataflow.f2LaneCert LeanNative.Dataflow.identityRoute = true := by
  decide

private theorem extractSwarZeroHeader_swar (n init : UInt64) :
    LeanNative.Dataflow.extractSwarZeroHeader? (LeanNative.Dataflow.swarZeroRefBody n init) =
      some (n, init) := by
  dsimp only [LeanNative.Dataflow.swarZeroRefBody, LeanNative.Dataflow.swarZeroRefLoop,
    LeanNative.Dataflow.litWord, LeanNative.Dataflow.extractSwarZeroHeader?]

private theorem extractSwarZeroHeader_triAdd (n init : UInt64) :
    LeanNative.Dataflow.extractSwarZeroHeader? (LeanNative.Dataflow.triAddRefBody n init) =
      some (n, init) := by
  dsimp only [LeanNative.Dataflow.triAddRefBody, LeanNative.Dataflow.triAddRefLoop,
    LeanNative.Dataflow.litWord, LeanNative.Dataflow.extractSwarZeroHeader?]

private theorem lowerSwarZeroSimd_match_eq (n init : UInt64) :
    LeanNative.Dataflow.matchSwarZeroRef? (LeanNative.Dataflow.swarZeroRefBody n init) =
      some (n, init) := by
  rw [LeanNative.Dataflow.matchSwarZeroRef?.eq_def, extractSwarZeroHeader_swar]
  dsimp only
  rw [code_exactEq_refl]; rfl

private theorem lowerSwarZeroSimd_plan_eq (n init : UInt64)
    (h : LeanNative.Dataflow.HardwareProfile)
    (hagree : LeanNative.Dataflow.lanesAgree h 4 n.toNat = true) :
    LeanNative.Dataflow.lowerSwarZeroSimd (LeanNative.Dataflow.swarZeroRefBody n init) h 4 =
      .simd (LeanNative.Dataflow.swarZeroOptBody n init)
        ⟨n, init, 4, LeanNative.Dataflow.identityRoute, swarZeroByteInstrs 4⟩ := by
  rw [LeanNative.Dataflow.lowerSwarZeroSimd.eq_def, lowerSwarZeroSimd_match_eq]
  dsimp only
  rw [hagree, f2LaneCert_identityRoute]
  rfl

theorem lowerSwarZeroSimd_block_eq (n init : UInt64) (a b c d : UInt64) :
    LeanNative.Dataflow.VectorLoop.swarZeroBlock
      ⟨n, init, 4, LeanNative.Dataflow.identityRoute, swarZeroByteInstrs 4⟩ [a, b, c, d] =
      some ([a, b, c, d].map fun w => UInt64.ofBitVec (swarZeroByteMask64 w.toBitVec)) := by
  have lane : ∀ i < 4, getLane 2 LeanNative.Dataflow.identityRoute i = i :=
    checkBoundedUnary_sound (bound := 2 ^ 2) f2LaneCert_identityRoute
  let xs := [a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec]
  have hargs : (List.range 4).map (fun i =>
      ([a, b, c, d][getLane 2 LeanNative.Dataflow.identityRoute i]?.getD 0).toBitVec) = xs := by
    rw [show List.range 4 = [0, 1, 2, 3] by decide]
    simp only [List.map_cons, lane 0 (by decide), lane 1 (by decide), lane 2 (by decide),
      lane 3 (by decide)]
    rfl
  have hrun := simdLower_runSwarZeroByte_sound 4 (by decide) xs rfl
  unfold LeanNative.Dataflow.VectorLoop.swarZeroBlock
  dsimp only
  rw [hargs, bind_readVec_do,
    show (do let st ← runSeq (unaryInitial .i64 xs) (swarZeroByteInstrs 4); readVec .i64 st) =
      runSwarZeroByte 4 xs from rfl, hrun]
  simp only [xs, List.map_cons, List.map_nil, Option.map_some]

/-- `Dataflow.LowerSimd` Consumer #2B: `lowerSwarZeroSimd` ties `.simd (swarZeroOptBody n init) v`
strictly to `df = swarZeroRefBody n init` (`emitsVector = true`), and executing `v`'s `<4 x i64>`
`LLVMInstr` loop body via `VectorLoop.swarZeroBlock` matches `swarZeroByteMask64` across all 4 words. -/
theorem lowerSwarZeroSimd_emits_and_block_sound (n init : UInt64)
    (h : LeanNative.Dataflow.HardwareProfile)
    (hagree : LeanNative.Dataflow.lanesAgree h 4 n.toNat = true)
    (a b c d : UInt64) :
    ∃ v,
      LeanNative.Dataflow.lowerSwarZeroSimd (LeanNative.Dataflow.swarZeroRefBody n init) h 4 =
        .simd (LeanNative.Dataflow.swarZeroOptBody n init) v ∧
      LeanNative.Dataflow.emitsVector (.simd (LeanNative.Dataflow.swarZeroOptBody n init) v) = true ∧
      LeanNative.Dataflow.VectorLoop.swarZeroBlock v [a, b, c, d] =
        some ([a, b, c, d].map fun w => UInt64.ofBitVec (swarZeroByteMask64 w.toBitVec)) :=
  ⟨⟨n, init, 4, LeanNative.Dataflow.identityRoute, swarZeroByteInstrs 4⟩,
   lowerSwarZeroSimd_plan_eq n init h hagree, rfl, lowerSwarZeroSimd_block_eq n init a b c d⟩

private theorem extractNibbleHeader_ref (hi init : UInt64) (allowedBytes : List UInt8) :
    LeanNative.Dataflow.extractNibbleClassifyHeader?
      (LeanNative.Dataflow.nibbleClassifyRefBody hi init allowedBytes) =
      some (hi, init,
        LeanNative.Dataflow.emitAllowedBytesOrGo 11 13 allowedBytes 0 12 fun hitVar =>
          let tailBase := 20 + 3 * allowedBytes.length
          .letOp tailBase (.scalar .i64) (.add .i64) [1, hitVar] <|
          .letOp (tailBase + 1) (.scalar .i64) (.add .i64) [0, 13]
            (.jmp 0 [tailBase + 1, tailBase])) := by
  dsimp only [LeanNative.Dataflow.nibbleClassifyRefBody, LeanNative.Dataflow.nibbleClassifyRefLoop,
    LeanNative.Dataflow.litWord, LeanNative.Dataflow.extractNibbleClassifyHeader?]

/-- `Dataflow.LowerSimd` Consumer #2C: `lowerNibbleClassifySimd` ties `.simd (nibbleClassifyOptBody hi init loTbl hiTbl) v`
strictly to `df = nibbleClassifyRefBody hi init allowedBytes`, embeds the full `<16 x i8>` `(loTbl, hiTbl)`
lookup tables inside `v.instrs = nibbleClassifyInstrs numBytes loTbl hiTbl`, and executing `v.nibbleBlock`
through `LLVMAst.Eval.execInstrsBy` (zero external table arguments!) equals exact per-byte `allowedBytesPred`! -/
theorem lowerNibbleClassifySimd_emits_and_eval_sound
    (hi init : UInt64) (allowedBytes : List UInt8) (use256 : Bool) (loTbl hiTbl : Nat)
    (hne : allowedBytes ≠ [])
    (hsynth : LeanNative.Dataflow.synthNibbleTables? allowedBytes = some (loTbl, hiTbl))
    (hcost : preferNibbleLut allowedBytes.length (hi.toNat / (if use256 then 32 else 16)) = true)
    (hcert : LeanNative.Dataflow.f2NibblePredCert loTbl hiTbl
      (LeanNative.Dataflow.allowedBytesPred allowedBytes) = true)
    (xs : List (BitVec 64)) (hlen : xs.length = if use256 then 32 else 16) :
    let numBytes := if use256 then 32 else 16
    ∃ v,
      LeanNative.Dataflow.lowerNibbleClassifySimd
        (LeanNative.Dataflow.nibbleClassifyRefBody hi init allowedBytes) use256 =
        .simd (LeanNative.Dataflow.nibbleClassifyOptBody hi init loTbl hiTbl) v ∧
      v.instrs = nibbleClassifyInstrs numBytes loTbl hiTbl ∧
      LeanNative.Dataflow.emitsVector
        (.simd (LeanNative.Dataflow.nibbleClassifyOptBody hi init loTbl hiTbl) v) = true ∧
      LeanNative.Dataflow.VectorLoop.nibbleBlock v xs =
        some (xs.map fun b =>
          if LeanNative.Dataflow.allowedBytesPred allowedBytes (b.toNat &&& 0xFF) then 1 else 0) := by
  intro numBytes
  have hnbPos : 0 < numBytes := by cases use256 <;> decide
  have hnb64 : numBytes < 2 ^ 64 := by cases use256 <;> decide
  have hmatch : LeanNative.Dataflow.matchNibbleClassifyRef?
      (LeanNative.Dataflow.nibbleClassifyRefBody hi init allowedBytes) =
      some (hi, init, allowedBytes) := by
    have hneB : (!allowedBytes.isEmpty) = true := by
      cases allowedBytes with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    let tailFn : VarId → LeanNative.IR.LNIR0.Code := fun hitVar =>
      let tailBase := 20 + 3 * allowedBytes.length
      .letOp tailBase (.scalar .i64) (.add .i64) [1, hitVar] <|
      .letOp (tailBase + 1) (.scalar .i64) (.add .i64) [0, 13]
        (.jmp 0 [tailBase + 1, tailBase])
    have hChainGo : ∀ (bs : List UInt8) (idx : Nat) (acc : VarId),
        LeanNative.Dataflow.extractAllowedBytesGo
          (LeanNative.Dataflow.emitAllowedBytesOrGo 11 13 bs idx acc tailFn) = bs := by
      intro bs
      induction bs with
      | nil => intros; rfl
      | cons c rest ih =>
        intro idx acc
        dsimp only [LeanNative.Dataflow.emitAllowedBytesOrGo, LeanNative.Dataflow.litWord,
          LeanNative.Dataflow.extractAllowedBytesGo]
        have hc : ((UInt64.ofNat c.toNat).toBitVec).toNat < 256 := by
          have h1 : c.toNat < 256 := c.toBitVec.isLt
          have h2 : (UInt64.ofNat c.toNat).toNat = c.toNat :=
            UInt64.toNat_ofNat_of_lt (Nat.lt_trans h1 (by decide))
          change (UInt64.ofNat c.toNat).toNat < 256
          omega
        have hcEq : UInt8.ofNat ((UInt64.ofNat c.toNat).toBitVec).toNat = c := by
          have h1 : c.toNat < 256 := c.toBitVec.isLt
          have h2 : (UInt64.ofNat c.toNat).toNat = c.toNat :=
            UInt64.toNat_ofNat_of_lt (Nat.lt_trans h1 (by decide))
          change UInt8.ofNat (UInt64.ofNat c.toNat).toNat = c
          rw [h2, UInt8.ofNat_toNat]
        simp only [hc, ↓reduceIte, hcEq]
        exact congrArg (c :: ·) (ih _ _)
    rw [LeanNative.Dataflow.matchNibbleClassifyRef?.eq_def, extractNibbleHeader_ref]
    dsimp only
    rw [hChainGo allowedBytes 0 12, hneB, code_exactEq_refl]; rfl
  refine ⟨⟨hi, init, numBytes, LeanNative.Dataflow.identityRoute,
      nibbleClassifyInstrs numBytes loTbl hiTbl⟩, ?_, rfl, ?_, ?_⟩
  · rw [LeanNative.Dataflow.lowerNibbleClassifySimd.eq_def, hmatch]
    dsimp only
    rw [hsynth]; dsimp only
    have hnbDec : decide (0 < numBytes) = true := decide_eq_true hnbPos
    have hcost' : preferNibbleLut allowedBytes.length (hi.toNat / numBytes) = true := hcost
    change (if decide (0 < numBytes) && preferNibbleLut allowedBytes.length (hi.toNat / numBytes) &&
        LeanNative.Dataflow.f2NibblePredCert loTbl hiTbl
          (LeanNative.Dataflow.allowedBytesPred allowedBytes)
      then LeanNative.Dataflow.Lowered.simd (LeanNative.Dataflow.nibbleClassifyOptBody hi init loTbl hiTbl)
        ⟨hi, init, numBytes, LeanNative.Dataflow.identityRoute,
          nibbleClassifyInstrs numBytes loTbl hiTbl⟩
      else LeanNative.Dataflow.Lowered.sequential
        (LeanNative.Dataflow.nibbleClassifyRefBody hi init allowedBytes)) = _
    rw [hnbDec, hcost', hcert]; rfl
  · cases use256 <;> rfl
  · have hrun := simdLower_runNibbleClassify_sound numBytes loTbl hiTbl hnbPos hnb64 xs hlen
    unfold LeanNative.Dataflow.VectorLoop.nibbleBlock
    rw [bind_readVec_do,
      show (do let st ← runSeq (unaryInitial .i8 xs) (nibbleClassifyInstrs numBytes loTbl hiTbl); readVec .i8 st) =
        runNibbleClassify numBytes loTbl hiTbl xs from rfl, hrun]
    simp only [Option.map_some, Option.some.injEq, List.map_map]
    apply List.map_congr_left; intro x _
    have hbLt : (x.toNat &&& 0xFF) < 2 ^ 8 := by
      rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hbyte := checkBoundedUnary_sound hcert (x.toNat &&& 0xFF) hbLt
    cases hpred : LeanNative.Dataflow.allowedBytesPred allowedBytes (x.toNat &&& 0xFF)
    · rw [hpred] at hbyte
      cases hand : (andNibbleByte loTbl hiTbl (x.toNat &&& 0xFF) != 0)
      · dsimp only [Function.comp]; rw [hand]; rfl
      · rw [hand] at hbyte; simp at hbyte
    · rw [hpred] at hbyte
      cases hand : (andNibbleByte loTbl hiTbl (x.toNat &&& 0xFF) != 0)
      · rw [hand] at hbyte; simp at hbyte
      · dsimp only [Function.comp]; rw [hand]; rfl

/-- `Dataflow.LowerSimd` Consumer #2D: `lowerTriAddSimd` ties `.simd (triAddRefBody n init) v`
strictly to `df = triAddRefBody n init`, selecting 7-op Harley–Seal `csaFoldAddInstrs` (`n / 4 ≥ 8`)
vs `twoAddInstrs` via `SimdChoose.preferHarleySealCsa`, and executing `v.triAddBlock` matches
3-stream modular addition across all 4 words. -/
theorem lowerTriAddSimd_emits_and_block_sound (n init : UInt64)
    (h : LeanNative.Dataflow.HardwareProfile)
    (hagree : LeanNative.Dataflow.lanesAgree h 4 n.toNat = true)
    (a b c d : UInt64) :
    ∃ v,
      LeanNative.Dataflow.lowerTriAddSimd (LeanNative.Dataflow.triAddRefBody n init) h 4 =
        .simd (LeanNative.Dataflow.triAddRefBody n init) v ∧
      LeanNative.Dataflow.emitsVector (.simd (LeanNative.Dataflow.triAddRefBody n init) v) = true ∧
      LeanNative.Dataflow.VectorLoop.triAddBlock v [a, b, c, d] =
        some ([a, b, c, d].map fun w => w + (w ^^^ 1) + (w &&& 3)) := by
  have hroute : LeanNative.Dataflow.f2LaneCert LeanNative.Dataflow.identityRoute = true := by decide
  have hmatch : LeanNative.Dataflow.matchTriAddRef? (LeanNative.Dataflow.triAddRefBody n init) =
      some (n, init) := by
    rw [LeanNative.Dataflow.matchTriAddRef?.eq_def, extractSwarZeroHeader_triAdd]
    dsimp only
    rw [code_exactEq_refl]; rfl
  refine ⟨⟨n, init, 4, LeanNative.Dataflow.identityRoute, lowerTriAddInstrs (n.toNat / 4) .i64 4⟩,
    ?_, ?_, ?_⟩
  · rw [LeanNative.Dataflow.lowerTriAddSimd.eq_def, hmatch]
    dsimp only; rw [hagree, hroute]; rfl
  · dsimp only [LeanNative.Dataflow.emitsVector, lowerTriAddInstrs]
    cases preferHarleySealCsa (n.toNat / 4) <;> rfl
  · have lane : ∀ i < 4, getLane 2 LeanNative.Dataflow.identityRoute i = i :=
      checkBoundedUnary_sound (bound := 2 ^ 2) hroute
    let xs := [a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec]
    have hargs : (List.range 4).map (fun i =>
        ([a, b, c, d][getLane 2 LeanNative.Dataflow.identityRoute i]?.getD 0).toBitVec) = xs := by
      rw [show List.range 4 = [0, 1, 2, 3] by decide]
      simp only [List.map_cons, lane 0 (by decide), lane 1 (by decide), lane 2 (by decide),
        lane 3 (by decide)]
      rfl
    have hshape : v4i64 ∈ portableShapes := by simp [portableShapes]
    have hrun := simdLower_runLowerTriAdd_sound (s := v4i64) (n.toNat / 4) hshape
      xs (xs.map (· ^^^ 1#64)) (xs.map (· &&& 3#64))
    dsimp only [v4i64] at hrun
    unfold LeanNative.Dataflow.VectorLoop.triAddBlock
    dsimp only
    rw [hargs, bind_readVec_do,
      show (do let st ← runSeq (triInitial .i64 xs (xs.map (· ^^^ 1#64)) (xs.map (· &&& 3#64)))
                 (lowerTriAddInstrs (n.toNat / 4) .i64 4); readVec .i64 st) =
        runLowerTriAdd (n.toNat / 4) .i64 4 xs (xs.map (· ^^^ 1#64)) (xs.map (· &&& 3#64)) from rfl,
      hrun]
    have hclamp64 : ∀ u : BitVec 64, ScalarTy.i64.clamp u = u := fun _ => BitVec.and_allOnes
    simp only [xs, zipWith3, List.map_cons, List.map_nil, Option.map_some, hclamp64]
    rfl

/-! ### `WordPeephole` <-> `Certs.F2Simd` Semantic Bridge (`bvDeltaSwap` = `deltaSwap`) -/

private theorem lt_two_pow_of_testBit_false {x m : Nat}
    (h : ∀ j, m ≤ j → x.testBit j = false) : x < 2 ^ m := by
  by_cases hx0 : x = 0
  · subst hx0; exact Nat.two_pow_pos m
  · by_cases hlt : x < 2 ^ m
    · exact hlt
    · exfalso
      have hge : 2 ^ m ≤ x := Nat.le_of_not_lt hlt
      have hlog : m ≤ Nat.log2 x := (Nat.le_log2 hx0).mpr hge
      have htb := h (Nat.log2 x) hlog
      rw [Nat.testBit_log2 hx0] at htb
      cases htb

/-- Exact semantic bridge between `WordPeephole`'s 64-bit `bvDeltaSwap` and `Certs.F2Simd.deltaSwap`
for every width-safe disjoint shifted mask (`validDeltaSwapMask s k m = true`). -/
theorem bvDeltaSwap_toNat_eq_deltaSwap {s : ScalarTy} {k : Nat} {m vx : BitVec 64}
    (hv : LeanNative.Transform.WordPeephole.validDeltaSwapMask s k m = true) :
    (LeanNative.Proofs.Passes.WordPeepholeRules.bvDeltaSwap k (s.clamp m) (s.clamp vx)).toNat =
      deltaSwap k (s.clamp m).toNat (s.clamp vx).toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [← BitVec.getLsbD]
  by_cases hi : i < 64
  · rw [LeanNative.Proofs.Passes.WordPeepholeRules.getLsbD_bvDeltaSwap hv (s.clamp vx) hi]
    have hdisj : (s.clamp m).toNat &&& ((s.clamp m).toNat <<< k) = 0 := by
      have hv' := hv
      unfold LeanNative.Transform.WordPeephole.validDeltaSwapMask at hv'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv'
      have h0 := congrArg BitVec.toNat hv'.2
      rw [BitVec.toNat_and, BitVec.toNat_shiftLeft] at h0
      have hrt := hv'.1.2
      have hshLt : ((s.clamp m).toNat <<< k) < 2 ^ 64 := by
        apply lt_two_pow_of_testBit_false
        intro j hj
        rw [Nat.testBit_shiftLeft]
        by_cases hkj : k ≤ j
        · simp only [ge_iff_le, hkj, decide_true, Bool.true_and]
          cases hmj : (s.clamp m).toNat.testBit (j - k)
          · rfl
          · exfalso
            have hbit : (s.clamp m).getLsbD (j - k) = true := hmj
            rw [← hrt, BitVec.getLsbD_ushiftRight] at hbit
            have h64 : 64 ≤ k + (j - k) := by omega
            rw [BitVec.getLsbD_of_ge _ _ h64] at hbit
            cases hbit
        · simp [hkj]
      rwa [Nat.mod_eq_of_lt hshLt] at h0
    rw [testBit_deltaSwap hdisj (s.clamp vx).toNat i]
    have hmTest : ∀ u, (s.clamp m).getLsbD u = (s.clamp m).toNat.testBit u := fun _ => rfl
    have hxTest : ∀ u, (s.clamp vx).getLsbD u = (s.clamp vx).toNat.testBit u := fun _ => rfl
    simp only [hmTest, hxTest, Nat.add_comm i k]
  · have hge : 64 ≤ i := Nat.le_of_not_lt hi
    rw [BitVec.getLsbD_of_ge _ _ hge]
    symm
    apply Nat.testBit_lt_two_pow
    refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) hge)
    unfold deltaSwap
    have hx64 : (s.clamp vx).toNat < 2 ^ 64 := (s.clamp vx).isLt
    have ht64 : ((((s.clamp vx).toNat >>> k) ^^^ (s.clamp vx).toNat) &&& (s.clamp m).toNat) < 2 ^ 64 :=
      Nat.and_lt_two_pow _ (s.clamp m).isLt
    have hts64 : ((((s.clamp vx).toNat >>> k) ^^^ (s.clamp vx).toNat) &&& (s.clamp m).toNat) <<< k < 2 ^ 64 := by
      apply lt_two_pow_of_testBit_false
      intro j hj
      rw [Nat.testBit_shiftLeft]
      by_cases hkj : k ≤ j
      · simp only [ge_iff_le, hkj, decide_true, Bool.true_and, Nat.testBit_and]
        cases hmj : (s.clamp m).toNat.testBit (j - k)
        · simp
        · exfalso
          have hv' := hv
          unfold LeanNative.Transform.WordPeephole.validDeltaSwapMask at hv'
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv'
          have hbit : (s.clamp m).getLsbD (j - k) = true := hmj
          rw [← hv'.1.2, BitVec.getLsbD_ushiftRight] at hbit
          have hgeJ : 64 ≤ k + (j - k) := by omega
          rw [BitVec.getLsbD_of_ge _ _ hgeJ] at hbit
          cases hbit
      · simp [hkj]
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx64 ht64) hts64

/-! ### `Loop.Mach.VecBytes` <-> `Certs.F2Simd` Semantic Bridge (Consumer #3) -/

/-- `Certs.F2Simd.getLane` agrees identically with `Loop.Mach.laneAt` across all widths `W`,
lane bit-widths `k`, and lane indices `i`. -/
theorem mach_laneAt_eq_getLane {W : Nat} (k : Nat) (v : BitVec W) (i : Nat) :
    (LeanNative.Loop.Mach.laneAt k v i).toNat = getLane k v.toNat i := by
  rw [LeanNative.Loop.Mach.laneAt_toNat, getLane_eq_mod, Nat.shiftRight_eq_div_pow]

/-- Every `Loop.Mach.wide W n w` packed vector register `rep a` extracts lane `i < n` identically
through `Certs.F2Simd.getLane (W / n)`. -/
theorem mach_wide_rep_getLane {W n : Nat} {w : IntWidth}
    (h : LeanNative.Loop.Mach.wide W n w = true)
    (a : Vector (BitVec w.bits) n) {i : Nat} (hi : i < n) :
    getLane (W / n) (LeanNative.Loop.Mach.rep a : BitVec W).toNat i = (a[i]).toNat := by
  rw [← mach_laneAt_eq_getLane, LeanNative.Loop.Mach.wide_lane h a hi]

/-- Packed `W`-bit machine-register `Loop.Mach.machCsaSum` and `Loop.Mach.machCsaCarry` compute
exact `Certs.F2Simd.csaSum` and `Certs.F2Simd.csaCarry` across all `n` lanes via `getLane (W / n)`. -/
theorem mach_wide_csa_getLane {W n : Nat} {w : IntWidth}
    (h : LeanNative.Loop.Mach.wide W n w = true)
    (a b c : Vector (BitVec w.bits) n) {i : Nat} (hi : i < n) :
    getLane (W / n) (LeanNative.Loop.Mach.machCsaSum (LeanNative.Loop.Mach.rep a : BitVec W)
        (LeanNative.Loop.Mach.rep b) (LeanNative.Loop.Mach.rep c)).toNat i =
      (csaSum a[i] b[i] c[i]).toNat ∧
    getLane (W / n) (LeanNative.Loop.Mach.machCsaCarry (LeanNative.Loop.Mach.rep a : BitVec W)
        (LeanNative.Loop.Mach.rep b) (LeanNative.Loop.Mach.rep c)).toNat i =
      (csaCarry a[i] b[i] c[i]).toNat := by
  have hs := LeanNative.Loop.Mach.wide_shape h
  rw [LeanNative.Loop.Mach.rep_machCsaSum hs a b c, LeanNative.Loop.Mach.rep_machCsaCarry hs a b c,
    mach_wide_rep_getLane h _ hi, mach_wide_rep_getLane h _ hi]
  simp [csaSum, csaCarry]

/-! ## Section 4: Two-Sided `FALSE_GOAL` Regressions & Multi-Bitplane Witness -/

/-- `FALSE_GOAL` 1: Naive Mycroft `(x - 0x01..01) & ~x & 0x80..80` fails as an exact per-lane
zero-byte mask at `x = 0x0100#64` (byte 0 = `0x00`, byte 1 = `0x01` ≠ `0`), spuriously setting
byte 1's MSB (`bit 15`), whereas `swarZeroByteMask64 0x0100#64 = 0x8080808080800080#64` sets MSBs
of zero bytes `{0, 2, 3, 4, 5, 6, 7}` while keeping non-zero byte 1's MSB (`bit 15`) `false`! -/
theorem false_goal_mycroft_per_lane_borrow_refuted :
    extractByte64 0x0100#64 1 ≠ 0#8 ∧
      (naiveMycroftZeroByte64 0x0100#64).getLsbD 15 = true ∧
      (swarZeroByteMask64 0x0100#64).getLsbD 15 = false ∧
      swarZeroByteMask64 0x0100#64 = 0x8080808080800080#64 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- `FALSE_GOAL` 2: Passing an unduplicated 128-bit lookup table (`jsonLoTbl128`, upper 128 bits 0)
into AVX2 256-bit `pshufb256` zeroes out valid JSON structural bytes (`'{' = 0x7B`) in the upper
128-bit lane (`byte 16`, bit `128`), whereas `andNibbleClassify256` (`dupLut256`) classifies byte 16! -/
theorem false_goal_undup_vpshufb256_high_lane_refuted :
    let x := (0x7B : Nat) <<< 128
    getLane 8 (pshufb256 jsonLoTbl128 (x &&& repeatByte 32 0x0F) &&&
      pshufb256 jsonHiTbl128 (mapLanes 8 32 (fun b => (b >>> 4) &&& 0x0F) x)) 16 = 0 ∧
    getLane 8 (andNibbleClassify256 jsonLoTbl128 jsonHiTbl128 x) 16 ≠ 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- `FALSE_GOAL` 3: No single 1-bitplane AND-nibble rectangle `loSet(b & 0xF) ∧ hiSet(b >> 4)` can
represent `{0x12, 0x34}` without admitting the cross-term `0x14` (proving why multi-bitplane
Boolean rank `> 1` up to `8` in `synthNibbleTbl128` is strictly necessary). -/
theorem false_goal_single_bitplane_nibble_non_rect_refuted
    (loSet hiSet : Nat → Bool)
    (h12 : (loSet (0x12 &&& 0x0F) && hiSet ((0x12 >>> 4) &&& 0x0F)) = true)
    (h34 : (loSet (0x34 &&& 0x0F) && hiSet ((0x34 >>> 4) &&& 0x0F)) = true) :
    (loSet (0x14 &&& 0x0F) && hiSet ((0x14 >>> 4) &&& 0x0F)) = true := by
  have h1 : loSet 2 = true ∧ hiSet 1 = true := Bool.and_eq_true_iff.mp h12
  have h2 : loSet 4 = true ∧ hiSet 3 = true := Bool.and_eq_true_iff.mp h34
  show (loSet 4 && hiSet 1) = true
  rw [h2.1, h1.2]; rfl

def nonRect2LoPred (plane nib : Nat) : Bool :=
  match plane with
  | 0 => nib == 0x2
  | 1 => nib == 0x4
  | _ => false

def nonRect2HiPred (plane nib : Nat) : Bool :=
  match plane with
  | 0 => nib == 0x1
  | 1 => nib == 0x3
  | _ => false

/-- Positive 2-Bitplane `{0x12, 0x34}` Separation Witness (pairing with `FALSE_GOAL` 3):
a 2-bitplane `synthNibbleTbl128` table accepts `0x12` (plane 0) and `0x34` (plane 1), rejects both
cross-terms `0x14` and `0x32`, and passes the exhaustive 256-byte `f2NibblePredCert`. -/
theorem two_bitplane_nibble_non_rect_exact :
    let loTbl := synthNibbleTbl128 nonRect2LoPred
    let hiTbl := synthNibbleTbl128 nonRect2HiPred
    andNibbleByte loTbl hiTbl 0x12 ≠ 0 ∧
      andNibbleByte loTbl hiTbl 0x34 ≠ 0 ∧
      andNibbleByte loTbl hiTbl 0x14 = 0 ∧
      andNibbleByte loTbl hiTbl 0x32 = 0 ∧
      LeanNative.Dataflow.f2NibblePredCert loTbl hiTbl
        (fun b => (b &&& 0xFF) == 0x12 || (b &&& 0xFF) == 0x34) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `FALSE_GOAL` 4: Overlapping shifted masks (`shift = 1, mask = 3`, where `3 &&& (3 <<< 1) = 2 ≠ 0`)
break `deltaSwap` involution at `x = 1` (proving necessity of `mask &&& (mask <<< shift) = 0`). -/
theorem false_goal_overlapping_deltaSwap_not_involutive :
    (3 &&& (3 <<< 1)) ≠ 0 ∧ deltaSwap 1 3 (deltaSwap 1 3 1) ≠ 1 :=
  ⟨by decide, by decide⟩

/-- `FALSE_GOAL` 5: In `LNIR0` `evalPrimOp`, `.shl .i1` masks the shift amount by
`ScalarTy.i1.shiftMask64 = 0#64`, so `(1 ^^^ 1) + ((1 &&& 1) <<<_i1 1)` evaluates to `1#64` whereas
`1 +_i1 1` evaluates to `0#64` (proving `s ≠ .i1` in `WordPeephole.matchCsaTwoAdd?` is load-bearing). -/
theorem false_goal_lnir_i1_csa_shl_mask_refuted :
    LeanNative.Semantics.evalPrimOp (.shl .i1) [.word .i1 1#64, .word .i1 1#64] {} =
      some (.word .i1 1#64) ∧
    LeanNative.Semantics.evalPrimOp (.add .i1) [.word .i1 0#64, .word .i1 1#64] {} ≠
      LeanNative.Semantics.evalPrimOp (.add .i1) [.word .i1 1#64, .word .i1 1#64] {} :=
  ⟨by decide, by decide⟩

/-- `FALSE_GOAL` 6: At `.i64` with `k = 1` and `m = 1 <<< 63`, `m &&& (m <<< 1) = 0#64` holds via
64-bit wraparound, yet `bvDeltaSwap 1 m (bvDeltaSwap 1 m m) = 0#64 ≠ m` (proving `validDeltaSwapMask`'s
no-overflow roundtrip check `((s.clamp (mc <<< k)) >>> k) == mc` is strictly load-bearing). -/
theorem false_goal_width_overflow_deltaSwap_not_involutive :
    let m : BitVec 64 := 0x8000000000000000#64
    (m &&& (m <<< 1)) = 0#64 ∧
      LeanNative.Transform.WordPeephole.validDeltaSwapMask .i64 1 m = false ∧
      LeanNative.Proofs.Passes.WordPeepholeRules.bvDeltaSwap 1 m
        (LeanNative.Proofs.Passes.WordPeepholeRules.bvDeltaSwap 1 m m) ≠ m :=
  ⟨by decide, by decide, by decide⟩

end LeanNative.Proofs.Passes.Wave3SimdSwarRules
