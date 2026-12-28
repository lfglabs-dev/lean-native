import LeanNative.Proofs.Passes.WordPeepholeRules

/-!
# WordPeephole rule soundness, part 2

Bitwise, shift, unary and `select` rules of `rewriteOp`, plus the umbrella theorem
`rewriteOp_sound`: under sound facts and a normalized environment, every rewritten step
computes exactly the value the original primitive computed.
-/

namespace LeanNative.Proofs.Passes.WordPeepholeRules

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.WordClamp
open LeanNative.Proofs.Passes.ValNorm

theorem clamp_or_mask (s : ScalarTy) (x : BitVec 64) : s.clamp x ||| s.mask64 = s.mask64 := by
  simp only [ScalarTy.clamp]; ext i hi; simp

theorem clamp_mask (s : ScalarTy) : s.clamp s.mask64 = s.mask64 := BitVec.and_self

theorem mapM1 {env : VarEnv} {a : VarId} {vs : List Val} (h : [a].mapM env.lookup? = some vs) :
    ∃ va, env.lookup? a = some va ∧ vs = [va] := by
  obtain ⟨va, r, ha, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some h
  simp at hr; subst hr
  exact ⟨va, ha, rfl⟩

theorem band_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.band s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.band s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  split
  · rename_i hab; simp at hab; subst hab
    obtain rfl := sameVar ha hb
    exact step_copy ha (by rw [BitVec.and_self, nx])
  · rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
      dsimp only
    · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF hb hcb]
      split
      · rename_i hz; simp at hz
        exact step_lit (by rw [clamp_and, hz, BitVec.and_zero, clamp_zero])
      · split
        · rename_i _ hm; simp at hm
          exact step_copy ha (by rw [clamp_and, hm, nx]; exact congrArg _ nx.symm)
        · split
          · rename_i t src m hf
            split
            · rename_i ht
              obtain rfl := sty_beq ht
              obtain ⟨u, hu, hx⟩ := lookupFact_sound hF hf
              have hx' : x = s.clamp (u &&& m) := by simpa [ha] using hx
              exact ⟨_, hu, by simp [evalPrimOp, evalLit, hx', clamp_and, clamp_idem, BitVec.and_assoc]⟩
            · exact step_same hA (by simp [evalPrimOp])
          · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca]
      split
      · rename_i hz; simp at hz
        exact step_lit (by rw [clamp_and, hz, BitVec.zero_and, clamp_zero])
      · split
        · rename_i _ hm; simp at hm
          exact step_copy hb (by rw [clamp_and, hm, ny, BitVec.and_comm]; exact congrArg _ ny.symm)
        · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
      exact step_lit (by rw [← clamp_and]; rw [clamp_idem, clamp_idem])

theorem bor_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.bor s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.bor s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  split
  · rename_i hab; simp at hab; subst hab
    obtain rfl := sameVar ha hb
    exact step_copy ha (by rw [BitVec.or_self, nx])
  · rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
      dsimp only
    · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF hb hcb]
      split
      · rename_i hz; simp at hz
        exact step_copy ha (by rw [clamp_or, hz, BitVec.or_zero, nx])
      · split
        · rename_i _ hm; simp at hm
          exact step_lit (by rw [clamp_or, hm, clamp_or_mask, clamp_mask])
        · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca]
      split
      · rename_i hz; simp at hz
        exact step_copy hb (by rw [clamp_or, hz, BitVec.zero_or, ny])
      · split
        · rename_i _ hm; simp at hm
          exact step_lit (by rw [clamp_or, hm, BitVec.or_comm, clamp_or_mask, clamp_mask])
        · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
      exact step_lit (by rw [← clamp_or]; rw [clamp_idem, clamp_idem])

private theorem validDeltaSwapMask_spec {s : ScalarTy} {k : Nat} {m : BitVec 64}
    (hv : validDeltaSwapMask s k m = true) :
    let mc := s.clamp m
    1 ≤ k ∧ k < s.bits ∧ ((s.clamp (mc <<< k)) >>> k) = mc ∧ (mc &&& (mc <<< k)) = 0#64 := by
  unfold validDeltaSwapMask at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, hv.2⟩

theorem validDeltaSwapMask_clamp {s : ScalarTy} {k : Nat} {m : BitVec 64}
    (hv : validDeltaSwapMask s k m = true) :
    validDeltaSwapMask s k (s.clamp m) = true := by
  unfold validDeltaSwapMask at hv ⊢
  rwa [clamp_idem]

private theorem mc_bit_shift_ok {s : ScalarTy} {k : Nat} {m : BitVec 64}
    (hv : validDeltaSwapMask s k m = true) {i : Nat} (hmc : (s.clamp m).getLsbD i = true) :
    i + k < 64 ∧ s.mask64.getLsbD (i + k) = true ∧ (s.clamp m).getLsbD (i + k) = false := by
  obtain ⟨_, _, hrt, hdisj⟩ := validDeltaSwapMask_spec hv
  let mc := s.clamp m
  change mc.getLsbD i = true at hmc
  have h1 : ((s.clamp (mc <<< k)) >>> k).getLsbD i = true := by rwa [hrt]
  rw [BitVec.getLsbD_ushiftRight] at h1
  by_cases hik : k + i < 64
  · have hik' : i + k < 64 := by omega
    rw [ScalarTy.clamp, BitVec.getLsbD_and] at h1
    obtain ⟨_, hmask⟩ := Bool.and_eq_true_iff.mp h1
    rw [show k + i = i + k by omega] at hmask
    have hd : (mc &&& (mc <<< k)).getLsbD (i + k) = false := by rw [hdisj]; simp
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft] at hd
    have hnot : decide (i + k < k) = false := by simp
    simp only [hik', decide_true, hnot, Bool.not_false, Bool.and_self,
      Nat.add_sub_cancel, hmc, Bool.and_true] at hd
    exact ⟨hik', hmask, hd⟩
  · have hge : 64 ≤ k + i := by omega
    have h0 : (s.clamp (mc <<< k)).getLsbD (k + i) = false := BitVec.getLsbD_of_ge _ _ hge
    rw [h0] at h1; cases h1

private theorem mc_bit_prev_false {s : ScalarTy} {k : Nat} {m : BitVec 64}
    (hv : validDeltaSwapMask s k m = true) {i : Nat} (hi : i < 64) (hki : k ≤ i)
    (hmc : (s.clamp m).getLsbD i = true) :
    (s.clamp m).getLsbD (i - k) = false := by
  obtain ⟨_, _, _, hdisj⟩ := validDeltaSwapMask_spec hv
  let mc := s.clamp m
  have hd : (mc &&& (mc <<< k)).getLsbD i = false := by rw [hdisj]; simp
  rw [BitVec.getLsbD_and, hmc, Bool.true_and, BitVec.getLsbD_shiftLeft] at hd
  simpa [hi, show ¬(i < k) by omega] using hd

private theorem clamp_shl_submask {s : ScalarTy} {k : Nat} {m t : BitVec 64}
    (hv : validDeltaSwapMask s k m = true) (ht : ∀ j, t.getLsbD j = true → (s.clamp m).getLsbD j = true) :
    s.clamp (t <<< k) = t <<< k := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [ScalarTy.clamp, BitVec.getLsbD_and]
  cases htj : (t <<< k).getLsbD j
  · rfl
  · rw [Bool.true_and]
    rw [BitVec.getLsbD_shiftLeft] at htj
    simp only [hj, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at htj
    have hkj : k ≤ j := by simpa using htj.1
    have hmc := ht (j - k) htj.2
    have hmask := (mc_bit_shift_ok hv hmc).2.1
    rwa [Nat.sub_add_cancel hkj] at hmask

theorem clamp_bvDeltaSwap {s : ScalarTy} {k : Nat} {m vx : BitVec 64}
    (hv : validDeltaSwapMask s k m = true) :
    s.clamp (bvDeltaSwap k (s.clamp m) (s.clamp vx)) = bvDeltaSwap k (s.clamp m) (s.clamp vx) := by
  unfold bvDeltaSwap
  dsimp only
  let mc := s.clamp m
  let t := (((s.clamp vx >>> k) ^^^ s.clamp vx) &&& mc)
  have ht_clamp : s.clamp t = t := by
    apply BitVec.eq_of_getLsbD_eq; intro j _
    simp only [t, mc, ScalarTy.clamp, BitVec.getLsbD_and]
    cases s.mask64.getLsbD j <;> simp
  have hts_clamp : s.clamp (t <<< k) = t <<< k := by
    refine clamp_shl_submask hv fun j hj => ?_
    dsimp only [t] at hj
    rw [BitVec.getLsbD_and] at hj
    exact (Bool.and_eq_true_iff.mp hj).2
  apply BitVec.eq_of_getLsbD_eq; intro j _
  change (((s.clamp vx ^^^ t ^^^ (t <<< k)) &&& s.mask64).getLsbD j) =
    (s.clamp vx ^^^ t ^^^ (t <<< k)).getLsbD j
  rw [BitVec.getLsbD_and]
  by_cases hm : s.mask64.getLsbD j = true
  · simp [hm]
  · simp only [Bool.not_eq_true] at hm
    have hvx0 : (s.clamp vx).getLsbD j = false := by
      rw [ScalarTy.clamp, BitVec.getLsbD_and, hm, Bool.and_false]
    have ht0 : t.getLsbD j = false := by
      rw [← ht_clamp, ScalarTy.clamp, BitVec.getLsbD_and, hm, Bool.and_false]
    have hts0 : (t <<< k).getLsbD j = false := by
      rw [← hts_clamp, ScalarTy.clamp, BitVec.getLsbD_and, hm, Bool.and_false]
    simp [BitVec.getLsbD_xor, hm, hvx0, ht0, hts0]

theorem getLsbD_bvDeltaSwap {s : ScalarTy} {k : Nat} {m : BitVec 64}
    (hv : validDeltaSwapMask s k m = true) (vx : BitVec 64) {i : Nat} (hi : i < 64) :
    (bvDeltaSwap k (s.clamp m) vx).getLsbD i =
      if (s.clamp m).getLsbD i then vx.getLsbD (i + k)
      else if decide (k ≤ i) && (s.clamp m).getLsbD (i - k) then vx.getLsbD (i - k)
      else vx.getLsbD i := by
  let mc := s.clamp m
  unfold bvDeltaSwap
  dsimp only
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases hmi : mc.getLsbD i = true
  · have hprev : (!decide (i < k) && (((vx.getLsbD (k + (i - k)) ^^ vx.getLsbD (i - k)) && mc.getLsbD (i - k)))) = false := by
      by_cases hki : k ≤ i
      · have hp0 : mc.getLsbD (i - k) = false := mc_bit_prev_false hv hi hki hmi
        simp [hp0]
      · have hik : i < k := by omega
        simp [hik]
    rw [hprev, hmi, Bool.xor_false, Bool.and_true, show k + i = i + k by omega]
    cases vx.getLsbD i <;> cases vx.getLsbD (i + k) <;> rfl
  · simp only [Bool.not_eq_true] at hmi
    rw [hmi, Bool.and_false, Bool.xor_false]
    by_cases hki : k ≤ i
    · have hnotlt : decide (i < k) = false := by simp; omega
      rw [hnotlt, Bool.not_false, Bool.true_and, show decide (k ≤ i) = true by simp [hki],
        Bool.true_and, show k + (i - k) = i by omega]
      cases mc.getLsbD (i - k) <;> cases vx.getLsbD i <;> cases vx.getLsbD (i - k) <;> rfl
    · have hlt : decide (i < k) = true := by simp; omega
      rw [hlt, Bool.not_true, Bool.false_and, Bool.xor_false,
        show decide (k ≤ i) = false by simp [hki], Bool.false_and]
      rfl

theorem bvDeltaSwap_involutive {s : ScalarTy} {k : Nat} {m : BitVec 64}
    (hv : validDeltaSwapMask s k m = true) (vx : BitVec 64) :
    bvDeltaSwap k (s.clamp m) (bvDeltaSwap k (s.clamp m) vx) = vx := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bvDeltaSwap hv _ hi]
  cases hmi : (s.clamp m).getLsbD i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hprev : (decide (k ≤ i) && (s.clamp m).getLsbD (i - k))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [getLsbD_bvDeltaSwap hv vx hi, hmi, hprev]; simp
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hprev
      have hsubLt : i - k < 64 := by omega
      rw [getLsbD_bvDeltaSwap hv vx hsubLt, hprev.2, Nat.sub_add_cancel hprev.1]; simp
  · simp only [↓reduceIte]
    obtain ⟨hik, _, hnext0⟩ := mc_bit_shift_ok hv hmi
    rw [getLsbD_bvDeltaSwap hv vx hik, hnext0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (decide (k ≤ i + k) && (s.clamp m).getLsbD (i + k - k)) = true := by
      simp [Nat.add_sub_cancel, hmi]
    rw [hcond, Nat.add_sub_cancel]; simp

private theorem clamp_lshr_clamp (s : ScalarTy) (k : Nat) (vx : BitVec 64) :
    s.clamp (s.clamp vx >>> k) = s.clamp vx >>> k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ScalarTy.clamp, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  cases h : (s.clamp vx).getLsbD (k + i)
  · rfl
  · rw [Bool.true_and]
    rw [ScalarTy.clamp, BitVec.getLsbD_and] at h
    have hm : s.mask64.getLsbD (k + i) = true := (Bool.and_eq_true_iff.mp h).2
    rw [show s.mask64 = BitVec.ofNat 64 (2 ^ s.bits - 1) by
      apply BitVec.eq_of_toNat_eq; rw [mask64_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (n := 2) (by decide) s.bits_le_64; omega)]] at hm ⊢
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one] at hm ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    simp [hi, show i < s.bits by omega]

theorem matchDeltaSwapStep_sound {wenv : WordEnv} {env : VarEnv} {s : ScalarTy}
    {a b x : VarId} {k : Nat} {mc va vb : BitVec 64}
    (hF : FactsSound wenv env)
    (ha : env.lookup? a = some (.word s va))
    (hb : env.lookup? b = some (.word s vb))
    (hm : matchDeltaSwapStep? wenv s a b = some (x, k, mc)) :
    validDeltaSwapMask s k mc = true ∧ s.clamp mc = mc ∧
      ∃ vx, env.lookup? x = some (.word s vx) ∧
        s.clamp (va ^^^ vb) = bvDeltaSwap k mc (s.clamp vx) := by
  unfold matchDeltaSwapStep? at hm
  split at hm
  · rename_i s1 x0 t s2 t' k0 hfa hfb
    split at hm
    · rename_i hc1
      simp only [Bool.and_eq_true] at hc1
      cases sty_beq hc1.1.1; cases sty_beq hc1.1.2
      have htt : t = t' := eq_of_beq hc1.2; subst htt
      split at hm
      · rename_i s3 d m hft
        split at hm
        · rename_i hc2
          simp only [Bool.and_eq_true] at hc2
          cases sty_beq hc2.1
          have hvMask : validDeltaSwapMask s k0 m = true := hc2.2
          split at hm
          · rename_i s4 r x' hfd
            split at hm
            · rename_i hs4; cases sty_beq hs4
              have finish : ∀ (rVar : VarId),
                  (∃ vd, env.lookup? rVar = some (.word s (s.clamp ((s.clamp vd >>> k0)))) ∧
                    env.lookup? x0 = some (.word s vd) ∧
                    env.lookup? d = some (.word s (s.clamp (s.clamp (s.clamp vd >>> k0) ^^^ vd)))) →
                  s.clamp m = mc → x0 = x → k0 = k →
                  validDeltaSwapMask s k mc = true ∧ s.clamp mc = mc ∧
                    ∃ vx, env.lookup? x = some (.word s vx) ∧
                      s.clamp (va ^^^ vb) = bvDeltaSwap k mc (s.clamp vx) := by
                intro rVar ⟨vx, hr, hx0, hdEq⟩ hmcEq hxEq hkEq
                rw [← hmcEq, ← hxEq, ← hkEq]
                obtain ⟨vx1, vt1, hx1, ht1, haEq⟩ := lookupFact_sound hF hfa
                obtain ⟨vt2, ht2, hbEq⟩ := lookupFact_sound hF hfb
                obtain ⟨vd0, hd0, htEq⟩ := lookupFact_sound hF hft
                rw [ha] at haEq; cases haEq
                rw [hb] at hbEq; cases hbEq
                rw [hx0] at hx1; cases hx1
                rw [htEq] at ht1; cases ht1
                rw [htEq] at ht2; cases ht2
                rw [hdEq] at hd0; cases hd0
                refine ⟨validDeltaSwapMask_clamp hvMask, clamp_idem s m, vx, hx0, ?_⟩
                rw [clamp_lshr_clamp] at *
                let mc0 := s.clamp m
                let t0 := (((s.clamp vx >>> k0) ^^^ s.clamp vx) &&& mc0)
                have ht0Clamp : s.clamp t0 = t0 := by
                  apply BitVec.eq_of_getLsbD_eq; intro j _
                  simp only [t0, mc0, ScalarTy.clamp, BitVec.getLsbD_and]
                  cases s.mask64.getLsbD j <;> simp
                have htSimpl : s.clamp (s.clamp ((s.clamp vx >>> k0) ^^^ vx) &&& m) = t0 := by
                  apply BitVec.eq_of_getLsbD_eq; intro j _
                  simp only [t0, mc0, ScalarTy.clamp, BitVec.getLsbD_and, BitVec.getLsbD_xor,
                    BitVec.getLsbD_ushiftRight]
                  cases s.mask64.getLsbD j <;> simp
                have htsClamp : s.clamp (t0 <<< k0) = t0 <<< k0 := by
                  refine clamp_shl_submask hvMask fun j hj => ?_
                  dsimp only [t0] at hj; rw [BitVec.getLsbD_and] at hj
                  exact (Bool.and_eq_true_iff.mp hj).2
                rw [htSimpl]
                have hGoal : s.clamp (s.clamp (vx ^^^ t0) ^^^ s.clamp (s.clamp t0 <<< k0)) =
                    s.clamp (bvDeltaSwap k0 (s.clamp m) (s.clamp vx)) := by
                  rw [ht0Clamp, htsClamp]
                  apply BitVec.eq_of_getLsbD_eq; intro j _
                  simp only [bvDeltaSwap, t0, mc0, ScalarTy.clamp, BitVec.getLsbD_and,
                    BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
                  cases s.mask64.getLsbD j <;> simp
                rw [hGoal]
                exact clamp_bvDeltaSwap hvMask
              split at hm
              · rename_i hxx'
                have hxx : x' = x0 := eq_of_beq hxx'
                split at hm
                · rename_i s5 x00 k00 hfr
                  split at hm
                  · rename_i hc5
                    simp only [Option.some.injEq, Prod.mk.injEq] at hm
                    rcases hm with ⟨hxEq, hkEq, hmcEq⟩
                    simp only [Bool.and_eq_true] at hc5
                    cases sty_beq hc5.1.1
                    have hx00 : x00 = x0 := eq_of_beq hc5.1.2
                    have hk00 : k00 = k0 := eq_of_beq hc5.2
                    obtain ⟨vr, vx', hr0, hx'0, hd0⟩ := lookupFact_sound hF hfd
                    obtain ⟨vx0, hx0, hrEq⟩ := lookupFact_sound hF hfr
                    rw [hx00] at hx0
                    rw [hk00] at hrEq
                    rw [hxx] at hx'0
                    rw [hr0] at hrEq; cases hrEq
                    rw [hx0] at hx'0; cases hx'0
                    exact finish r ⟨_, hr0, hx0, hd0⟩ hmcEq hxEq hkEq
                  · cases hm
                · cases hm
              · split at hm
                · rename_i _ hrx
                  have hrEq0 : r = x0 := eq_of_beq hrx
                  split at hm
                  · rename_i s5 x00 k00 hfx'
                    split at hm
                    · rename_i hc5
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm
                      rcases hm with ⟨hxEq, hkEq, hmcEq⟩
                      simp only [Bool.and_eq_true] at hc5
                      cases sty_beq hc5.1.1
                      have hx00 : x00 = x0 := eq_of_beq hc5.1.2
                      have hk00 : k00 = k0 := eq_of_beq hc5.2
                      obtain ⟨vr, vx', hr0, hx'0, hd0⟩ := lookupFact_sound hF hfd
                      obtain ⟨vx0, hx0, hx'Eq⟩ := lookupFact_sound hF hfx'
                      rw [hx00] at hx0
                      rw [hk00] at hx'Eq
                      rw [hrEq0] at hr0
                      rw [hx'0] at hx'Eq; cases hx'Eq
                      rw [hx0] at hr0; cases hr0
                      rw [BitVec.xor_comm _ _] at hd0
                      exact finish x' ⟨_, hx'0, hx0, hd0⟩ hmcEq hxEq hkEq
                    · cases hm
                  · cases hm
                · cases hm
            · cases hm
          · cases hm
        · cases hm
      · cases hm
    · cases hm
  · cases hm

theorem matchDeltaSwapCancel_sound {wenv : WordEnv} {env : VarEnv} {s : ScalarTy}
    {a b x : VarId} {va vb : BitVec 64}
    (hF : FactsSound wenv env) (hN : EnvNorm env)
    (ha : env.lookup? a = some (.word s va))
    (hb : env.lookup? b = some (.word s vb))
    (hm : matchDeltaSwapCancel? wenv s a b = some x) :
    ∃ vx, env.lookup? x = some (.word s vx) ∧ s.clamp (va ^^^ vb) = vx := by
  unfold matchDeltaSwapCancel? at hm
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
  obtain ⟨⟨y, k, mc⟩, hstep, f, hfy, hrest⟩ := hm
  obtain ⟨hv, hmc, vy, hy, heq1⟩ := matchDeltaSwapStep_sound hF ha hb hstep
  have hfs := lookupFact_sound hF hfy
  cases f with
  | deltaSwap sy x0 ky my =>
    dsimp only at hrest
    split at hrest
    · rename_i hcond
      cases hrest
      simp only [Bool.and_eq_true] at hcond
      cases sty_beq hcond.1.1
      have hk : k = ky := eq_of_beq hcond.1.2; subst hk
      have hmy : mc = s.clamp my := eq_of_beq hcond.2
      obtain ⟨_, hmyClamp, vx, hx, hyEq⟩ := hfs
      rw [hy] at hyEq; cases hyEq
      have hmcMy : mc = my := hmy.trans hmyClamp
      subst hmcMy
      have hvxNorm : s.clamp vx = vx := lookup_norm hN hx
      have hvyNorm : s.clamp (bvDeltaSwap k mc (s.clamp vx)) = bvDeltaSwap k mc (s.clamp vx) := by
        rw [← hmc]; exact clamp_bvDeltaSwap hv
      refine ⟨vx, hx, ?_⟩
      rw [heq1, hvyNorm, ← hmc, bvDeltaSwap_involutive hv (s.clamp vx), hvxNorm]
    · cases hrest
  | _ => cases hrest

theorem bxor_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.bxor s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.bxor s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  split
  · rename_i hab; simp at hab; subst hab
    obtain rfl := sameVar ha hb
    exact step_lit (by rw [BitVec.xor_self])
  · rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
      dsimp only
    · rcases hdc : matchDeltaSwapCancel? wenv s a b with _ | xds
      · rcases hf : lookupFact? wenv a with _ | f
        · exact step_same hA (by simp [evalPrimOp])
        · have hfs := lookupFact_sound hF hf
          cases f with
          | xorPair s' x0 y0 =>
            obtain ⟨vx, vy, hx0, hy0, ha'⟩ := hfs
            dsimp only
            split
            · rename_i hc; simp only [Bool.and_eq_true] at hc
              obtain ⟨hs, hy⟩ := hc
              cases sty_beq hs; simp at hy; subst hy
              obtain rfl := sameVar hb hy0
              obtain rfl := sameVar ha' ha
              exact step_copy hx0 (by rw [clamp_xor_cancel_right, lookup_norm hN hx0])
            · split
              · rename_i _ hc; simp only [Bool.and_eq_true] at hc
                obtain ⟨hs, hx⟩ := hc
                cases sty_beq hs; simp at hx; subst hx
                obtain rfl := sameVar hb hx0
                obtain rfl := sameVar ha' ha
                exact step_copy hy0 (by rw [clamp_xor_cancel_left, lookup_norm hN hy0])
              · exact step_same hA (by simp [evalPrimOp])
          | _ => exact step_same hA (by simp [evalPrimOp])
      · obtain ⟨vx, hxds, heq⟩ := matchDeltaSwapCancel_sound hF hN ha hb hdc
        exact step_copy hxds (congrArg (Val.word s) heq.symm)
    · rw [lookupConst_sound hF hb hcb]
      split
      · rename_i hz; simp at hz
        exact step_copy ha (by rw [← clamp_xor, hz, BitVec.xor_zero, clamp_idem, nx])
      · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca]
      split
      · rename_i hz; simp at hz
        exact step_copy hb (by rw [← clamp_xor, hz, BitVec.zero_xor, clamp_idem, ny])
      · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
      exact step_lit (by rw [clamp_idem, clamp_xor])

theorem shl_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.shl s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.shl s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i hz; simp only [beq_iff_eq] at hz; rw [shiftMask_and_mask] at hz
      have hz' : (y.toNat &&& s.shiftMask64.toNat) = 0 := by rw [← BitVec.toNat_and, hz]; rfl
      exact step_copy ha (by simp [hz', nx])
    · exact step_same hA (by simp [evalPrimOp])
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    exact step_lit (by rw [clamp_idem, shiftMask_and_mask, ← BitVec.toNat_and]; rfl)

theorem lshr_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.lshr s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.lshr s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i hz; simp only [beq_iff_eq] at hz; rw [shiftMask_and_mask] at hz
      have hz' : (y.toNat &&& s.shiftMask64.toNat) = 0 := by rw [← BitVec.toNat_and, hz]; rfl
      exact step_copy ha (by simp [hz', nx])
    · exact step_same hA (by simp [evalPrimOp])
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    exact step_lit (by rw [clamp_idem, shiftMask_and_mask, ← BitVec.toNat_and]; rfl)

theorem not_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a].mapM env.lookup? = some vs) (hOp : evalPrimOp (.not s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.not s) [a]) v := by
  obtain ⟨va, ha, rfl⟩ := mapM1 hA
  obtain ⟨x, rfl⟩ := inv_word1 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> dsimp only
  · rcases hf : lookupFact? wenv a with _ | f
    · exact step_same hA (by simp [evalPrimOp])
    · have hfs := lookupFact_sound hF hf
      cases f with
      | bitNot s' x0 =>
        obtain ⟨v0, h0, ha'⟩ := hfs
        dsimp only
        split
        · rename_i hs; cases sty_beq hs
          obtain rfl := sameVar ha' ha
          exact step_copy h0 (by rw [clamp_not_not, lookup_norm hN h0])
        · exact step_same hA (by simp [evalPrimOp])
      | _ => exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca]
    exact step_lit (by rw [clamp_idem, clamp_not])

theorem neg_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a].mapM env.lookup? = some vs) (hOp : evalPrimOp (.neg s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.neg s) [a]) v := by
  obtain ⟨va, ha, rfl⟩ := mapM1 hA
  obtain ⟨x, rfl⟩ := inv_word1 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> dsimp only
  · rcases hf : lookupFact? wenv a with _ | f
    · exact step_same hA (by simp [evalPrimOp])
    · have hfs := lookupFact_sound hF hf
      cases f with
      | arithNeg s' x0 =>
        obtain ⟨v0, h0, ha'⟩ := hfs
        dsimp only
        split
        · rename_i hs; cases sty_beq hs
          obtain rfl := sameVar ha' ha
          exact step_copy h0 (by rw [clamp_neg_neg, lookup_norm hN h0])
        · exact step_same hA (by simp [evalPrimOp])
      | _ => exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca]
    exact step_lit (by rw [clamp_idem, clamp_neg])

theorem select_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {c t e : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [c, t, e].mapM env.lookup? = some vs) (hOp : evalPrimOp (.select s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.select s) [c, t, e]) v := by
  obtain ⟨vc, r, hc, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some hA
  obtain ⟨vt, ve, ht, he, rfl⟩ := mapM2 hr
  cases vc <;> cases vt <;> cases ve <;> simp [evalPrimOp] at hOp
  rename_i sc cc s1 tv s2 ev
  obtain ⟨⟨hs1, hs2⟩, rfl⟩ := hOp
  cases sty_beq hs1; cases sty_beq hs2
  have nt : s.clamp tv = tv := lookup_norm hN ht
  have ne : s.clamp ev = ev := lookup_norm hN he
  simp only [rewriteOp]
  split
  · rename_i hte; simp at hte; subst hte
    obtain rfl := sameVar ht he
    exact step_copy ht (by simp [nt])
  · rcases hk : lookupAnyConst? wenv c with _ | ⟨s', cb⟩ <;> dsimp only
    · exact step_same hA (by simp [evalPrimOp])
    · obtain ⟨bv, hc', rfl⟩ := lookupAnyConst_sound hF hk
      rw [hc] at hc'; cases hc'
      split
      · rename_i hz; exact step_copy ht (by simp_all)
      · rename_i hz; exact step_copy he (by simp_all)

/-- Umbrella: every `rewriteOp` result computes the original primitive's value, provided the
    pass facts are sound and the environment holds only clamped words. -/
theorem rewriteOp_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {op : PrimOp}
    {args : List VarId} {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : args.mapM env.lookup? = some vs) (hOp : evalPrimOp op vs h = some v) :
    StepSound env h (rewriteOp wenv op args) v := by
  cases op <;> first
    | exact step_same hA hOp
    | skip
  all_goals
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    first
    | with_reducible exact add_sound hF hN hA hOp
    | with_reducible exact sub_sound hF hN hA hOp
    | with_reducible exact mul_sound hF hN hA hOp
    | with_reducible exact udiv_sound hF hN hA hOp
    | with_reducible exact urem_sound hF hN hA hOp
    | with_reducible exact band_sound hF hN hA hOp
    | with_reducible exact bor_sound hF hN hA hOp
    | with_reducible exact bxor_sound hF hN hA hOp
    | with_reducible exact shl_sound hF hN hA hOp
    | with_reducible exact lshr_sound hF hN hA hOp
    | with_reducible exact not_sound hF hN hA hOp
    | with_reducible exact neg_sound hF hN hA hOp
    | with_reducible exact select_sound hF hN hA hOp
    | exact step_same hA hOp

end LeanNative.Proofs.Passes.WordPeepholeRules
