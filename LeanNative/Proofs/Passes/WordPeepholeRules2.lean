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

private theorem clamp_and_of_clamped {s : ScalarTy} {z c : BitVec 64} (hc : s.clamp c = c) :
    s.clamp (z &&& c) = z &&& c := by
  simp only [ScalarTy.clamp] at hc ⊢
  rw [BitVec.and_assoc, hc]

private theorem clamp_lhs_and_of_clamped {s : ScalarTy} {z c : BitVec 64} (hc : s.clamp c = c) :
    s.clamp z &&& c = z &&& c := by
  simp only [ScalarTy.clamp] at hc ⊢
  rw [BitVec.and_assoc, BitVec.and_comm s.mask64 c, hc]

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
  have hta := lookupTnum_sound_norm hF hN ha
  have htb := lookupTnum_sound_norm hF hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  split
  · rename_i hab; simp at hab; subst hab
    obtain rfl := sameVar ha hb
    exact step_copy ha (by rw [BitVec.and_self, nx])
  · split
    · rename_i ca cb hca hcb
      rw [← Tnum64Proofs.isConst_sound hta hca, ← Tnum64Proofs.isConst_sound htb hcb]
      exact step_lit (by rw [clamp_idem])
    · split
      · rename_i hd
        exact step_lit (by rw [Tnum64Proofs.and_eq_zero_of_disjoint hta htb hd])
      · split
        · rename_i _ hcov
          exact step_copy ha (by rw [Tnum64Proofs.and_eq_left_of_covers hta htb hcov, nx])
        · split
          · rename_i _ _ hcov
            exact step_copy hb (by rw [BitVec.and_comm x y, Tnum64Proofs.and_eq_left_of_covers htb hta hcov, ny])
          · split
            · rename_i _ _ cb t src m hcb hf
              split
              · rename_i ht; obtain rfl := sty_beq ht
                obtain ⟨u, hu, hx⟩ := lookupFact_sound hF hf
                have hx' : x = s.clamp (u &&& m) := by simpa [ha] using hx
                have hy' : y = cb := Tnum64Proofs.isConst_sound htb hcb
                exact ⟨_, hu, by simp [evalPrimOp, evalLit, hx', hy', clamp_and, clamp_idem, BitVec.and_assoc]⟩
              · exact step_same hA (by simp [evalPrimOp])
            · rename_i _ _ cb t xl xr hcb hf
              have hy' : y = cb := Tnum64Proofs.isConst_sound htb hcb
              have ncb : s.clamp cb = cb := hy' ▸ ny
              split
              · rename_i hu; simp only [Bool.and_eq_true] at hu
                obtain rfl := sty_beq hu.1
                obtain ⟨vl, vr, hl, hr, hx⟩ := lookupFact_sound hF hf
                have hx' : x = s.clamp (vl ^^^ vr) := by simpa [ha] using hx
                have htr := lookupTnum_sound_norm hF hN hr
                have heq : s.clamp (x &&& y) = s.clamp (vl &&& y) := by
                  rw [hx', hy', clamp_and_of_clamped ncb, clamp_lhs_and_of_clamped ncb,
                    clamp_and_of_clamped ncb]
                  exact Tnum64Proofs.demanded_xor_drop_right htr hu.2
                exact ⟨[.word s vl, .word s y], by simp [List.mapM_cons, hl, hb],
                  by simp [evalPrimOp, heq]⟩
              · split
                · rename_i _ hu; simp only [Bool.and_eq_true] at hu
                  obtain rfl := sty_beq hu.1
                  obtain ⟨vl, vr, hl, hr, hx⟩ := lookupFact_sound hF hf
                  have hx' : x = s.clamp (vl ^^^ vr) := by simpa [ha] using hx
                  have htl := lookupTnum_sound_norm hF hN hl
                  have heq : s.clamp (x &&& y) = s.clamp (vr &&& y) := by
                    rw [hx', hy', BitVec.xor_comm vl vr, clamp_and_of_clamped ncb,
                      clamp_lhs_and_of_clamped ncb, clamp_and_of_clamped ncb]
                    exact Tnum64Proofs.demanded_xor_drop_right htl hu.2
                  exact ⟨[.word s vr, .word s y], by simp [List.mapM_cons, hr, hb],
                    by simp [evalPrimOp, heq]⟩
                · exact step_same hA (by simp [evalPrimOp])
            · rename_i _ _ cb t xl xr _ hcb hf
              have hy' : y = cb := Tnum64Proofs.isConst_sound htb hcb
              have ncb : s.clamp cb = cb := hy' ▸ ny
              split
              · rename_i hu; simp only [Bool.and_eq_true] at hu
                obtain rfl := sty_beq hu.1
                obtain ⟨vl, vr, hl, hr, hx, _⟩ := lookupFact_sound hF hf
                have hx' : x = s.clamp (vl ||| vr) := by simpa [ha] using hx
                have htr := lookupTnum_sound_norm hF hN hr
                have heq : s.clamp (x &&& y) = s.clamp (vl &&& y) := by
                  rw [hx', hy', clamp_and_of_clamped ncb, clamp_lhs_and_of_clamped ncb,
                    clamp_and_of_clamped ncb]
                  exact Tnum64Proofs.demanded_or_drop_right htr hu.2
                exact ⟨[.word s vl, .word s y], by simp [List.mapM_cons, hl, hb],
                  by simp [evalPrimOp, heq]⟩
              · split
                · rename_i _ hu; simp only [Bool.and_eq_true] at hu
                  obtain rfl := sty_beq hu.1
                  obtain ⟨vl, vr, hl, hr, hx, _⟩ := lookupFact_sound hF hf
                  have hx' : x = s.clamp (vl ||| vr) := by simpa [ha] using hx
                  have htl := lookupTnum_sound_norm hF hN hl
                  have heq : s.clamp (x &&& y) = s.clamp (vr &&& y) := by
                    rw [hx', hy', BitVec.or_comm vl vr, clamp_and_of_clamped ncb,
                      clamp_lhs_and_of_clamped ncb, clamp_and_of_clamped ncb]
                    exact Tnum64Proofs.demanded_or_drop_right htl hu.2
                  exact ⟨[.word s vr, .word s y], by simp [List.mapM_cons, hr, hb],
                    by simp [evalPrimOp, heq]⟩
                · exact step_same hA (by simp [evalPrimOp])
            · exact step_same hA (by simp [evalPrimOp])

theorem bor_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.bor s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.bor s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  have hta := lookupTnum_sound_norm hF hN ha
  have htb := lookupTnum_sound_norm hF hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  split
  · rename_i hab; simp at hab; subst hab
    obtain rfl := sameVar ha hb
    exact step_copy ha (by rw [BitVec.or_self, nx])
  · split
    · rename_i ca cb hca hcb
      rw [← Tnum64Proofs.isConst_sound hta hca, ← Tnum64Proofs.isConst_sound htb hcb]
      exact step_lit (by rw [clamp_idem])
    · split
      · rename_i hsat
        exact step_lit (by rw [Tnum64Proofs.or_eq_wmask_of_saturates hta htb nx ny hsat])
      · split
        · rename_i _ hsub
          exact step_copy ha (by rw [Tnum64Proofs.or_eq_left_of_subsumed hta htb hsub, nx])
        · split
          · rename_i _ _ hsub
            exact step_copy hb (by rw [BitVec.or_comm x y, Tnum64Proofs.or_eq_left_of_subsumed htb hta hsub, ny])
          · exact step_same hA (by simp [evalPrimOp])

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
        | constWord => exact step_same hA (by simp [evalPrimOp])
        | bitNot => exact step_same hA (by simp [evalPrimOp])
        | orPair | andPair | arithNeg | addConst | andMask | uremOddConst | tnum =>
          exact step_same hA (by simp [evalPrimOp])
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
  have htb := lookupTnum_sound_norm hF hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;>
    rcases hcb : (lookupTnum wenv b s).isConst? with _ | cb <;> dsimp only
  all_goals try (
    split
    · rename_i hu
      have hd : (lookupTnum wenv b s).andDisjoint (.ofConst s.shiftMask64) = true := by
        unfold LeanNative.Analysis.Tnum64.andDisjoint LeanNative.Analysis.Tnum64.ofConst
        simpa [LeanNative.Analysis.Tnum64.unobservedUnderMask] using hu
      have hz := Tnum64Proofs.and_eq_zero_of_disjoint htb (Tnum64Proofs.ofConst_mem _) hd
      have hz' : (y.toNat &&& s.shiftMask64.toNat) = 0 := by rw [← BitVec.toNat_and, hz]; rfl
      exact step_copy ha (by simp [hz', nx])
    · exact step_same hA (by simp [evalPrimOp]))
  · rw [lookupConst_sound hF ha hca, ← Tnum64Proofs.isConst_sound htb hcb]
    exact step_lit (by rw [clamp_idem, ← BitVec.toNat_and]; rfl)

theorem lshr_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.lshr s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.lshr s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have htb := lookupTnum_sound_norm hF hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;>
    rcases hcb : (lookupTnum wenv b s).isConst? with _ | cb <;> dsimp only
  all_goals try (
    split
    · rename_i hu
      have hd : (lookupTnum wenv b s).andDisjoint (.ofConst s.shiftMask64) = true := by
        unfold LeanNative.Analysis.Tnum64.andDisjoint LeanNative.Analysis.Tnum64.ofConst
        simpa [LeanNative.Analysis.Tnum64.unobservedUnderMask] using hu
      have hz := Tnum64Proofs.and_eq_zero_of_disjoint htb (Tnum64Proofs.ofConst_mem _) hd
      have hz' : (y.toNat &&& s.shiftMask64.toNat) = 0 := by rw [← BitVec.toNat_and, hz]; rfl
      exact step_copy ha (by simp [hz', nx])
    · exact step_same hA (by simp [evalPrimOp]))
  · rw [lookupConst_sound hF ha hca, ← Tnum64Proofs.isConst_sound htb hcb]
    exact step_lit (by rw [clamp_idem, ← BitVec.toNat_and]; rfl)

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
  · rcases hk : lookupAnyTnum? wenv c with _ | ⟨s', tc⟩ <;> dsimp only
    · exact step_same hA (by simp [evalPrimOp])
    · obtain ⟨bv, hc', hmem⟩ := lookupAnyTnum_sound hF hk
      rw [hc] at hc'; cases hc'
      split
      · rename_i hmin
        have hpos : 0 < (sc.clamp cc).toNat :=
          Nat.lt_of_lt_of_le hmin (Tnum64Proofs.minVal_le_toNat hmem)
        have hne : sc.clamp cc ≠ 0#64 := fun h0 => by
          rw [h0] at hpos; simp at hpos
        exact step_copy ht (by simp [hne, nt])
      · split
        · rename_i _ hmax
          simp only [beq_iff_eq] at hmax
          have hle0 : (sc.clamp cc).toNat ≤ 0 := by
            rw [← hmax]; exact Tnum64Proofs.toNat_le_maxVal hmem
          have hz0 : sc.clamp cc = 0#64 :=
            BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hle0)
          exact step_copy he (by simp [hz0, ne])
        · exact step_same hA (by simp [evalPrimOp])

private theorem inv_wordCmp2 {op : PrimOp} {s : ScalarTy} {va vb v : Val} {h : Heap}
    (hop : op = .eq s ∨ op = .ne s) (hOp : evalPrimOp op [va, vb] h = some v) :
    ∃ x y, va = .word s x ∧ vb = .word s y := by
  rcases hop with rfl | rfl <;>
  cases va <;> cases vb <;> simp [evalPrimOp] at hOp <;>
  exact ⟨_, _, by rw [sty_beq hOp.1.1], by rw [sty_beq hOp.1.2]⟩

private theorem oddInv64_clamped (s : ScalarTy) (d : BitVec 64) :
    s.clamp (LeanNative.Analysis.ModularDiv.oddInv64 s d) =
      LeanNative.Analysis.ModularDiv.oddInv64 s d := by
  unfold LeanNative.Analysis.ModularDiv.oddInv64
  exact clamp_idem s _

private theorem oddDivBound64_clamped (s : ScalarTy) (d : BitVec 64) :
    s.clamp (LeanNative.Analysis.ModularDiv.oddDivBound64 s d) =
      LeanNative.Analysis.ModularDiv.oddDivBound64 s d := by
  unfold LeanNative.Analysis.ModularDiv.oddDivBound64
  exact clamp_idem s _

private theorem ult_eq_not_ule64 (u v : BitVec 64) : v.ult u = !(u.ule v) := by
  simp only [BitVec.ult, BitVec.ule]
  by_cases hlt : v.toNat < u.toNat
  · simp [hlt, Nat.not_le_of_gt hlt]
  · simp [hlt, Nat.le_of_not_lt hlt]

private theorem beq_zero_comm64 (u : BitVec 64) : (0#64 == u) = (u == 0#64) := by
  cases h1 : (0#64 == u) <;> cases h2 : (u == 0#64) <;> simp_all [beq_iff_eq]

private theorem bne_zero_comm64 (u : BitVec 64) : (0#64 != u) = (u != 0#64) := by
  change (!(0#64 == u)) = (!(u == 0#64))
  rw [beq_zero_comm64]

private theorem oddDivCmp_bridge {s : ScalarTy} {vx d : BitVec 64} (isNe : Bool)
    (hodd : (s.clamp d).toNat % 2 = 1) :
    (if isNe then (s.clamp (s.clamp vx % s.clamp d) != 0#64)
     else (s.clamp (s.clamp vx % s.clamp d) == 0#64)) =
    (if isNe then
       (s.clamp (LeanNative.Analysis.ModularDiv.oddDivBound64 s d)).ult
         (s.clamp (vx * s.clamp (LeanNative.Analysis.ModularDiv.oddInv64 s d)))
     else
       (s.clamp (vx * s.clamp (LeanNative.Analysis.ModularDiv.oddInv64 s d))).ule
         (s.clamp (LeanNative.Analysis.ModularDiv.oddDivBound64 s d))) := by
  rw [oddInv64_clamped, oddDivBound64_clamped]
  have hiff := ModularDivMbaRules.clamp_urem_eq_zero_iff_oddInv_ule (x := vx) hodd
  cases isNe
  · exact hiff
  · simp only [ite_true]
    rw [ult_eq_not_ule64]
    change (!(s.clamp (s.clamp vx % s.clamp d) == 0#64)) = _
    rw [hiff]

private theorem oddDivZeroCmp_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy}
    (isNe : Bool) {a b : VarId} {x y : BitVec 64}
    (hF : FactsSound wenv env) (ha : env.lookup? a = some (.word s x))
    (hb : env.lookup? b = some (.word s y)) :
    StepSound env h
      ((rewriteOddDivZeroCmp wenv s isNe a b).getD (.op (if isNe then .ne s else .eq s) [a, b]))
      (.word .i1 (if (if isNe then (s.clamp x != s.clamp y) else (s.clamp x == s.clamp y))
                  then 1#64 else 0#64)) := by
  have hsame : StepSound env h (.op (if isNe then .ne s else .eq s) [a, b])
      (.word .i1 (if (if isNe then (s.clamp x != s.clamp y) else (s.clamp x == s.clamp y))
                  then 1#64 else 0#64)) := by
    refine ⟨[.word s x, .word s y], by simp [List.mapM_cons, ha, hb], ?_⟩
    cases isNe <;> simp [evalPrimOp]
  unfold rewriteOddDivZeroCmp
  have fallback :
      StepSound env h
        ((match lookupConst? wenv a s, lookupFact? wenv b with
          | some ca, some (.uremOddConst s' src d) =>
            if s == s' && ca == 0#64 && LeanNative.Analysis.ModularDiv.isNontrivialOddDiv64 s d then
              some (RewrittenStep.mulOddDivCmp s (LeanNative.Analysis.ModularDiv.oddInv64 s d)
                (LeanNative.Analysis.ModularDiv.oddDivBound64 s d) isNe src)
            else none
          | _, _ => none).getD (.op (if isNe then .ne s else .eq s) [a, b]))
        (.word .i1 (if (if isNe then (s.clamp x != s.clamp y) else (s.clamp x == s.clamp y))
                    then 1#64 else 0#64)) := by
    rcases hca : lookupConst? wenv a s with _ | ca
    · exact hsame
    · rcases hfb : lookupFact? wenv b with _ | fb
      · exact hsame
      · cases fb with
        | uremOddConst s' src d =>
          dsimp only; split
          · rename_i hg
            simp only [Bool.and_eq_true] at hg
            obtain ⟨⟨hs', hca0⟩, _⟩ := hg
            cases sty_beq hs'
            simp only [beq_iff_eq] at hca0; subst hca0
            have hx0 : s.clamp x = 0#64 := (lookupConst_sound hF ha hca).symm
            obtain ⟨vx, hsrc, hy', hodd⟩ := lookupFact_sound hF hfb
            obtain rfl := sameVar hb hy'
            refine ⟨vx, hsrc, ?_⟩
            rw [hx0, clamp_idem]
            have hcomm :
                (if isNe then (0#64 != s.clamp (s.clamp vx % s.clamp d))
                 else (0#64 == s.clamp (s.clamp vx % s.clamp d))) =
                (if isNe then (s.clamp (s.clamp vx % s.clamp d) != 0#64)
                 else (s.clamp (s.clamp vx % s.clamp d) == 0#64)) := by
              cases isNe
              · exact beq_zero_comm64 _
              · exact bne_zero_comm64 _
            rw [hcomm, oddDivCmp_bridge isNe hodd]
          · exact hsame
        | _ => exact hsame
  rcases hfa : lookupFact? wenv a with _ | fa
  · exact fallback
  · rcases hcb : lookupConst? wenv b s with _ | cb
    · cases fa <;> exact fallback
    · cases fa with
      | uremOddConst s' src d =>
        dsimp only; split
        · rename_i hg
          simp only [Bool.and_eq_true] at hg
          obtain ⟨⟨hs', hcb0⟩, _⟩ := hg
          cases sty_beq hs'
          simp only [beq_iff_eq] at hcb0; subst hcb0
          have hy0 : s.clamp y = 0#64 := (lookupConst_sound hF hb hcb).symm
          obtain ⟨vx, hsrc, hx', hodd⟩ := lookupFact_sound hF hfa
          obtain rfl := sameVar ha hx'
          refine ⟨vx, hsrc, ?_⟩
          rw [hy0, clamp_idem, oddDivCmp_bridge isNe hodd]
        · exact hsame
      | _ => exact fallback

theorem eq_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (_hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.eq s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.eq s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_wordCmp2 (s := s) (Or.inl rfl) hOp
  simp [evalPrimOp] at hOp; subst hOp
  simpa [rewriteOp] using oddDivZeroCmp_sound false hF ha hb

theorem ne_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (_hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.ne s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.ne s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_wordCmp2 (s := s) (Or.inr rfl) hOp
  simp [evalPrimOp] at hOp; subst hOp
  simpa [rewriteOp] using oddDivZeroCmp_sound true hF ha hb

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
    | with_reducible exact eq_sound hF hN hA hOp
    | with_reducible exact ne_sound hF hN hA hOp
    | exact step_same hA hOp

end LeanNative.Proofs.Passes.WordPeepholeRules
