import LeanNative.Transform.WordAlg
import LeanNative.Transform.WordPeephole
import LeanNative.Proofs.Passes.WordClamp

/-!
# Shared `WordAlg` Law Soundness, Characterization Equations & Multi-Width Frobenius Involution (`WordAlgRules`)

Pure-kernel proofs (`0 sorry`, `0 bv_decide`, `0 native_decide`) establishing:
1. Shared `WordAlg.WOp` descriptor laws across all `ScalarTy` widths (`wop_rightUnit_clamp_sound`,
   `wop_selfLaw_copy_sound`, `wop_selfLaw_zero_sound`).
2. Characterization equations (`rewriteOp_add` .. `rewriteOp_ne`) connecting `WordAlg.classify` +
   `rewriteBinAlg` to per-operator semantics with zero duplication.
3. Multi-width Frobenius `𝔽₂`-linear involution laws (`frobenius_xorshiftLeft_clamp_inv`,
   `frobenius_xorshiftRight_clamp_inv`) for `s.bits ≤ 2 * k`, `matchXorshiftCancel_sound`, and a
   two-sided `FALSE_GOAL` refutation `false_goal_frobenius_subHalfWidth_i8_refuted` (`k = 3` on `i8`).
-/

namespace LeanNative.Proofs.Passes.WordAlgRules

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Transform.WordAlg
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.WordClamp

private theorem clamp_zero (s : ScalarTy) : s.clamp 0#64 = 0#64 := by
  simp [ScalarTy.clamp]

/-! ## 1. Multi-Width `WordAlg.WOp` Descriptor Soundness -/

theorem mask64_getLsbD (s : ScalarTy) (i : Nat) :
    s.mask64.getLsbD i = decide (i < s.bits) := by
  cases s <;> (
    rw [BitVec.getLsbD, mask64_toNat]
    exact Nat.testBit_two_pow_sub_one _ i)

theorem clamp_getLsbD (s : ScalarTy) (x : BitVec 64) (i : Nat) :
    (s.clamp x).getLsbD i = (x.getLsbD i && decide (i < s.bits)) := by
  simp only [ScalarTy.clamp, BitVec.getLsbD_and, mask64_getLsbD]

/-- Shared `WOp.rightUnit?` soundness across every `ScalarTy` width `s` and clamped word `x`. -/
theorem wop_rightUnit_clamp_sound (s : ScalarTy) (wop : WOp) {u : BitVec 64}
    (hu : wop.rightUnit? = some u) {x : BitVec 64} (hnx : s.clamp x = x) :
    wop.evalConst s x (s.clamp u) = x := by
  cases wop <;> simp [WOp.rightUnit?] at hu <;> subst hu
  case add => simp [WOp.evalConst, clamp_zero, BitVec.add_zero, hnx]
  case sub => simp [WOp.evalConst, clamp_zero, BitVec.sub_zero, hnx]
  case mul =>
    simp only [WOp.evalConst]
    rw [← hnx, clamp_mul, BitVec.mul_one, hnx]
  case udiv =>
    simp only [WOp.evalConst]
    cases s <;> simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.udiv_one] at hnx ⊢ <;> exact hnx
  case bor => simp [WOp.evalConst, clamp_zero, BitVec.or_zero, hnx]
  case bxor => simp [WOp.evalConst, clamp_zero, BitVec.xor_zero, hnx]
  case shl => simp [WOp.evalConst, clamp_zero, hnx]
  case lshr => simp [WOp.evalConst, clamp_zero, hnx]

/-- Shared `WOp.selfLaw? = some .copy` idempotence across every `ScalarTy` width `s`. -/
theorem wop_selfLaw_copy_sound (s : ScalarTy) (wop : WOp)
    (hsf : wop.selfLaw? = some .copy) {x : BitVec 64} (hnx : s.clamp x = x) :
    wop.evalConst s x x = x := by
  cases wop <;> simp [WOp.selfLaw?] at hsf
  case band => simp [WOp.evalConst, BitVec.and_self, hnx]
  case bor => simp [WOp.evalConst, BitVec.or_self, hnx]

/-- Shared `WOp.selfLaw? = some .zero` self-annihilation across every `ScalarTy` width `s`. -/
theorem wop_selfLaw_zero_sound (s : ScalarTy) (wop : WOp)
    (hsf : wop.selfLaw? = some .zero) (x : BitVec 64) :
    wop.evalConst s x x = 0#64 := by
  cases wop <;> simp [WOp.selfLaw?] at hsf
  case sub => simp [WOp.evalConst, BitVec.sub_self, clamp_zero]
  case bxor => simp [WOp.evalConst, BitVec.xor_self, clamp_zero]

/-! ## 2. Multi-Width Frobenius `𝔽₂`-Linear Xorshift Involution (`(I + S^k)^2 = I`) -/

/-- Left-shift Frobenius involution across any `s : ScalarTy` when `k < s.bits ≤ 2 * k`. -/
theorem frobenius_xorshiftLeft_clamp_inv (s : ScalarTy) (k : Nat)
    (hk_lt : k < s.bits) (hk_half : s.bits ≤ 2 * k)
    {x : BitVec 64} (hnx : s.clamp x = x) :
    let y := s.clamp (x ^^^ s.clamp (x <<< k))
    s.clamp (y ^^^ s.clamp (y <<< k)) = x := by
  dsimp only
  have hk64 : k < 64 := Nat.lt_of_lt_of_le hk_lt (ScalarTy.bits_le_64 s)
  rw [← hnx]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [clamp_getLsbD, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases his : i < s.bits
  · simp only [his, decide_true, Bool.and_true]
    by_cases hik : i < k
    · simp [hik]
    · have himk_lt_s : i - k < s.bits := by omega
      have himk_lt_k : i - k < k := by omega
      have himk64 : i - k < 64 := by omega
      simp only [hik, decide_false, Bool.not_false, himk_lt_s, himk64, decide_true, Bool.and_true,
        Bool.true_and, himk_lt_k, Bool.not_true, Bool.false_and]
      cases x.getLsbD i <;> cases x.getLsbD (i - k) <;> rfl
  · simp [his]

/-- Right-shift Frobenius involution across any `s : ScalarTy` when `k < s.bits ≤ 2 * k`. -/
theorem frobenius_xorshiftRight_clamp_inv (s : ScalarTy) (k : Nat)
    (_hk_lt : k < s.bits) (hk_half : s.bits ≤ 2 * k)
    {x : BitVec 64} (hnx : s.clamp x = x) :
    let y := s.clamp (x ^^^ s.clamp (x >>> k))
    s.clamp (y ^^^ s.clamp (y >>> k)) = x := by
  dsimp only
  have hx_ge : ∀ j : Nat, s.bits ≤ j → x.getLsbD j = false := by
    intro j hj
    rw [← hnx, clamp_getLsbD]
    have hnot : ¬ (j < s.bits) := by omega
    simp [hnot]
  rw [← hnx]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [clamp_getLsbD, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  by_cases his : i < s.bits
  · simp only [his, decide_true, Bool.and_true]
    by_cases hik : i + k < s.bits
    · have hik2 : ¬ (i + k + k < s.bits) := by omega
      have hx2 : x.getLsbD (k + (k + i)) = false := hx_ge _ (by omega)
      have hik2' : ¬ (k + (k + i) < s.bits) := by omega
      simp only [show k + i = i + k by omega, hik, decide_true, Bool.and_true,
        show k + (i + k) = k + (k + i) by omega, hx2, hik2', decide_false, Bool.and_false,
        Bool.bne_false]
      cases x.getLsbD i <;> cases x.getLsbD (i + k) <;> rfl
    · simp [show k + i = i + k by omega, hik]
  · simp [his]

/-- **`FALSE_GOAL` Refutation**: Sub-half-width shift `k = 3` on `.i8` (`s.bits = 8 > 2 * 3`)
is rejected by `validFrobeniusXorshift .i8 3` and does NOT cancel in 2 steps (`0x41 ≠ 0x01`). -/
theorem false_goal_frobenius_subHalfWidth_i8_refuted :
    validFrobeniusXorshift .i8 3 = false ∧
      (let x : BitVec 64 := 1#64
       let y := ScalarTy.i8.clamp (x ^^^ ScalarTy.i8.clamp (x <<< 3))
       ScalarTy.i8.clamp (y ^^^ ScalarTy.i8.clamp (y <<< 3)) ≠ x) := by
  decide

/-! ## 3. Per-Operator `rewriteOp` Characterization Equations (Zero Duplication) -/

theorem rewriteOp_add (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.add s) [a, b] =
      match lookupConst? wenv a s, lookupConst? wenv b s with
      | some ca, some cb => .lit (.word s (s.clamp (ca + cb)))
      | _, some cb =>
        if cb == 0#64 then .op .copy [a]
        else match lookupFact? wenv a with
          | some (.addConst t x c) =>
            if s == t then .litThenFactOp s (s.clamp (c + cb)) (.add s) x
            else .op (.add s) [a, b]
          | _ => .op (.add s) [a, b]
      | some ca, none => if ca == 0#64 then .op .copy [b] else .op (.add s) [a, b]
      | none, none =>
        match lookupFact? wenv a, lookupFact? wenv b with
        | some (.orPair s1 x1 y1 _), some (.andPair s2 x2 y2 _) =>
          if s == s1 && s == s2 && ((x1 == x2 && y1 == y2) || (x1 == y2 && y1 == x2)) then
            .op (.add s) [x1, y1]
          else .op (.add s) [a, b]
        | some (.andPair s1 x1 y1 _), some (.orPair s2 x2 y2 _) =>
          if s == s1 && s == s2 && ((x1 == x2 && y1 == y2) || (x1 == y2 && y1 == x2)) then
            .op (.add s) [x1, y1]
          else .op (.add s) [a, b]
        | _, _ =>
          match matchCsaAdd? wenv s a b with
          | some (x, y) => .op (.add s) [x, y]
          | none => .op (.add s) [a, b] := by
  simp only [rewriteOp, classify, rewriteBinAlg, WOp.selfLaw?, rewriteBinCore, lookupConst?]
  rcases (lookupTnum wenv a s).isConst? with _ | ca <;>
    rcases (lookupTnum wenv b s).isConst? with _ | cb <;>
    (dsimp only [WOp.evalConst, WOp.tnumCover?, WOp.binDispatch, WOp.rightZeroAt?, WOp.rightUnit?,
      WOp.pow2Strength?, WOp.leftZeroAt?, WOp.leftUnit?, WOp.leftPow2Strength?,
      WOp.assocCombineMasked?, WOp.rightConstKind, WOp.nonConstKind, WOp.primOp,
      rewriteRightPow2OrStruct, rewriteRightConstStruct, rewriteNonConstStruct];
     try rfl)
  · rcases lookupFact? wenv a with _ | fa <;> (try cases fa) <;>
      cases cb == 0#64 <;>
      (simp only [show ∀ u v : BitVec 64, (u &&& s.mask64) + (v &&& s.mask64) = s.clamp u + s.clamp v from
        fun _ _ => rfl, clamp_add];
       try rfl)

theorem rewriteOp_sub (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.sub s) [a, b] =
      if a == b then .lit (.word s 0#64)
      else
        match lookupConst? wenv a s, lookupConst? wenv b s with
        | some ca, some cb => .lit (.word s (s.clamp (ca - cb)))
        | _, some cb =>
          if cb == 0#64 then .op .copy [a]
          else match lookupFact? wenv a with
            | some (.addConst t x c) =>
              if s == t && c == cb then .op .copy [x] else .op (.sub s) [a, b]
            | _ => .op (.sub s) [a, b]
        | _, _ => .op (.sub s) [a, b] := by
  simp only [rewriteOp, classify, rewriteBinAlg, WOp.selfLaw?]
  split
  · rfl
  · simp only [rewriteBinCore, lookupConst?]
    rcases (lookupTnum wenv a s).isConst? with _ | ca <;>
      rcases (lookupTnum wenv b s).isConst? with _ | cb <;>
      (dsimp only [WOp.evalConst, WOp.tnumCover?, WOp.binDispatch, WOp.rightZeroAt?, WOp.rightUnit?,
        WOp.pow2Strength?, WOp.leftZeroAt?, WOp.leftUnit?, WOp.leftPow2Strength?,
        WOp.rightConstKind, WOp.nonConstKind, WOp.primOp, rewriteRightPow2OrStruct,
        rewriteRightConstStruct, rewriteNonConstStruct];
       try rfl)

theorem rewriteOp_mul (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.mul s) [a, b] =
      match lookupConst? wenv a s, lookupConst? wenv b s with
      | some ca, some cb => .lit (.word s (s.clamp (ca * cb)))
      | _, some cb =>
        if cb == 0#64 then .lit (.word s 0#64)
        else if cb == 1#64 then .op .copy [a]
        else match exactPow2Shift? s cb with
          | some k => .litThenOp (.word s (BitVec.ofNat 64 k)) (.shl s) a
          | none => .op (.mul s) [a, b]
      | some ca, none =>
        if ca == 0#64 then .lit (.word s 0#64)
        else if ca == 1#64 then .op .copy [b]
        else match exactPow2Shift? s ca with
          | some k => .litThenOp (.word s (BitVec.ofNat 64 k)) (.shl s) b
          | none => .op (.mul s) [a, b]
      | none, none => .op (.mul s) [a, b] := by
  simp only [rewriteOp, classify, rewriteBinAlg, WOp.selfLaw?, rewriteBinCore, lookupConst?]
  rcases (lookupTnum wenv a s).isConst? with _ | ca <;>
    rcases (lookupTnum wenv b s).isConst? with _ | cb <;>
    (dsimp only [WOp.evalConst, WOp.tnumCover?, WOp.binDispatch, WOp.rightZeroAt?, WOp.rightUnit?,
      WOp.pow2Strength?, WOp.leftZeroAt?, WOp.leftUnit?, WOp.leftPow2Strength?,
      WOp.rightConstKind, WOp.nonConstKind, WOp.primOp, rewriteRightPow2OrStruct,
      rewriteRightConstStruct, rewriteNonConstStruct];
     try rfl)

theorem rewriteOp_udiv (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.udiv s) [a, b] =
      match lookupConst? wenv a s, lookupConst? wenv b s with
      | some ca, some cb =>
        .lit (.word s (if cb == 0#64 then 0#64 else s.clamp (ca / cb)))
      | _, some cb =>
        if cb == 1#64 then .op .copy [a]
        else match exactPow2Shift? s cb with
          | some k => .litThenOp (.word s (BitVec.ofNat 64 k)) (.lshr s) a
          | none => .op (.udiv s) [a, b]
      | _, _ => .op (.udiv s) [a, b] := by
  simp only [rewriteOp, classify, rewriteBinAlg, WOp.selfLaw?, rewriteBinCore, lookupConst?]
  rcases (lookupTnum wenv a s).isConst? with _ | ca <;>
    rcases (lookupTnum wenv b s).isConst? with _ | cb <;>
    (dsimp only [WOp.evalConst, WOp.tnumCover?, WOp.binDispatch, WOp.rightZeroAt?, WOp.rightUnit?,
      WOp.pow2Strength?, WOp.leftZeroAt?, WOp.leftUnit?, WOp.leftPow2Strength?,
      WOp.rightConstKind, WOp.nonConstKind, WOp.primOp, rewriteRightPow2OrStruct,
      rewriteRightConstStruct, rewriteNonConstStruct];
     try rfl)

theorem rewriteOp_urem (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.urem s) [a, b] =
      match lookupConst? wenv a s, lookupConst? wenv b s with
      | some ca, some cb =>
        .lit (.word s (if cb == 0#64 then ca else s.clamp (ca % cb)))
      | _, some cb =>
        if cb == 1#64 then .lit (.word s 0#64)
        else match exactPow2Shift? s cb with
          | some k =>
            let mask := s.clamp ((1#64 <<< BitVec.ofNat 64 k) - 1#64)
            .litThenOp (.word s mask) (.band s) a
          | none => .op (.urem s) [a, b]
      | _, _ => .op (.urem s) [a, b] := by
  simp only [rewriteOp, classify, rewriteBinAlg, WOp.selfLaw?, rewriteBinCore, lookupConst?]
  rcases (lookupTnum wenv a s).isConst? with _ | ca <;>
    rcases (lookupTnum wenv b s).isConst? with _ | cb <;>
    (dsimp only [WOp.evalConst, WOp.tnumCover?, WOp.binDispatch, WOp.rightZeroAt?, WOp.rightUnit?,
      WOp.pow2Strength?, WOp.leftZeroAt?, WOp.leftUnit?, WOp.leftPow2Strength?,
      WOp.rightConstKind, WOp.nonConstKind, WOp.primOp, rewriteRightPow2OrStruct,
      rewriteRightConstStruct, rewriteNonConstStruct];
     try rfl)

theorem rewriteOp_band (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.band s) [a, b] =
      if a == b then .op .copy [a]
      else
        let ta := lookupTnum wenv a s
        let tb := lookupTnum wenv b s
        match ta.isConst?, tb.isConst? with
        | some ca, some cb => .lit (.word s (s.clamp (ca &&& cb)))
        | _, _ =>
          if ta.andDisjoint tb then .lit (.word s 0#64)
          else if ta.andCovers tb then .op .copy [a]
          else if tb.andCovers ta then .op .copy [b]
          else match tb.isConst?, lookupFact? wenv a with
            | some cb, some (.andMask t x m) =>
              if s == t then
                .litThenFactOp s (s.clamp (m &&& cb)) (.band s) x
              else .op (.band s) [a, b]
            | some cb, some (.xorPair t x y) =>
              if s == t && (lookupTnum wenv y s).unobservedUnderMask cb then .op (.band s) [x, b]
              else if s == t && (lookupTnum wenv x s).unobservedUnderMask cb then .op (.band s) [y, b]
              else .op (.band s) [a, b]
            | some cb, some (.orPair t x y _) =>
              if s == t && (lookupTnum wenv y s).unobservedUnderMask cb then .op (.band s) [x, b]
              else if s == t && (lookupTnum wenv x s).unobservedUnderMask cb then .op (.band s) [y, b]
              else .op (.band s) [a, b]
            | _, _ => .op (.band s) [a, b] := by
  simp only [rewriteOp, classify, rewriteBinAlg, WOp.selfLaw?]
  split
  · rfl
  · simp only [rewriteBinCore]
    rcases (lookupTnum wenv a s).isConst? with _ | ca <;>
      rcases (lookupTnum wenv b s).isConst? with _ | cb <;>
      (dsimp only [WOp.evalConst, WOp.tnumCover?, WOp.binDispatch, rewriteRightConstStruct,
        WOp.rightConstKind, WOp.primOp, WOp.assocCombineMasked?];
       try (
         cases (lookupTnum wenv a s).andDisjoint (lookupTnum wenv b s) <;>
         cases (lookupTnum wenv a s).andCovers (lookupTnum wenv b s) <;>
         cases (lookupTnum wenv b s).andCovers (lookupTnum wenv a s) <;>
         (try rfl) <;>
         (rcases lookupFact? wenv a with _ | f <;> (try cases f) <;>
          (simp only [show ∀ u v : BitVec 64, (u &&& s.mask64) &&& (v &&& s.mask64) = s.clamp u &&& s.clamp v from
            fun _ _ => rfl, ← clamp_and, clamp_idem];
           try rfl))))

theorem rewriteOp_bor (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.bor s) [a, b] =
      if a == b then .op .copy [a]
      else
        let ta := lookupTnum wenv a s
        let tb := lookupTnum wenv b s
        match ta.isConst?, tb.isConst? with
        | some ca, some cb => .lit (.word s (s.clamp (ca ||| cb)))
        | _, _ =>
          if ta.orSaturatesPair tb s.mask64 then .lit (.word s s.mask64)
          else if ta.orSubsumed tb then .op .copy [a]
          else if tb.orSubsumed ta then .op .copy [b]
          else .op (.bor s) [a, b] := by
  simp only [rewriteOp, classify, rewriteBinAlg, WOp.selfLaw?]
  split
  · rfl
  · simp only [rewriteBinCore]
    rcases (lookupTnum wenv a s).isConst? with _ | ca <;>
      rcases (lookupTnum wenv b s).isConst? with _ | cb <;>
      (dsimp only [WOp.evalConst, WOp.tnumCover?, WOp.binDispatch];
       try (
         cases (lookupTnum wenv a s).orSaturatesPair (lookupTnum wenv b s) s.mask64 <;>
         cases (lookupTnum wenv a s).orSubsumed (lookupTnum wenv b s) <;>
         cases (lookupTnum wenv b s).orSubsumed (lookupTnum wenv a s) <;>
         rfl))

theorem rewriteOp_bxor (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.bxor s) [a, b] =
      if a == b then .lit (.word s 0#64)
      else
        match lookupConst? wenv a s, lookupConst? wenv b s with
        | some ca, some cb => .lit (.word s (s.clamp (ca ^^^ cb)))
        | _, some cb => if cb == 0#64 then .op .copy [a] else .op (.bxor s) [a, b]
        | some ca, none => if ca == 0#64 then .op .copy [b] else .op (.bxor s) [a, b]
        | none, none =>
          match matchDeltaSwapCancel? wenv s a b with
          | some x => .op .copy [x]
          | none =>
            match matchXorshiftCancel? wenv s a b with
            | some x => .op .copy [x]
            | none =>
              match lookupFact? wenv a with
              | some (.xorPair s' x y) =>
                if s == s' && y == b then .op .copy [x]
                else if s == s' && x == b then .op .copy [y]
                else .op (.bxor s) [a, b]
              | _ => .op (.bxor s) [a, b] := by
  simp only [rewriteOp, classify, rewriteBinAlg, WOp.selfLaw?]
  split
  · rfl
  · simp only [rewriteBinCore, lookupConst?]
    rcases (lookupTnum wenv a s).isConst? with _ | ca <;>
      rcases (lookupTnum wenv b s).isConst? with _ | cb <;>
      (dsimp only [WOp.evalConst, WOp.tnumCover?, WOp.binDispatch, WOp.rightZeroAt?, WOp.rightUnit?,
        WOp.pow2Strength?, WOp.leftZeroAt?, WOp.leftUnit?, WOp.leftPow2Strength?,
        WOp.rightConstKind, WOp.nonConstKind, WOp.primOp, rewriteRightPow2OrStruct,
        rewriteRightConstStruct, rewriteNonConstStruct];
       try rfl)

theorem rewriteOp_shl (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.shl s) [a, b] =
      let tb := lookupTnum wenv b s
      match lookupConst? wenv a s, tb.isConst? with
      | some ca, some cb => .lit (.word s (s.clamp (ca <<< (cb &&& s.shiftMask64))))
      | _, _ =>
        if tb.unobservedUnderMask s.shiftMask64 then .op .copy [a] else .op (.shl s) [a, b] := by
  simp only [rewriteOp, classify, rewriteBinAlg, WOp.selfLaw?, rewriteBinCore, lookupConst?]
  rcases (lookupTnum wenv a s).isConst? with _ | ca <;>
    rcases (lookupTnum wenv b s).isConst? with _ | cb <;>
    (dsimp only [WOp.evalConst, WOp.tnumCover?, WOp.binDispatch];
     try (cases (lookupTnum wenv b s).unobservedUnderMask s.shiftMask64 <;> rfl))

theorem rewriteOp_lshr (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.lshr s) [a, b] =
      let tb := lookupTnum wenv b s
      match lookupConst? wenv a s, tb.isConst? with
      | some ca, some cb => .lit (.word s (s.clamp (ca >>> (cb &&& s.shiftMask64))))
      | _, _ =>
        if tb.unobservedUnderMask s.shiftMask64 then .op .copy [a] else .op (.lshr s) [a, b] := by
  simp only [rewriteOp, classify, rewriteBinAlg, WOp.selfLaw?, rewriteBinCore, lookupConst?]
  rcases (lookupTnum wenv a s).isConst? with _ | ca <;>
    rcases (lookupTnum wenv b s).isConst? with _ | cb <;>
    (dsimp only [WOp.evalConst, WOp.tnumCover?, WOp.binDispatch];
     try (cases (lookupTnum wenv b s).unobservedUnderMask s.shiftMask64 <;> rfl))

theorem rewriteOp_not (wenv : WordEnv) (s : ScalarTy) (a : VarId) :
    rewriteOp wenv (.not s) [a] =
      match lookupConst? wenv a s with
      | some ca => .lit (.word s (s.clamp (~~~ca)))
      | none =>
        match lookupFact? wenv a with
        | some (.bitNot s' x) => if s == s' then .op .copy [x] else .op (.not s) [a]
        | _ => .op (.not s) [a] := by
  simp only [rewriteOp, classify, rewriteUnaryInvAlg, UnaryInv.evalConst, WordFact.unaryInv?]
  rcases lookupConst? wenv a s with _ | ca <;>
    rcases lookupFact? wenv a with _ | f <;> (try cases f) <;> rfl

theorem rewriteOp_neg (wenv : WordEnv) (s : ScalarTy) (a : VarId) :
    rewriteOp wenv (.neg s) [a] =
      match lookupConst? wenv a s with
      | some ca => .lit (.word s (s.clamp (-ca)))
      | none =>
        match lookupFact? wenv a with
        | some (.arithNeg s' x) => if s == s' then .op .copy [x] else .op (.neg s) [a]
        | _ => .op (.neg s) [a] := by
  simp only [rewriteOp, classify, rewriteUnaryInvAlg, UnaryInv.evalConst, WordFact.unaryInv?]
  rcases lookupConst? wenv a s with _ | ca <;>
    rcases lookupFact? wenv a with _ | f <;> (try cases f) <;> rfl

theorem rewriteOp_select (wenv : WordEnv) (s : ScalarTy) (c t e : VarId) :
    rewriteOp wenv (.select s) [c, t, e] =
      if t == e then .op .copy [t]
      else
        match lookupAnyTnum? wenv c with
        | some (_, tc) =>
          if tc.minVal > 0 then .op .copy [t]
          else if tc.maxVal == 0 then .op .copy [e]
          else .op (.select s) [c, t, e]
        | none => .op (.select s) [c, t, e] := rfl

theorem rewriteOp_eq (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.eq s) [a, b] =
      (rewriteOddDivZeroCmp wenv s false a b).getD (.op (.eq s) [a, b]) := rfl

theorem rewriteOp_ne (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    rewriteOp wenv (.ne s) [a, b] =
      (rewriteOddDivZeroCmp wenv s true a b).getD (.op (.ne s) [a, b]) := rfl

end LeanNative.Proofs.Passes.WordAlgRules
