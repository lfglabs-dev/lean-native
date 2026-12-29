import LeanNative.Analysis.AiPcc

/-!
# Shared Multi-Width `Tnum64` & `DemandedBits` Soundness (`LeanNative.Proofs.Passes.Tnum64Proofs`)

Pure-kernel soundness, range-bound, algebraic elimination, and `AiPcc.Tnum` bridge theorems for
`LeanNative.Analysis.Tnum64` (`0 sorry`, `0 bv_decide`, `0 native_decide`, `0 inductive`),
shared across `AiPcc`, `WordPeephole`, and `CongruenceDag`.
-/

namespace LeanNative.Proofs.Passes.Tnum64Proofs

open LeanNative.Analysis

private theorem bit_of_mem {t : Tnum64} {x : BitVec 64} (h : t.mem x) (i : Nat) (hi : i < 64) :
    t.val[i] = (x[i] && !t.mask[i]) := by
  have := congrArg (fun v : BitVec 64 => v[i]) h
  simpa [BitVec.getElem_and, BitVec.getElem_not] using this.symm

private theorem and_not_zero64 (c : BitVec 64) : c &&& ~~~0#64 = c := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]; simp

theorem mem_wf {t : Tnum64} {x : BitVec 64} (h : t.mem x) : t.WF := by
  unfold Tnum64.WF; ext i hi
  rw [BitVec.getElem_and, bit_of_mem h i hi, BitVec.getElem_zero]
  cases x[i] <;> cases t.mask[i] <;> rfl

private theorem getElem_ofNat64 (n i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 n)[i] = n.testBit i := by
  rw [← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]

theorem ofTnum_wf (t : Tnum) : (Tnum64.ofTnum t).WF := by
  unfold Tnum64.WF Tnum64.ofTnum; ext i hi; simp

/-- Bidirectional semantic equivalence between 64-bit `AiPcc.Tnum` and `Tnum64` (zero `WF` assumptions). -/
theorem ofTnum_mem_iff {t : Tnum} {v : Nat} :
    (Tnum64.ofTnum t).mem (BitVec.ofNat 64 v) ↔ t.mem v := by
  constructor
  · intro hm i hi hmask
    have hi64 : i < 64 := hi
    have hbit := congrArg (fun b : BitVec 64 => b[i]) hm
    simp only [Tnum64.ofTnum, BitVec.getElem_and, BitVec.getElem_not,
      getElem_ofNat64 _ i hi64, hmask] at hbit
    simpa using hbit
  · intro hm
    ext i hi
    have hw : i < wordBits := hi
    simp only [Tnum64.ofTnum, BitVec.getElem_and, BitVec.getElem_not, getElem_ofNat64 _ i hi]
    cases hmask : t.mask.testBit i
    · simpa using hm i hw hmask
    · simp

/-- Semantic bridge from `BitVec 64` `Tnum64.mem` to `Nat` `AiPcc.Tnum.mem`. -/
theorem mem_toTnum {t : Tnum64} {x : BitVec 64} (h : t.mem x) : t.toTnum.mem x.toNat := by
  intro i hi hm
  have hi64 : i < 64 := hi
  simp only [Tnum64.toTnum] at hm ⊢
  rw [← BitVec.getElem_eq_testBit_toNat t.mask i (h := hi64)] at hm
  rw [← BitVec.getElem_eq_testBit_toNat x i (h := hi64),
      ← BitVec.getElem_eq_testBit_toNat t.val i (h := hi64),
      bit_of_mem h i hi64, hm]
  simp

theorem toTnum_mem_of_ofNat {t : Tnum64} {v : Nat} (h : t.mem (BitVec.ofNat 64 v)) :
    t.toTnum.mem v := by
  have h1 := mem_toTnum h
  intro i hi hm
  have hi64 : i < 64 := hi
  have h2 := h1 i hi hm
  rwa [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, decide_eq_true hi64, Bool.true_and] at h2

theorem ofConst_wf (c : BitVec 64) : (Tnum64.ofConst c).WF := by
  simp [Tnum64.WF, Tnum64.ofConst]

theorem ofConst_mem (c : BitVec 64) : (Tnum64.ofConst c).mem c :=
  and_not_zero64 c

theorem topMask_wf (wm : BitVec 64) : (Tnum64.topMask wm).WF := by
  simp [Tnum64.WF, Tnum64.topMask]

theorem topMask_mem (wm x : BitVec 64) : (Tnum64.topMask wm).mem (x &&& wm) := by
  ext i hi; simp [Tnum64.topMask]

theorem topMask_mem_of_clamped {wm x : BitVec 64} (hx : x &&& wm = x) :
    (Tnum64.topMask wm).mem x := by
  rw [← hx]; exact topMask_mem wm x

theorem clamp_wf (wm : BitVec 64) {t : Tnum64} (hwf : t.WF) : (t.clamp wm).WF := by
  unfold Tnum64.WF Tnum64.clamp at *; ext i hi
  have hb := congrArg (fun v : BitVec 64 => v[i]) hwf
  simp only [BitVec.getElem_and, BitVec.getElem_zero] at hb ⊢
  cases h1 : t.val[i] <;> cases h2 : t.mask[i] <;> cases h3 : wm[i] <;> simp_all

theorem clamp_mem (wm : BitVec 64) {t : Tnum64} {x : BitVec 64} (ht : t.mem x) :
    (t.clamp wm).mem (x &&& wm) := by
  unfold Tnum64.mem Tnum64.clamp; ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, bit_of_mem ht i hi]
  cases x[i] <;> cases t.mask[i] <;> cases wm[i] <;> rfl

theorem and_wf (a b : Tnum64) : (Tnum64.and a b).WF := by
  unfold Tnum64.WF Tnum64.and; ext i hi; simp; cases a.val[i] <;> cases b.val[i] <;> simp

theorem and_mem {a b : Tnum64} {x y : BitVec 64} (ha : a.mem x) (hb : b.mem y) :
    (Tnum64.and a b).mem (x &&& y) := by
  unfold Tnum64.mem Tnum64.and; ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
    bit_of_mem ha i hi, bit_of_mem hb i hi]
  cases x[i] <;> cases y[i] <;> cases a.mask[i] <;> cases b.mask[i] <;> rfl

theorem or_wf (a b : Tnum64) : (Tnum64.or a b).WF := by
  unfold Tnum64.WF Tnum64.or; ext i hi; simp; cases a.val[i] <;> cases b.val[i] <;> simp

theorem or_mem {a b : Tnum64} {x y : BitVec 64} (ha : a.mem x) (hb : b.mem y) :
    (Tnum64.or a b).mem (x ||| y) := by
  unfold Tnum64.mem Tnum64.or; ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
    bit_of_mem ha i hi, bit_of_mem hb i hi]
  cases x[i] <;> cases y[i] <;> cases a.mask[i] <;> cases b.mask[i] <;> rfl

theorem xor_wf (a b : Tnum64) : (Tnum64.xor a b).WF := by
  unfold Tnum64.WF Tnum64.xor; ext i hi; simp

theorem xor_mem {a b : Tnum64} {x y : BitVec 64} (ha : a.mem x) (hb : b.mem y) :
    (Tnum64.xor a b).mem (x ^^^ y) := by
  unfold Tnum64.mem Tnum64.xor; ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not,
    bit_of_mem ha i hi, bit_of_mem hb i hi]
  cases x[i] <;> cases y[i] <;> cases a.mask[i] <;> cases b.mask[i] <;> rfl

theorem notMask_wf (wm : BitVec 64) (a : Tnum64) : (Tnum64.notMask wm a).WF := by
  unfold Tnum64.WF Tnum64.notMask; ext i hi; simp; cases a.mask[i] <;> cases wm[i] <;> simp

theorem notMask_mem (wm : BitVec 64) {a : Tnum64} {x : BitVec 64} (ha : a.mem x) :
    (Tnum64.notMask wm a).mem ((~~~x) &&& wm) := by
  unfold Tnum64.mem Tnum64.notMask; ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, bit_of_mem ha i hi]
  cases x[i] <;> cases a.mask[i] <;> cases wm[i] <;> rfl

theorem shlConst_mem (wm : BitVec 64) {a : Tnum64} {x : BitVec 64} (k : Nat) (ha : a.mem x) :
    (Tnum64.shlConst wm a k).mem ((x <<< k) &&& wm) := by
  unfold Tnum64.mem Tnum64.shlConst; ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft]
  by_cases hik : i < k
  · simp [hik]
  · have hlt : i - k < 64 := by omega
    simp only [hik, decide_false, Bool.not_false, Bool.true_and, bit_of_mem ha (i - k) hlt]
    cases x[i - k] <;> cases a.mask[i - k] <;> cases wm[i] <;> rfl

theorem lshrConst_mem {a : Tnum64} {x : BitVec 64} (k : Nat) (ha : a.mem x) :
    (Tnum64.lshrConst a k).mem (x >>> k) := by
  unfold Tnum64.mem Tnum64.lshrConst; ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_ushiftRight]
  by_cases hik : k + i < 64
  · simp [BitVec.getLsbD_eq_getElem hik, bit_of_mem ha (k + i) hik]
  · have hge : 64 ≤ k + i := by omega
    simp [BitVec.getLsbD_of_ge _ _ hge]

/-! ## Exact Constant Collapse, Bounds & Algebraic Elimination Laws -/

theorem isConst_sound {t : Tnum64} {x c : BitVec 64} (ht : t.mem x)
    (hc : t.isConst? = some c) : x = c := by
  unfold Tnum64.isConst? at hc
  split at hc
  · rename_i hm; simp only [beq_iff_eq] at hm; cases hc
    have h1 : x &&& ~~~0#64 = t.val := by simpa [Tnum64.mem, hm] using ht
    rwa [and_not_zero64] at h1
  · cases hc

theorem and_val_or_mask_eq {t : Tnum64} {x : BitVec 64} (ht : t.mem x) :
    x &&& (t.val ||| t.mask) = x := by
  ext i hi; rw [BitVec.getElem_and, BitVec.getElem_or, bit_of_mem ht i hi]
  cases x[i] <;> cases t.mask[i] <;> rfl

theorem val_and_eq_val {t : Tnum64} {x : BitVec 64} (ht : t.mem x) :
    t.val &&& x = t.val := by
  ext i hi; rw [BitVec.getElem_and, bit_of_mem ht i hi]
  cases x[i] <;> cases t.mask[i] <;> rfl

theorem toNat_le_maxVal {t : Tnum64} {x : BitVec 64} (ht : t.mem x) :
    x.toNat ≤ t.maxVal := by
  unfold Tnum64.maxVal
  rw [← and_val_or_mask_eq ht, BitVec.toNat_and]
  exact Nat.and_le_right

theorem maxVal_and_ofConst_le (t : Tnum64) (c : BitVec 64) :
    (t.and (.ofConst c)).maxVal ≤ c.toNat := by
  have hsub : ((t.and (.ofConst c)).val ||| (t.and (.ofConst c)).mask) =
      (((t.and (.ofConst c)).val ||| (t.and (.ofConst c)).mask) &&& c) := by
    ext i hi; simp [Tnum64.and, Tnum64.ofConst]; cases c[i] <;> simp
  unfold Tnum64.maxVal
  rw [hsub, BitVec.toNat_and]
  exact Nat.and_le_right

theorem minVal_le_toNat {t : Tnum64} {x : BitVec 64} (ht : t.mem x) :
    t.minVal ≤ x.toNat := by
  unfold Tnum64.minVal
  rw [← val_and_eq_val ht, BitVec.toNat_and]
  exact Nat.and_le_right

theorem and_eq_zero_of_disjoint {ta tb : Tnum64} {x y : BitVec 64}
    (ha : ta.mem x) (hb : tb.mem y) (hd : Tnum64.andDisjoint ta tb = true) :
    x &&& y = 0#64 := by
  unfold Tnum64.andDisjoint at hd; simp only [beq_iff_eq] at hd
  ext i hi
  have h0 := congrArg (fun v : BitVec 64 => v[i]) hd
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero,
    bit_of_mem ha i hi, bit_of_mem hb i hi] at h0 ⊢
  cases hx : x[i] <;> cases hy : y[i] <;> cases hma : ta.mask[i] <;> cases hmb : tb.mask[i] <;> simp_all

theorem and_eq_left_of_covers {ta tb : Tnum64} {x y : BitVec 64}
    (ha : ta.mem x) (hb : tb.mem y) (hc : Tnum64.andCovers ta tb = true) :
    x &&& y = x := by
  unfold Tnum64.andCovers at hc; simp only [beq_iff_eq] at hc
  ext i hi
  have h0 := congrArg (fun v : BitVec 64 => v[i]) hc
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero,
    bit_of_mem ha i hi, bit_of_mem hb i hi] at h0 ⊢
  cases hx : x[i] <;> cases hy : y[i] <;> cases hma : ta.mask[i] <;> cases hmb : tb.mask[i] <;> simp_all

theorem or_eq_left_of_subsumed {ta tb : Tnum64} {x y : BitVec 64}
    (ha : ta.mem x) (hb : tb.mem y) (hs : Tnum64.orSubsumed ta tb = true) :
    x ||| y = x := by
  unfold Tnum64.orSubsumed at hs; simp only [beq_iff_eq] at hs
  ext i hi
  have h0 := congrArg (fun v : BitVec 64 => v[i]) hs
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero,
    bit_of_mem ha i hi, bit_of_mem hb i hi] at h0 ⊢
  cases hx : x[i] <;> cases hy : y[i] <;> cases hma : ta.mask[i] <;> cases hmb : tb.mask[i] <;> simp_all

theorem or_eq_wmask_of_saturates {ta tb : Tnum64} {x y wm : BitVec 64}
    (ha : ta.mem x) (hb : tb.mem y) (hx : x &&& wm = x) (hy : y &&& wm = y)
    (hs : Tnum64.orSaturatesPair ta tb wm = true) :
    x ||| y = wm := by
  unfold Tnum64.orSaturatesPair at hs; simp only [beq_iff_eq] at hs
  ext i hi
  have h0 := congrArg (fun v : BitVec 64 => v[i]) hs
  have hxi := congrArg (fun v : BitVec 64 => v[i]) hx
  have hyi := congrArg (fun v : BitVec 64 => v[i]) hy
  simp only [BitVec.getElem_and, BitVec.getElem_or, bit_of_mem ha i hi, bit_of_mem hb i hi]
    at h0 hxi hyi ⊢
  cases hxv : x[i] <;> cases hyv : y[i] <;> cases hma : ta.mask[i] <;>
    cases hmb : tb.mask[i] <;> cases hwm : wm[i] <;> simp_all

theorem demanded_or_drop_right {ty : Tnum64} {x y d : BitVec 64}
    (hy : ty.mem y) (hu : ty.unobservedUnderMask d = true) :
    (x ||| y) &&& d = x &&& d := by
  have hd : Tnum64.andDisjoint ty (Tnum64.ofConst d) = true := by
    unfold Tnum64.andDisjoint Tnum64.ofConst; simpa [Tnum64.unobservedUnderMask] using hu
  have hz : y &&& d = 0#64 := and_eq_zero_of_disjoint hy (ofConst_mem d) hd
  ext i hi
  have hzi := congrArg (fun v : BitVec 64 => v[i]) hz
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hzi ⊢
  cases hx : x[i] <;> cases hy0 : y[i] <;> cases hd0 : d[i] <;> simp_all

theorem demanded_xor_drop_right {ty : Tnum64} {x y d : BitVec 64}
    (hy : ty.mem y) (hu : ty.unobservedUnderMask d = true) :
    (x ^^^ y) &&& d = x &&& d := by
  have hd : Tnum64.andDisjoint ty (Tnum64.ofConst d) = true := by
    unfold Tnum64.andDisjoint Tnum64.ofConst; simpa [Tnum64.unobservedUnderMask] using hu
  have hz : y &&& d = 0#64 := and_eq_zero_of_disjoint hy (ofConst_mem d) hd
  ext i hi
  have hzi := congrArg (fun v : BitVec 64 => v[i]) hz
  simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_zero] at hzi ⊢
  cases hx : x[i] <;> cases hy0 : y[i] <;> cases hd0 : d[i] <;> simp_all

/-! ## Two-Sided Mutant / Negative Refutations -/

/-- Mutant refutation: naive `or` mask `a.mask ||| b.mask` (without `&&& ~~~v`) violates `Tnum64.WF`
    and rejects inhabited concretizations whenever a known-1 bit meets an unknown bit. -/
theorem naiveOr_not_wf_and_empty :
    let a : Tnum64 := ⟨1#64, 0#64⟩
    let b : Tnum64 := ⟨0#64, 1#64⟩
    let naive : Tnum64 := ⟨a.val ||| b.val, a.mask ||| b.mask⟩
    ¬ naive.WF ∧ ∀ x, ¬ naive.mem x := by
  have hnw : ¬ (Tnum64.mk (1#64 ||| 0#64) (0#64 ||| 1#64)).WF := by
    unfold Tnum64.WF; decide
  exact ⟨hnw, fun x hx => hnw (mem_wf hx)⟩

/-- Mutant refutation: `topMask` does not cover unclamped words outside `wm` (`0x100` under `0xff`). -/
theorem topMask_unclamped_refuted :
    ¬ (Tnum64.topMask 0xff#64).mem 0x100#64 := by
  unfold Tnum64.mem Tnum64.topMask; decide

end LeanNative.Proofs.Passes.Tnum64Proofs
