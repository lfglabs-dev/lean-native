import LeanNative.Proofs.Passes.WordPeepholeRules

/-!
# WordPeephole fact maintenance (`LeanNative.Proofs.Passes.WordPeepholeFacts`)

`FactsSound wenv env` (part 1) is preserved by every fact update `peepholeCode` performs
when the optimized environment binds a variable:

* `factsSound_erase`: `eraseFact wenv x` stays sound after `env.bind x v`, for any `v`;
* `factsSound_bind`: `bindFact wenv x f` is sound after `env.bind x v` when `f` holds for `x`
  in the new environment (needed only if `factSafeForDst x f`, the case where it is kept);
* `factHolds_copy`: the copy rule's propagation of `src`'s fact to `dst`;
* `factHolds_lit`, `factHolds_bxor`, `factHolds_not`, `factHolds_neg`: the facts recorded for
  a word literal, `bxor`, `not` and `neg` results hold.
-/

namespace LeanNative.Proofs.Passes.WordPeepholeRules

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)
open LeanNative.Proofs.Passes.ValNorm (EnvNorm lookup_norm)

theorem lb_ne {env : VarEnv} {x y : VarId} {v : Val} (h : y ≠ x) :
    (env.bind x v).lookup? y = env.lookup? y := by
  rw [lookup_bind]; simp [h]

theorem lb_self {env : VarEnv} {x : VarId} {v : Val} : (env.bind x v).lookup? x = some v := by
  rw [lookup_bind]; simp

theorem mem_eraseFact {wenv : WordEnv} {x : VarId} {p : VarId × WordFact}
    (h : p ∈ eraseFact wenv x) : p ∈ wenv ∧ p.1 ≠ x ∧ factSafeForDst x p.2 = true := by
  unfold eraseFact at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  rcases p with ⟨y, f⟩
  simpa only [Bool.and_eq_true, bne_iff_ne] using And.intro hm hp

theorem factHolds_bind_other {env : VarEnv} {x y : VarId} {v : Val} {f : WordFact}
    (hy : y ≠ x) (hs : factSafeForDst x f = true) (h : FactHolds env y f) :
    FactHolds (env.bind x v) y f := by
  cases f with
  | constWord s bv => simpa [FactHolds, lookup_bind, hy] using h
  | tnum s t =>
    obtain ⟨va, hx, hm⟩ := h
    exact ⟨va, by rw [lb_ne hy]; exact hx, hm⟩
  | xorPair s a b =>
    simp only [factSafeForDst, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, vb, ha, hb, hx⟩ := h
    exact ⟨va, vb, by rw [lb_ne (Ne.symm hs.1)]; exact ha,
      by rw [lb_ne (Ne.symm hs.2)]; exact hb, by rw [lb_ne hy]; exact hx⟩
  | orPair s a b t | andPair s a b t =>
    simp only [factSafeForDst, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, vb, ha, hb, hx, hm⟩ := h
    exact ⟨va, vb, by rw [lb_ne (Ne.symm hs.1)]; exact ha,
      by rw [lb_ne (Ne.symm hs.2)]; exact hb, by rw [lb_ne hy]; exact hx, hm⟩
  | uremOddConst s a d =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, ha, hx, hodd⟩ := h
    exact ⟨va, by rw [lb_ne (Ne.symm hs)]; exact ha,
      by rw [lb_ne hy]; exact hx, hodd⟩
  | shlConst s a k t | lshrConst s a k t =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, ha, hx, hm⟩ := h
    exact ⟨va, by rw [lb_ne (Ne.symm hs)]; exact ha,
      by rw [lb_ne hy]; exact hx, hm⟩
  | deltaSwap s a k mc =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨hv, hmc, va, ha, hx⟩ := h
    exact ⟨hv, hmc, va, by rw [lb_ne (Ne.symm hs)]; exact ha, by rw [lb_ne hy]; exact hx⟩
  | bitNot s a | arithNeg s a | addConst s a _ | andMask s a _ =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, ha, hx⟩ := h
    exact ⟨va, by rw [lb_ne (Ne.symm hs)]; exact ha,
      by rw [lb_ne hy]; exact hx⟩

theorem factsSound_nil (env : VarEnv) : FactsSound [] env := fun _ h => absurd h List.not_mem_nil

theorem factsSound_erase {wenv : WordEnv} {env : VarEnv} {x : VarId} (v : Val)
    (hF : FactsSound wenv env) : FactsSound (eraseFact wenv x) (env.bind x v) := by
  intro p hp
  obtain ⟨hm, hy, hs⟩ := mem_eraseFact hp
  exact factHolds_bind_other hy hs (hF p hm)

/-- Erasing facts without rebinding (e.g. for `cases` binders handled elsewhere) keeps
    soundness, since it only drops facts. -/
theorem factsSound_erase_same {wenv : WordEnv} {env : VarEnv} {x : VarId}
    (hF : FactsSound wenv env) : FactsSound (eraseFact wenv x) env :=
  fun p hp => hF p (mem_eraseFact hp).1

theorem factsSound_bind {wenv : WordEnv} {env : VarEnv} {x : VarId} {v : Val} {f : WordFact}
    (hF : FactsSound wenv env) (hf : factSafeForDst x f = true → FactHolds (env.bind x v) x f) :
    FactsSound (bindFact wenv x f) (env.bind x v) := by
  unfold bindFact
  split
  · rename_i hs
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hf hs
    · exact factsSound_erase v hF p hp
  · exact factsSound_erase v hF

theorem factHolds_lit {env : VarEnv} {x : VarId} {s : ScalarTy} {bv : BitVec 64} :
    FactHolds (env.bind x (evalLit (.word s bv))) x (.constWord s (s.clamp bv)) := by
  simp [FactHolds, lookup_bind, evalLit]

theorem factHolds_word {env : VarEnv} {x : VarId} {s : ScalarTy} {bv : BitVec 64} :
    FactHolds (env.bind x (.word s bv)) x (.constWord s bv) := by
  simp [FactHolds, lookup_bind]

/-- The copy rule hands `src`'s fact to `dst`. -/
theorem factHolds_copy {env : VarEnv} {src dst : VarId} {w : Val} {f : WordFact}
    (hsrc : env.lookup? src = some w) (hf : FactHolds env src f)
    (hs : factSafeForDst dst f = true) : FactHolds (env.bind dst w) dst f := by
  cases f with
  | constWord s bv => simp only [FactHolds] at hf ⊢; rw [lb_self, ← hsrc, hf]
  | tnum s t =>
    obtain ⟨va, hx, hm⟩ := hf
    exact ⟨va, by rw [lb_self, ← hsrc, hx], hm⟩
  | xorPair s a b =>
    simp only [factSafeForDst, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, vb, ha, hb, hx⟩ := hf
    exact ⟨va, vb, by rw [lb_ne (Ne.symm hs.1)]; exact ha,
      by rw [lb_ne (Ne.symm hs.2)]; exact hb, by rw [lb_self, ← hsrc, hx]⟩
  | orPair s a b t | andPair s a b t =>
    simp only [factSafeForDst, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, vb, ha, hb, hx, hm⟩ := hf
    exact ⟨va, vb, by rw [lb_ne (Ne.symm hs.1)]; exact ha,
      by rw [lb_ne (Ne.symm hs.2)]; exact hb, by rw [lb_self, ← hsrc, hx], hm⟩
  | uremOddConst s a d =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, ha, hx, hodd⟩ := hf
    exact ⟨va, by rw [lb_ne (Ne.symm hs)]; exact ha,
      by rw [lb_self, ← hsrc, hx], hodd⟩
  | shlConst s a k t | lshrConst s a k t =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, ha, hx, hm⟩ := hf
    exact ⟨va, by rw [lb_ne (Ne.symm hs)]; exact ha,
      by rw [lb_self, ← hsrc, hx], hm⟩
  | deltaSwap s a k mc =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨hv, hmc, va, ha, hx⟩ := hf
    exact ⟨hv, hmc, va, by rw [lb_ne (Ne.symm hs)]; exact ha, by rw [lb_self, ← hsrc, hx]⟩
  | bitNot s a | arithNeg s a | addConst s a _ | andMask s a _ =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, ha, hx⟩ := hf
    exact ⟨va, by rw [lb_ne (Ne.symm hs)]; exact ha,
      by rw [lb_self, ← hsrc, hx]⟩

theorem factHolds_bxor {env : VarEnv} {a b dst : VarId} {s : ScalarTy} {vs : List Val} {v : Val}
    {h : Heap} (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.bxor s) vs h = some v)
    (hs : factSafeForDst dst (.xorPair s a b) = true) :
    FactHolds (env.bind dst v) dst (.xorPair s a b) := by
  simp only [factSafeForDst, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst hOp
  exact ⟨x, y, by rw [lb_ne (Ne.symm hs.1)]; exact ha,
    by rw [lb_ne (Ne.symm hs.2)]; exact hb, by rw [lb_self]⟩

theorem factHolds_not {env : VarEnv} {a dst : VarId} {s : ScalarTy} {vs : List Val} {v : Val}
    {h : Heap} (hA : [a].mapM env.lookup? = some vs) (hOp : evalPrimOp (.not s) vs h = some v)
    (hs : factSafeForDst dst (.bitNot s a) = true) :
    FactHolds (env.bind dst v) dst (.bitNot s a) := by
  simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
  obtain ⟨va, r, ha, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some hA
  simp at hr; subst hr
  obtain ⟨x, rfl⟩ := inv_word1 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst hOp
  exact ⟨x, by rw [lb_ne (Ne.symm hs)]; exact ha, by rw [lb_self]⟩

theorem factHolds_neg {env : VarEnv} {a dst : VarId} {s : ScalarTy} {vs : List Val} {v : Val}
    {h : Heap} (hA : [a].mapM env.lookup? = some vs) (hOp : evalPrimOp (.neg s) vs h = some v)
    (hs : factSafeForDst dst (.arithNeg s a) = true) :
    FactHolds (env.bind dst v) dst (.arithNeg s a) := by
  simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
  obtain ⟨va, r, ha, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some hA
  simp at hr; subst hr
  obtain ⟨x, rfl⟩ := inv_word1 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst hOp
  exact ⟨x, by rw [lb_ne (Ne.symm hs)]; exact ha, by rw [lb_self]⟩

theorem factHolds_addConst {w : WordEnv} {env : VarEnv} {a b dst : VarId} {s : ScalarTy}
    {vs : List Val} {v : Val} {h : Heap} {c : BitVec 64}
    (hF : FactsSound w env) (hN : EnvNorm env) (hc : lookupConst? w b s = some c)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.add s) vs h = some v)
    (hs : factSafeForDst dst (.addConst s a c) = true) :
    FactHolds (env.bind dst v) dst (.addConst s a c) := by
  simp only [factSafeForDst, bne_iff_ne] at hs
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have hc' := (lookupConst_sound hF hb hc).trans (lookup_norm hN hb)
  subst c
  simp [evalPrimOp] at hOp; subst v
  exact ⟨x, (lb_ne (Ne.symm hs)).trans ha, lb_self⟩

theorem factHolds_andMask {w : WordEnv} {env : VarEnv} {a b dst : VarId} {s : ScalarTy}
    {vs : List Val} {v : Val} {h : Heap} {m : BitVec 64}
    (hF : FactsSound w env) (hN : EnvNorm env) (hm : lookupConst? w b s = some m)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.band s) vs h = some v)
    (hs : factSafeForDst dst (.andMask s a m) = true) :
    FactHolds (env.bind dst v) dst (.andMask s a m) := by
  simp only [factSafeForDst, bne_iff_ne] at hs
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have hm' := (lookupConst_sound hF hb hm).trans (lookup_norm hN hb)
  subst m
  simp [evalPrimOp] at hOp; subst v
  exact ⟨x, (lb_ne (Ne.symm hs)).trans ha, lb_self⟩

theorem factHolds_bandTnum {w : WordEnv} {env : VarEnv} {a b dst : VarId} {s : ScalarTy}
    {vs : List Val} {v : Val} {h : Heap} (hF : FactsSound w env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.band s) vs h = some v) :
    FactHolds (env.bind dst v) dst
      (.tnum s (((lookupTnum w a s).and (lookupTnum w b s)).clamp s.mask64)) := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst v
  exact ⟨s.clamp (x &&& y), lb_self,
    Tnum64Proofs.clamp_mem s.mask64
      (Tnum64Proofs.and_mem (lookupTnum_sound_norm hF hN ha) (lookupTnum_sound_norm hF hN hb))⟩

theorem factHolds_andPair {w : WordEnv} {env : VarEnv} {a b dst : VarId} {s : ScalarTy}
    {vs : List Val} {v : Val} {h : Heap} (hF : FactsSound w env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.band s) vs h = some v)
    (hs : factSafeForDst dst (.andPair s a b (((lookupTnum w a s).and (lookupTnum w b s)).clamp s.mask64)) = true) :
    FactHolds (env.bind dst v) dst
      (.andPair s a b (((lookupTnum w a s).and (lookupTnum w b s)).clamp s.mask64)) := by
  simp only [factSafeForDst, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst v
  exact ⟨x, y, by rw [lb_ne (Ne.symm hs.1)]; exact ha,
    by rw [lb_ne (Ne.symm hs.2)]; exact hb, lb_self,
    Tnum64Proofs.clamp_mem s.mask64
      (Tnum64Proofs.and_mem (lookupTnum_sound_norm hF hN ha) (lookupTnum_sound_norm hF hN hb))⟩

theorem factHolds_uremOddConst {w : WordEnv} {env : VarEnv} {a b dst : VarId} {s : ScalarTy}
    {vs : List Val} {v : Val} {h : Heap} {cb : BitVec 64}
    (hF : FactsSound w env) (hc : lookupConst? w b s = some cb)
    (hodd_chk : LeanNative.Analysis.ModularDiv.isNontrivialOddDiv64 s cb = true)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.urem s) vs h = some v)
    (hs : factSafeForDst dst (.uremOddConst s a cb) = true) :
    FactHolds (env.bind dst v) dst (.uremOddConst s a cb) := by
  simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have hcb_eq : cb = s.clamp y := lookupConst_sound hF hb hc
  have hodd : (s.clamp cb).toNat % 2 = 1 := by
    unfold LeanNative.Analysis.ModularDiv.isNontrivialOddDiv64 at hodd_chk
    simp only [Bool.and_eq_true, beq_iff_eq] at hodd_chk
    exact hodd_chk.1.2
  have hcl_eq : s.clamp cb = s.clamp y := by rw [hcb_eq, WordClamp.clamp_idem]
  have hne0 : (s.clamp y == 0#64) = false := by
    rw [← hcl_eq]
    apply beq_false_of_ne
    intro h0
    rw [h0] at hodd
    simp at hodd
  simp only [evalPrimOp, sty_beq_self, Bool.and_self, ↓reduceIte, hne0, Bool.false_eq_true,
    Option.some.injEq] at hOp
  subst v
  rw [← hcl_eq]
  exact ⟨x, by rw [lb_ne (Ne.symm hs)]; exact ha, lb_self, hodd⟩

theorem factHolds_borTnum {w : WordEnv} {env : VarEnv} {a b dst : VarId} {s : ScalarTy}
    {vs : List Val} {v : Val} {h : Heap} (hF : FactsSound w env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.bor s) vs h = some v) :
    FactHolds (env.bind dst v) dst
      (.tnum s (((lookupTnum w a s).or (lookupTnum w b s)).clamp s.mask64)) := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst v
  exact ⟨s.clamp (x ||| y), lb_self,
    Tnum64Proofs.clamp_mem s.mask64
      (Tnum64Proofs.or_mem (lookupTnum_sound_norm hF hN ha) (lookupTnum_sound_norm hF hN hb))⟩

theorem factHolds_orPair {w : WordEnv} {env : VarEnv} {a b dst : VarId} {s : ScalarTy}
    {vs : List Val} {v : Val} {h : Heap} (hF : FactsSound w env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.bor s) vs h = some v)
    (hs : factSafeForDst dst (.orPair s a b (((lookupTnum w a s).or (lookupTnum w b s)).clamp s.mask64)) = true) :
    FactHolds (env.bind dst v) dst
      (.orPair s a b (((lookupTnum w a s).or (lookupTnum w b s)).clamp s.mask64)) := by
  simp only [factSafeForDst, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst v
  exact ⟨x, y, by rw [lb_ne (Ne.symm hs.1)]; exact ha,
    by rw [lb_ne (Ne.symm hs.2)]; exact hb, lb_self,
    Tnum64Proofs.clamp_mem s.mask64
      (Tnum64Proofs.or_mem (lookupTnum_sound_norm hF hN ha) (lookupTnum_sound_norm hF hN hb))⟩

theorem factHolds_lshrTnum {w : WordEnv} {env : VarEnv} {a b dst : VarId} {s : ScalarTy}
    {vs : List Val} {v : Val} {h : Heap} {cb : BitVec 64}
    (hF : FactsSound w env) (hN : EnvNorm env) (hc : lookupConst? w b s = some cb)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.lshr s) vs h = some v) :
    FactHolds (env.bind dst v) dst
      (.tnum s (((lookupTnum w a s).lshrConst (cb &&& s.shiftMask64).toNat).clamp s.mask64)) := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have hc' := (lookupConst_sound hF hb hc).trans (lookup_norm hN hb)
  subst cb
  simp [evalPrimOp] at hOp; subst v
  refine ⟨_, lb_self, ?_⟩
  rw [lookup_norm hN ha, ← BitVec.toNat_and]
  exact Tnum64Proofs.clamp_mem s.mask64 (Tnum64Proofs.lshrConst_mem _ (lookupTnum_sound_norm hF hN ha))

theorem factHolds_shlTnum {w : WordEnv} {env : VarEnv} {a b dst : VarId} {s : ScalarTy}
    {vs : List Val} {v : Val} {h : Heap} {cb : BitVec 64}
    (hF : FactsSound w env) (hN : EnvNorm env) (hc : lookupConst? w b s = some cb)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.shl s) vs h = some v) :
    FactHolds (env.bind dst v) dst
      (.tnum s ((lookupTnum w a s).shlConst s.mask64 (cb &&& s.shiftMask64).toNat)) := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have hc' := (lookupConst_sound hF hb hc).trans (lookup_norm hN hb)
  subst cb
  simp [evalPrimOp] at hOp; subst v
  refine ⟨_, lb_self, ?_⟩
  rw [lookup_norm hN ha, ← BitVec.toNat_and]
  exact Tnum64Proofs.shlConst_mem s.mask64 _ (lookupTnum_sound_norm hF hN ha)

theorem factHolds_shlConst {w : WordEnv} {env : VarEnv} {a b dst : VarId} {s : ScalarTy}
    {vs : List Val} {v : Val} {h : Heap} {cb : BitVec 64}
    (hF : FactsSound w env) (hN : EnvNorm env) (hc : lookupConst? w b s = some cb)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.shl s) vs h = some v)
    (hs : factSafeForDst dst
      (.shlConst s a (cb &&& s.shiftMask64).toNat
        ((lookupTnum w a s).shlConst s.mask64 (cb &&& s.shiftMask64).toNat)) = true) :
    FactHolds (env.bind dst v) dst
      (.shlConst s a (cb &&& s.shiftMask64).toNat
        ((lookupTnum w a s).shlConst s.mask64 (cb &&& s.shiftMask64).toNat)) := by
  simp only [factSafeForDst, bne_iff_ne] at hs
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have hc' := lookupConst_sound hF hb hc
  subst cb
  simp only [evalPrimOp, sty_beq_self, Bool.and_self, ↓reduceIte, Option.some.injEq] at hOp
  subst v
  have hsh : s.clamp (s.clamp x <<< (s.clamp y &&& s.shiftMask64).toNat) =
      s.clamp (s.clamp x <<< (y &&& s.shiftMask64)) := by
    rw [WordClamp.shiftMask_and_mask, ← BitVec.shiftLeft_eq']
  refine ⟨x, (lb_ne (Ne.symm hs)).trans ha, ?_, ?_⟩
  · rw [hsh]; exact lb_self
  · rw [lookup_norm hN ha, WordClamp.shiftMask_and_mask]
    exact Tnum64Proofs.shlConst_mem s.mask64 _ (lookupTnum_sound_norm hF hN ha)

theorem factHolds_lshrConst {w : WordEnv} {env : VarEnv} {a b dst : VarId} {s : ScalarTy}
    {vs : List Val} {v : Val} {h : Heap} {cb : BitVec 64}
    (hF : FactsSound w env) (hN : EnvNorm env) (hc : lookupConst? w b s = some cb)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.lshr s) vs h = some v)
    (hs : factSafeForDst dst
      (.lshrConst s a (cb &&& s.shiftMask64).toNat
        (((lookupTnum w a s).lshrConst (cb &&& s.shiftMask64).toNat).clamp s.mask64)) = true) :
    FactHolds (env.bind dst v) dst
      (.lshrConst s a (cb &&& s.shiftMask64).toNat
        (((lookupTnum w a s).lshrConst (cb &&& s.shiftMask64).toNat).clamp s.mask64)) := by
  simp only [factSafeForDst, bne_iff_ne] at hs
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have hc' := lookupConst_sound hF hb hc
  subst cb
  simp only [evalPrimOp, sty_beq_self, Bool.and_self, ↓reduceIte, Option.some.injEq] at hOp
  subst v
  have hsh : s.clamp (s.clamp x >>> (s.clamp y &&& s.shiftMask64).toNat) =
      s.clamp (s.clamp x >>> (y &&& s.shiftMask64)) := by
    rw [WordClamp.shiftMask_and_mask, ← BitVec.ushiftRight_eq']
  refine ⟨x, (lb_ne (Ne.symm hs)).trans ha, ?_, ?_⟩
  · rw [hsh]; exact lb_self
  · rw [lookup_norm hN ha, WordClamp.shiftMask_and_mask]
    exact Tnum64Proofs.clamp_mem s.mask64 (Tnum64Proofs.lshrConst_mem _ (lookupTnum_sound_norm hF hN ha))

end LeanNative.Proofs.Passes.WordPeepholeRules
