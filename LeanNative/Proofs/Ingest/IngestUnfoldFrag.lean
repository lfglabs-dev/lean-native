import LeanNative.Semantics.LCNFEval
import LeanNative.Semantics.ScalarLayout
import LeanNative.Proofs.Ingest.IngestUnfold

/-!
# Track C (stream C4): `InFragment` unfolding and padding agreement

Fuel monotonicity / unfolding for the checked fragment predicate `inFragAux` (C1, `LCNFEval`), and the
agreement of the constructor scalar area of the semantics (`LCNFEval.ctorScalarArea`) with the bytes of
ingest's `ctorPaddingTys` (the `ctorFields` padding, `haveBytes = 0`).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure LeanNative.Semantics.ScalarLayout

/-! ## Padding: ingest's slots (`ctorPaddingTys`) lay out as the semantics' area (`ctorScalarArea`) -/

/-- Greedy padding slots for `n` bytes, laid out, are `n` zero bytes. -/
theorem layout_scalarPadding : ∀ (f n : Nat), n ≤ f →
    layoutScalars ((scalarPaddingTys f n).map (·, 0#64)) = List.replicate n (ScalarTy.i8, 0#64)
  | 0, n, h => by obtain rfl : n = 0 := by omega
                  rfl
  | f + 1, n, h => by
    by_cases hn : n = 0
    · subst hn; simp [scalarPaddingTys]
    · have key : ∀ s : ScalarTy, slotBytes (s, 0#64) = List.replicate s.byteSize (ScalarTy.i8, 0#64) →
          0 < s.byteSize → s.byteSize ≤ n →
          layoutScalars ((s :: scalarPaddingTys f (n - s.byteSize)).map (·, 0#64)) =
            List.replicate n (ScalarTy.i8, 0#64) := by
        intro s hs h0 hle
        rw [List.map_cons, layout_cons, hs, layout_scalarPadding f _ (by omega), List.replicate_append_replicate]
        congr 1; omega
      simp only [scalarPaddingTys, hn, ↓reduceIte, ge_iff_le, beq_iff_eq]
      split
      · exact key .i64 (by decide) (by decide) (by simpa [ScalarTy.byteSize])
      · split
        · exact key .i32 (by decide) (by decide) (by simpa [ScalarTy.byteSize])
        · split
          · exact key .i16 (by decide) (by decide) (by simpa [ScalarTy.byteSize])
          · exact key .i8 (by decide) (by decide) (by simp [ScalarTy.byteSize]; omega)

/-- With no explicit scalar arguments (`haveBytes = 0`), the zero slots ingest allocates are, as bytes, the
    scalar area the semantics gives the cell. -/
theorem layout_ctorPadding (c : Lean.Compiler.LCNF.CtorInfo) :
    layoutScalars ((ctorPaddingTys c 0).map (·, 0#64)) = ctorScalarArea c := by
  have hu : ∀ n, layoutScalars (List.replicate n (ScalarTy.usize, 0#64)) = List.replicate n (ScalarTy.usize, 0#64) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, layout_cons, ih]; rfl
  simp only [ctorPaddingTys, beq_self_eq_true, ↓reduceIte, ctorScalarArea, List.map_append, List.map_replicate,
    layout_append, hu, layout_scalarPadding _ _ (Nat.le_refl _)]

/-! ## `inFragAux`: fuel monotonicity -/

theorem inFragAux_succ : ∀ (n : Nat) (toks : List FVarId) (c : Lean.Compiler.LCNF.Code .impure),
    inFragAux n toks c = true → inFragAux (n + 1) toks c = true
  | 0, _, _, h => by simp [inFragAux] at h
  | n + 1, toks, c, h => by
    have ih := inFragAux_succ n
    cases c with
    | «let» d k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | jp fd k =>
      obtain ⟨_, _, _, _, body⟩ := fd
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨ih _ _ h.1, ih _ _ h.2⟩
    | jmp _ _ => simpa [inFragAux] using h
    | cases cs =>
      obtain ⟨_, _, x, alts⟩ := cs
      simp only [inFragAux, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.1, fun a ha => ih _ _ (h.2 a ha)⟩
    | «return» _ => simpa [inFragAux] using h
    | unreach _ => simp [inFragAux]
    | oset _ _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | uset _ _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | sset _ _ _ _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | setTag _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | inc _ _ _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | dec _ _ _ _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | del _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | «fun» _ _ _ => simp [inFragAux] at h

theorem inFragAux_mono {n m : Nat} (hnm : n ≤ m) {toks : List FVarId} {c : Lean.Compiler.LCNF.Code .impure}
    (h : inFragAux n toks c = true) : inFragAux m toks c = true := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact inFragAux_succ _ _ _ ih

/-! ## `inFragAux`: per-construct unfolding (the shapes the soundness induction consumes) -/

theorem inFrag_let {n : Nat} {toks} {d : Lean.Compiler.LCNF.LetDecl .impure} {k}
    (h : inFragAux (n + 1) toks (.let d k) = true) :
    letValueOK toks d.type d.value = true ∧
      inFragAux n (if isResetValue d.value then d.fvarId :: toks else toks) k = true := by
  simpa [inFragAux] using h

theorem inFrag_jp {n : Nat} {toks} {jpFv bn params ty body k}
    (h : inFragAux (n + 1) toks (.jp (.mk jpFv bn params ty body) k) = true) :
    inFragAux n toks body = true ∧ inFragAux n toks k = true := by
  simpa [inFragAux] using h

theorem inFrag_cases {n : Nat} {toks} {tn rt x alts}
    (h : inFragAux (n + 1) toks (.cases (.mk tn rt x alts)) = true) :
    tokFree toks x = true ∧ ∀ alt ∈ alts.toList, inFragAux n toks alt.getCode = true := by
  simp only [inFragAux, Bool.and_eq_true, List.all_eq_true] at h
  exact h

theorem inFrag_inc {n : Nat} {toks} {y m ch p k}
    (h : inFragAux (n + 1) toks (.inc y m ch p k) = true) :
    p = false ∧ tokFree toks y = true ∧ inFragAux n toks k = true := by
  simp [inFragAux] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem inFrag_dec {n : Nat} {toks} {y m ch p objs k}
    (h : inFragAux (n + 1) toks (.dec y m ch p objs k) = true) :
    p = false ∧ m = 1 ∧ (objs = none ∨ ch = false ∧ tokFree toks y = true) ∧ inFragAux n toks k = true := by
  simp [inFragAux] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem inFrag_del {n : Nat} {toks} {y k}
    (h : inFragAux (n + 1) toks (.del y k) = true) :
    tokFree toks y = true ∧ inFragAux n toks k = true := by
  simpa [inFragAux] using h

theorem inFrag_fun {n : Nat} {toks} {fd k pf} : inFragAux n toks (.fun fd k pf) = false := by
  cases n <;> simp [inFragAux]

/-- Fragment code never contains `pap` (closures are phase 2). -/
theorem letValueOK_pap {toks ty fn args pf} : letValueOK toks ty (.pap fn args pf) = false := rfl

end LeanNative.Proofs.Ingest
