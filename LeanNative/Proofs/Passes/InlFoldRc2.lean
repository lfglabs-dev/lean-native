import LeanNative.Proofs.Passes.InlFoldRc1

/-!
# `cases` folding refines every reuse-free module (`InlFoldRc2`)

`InlineFoldSim.fold_modRefines` needs `RcFree` (no `rcDec`, no `reuse`). `foldCasesCode` drops every
constructor fact at `rcDec src n` (`n ≠ 0`), so `rcDec` is harmless: the remaining literal facts do
not mention the heap, and `rcDec src 0` leaves the heap unchanged. Only in-place `reuse` stays
excluded. So:

* **`fold_closed`**: the folding simulation for reuse-free code, also with an unchecked `copy` (`LaxEval`);
  `fold_simR` is the case of `OmniEval`.
* **`fold_modRefinesR`**: `foldModule m` refines every `ReuseFree` module (normalizing oracle,
  normalized entry).
-/

namespace LeanNative.Proofs.Passes.InlFoldRc

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.InlineFrag
open LeanNative.Proofs.Passes.InlineFold
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Lax
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

theorem kvalid_kOpE {ev : OpEval} (hev : CopyOnly ev) {kenv : KnownEnv} {env : VarEnv} {h : Heap}
    (hK : KValid kenv env h) {dst : VarId} {op : PrimOp} {args : List VarId} {argVals : List Val} {v : Val}
    (hm : args.mapM env.lookup? = some argVals) (he : ev op argVals h = some v) :
    KValid (kOp kenv dst op args) (env.bind dst v) h := by
  rcases hev.2 he with he | ⟨rfl, rfl⟩
  · exact kvalid_kOp hK hm he
  · unfold kOp
    split
    · obtain ⟨w, ws, hw, -, hvs⟩ := mapM_cons_some hm
      cases hvs; exact kvalid_copy hK hw
    · exact kvalid_erase_bind hK dst v

/-- What the folding simulation proves for one evaluation; the result is also normalized. -/
def FMotive (ev : OpEval) (progO : ProgEnv) : Rel := fun env J h c Q =>
  ∀ (kenv : KnownEnv) (J' : JPEnv), reuseFreeCode c = true → EnvNorm env → JpsNorm J → HeapNorm h →
    KValid kenv env h → FJpsRelR J J' →
    Eval ev progO env J' h (foldCasesCode kenv c) (fun v h => Q v h ∧ ValNorm v ∧ HeapNorm h)

/-- **The folding simulation**, for every `CopyOnly` primitive evaluation. -/
theorem fold_closed {ev : OpEval} (hev : CopyOnly ev) {progR progO : ProgEnv} (hX : progO.extCall = progR.extCall)
    (hPR : ∀ d ∈ progR.decls, reuseFreeCode d.body = true)
    (hFind : ∀ fn d, progR.decls.find? (·.name == fn) = some d →
      ∃ d', progO.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        d'.body = foldCasesCode [] d.body)
    (hNone : ∀ fn, progR.decls.find? (·.name == fn) = none → progO.decls.find? (·.name == fn) = none)
    (hExtN : ExtNorm progO) : Closed ev progR (FMotive ev progO) := by
  have hC := eval_closed ev progO
  intro env jps h c Q hs kenv J' hrc hN hJ hH hK hR
  cases c <;> simp only [Step] at hs
  case ret => obtain ⟨v, hx, hwf, hQ⟩ := hs; exact hC.ret hx hwf ⟨hQ, lookup_norm hN hx, hH⟩
  case letLit =>
    exact hC.letLit (hs _ J' hrc (bind_norm hN (evalLit_norm _)) hJ hH (kvalid_lit hK _ _) hR)
  case letOp =>
    obtain ⟨vs, v, hArgs, hOp, ih⟩ := hs
    rw [foldCasesCode_letOp]
    refine hC.letOp hArgs hOp (ih _ J' hrc (bind_norm hN ?_) hJ hH (kvalid_kOpE hev hK hArgs hOp) hR)
    rcases hev.2 hOp with hOp | ⟨-, rfl⟩
    · exact evalPrimOp_norm (mapM_norm hN hArgs) hH hOp
    · exact mapM_norm hN hArgs v List.mem_cons_self
  case alloc =>
    obtain ⟨ovs, sps, v, h', hOb, hSc, hAl, ih⟩ := hs
    obtain ⟨hv, hH'⟩ := heapAlloc_norm hH (mapM_norm hN hOb) hAl
    exact hC.alloc hOb hSc hAl (ih _ J' hrc (bind_norm hN hv) hJ hH' (kvalid_alloc hK hN hOb hSc hAl) hR)
  case reuse => simp [reuseFreeCode] at hrc
  case rcInc =>
    obtain ⟨v, h', hSrc, hInc, ih⟩ := hs
    exact hC.rcInc hSrc hInc (ih kenv J' hrc hN hJ (heapRcInc_norm hH hInc)
      (kvalid_heapPres hK (heapPres_rcInc hInc)) hR)
  case rcDec s n k =>
    obtain ⟨v, h', hSrc, hDec, ih⟩ := hs
    simp only [reuseFreeCode] at hrc
    simp only [foldCasesCode]
    refine hC.rcDec hSrc hDec (ih _ J' hrc hN hJ (heapRcDec_norm hH hDec) ?_ hR)
    split
    · rename_i hn
      have hn' : n = 0 := beq_iff_eq.mp hn
      subst hn'
      have hh : h' = h := by
        unfold heapRcDec at hDec
        cases v <;> simp only [heapRcDecAux] at hDec <;> split at hDec <;> simp_all
      subst hh; exact hK
    · exact kvalid_clear (fun p hp => hK p (mem_eraseKnown hp).1) h'
  case call dst ty fn args k =>
    obtain ⟨vs, Qmid, hArgs, hCall, ihK⟩ := hs
    have hk : ∀ v hMid, Qmid v hMid ∧ ValNorm v ∧ HeapNorm hMid → Eval ev progO (env.bind dst v) J' hMid _ _ :=
      fun v hMid hq => ihK v hMid hq.1 _ J' hrc (bind_norm hN hq.2.1) hJ hq.2.2 (kvalid_clear
        (kvalid_foldl_erase (L := dst :: args) hK (fun y hy => by
          rw [lookup_bind]; simp [show y ≠ dst from fun e => hy (e ▸ List.mem_cons_self)])) hMid) hR
    rcases hCall with ⟨d, ce, hFn, hBind, ihBody⟩ | ⟨hNoFn, hExtC⟩
    · obtain ⟨d', hd', hp, hb⟩ := hFind fn d hFn
      have hcN := bindParamList_norm (mapM_norm hN hArgs) (fun _ h => by simp at h) hBind
      exact hC.callInternal hArgs hd' (by rw [hp]; exact hBind) (by
        rw [hb]; exact ihBody [] [] (hPR d (List.mem_of_find?_eq_some hFn)) hcN trivial hH (kvalid_nil _ _) trivial) hk
    · exact hC.callExtern hArgs (hNone fn hNoFn)
        (hExtN _ _ _ _ (by rw [hX]; exact hExtC) (mapM_norm hN hArgs) hH) hk
  case cases scrut alts default? =>
    obtain ⟨scrutVal, env', branch, hScrut, hMatch, ih⟩ := hs
    simp only [reuseFreeCode, Bool.and_eq_true] at hrc
    have hN' := matchCases_norm hN hH hMatch
    have hKept : Eval ev progO env J' h
        (.cases scrut (foldCasesAltList kenv alts) (foldCasesOpt kenv default?))
        (fun v h => Q v h ∧ ValNorm v ∧ HeapNorm h) := by
      obtain ⟨K', hK', hrb, hM'⟩ := matchCases_foldR hK hMatch hrc.1 hrc.2
      exact hC.cases hScrut hM' (ih K' J' hrb hN' hJ hH hK' hR)
    simp only [foldCasesCode]
    split
    · rename_i l hl
      split
      · rename_i f hf
        have hv := hK _ (lookupKnown_mem hl)
        simp only [FactOK] at hv
        rw [hScrut] at hv; cases hv
        obtain ⟨K', hK', hrb, rfl, rfl⟩ := resolveLit_simR hK hMatch hrc.1 hrc.2 hf
        exact ih K' J' hrb hN' hJ hH hK' hR
      · exact hKept
    · rename_i tag objs scs hl
      split
      · rename_i f hf
        have hv := hK _ (lookupKnown_mem hl)
        obtain ⟨a, o, h1, -, h3, h4, h5, h6, h7, h8⟩ := hv
        rw [hScrut] at h1; cases h1
        obtain ⟨K', hK', hrb, hT⟩ := resolveCtor_simR hev hC (J := J') hK h3 h4 h5 h6 h7 h8
          hMatch hrc.1 hrc.2 hf
        exact hT _ (ih K' J' hrb hN' hJ hH hK' hR)
      · exact hKept
    · exact hKept
  case jp id params body k =>
    simp only [reuseFreeCode, Bool.and_eq_true] at hrc
    simp only [foldCasesCode]
    refine hC.jp (hs kenv _ hrc.2 hN ⟨⟨hN, hJ⟩, jpsNorm_filter _ hJ⟩ hH hK ⟨?_, fjpsRelR_filter id hR⟩)
    exact ⟨rfl, rfl, rfl, hR, hrc.1, _, rfl, litK_jp hK params⟩
  case jmp id args =>
    obtain ⟨vs, ps, cap, cj, b, env', hArgs, hJp, hBind, ih⟩ := hs
    obtain ⟨⟨i', ps', cap', cj', b'⟩, he2, rfl, rfl, rfl, hcj, hrb, K, rfl, hLK⟩ := fjpsRelR_find id hR hJp
    have he := jpsNorm_find hJ hJp
    simp only [JPEntryNorm] at he
    exact hC.jmp hArgs he2 hBind (ih K _ hrb (bindParamList_norm (mapM_norm hN hArgs) he.1 hBind)
      ⟨⟨he.1, he.2⟩, jpsNorm_filter _ he.2⟩ hH (kvalid_jmp h hLK hBind)
      ⟨⟨rfl, rfl, rfl, hcj, hrb, K, rfl, hLK⟩, fjpsRelR_filter _ hcj⟩)
  case guard =>
    obtain ⟨b, hG, ih⟩ := hs
    simp only [reuseFreeCode, Bool.and_eq_true] at hrc
    refine hC.guard b hG ?_
    cases b
    · exact ih kenv J' hrc.2 hN hJ hH hK hR
    · exact ih kenv J' hrc.1 hN hJ hH hK hR

/-- `fold_closed` for `OmniEval`. -/
theorem fold_simR {progR progO : ProgEnv} (hX : progO.extCall = progR.extCall)
    (hPR : ∀ d ∈ progR.decls, reuseFreeCode d.body = true)
    (hFind : ∀ fn d, progR.decls.find? (·.name == fn) = some d →
      ∃ d', progO.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        d'.body = foldCasesCode [] d.body)
    (hNone : ∀ fn, progR.decls.find? (·.name == fn) = none → progO.decls.find? (·.name == fn) = none)
    (hExtN : ExtNorm progO) {env : VarEnv} {J : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hE : OmniEval progR env J h c Q) :
    ∀ (kenv : KnownEnv) (J' : JPEnv), reuseFreeCode c = true → EnvNorm env → JpsNorm J → HeapNorm h →
      KValid kenv env h → FJpsRelR J J' → OmniEval progO env J' h (foldCasesCode kenv c) Q := by
  intro kenv J' hrc hN hJ hH hK hR
  exact (eval_iff.mp (eval_iff.mpr hE _ (fold_closed copyOnly_prim hX hPR hFind hNone hExtN) kenv J' hrc hN hJ hH hK
    hR)).mono fun _ _ hq => hq.1

/-! ## Module level -/

def foldDecl (d : Decl) : Decl := { d with body := foldCasesCode [] d.body }

def foldModule (m : Module) : Module := { m with decls := m.decls.map foldDecl }

/-- Normalized entry environment and heap. -/
def foldAdm : DeclAdmitted := fun _ _ _ env h => EnvNorm env ∧ HeapNorm h

theorem find_foldModule {m : Module} {fn : String} :
    (foldModule m).decls.find? (·.name == fn) = (m.decls.find? (·.name == fn)).map foldDecl := by
  simp only [foldModule, List.find?_map]
  rfl

/-- **`cases` folding refines every reuse-free module** (normalizing oracle). -/
theorem fold_modRefinesR {ext : ExtOracle} (hN : ∀ m, ExtNorm (progOf ext m)) (m : Module)
    (hm : ReuseFree m) : ModRefines ext foldAdm m (foldModule m) := by
  intro fn d hd
  refine ⟨foldDecl d, by rw [find_foldModule, hd]; rfl, rfl, ?_⟩
  rintro roots env h Q ⟨hEN, hHN⟩ _ hE
  refine fold_simR (progR := progOf ext m) (progO := progOf ext (foldModule m)) rfl hm
    (fun fn' d' hd' => ⟨foldDecl d', by simp only [progOf] at hd' ⊢; rw [find_foldModule, hd']; rfl, rfl, rfl⟩)
    (fun fn' h' => by simp only [progOf] at h' ⊢; rw [find_foldModule, h']; rfl)
    (hN _) hE [] [] (hm d (List.mem_of_find?_eq_some hd)) hEN trivial hHN (kvalid_nil _ _) trivial

end LeanNative.Proofs.Passes.InlFoldRc
