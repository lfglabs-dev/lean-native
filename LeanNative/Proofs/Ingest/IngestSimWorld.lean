import LeanNative.Proofs.Ingest.IngestSimTyped
import LeanNative.Proofs.Ingest.IngestSimCallLocal

/-!
# World tokens in the main simulation (`LeanNative.Proofs.Ingest.IngestSimWorld`)

Ingest drops a world parameter by the parameter's type. At a jump, and at a call of a callee that is not in the table, it
drops a world argument by the argument's type (`stripWorldArgs`). The lemmas here say when the two agree. At a call of a
tabled callee it drops arguments by the callee's `keep` (`keepVals_eq_eraseWorld`).

* `CexWorld.callWorldMatch_of_fitW`: the class check `argsFitW` gives `CallWorldMatch`.
* `callWorldMatch_of_mapM`: so does the check of a jump, which asks for equal classes.
* `strip_args_erase`: then the lowered call or jump passes `eraseWorld ps vs`.
* `worldParamsVoid_of_cls`: parameters that have a class satisfy `WorldParamsVoid`.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

namespace CexWorld

def argsFitW : List (Option TCls) → List TCls → Bool
  | [], [] => true
  | some a :: as, c :: cs => (c == .void) == (a == .void) && (c == .void || a == c) && argsFitW as cs
  | _, _ => false

theorem argsFitW_fit : ∀ (as : List (Option TCls)) (cs : List TCls), argsFitW as cs = true → argsFit as cs = true
  | [], [], _ => rfl
  | some a :: as, c :: cs, h => by
    simp only [argsFitW, Bool.and_eq_true] at h
    simp only [argsFit, Bool.and_eq_true]
    exact ⟨h.1, argsFitW_fit as cs h.2⟩
  | none :: _, _ :: _, h => by simp [argsFitW] at h
  | [], _ :: _, h => by simp [argsFitW] at h
  | _ :: _, [], h => by simp [argsFitW] at h

theorem isWorldParam_of_cls {p : Lean.Compiler.LCNF.Param .impure} {c : TCls} (h : tclsOf? p.type = some c) :
    isWorldParam p = (c == .void) := by
  obtain ⟨t, ht, hc⟩ := classify_of_tclsOf h
  subst hc
  unfold isWorldParam
  rw [ht]
  cases t <;> rfl

theorem world_iff (t : LNIRType) (c : TCls) (h : ((c == .void) == (lnirCls t == .void)) = true) :
    (t == .unit) = (c == .void) := by
  cases t <;> cases c <;> first | rfl | (simp [lnirCls] at h) | (revert h; decide)

theorem world_erased {ctx : IngestCtx} (c : TCls) (h : ((c == .void) == (TCls.obj == .void)) = true) :
    argWorld ctx .erased = (c == .void) := by
  cases c <;> simp_all [argWorld]

theorem callWorldMatch_of_fitW {ctx : IngestCtx} {Γ : TEnv} (hT : CtxTyped ctx Γ) :
    ∀ (args : List (Lean.Compiler.LCNF.Arg .impure)) (ps : List (Lean.Compiler.LCNF.Param .impure))
      (cs : List TCls), paramCls? ps = some cs → argsFitW (args.map (argCls Γ)) cs = true →
      CallWorldMatch ctx args ps
  | [], [], _, _, _ => rfl
  | a :: as, p :: ps, cs, hp, hf => by
    simp only [paramCls?, List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hp
    obtain ⟨c, hc, cs', hcs', rfl⟩ := hp
    simp only [List.map_cons] at hf
    have ih := callWorldMatch_of_fitW hT as ps cs' hcs'
    unfold CallWorldMatch at ih ⊢
    simp only [List.map_cons, List.cons.injEq]
    cases a with
    | fvar fv =>
      rcases hcl : Γ.cls fv with _ | a'
      · simp [argCls, hcl, argsFitW] at hf
      · simp only [argCls, hcl, argsFitW, Bool.and_eq_true] at hf
        obtain ⟨vid, t, hl, ht⟩ := hT fv a' hcl
        refine ⟨?_, ih hf.2⟩
        rw [isWorldParam_of_cls hc]
        simp only [argWorld, hl]
        subst ht
        exact world_iff t c hf.1.1
    | erased =>
      simp only [argCls, argsFitW, Bool.and_eq_true] at hf
      refine ⟨?_, ih hf.2⟩
      rw [isWorldParam_of_cls hc]
      exact world_erased c hf.1.1
    | type e _ => simp [argCls, argsFitW] at hf
  | [], _ :: _, cs, hp, hf => by
    simp only [paramCls?, List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hp
    obtain ⟨c, -, cs', -, rfl⟩ := hp
    simp [argsFitW] at hf
  | _ :: _, [], cs, hp, hf => by
    simp only [paramCls?, List.mapM_nil, Option.pure_def, Option.some.injEq] at hp
    subst hp
    simp [argsFitW] at hf

/-- Round 7: the fragment's `argsFit` coincides with `argsFitW`. -/
theorem argsFit_eq_argsFitW : ∀ (as : List (Option TCls)) (cs : List TCls), argsFit as cs = argsFitW as cs
  | [], [] => rfl
  | some a :: as, c :: cs => by simp only [argsFit, argsFitW, argsFit_eq_argsFitW as cs]
  | none :: _, _ :: _ => rfl
  | [], _ :: _ => rfl
  | some _ :: _, [] => rfl
  | none :: _, [] => rfl

end CexWorld

theorem bindL_length : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (vs : List Val) (ρ ρ' : LEnv),
    bindL? ps vs ρ = some ρ' → ps.length = vs.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [bindL?] at h
  | _ :: _, [], _, _, h => by simp [bindL?] at h
  | _ :: ps, _ :: vs, _, _, h => by
    simp only [bindL?] at h
    simp [bindL_length ps vs _ _ h]

theorem eraseWorld_noWorld : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (vs : List Val),
    (∀ p ∈ ps, classifyImpureType? p.type ≠ .ok .unit) → ps.length = vs.length → eraseWorld ps vs = vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: ps, v :: vs, hn, hl => by
    have hw : isWorldParam p = false := by
      unfold isWorldParam
      split
      · rename_i h; exact absurd h (hn p (List.mem_cons_self ..))
      · rfl
    simp only [eraseWorld, hw, Bool.false_eq_true, ↓reduceIte]
    rw [eraseWorld_noWorld ps vs (fun q hq => hn q (List.mem_cons_of_mem _ hq)) (by simpa using hl)]

theorem argsFitW_of_mapM {Γ : TEnv} : ∀ (as : List (Lean.Compiler.LCNF.Arg .impure)) {cs : List TCls},
    as.mapM (argCls Γ) = some cs → CexWorld.argsFitW (as.map (argCls Γ)) cs = true
  | [], cs, h => by simp at h; subst h; rfl
  | a :: as, cs, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨c, hc, cs', hcs, rfl⟩ := h
    simp only [List.map_cons, hc, CexWorld.argsFitW, argsFitW_of_mapM as hcs]
    cases c <;> simp

theorem callWorldMatch_of_mapM {ctx : IngestCtx} {Γ : TEnv} (hT : CtxTyped ctx Γ)
    {args : List (Lean.Compiler.LCNF.Arg .impure)} {ps : List (Lean.Compiler.LCNF.Param .impure)} {cs : List TCls}
    (hp : paramCls? ps = some cs) (ha : args.mapM (argCls Γ) = some cs) : CallWorldMatch ctx args ps :=
  CexWorld.callWorldMatch_of_fitW hT _ _ cs hp (argsFitW_of_mapM _ ha)

/-- A parameter whose type has a class is a world token for ingest only if it is one for the source semantics. -/
theorem worldParamsVoid_of_cls : ∀ {ps : List (Lean.Compiler.LCNF.Param .impure)} {cs : List TCls},
    paramCls? ps = some cs → WorldParamsVoid ps
  | [], _, _ => fun _ hp => by cases hp
  | p :: ps, cs, h => by
    obtain ⟨c, cs', hc, hcs, rfl⟩ := paramCls_cons h
    intro q hq hu
    rcases List.mem_cons.1 hq with rfl | hq
    · have hv : c = .void := (classify_tcls hc hu).symm
      subst hv
      exact tclsOf_isVoid hc
    · exact worldParamsVoid_of_cls hcs q hq hu

/-- What the lowered call passes when world arguments stand exactly at world parameters. -/
theorem strip_args_erase {ctx ctx1 : IngestCtx} (hw : CtxWF ctx) {args : List (Lean.Compiler.LCNF.Arg .impure)}
    {ids : List VarId} {w : LNIR0.Code → LNIR0.Code} (hr : resolveArgs ctx args = .ok (ids, ctx1, w))
    {ps : List (Lean.Compiler.LCNF.Param .impure)} (hM : CallWorldMatch ctx args ps)
    {f : VarId → Option Val} {vs : List Val} (hv : ids.mapM f = some vs) :
    (stripWorldArgs ctx1 ids).mapM f = some (eraseWorld ps vs) := by
  have hvars : ctx1.vars = ctx.vars := by rw [(resolveArgs_bump _ _ hr).1]
  have h1 : stripWorldArgs ctx1 ids = stripWorldArgs ctx ids := by unfold stripWorldArgs; rw [hvars]
  rw [h1, strip_resolve ctx hw.2.1 args ctx hr rfl hw.1, show args.map (argWorld ctx) = ps.map isWorldParam from hM,
    eraseWorld_eq_dropFlags]
  exact mapM_dropFlags _ _ _ hv

/-- `bindParams` keeps the join-point table. -/
theorem bpFold_jps_world : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (st r),
    ps.foldlM bpStep st = .ok r → r.2.1.jps = st.2.1.jps
  | [], st, r, h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | p :: ps, ⟨acc, c, wrap⟩, r, h => by
    simp only [List.foldlM] at h
    obtain ⟨st', hs, h⟩ := bind_ok.1 h
    simp only [bpStep] at hs
    obtain ⟨ty, hty, hs⟩ := bind_ok.1 hs
    have hst : st'.2.1 = (c.allocVar p.fvarId ty).2 := by
      split at hs <;> (simp only [Except.ok.injEq] at hs; rw [← hs])
    rw [bpFold_jps_world ps st' r h, hst]; rfl

end LeanNative.Proofs.Ingest
