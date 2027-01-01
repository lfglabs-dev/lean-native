import LeanNative.Proofs.Ingest.IngestUnfoldIH

/-!
# Track C (stream C4): `VarAgreeEx` under binding and temporaries

The facts about `VarAgreeEx ctx S ρ env` that the heap cases of the main induction use at any list `S` of
dead tokens.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure LeanNative.Semantics.Wave1Specs

/-! ## `VarAgreeEx` plumbing -/

theorem VarAgreeEx.bindV {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) (hw : CtxWF ctx) (fv : FVarId) (ty : LNIRType) (v : Val) :
    VarAgreeEx (ctx.allocVar fv ty).2 S (ρ.bind fv v) (env.bind ctx.nextVar v) := by
  intro fv' v' hS hρ
  by_cases he : fv' = fv
  · subst he
    rw [lenv_lookup_bind_self] at hρ
    cases hρ
    exact ⟨ctx.nextVar, ty, lookupVar_allocVar_self ctx fv' ty, venv_lookup_bind_self _ _ _⟩
  · rw [lenv_lookup_bind_ne ρ v he] at hρ
    obtain ⟨vid, ty', hl, hv⟩ := hA fv' v' hS hρ
    refine ⟨vid, ty', by rw [lookupVar_allocVar_ne ctx ty he]; exact hl, ?_⟩
    rw [venv_lookup_bind_ne env v (Nat.ne_of_lt (hw.1 _ (lookupVar_mem hl)))]
    exact hv

theorem VarAgreeEx.tempV {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) (hw : CtxWF ctx) {x : VarId} (hx : ctx.nextVar ≤ x) (v : Val) :
    VarAgreeEx ctx S ρ (env.bind x v) := by
  intro fv w hS hρ
  obtain ⟨vid, ty, hl, he⟩ := hA fv w hS hρ
  have hlt : vid < ctx.nextVar := hw.1 _ (lookupVar_mem hl)
  exact ⟨vid, ty, hl, by rw [venv_lookup_bind_ne env v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hx))]; exact he⟩

/-- Agreement only reads `ctx.vars`. -/
theorem VarAgreeEx.of_vars {c1 c2 : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hv : c2.vars = c1.vars) (hA : VarAgreeEx c1 S ρ env) : VarAgreeEx c2 S ρ env := by
  intro fv w hS hρ
  obtain ⟨vid, ty, hl, he⟩ := hA fv w hS hρ
  refine ⟨vid, ty, ?_, he⟩
  simpa [IngestCtx.lookupVar?, hv] using hl

theorem VarAgreeEx.temp2V {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) (hw : CtxWF ctx) (v w : Val) :
    VarAgreeEx ctx.allocTemp.2.allocTemp.2 S ρ ((env.bind ctx.nextVar v).bind (ctx.nextVar + 1) w) :=
  VarAgreeEx.of_vars rfl ((hA.tempV hw (Nat.le_refl _) v).tempV hw (Nat.le_succ _) w)

theorem lookup_belowV {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) (hw : CtxWF ctx)
    {fv : FVarId} {v : Val} {vid : VarId} {ty : LNIRType} (hS : fv ∉ S) (hρ : ρ.lookup? fv = some v)
    (hl : ctx.lookupVar? fv = some (vid, ty)) (w : Val) :
    (env.bind ctx.nextVar w).lookup? vid = some v := by
  have hlt : vid < ctx.nextVar := hw.1 _ (lookupVar_mem hl)
  rw [venv_lookup_bind_ne env w (Nat.ne_of_lt hlt)]; exact hA.lookup hS hρ hl

end LeanNative.Proofs.Ingest
