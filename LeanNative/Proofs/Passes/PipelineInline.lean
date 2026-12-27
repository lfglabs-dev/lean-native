import LeanNative.Proofs.Passes.InlineUpReject
import LeanNative.Proofs.Passes.PipelineUp

/-!
# The default pipeline without a premise on inlining (`LeanNative.Proofs.Passes.PipelineInline`)

`optimizeModule_refinesUp_checked` is `optimizeModule_refinesUp` without `hInline` and without the
admission of `InlineCases`. Two things replace them:

* a check of the module, `inlineForwardOK m = true`;
* in the admission, that on entry only parameters are bound.

What remains are laws of the runtime functions (`hX`, `hXD`, `hN`, `hSet`, `spec`, `range`, `objects`),
the check `hCalls` that the module calls only functions with these laws, and `startAdm`.
`argsOK` is a sufficient check for `startAdm`, for a call without heap arguments from the empty heap.
`inlModule_run` applies the theorem to a run that `InlineCases` alone breaks; `typeModule_not_up` shows
that the pipeline theorem is false without the check on `copy`.
-/

namespace LeanNative.Proofs.Passes.PipelineInline

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.InlineForward
open LeanNative.Proofs.Passes.PipelineRefines
open LeanNative.Proofs.Passes.PipelineUp
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec admitted)
open LeanNative.Proofs.Passes.ObjTypes (ObjExt)
open LeanNative.Proofs.Passes.PerceusReuseReject (strongAdm heap0 retZero strongAdm_heap0)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec entryAdm)

/-- **The entry states of the pipeline theorem.** The parameters are bound and nothing else, those
    declared `.obj` hold objects, words are normalized, and the heap has no pointer to an address that
    was never allocated. -/
def startAdm : DeclAdmitted := fun fn ps roots env h =>
  BoundIn ps env ∧ UnboxSim.unboxAdm fn ps roots env h ∧ entryAdm fn ps roots env h

theorem startAdm_admitted {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv} {h : Heap}
    (hA : startAdm fn ps roots env h) : admitted fn ps roots env h := by
  refine ⟨?_, hA.2.2.2⟩
  rintro n a rfl
  obtain ⟨v, hv⟩ := hA.2.2.1 1 (by simp [NatCountdownSpec.params])
  simp [hv]

/-- The first eleven stages, for a module that passes the check. -/
theorem beforeCountdown_refinesUp_checked {ext : ExtOracle} {m : Module} {A : String → Bool}
    (hX : ∀ n₀, ExtRenameOn A ext n₀) (hXD : ExtDeadOn A ext) (hC : inlineForwardOK m = true)
    (hCalls : extCallsIn A (inlineForward m) = true) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext) : ModRefinesUp ext startAdm m (beforeCountdown m) :=
  (ModRefinesUp.mono_adm (fun _ _ _ _ _ hA => ⟨hA.1, hA.2.1.2.2.2⟩)
    (ModRefines.up (inlineForward_modRefines hN hC))).trans
    (ModRefinesUp.mono_adm (fun _ _ _ _ _ hA => hA.2.1) (modRefinesUp_of_extOn hCalls
      ((ModRefines.up (forwarded_refines (fun n₀ => extRename_extOn (hX n₀)) (extNorm_extOn A hN)
        (InlineCases.runModule m) (initOK_extOn A (.inl hSet)))).trans
        ((ModRefinesUp.mono_adm (fun _ _ _ _ _ => unboxAdm_perceusAdm)
          ((ModRefines.up (dropToken_refinesOn hX _)).trans
            (perceusReuse_modRefinesUp (extRename_extOn (hX 0)) (extDead_extOn hXD) _))).trans
          (ModRefines.up (wordPeephole_refinesOn A hN _))))))

/-- **All fourteen stages refine every module that passes the check.** -/
theorem optimizeModule_refinesUp_checked {ext : ExtOracle} {m : Module} {A : String → Bool}
    (hX : ∀ n₀, ExtRenameOn A ext n₀) (hXD : ExtDeadOn A ext) (hC : inlineForwardOK m = true)
    (hCalls : extCallsIn A (inlineForward m) = true) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext) (spec : NatShimSpec ext) (range : RangeShimSpec ext)
    (objects : ObjExt m.externSigs ext) : ModRefinesUp ext startAdm m (optimizeModule m).1 :=
  (beforeCountdown_refinesUp_checked hX hXD hC hCalls hN hSet).trans
    (ModRefinesUp.mono_adm (fun _ _ _ _ _ hA => ⟨startAdm_admitted hA, hA.2.2⟩)
      (ModRefines.up (afterCountdown_refines spec range objects)))

/-! ## Entry states -/

/-- A value for a parameter that needs no heap: an unboxed object, or a normalized word where the
    parameter is no object. -/
def argOK (p : Param) : Val → Bool
  | .imm _ => true
  | .word s b => p.ty != .obj && s.clamp b == b
  | .unit => p.ty != .obj
  | .ptr _ => false

/-- The parameters are distinct and each gets a value that needs no heap. -/
def argsOK (ps : List Param) (vs : List Val) : Bool :=
  decide (ps.map (·.id)).Nodup && vs.length == ps.length && (ps.zip vs).all fun (p, v) => argOK p v

def argsEnv (ps : List Param) (vs : List Val) : VarEnv := (ps.zip vs).map fun (p, v) => (p.id, v)

theorem argsEnv_lookup : ∀ {ps : List Param} {vs : List Val}, (ps.map (·.id)).Nodup → vs.length = ps.length →
    ∀ p ∈ ps, ∃ v, (p, v) ∈ ps.zip vs ∧ (argsEnv ps vs).lookup? p.id = some v
  | [], _, _, _, _, hp => absurd hp List.not_mem_nil
  | q :: ps, [], _, hl, _, _ => by simp at hl
  | q :: ps, w :: vs, hN, hl, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hN
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨w, List.mem_cons_self, by simp [argsEnv, VarEnv.lookup?]⟩
    · obtain ⟨v, hv, he⟩ := argsEnv_lookup hN.2 (Nat.succ.inj hl) p hp
      have hne : (q.id == p.id) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; exact hN.1 (e ▸ List.mem_map_of_mem hp)
      refine ⟨v, List.mem_cons_of_mem _ hv, ?_⟩
      simp only [argsEnv, VarEnv.lookup?, List.zip_cons_cons, List.map_cons, List.find?_cons, hne] at he ⊢
      exact he

theorem mem_objParams : ∀ {ps : List Param} {G : List VarId} {x : VarId}, x ∈ Analysis.ObjTypes.bindParams G ps →
    x ∈ G ∨ ∃ p ∈ ps, (p.ty == .obj) = true ∧ p.id = x
  | [], _, _, hx => .inl hx
  | q :: ps, G, x, hx => by
    have hx' : x ∈ Analysis.ObjTypes.bindParams (Analysis.ObjTypes.bindTy G q.id (q.ty == .obj)) ps := hx
    rcases mem_objParams hx' with hG | ⟨p, hp, h⟩
    · unfold Analysis.ObjTypes.bindTy at hG
      split at hG
      · rename_i ho
        rcases List.mem_cons.mp hG with rfl | hG
        · exact .inr ⟨q, List.mem_cons_self, ho, rfl⟩
        · exact .inl hG
      · split at hG
        · exact .inl (List.mem_filter.mp hG).1
        · exact .inl hG
    · exact .inr ⟨p, List.mem_cons_of_mem _ hp, h⟩

/-- **A sufficient check of the admission**, for a call without heap arguments from the empty heap. -/
theorem startAdm_args {ps : List Param} {vs : List Val} (hA : argsOK ps vs = true) (fn : String) :
    startAdm fn ps [] (argsEnv ps vs) {} := by
  simp only [argsOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hA
  obtain ⟨⟨hN, hl⟩, hv⟩ := hA
  have hmem : ∀ x v, (argsEnv ps vs).lookup? x = some v → ∃ p, (p, v) ∈ ps.zip vs ∧ p.id = x := by
    intro x v hx
    unfold VarEnv.lookup? at hx
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨⟨p, w⟩, hp, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hq)
    exact ⟨p, hp, by simpa using List.find?_some hq⟩
  refine ⟨fun x v hx => ?_, ⟨⟨?_, ?_, ?_, ?_⟩, fun x a hx => ?_, by simp, ?_, ?_⟩, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hmem x v hx
    exact List.mem_map_of_mem (List.of_mem_zip hp).1
  · intro c hc; simp at hc
  · simp [KeysNodup]
  · intro a ha; simp [Heap.isLive, Heap.lookup?] at ha
  · intro a o ho; simp [Heap.lookup?] at ho
  · obtain ⟨p, hp, -⟩ := hmem x _ hx
    exact absurd (hv _ hp) (by simp [argOK])
  · intro q hq
    obtain ⟨⟨p, w⟩, hp, rfl⟩ := List.mem_map.mp hq
    have := hv _ hp
    cases w <;> simp_all [argOK, ValNorm]
  · intro c hc; simp at hc
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, -, he⟩ := argsEnv_lookup hN hl p hp
    exact ⟨v, he⟩
  · obtain ⟨p, hp, ho, rfl⟩ := (mem_objParams hx).resolve_left List.not_mem_nil
    obtain ⟨v, hz, he⟩ := argsEnv_lookup hN hl p hp
    refine ⟨v, he, ?_⟩
    have := hv _ hz
    cases v <;> simp_all [argOK, LeanNative.Proofs.Ingest.isObjVal]
  · intro c hc; simp at hc

/-! ## Witnesses -/

/-- The pipeline deletes the stuck `copy` of `InlineCases`: a freed pointer is no longer read. -/
theorem inlModule_body : (optimizeModule InlineDanglingReject.inlModule).1.decls.map (·.body) =
    [.rcDec 0 1 (.letLit 4 .obj (.imm 0) (.ret 4)), .letLit 1 .obj (.imm 0) (.ret 1)] := by
  rw [← optimizeModuleCore_eq]; rfl

/-- **Non-vacuity**: all premises hold together on a module where `InlineCases` alone is refuted
    (`inline_not_up_dangling`), so `optimizeModule_refinesUp` says nothing about it. -/
theorem inlModule_refinesUp :
    ModRefinesUp model' startAdm InlineDanglingReject.inlModule (optimizeModule InlineDanglingReject.inlModule).1 :=
  optimizeModule_refinesUp_checked (extRenameOn_all model'_rename) (extDeadOn_all model'_dead)
    InlineUpReject.inlineForwardOK_inl (extCallsIn_all _) model'_norm model'_setter model'_spec model'_range
    (model'_objExt _)

/-- **The theorem used on a run**: `f` frees its argument and passes it on, and the optimized code returns 0
    like the reference. -/
theorem inlModule_run : ∃ d', (optimizeModule InlineDanglingReject.inlModule).1.decls.find? (·.name == "f") = some d' ∧
    OmniEval (progOf model' (optimizeModule InlineDanglingReject.inlModule).1) [(0, .ptr 0)] [] heap0 d'.body retZero := by
  obtain ⟨d', hd', -, hr⟩ := inlModule_refinesUp "f" InlineDanglingReject.fDecl rfl
  have hB : ∀ x ∈ [0], ∃ v, VarEnv.lookup? [(0, .ptr 0)] x = some v ∧ LeanNative.Proofs.Ingest.isObjVal v = true := by
    intro x hx
    cases List.mem_singleton.mp hx; exact ⟨_, rfl, rfl⟩
  refine ⟨d', hd', hr [] _ _ _ ⟨fun x v hx => ?_, strongAdm_heap0, fun x hx => (hB x hx).imp fun _ => And.left, hB,
    by unfold LeanNative.Proofs.Ingest.HeapConf; decide⟩ (fun _ _ _ _ he hq => he.1 _ hq)
    (InlineUpReject.free_call_run (g := InlineDanglingReject.gDecl) rfl rfl rfl)⟩
  by_cases h : (0 == x) = true
  · simp [InlineDanglingReject.fDecl, eq_of_beq h]
  · simp [VarEnv.lookup?, h] at hx

/-- **The check on `copy` is needed for the whole pipeline**: no stage repairs `typeModule`. -/
theorem typeModule_not_up (ext : ExtOracle) :
    ¬ ModRefinesUp ext strongAdm InlineUpReject.typeModule (optimizeModule InlineUpReject.typeModule).1 := by
  rw [← optimizeModuleCore_eq]
  exact InlineUpReject.not_up rfl rfl
    (InlineUpReject.free_call_run (g := InlineUpReject.gWordDecl) rfl rfl rfl) (by exact InlineUpReject.stuck_copy)

end LeanNative.Proofs.Passes.PipelineInline
