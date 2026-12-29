import LeanNative.Proofs.Passes.InlComp
import LeanNative.Proofs.Passes.OwnTable
import LeanNative.Proofs.Passes.UnpackWitness

/-!
# The ownership theorems for what a build runs

`optimizeModule_modRefinesOn_own` and `optimizeModule_modRefinesOn_own_ranges` start behind the stage `unpackLoops`. The
two theorems here start with the module that ingestion made. The ownership check is about the module that the stage
returns, and the stage adds two premises: `UnpackLawful`, and `ObjExt` with the admission `objAdm`.
-/

namespace LeanNative.Proofs.Passes.UnpackLoopsPass

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.PipelineRefines LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.Own LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec admitted)
open LeanNative.Proofs.Passes.ObjTypes (ObjExt objAdm)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec entryAdm)

/-- The stage alone, for the states at entry of the ownership theorems. -/
theorem unpackLoops_modRefines_own {A : String → Bool} {ext : ExtOracle} {m : Module}
    (hX : ∀ n₀, ExtRenameOn A ext n₀) (hU : UnpackLawful A ext m) (objects : ObjExt m.externSigs ext) :
    ModRefines ext (fun f ps r e h => pipeOwnAdm f ps r e h ∧ objAdm f ps r e h) m (unpackLoops m) := by
  rcases hU with h | ⟨hs, hA, hCalls⟩
  · rw [h]; exact ModRefines.refl _ _ _
  · intro fn d hd
    obtain ⟨d', h1, h2, h3⟩ :=
      runModule_refines hs hA hX (Analysis.UnpackPlan.plan optimizeModuleCore) hCalls objects fn d hd
    refine ⟨d', h1, h2, fun roots env h Q ha => h3 roots env h Q ⟨⟨ha.1.2.1, ha.1.2.2.1, ha.1.2.2.2.1, ?_⟩, ha.2⟩⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact Option.ne_none_iff_exists'.1 (ha.1.1.2.2.2 p hp)

/-- **What a build runs refines what ingestion made**, for functions that pass the ownership check, where the two loop
    passes change nothing. -/
theorem optimizeAll_modRefinesOn_own {ext : ExtOracle} {extSig : Sig} {m : Module} (S : List String)
    {A : String → Bool} (hX : ∀ n₀, ExtRenameOn A ext n₀) (hU : UnpackLawful A ext m)
    (hCalls : extCallsIn A (unpackLoops m) = true) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : InitOK ext (InlineGuard.runModule (unpackLoops m))) (hE : ExtOwnSig extSig ext)
    (hD : ∀ m, ExternDet (progOf ext m)) (objects : ObjExt m.externSigs ext)
    (hC : pipeOwnOK extSig (unpackLoops m) S = true) :
    ModRefinesOn (· ∈ S) ext (fun f ps r e h => pipeOwnAdm f ps r e h ∧ objAdm f ps r e h) m (optimizeAll m) := by
  rw [optimizeAll, optimizeModuleCore_eq]
  exact ModRefinesOn.trans (ModRefines.toOn (unpackLoops_modRefines_own hX hU objects))
    (ModRefinesOn.mono_adm (fun _ _ _ _ _ ha => ha.1)
      (optimizeModule_modRefinesOn_own S hX hCalls hN hSet hE hD hC))

/-- The same where `NatCountdownSpec` or `RangeSpec` changes the module, with the laws of the functions that they put
    in. -/
theorem optimizeAll_modRefinesOn_own_ranges {ext : ExtOracle} {extSig : Sig} {m : Module} (S : List String)
    {A : String → Bool} (hX : ∀ n₀, ExtRenameOn A ext n₀) (hU : UnpackLawful A ext m)
    (hCalls : extCallsIn A (unpackLoops m) = true) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : InitOK ext (InlineGuard.runModule (unpackLoops m))) (hE : ExtOwnSig extSig ext)
    (hD : ∀ m, ExternDet (progOf ext m)) (spec : NatShimSpec ext) (range : RangeShimSpec ext)
    (objects : ObjExt m.externSigs ext) (hC : pipeOwnFrontOK extSig (unpackLoops m) S = true) :
    ModRefinesOn (· ∈ S) ext
      (fun f ps r e h => (pipeOwnAdm f ps r e h ∧ objAdm f ps r e h) ∧ admitted f ps r e h ∧ entryAdm f ps r e h) m
      (optimizeAll m) := by
  rw [optimizeAll, optimizeModuleCore_eq]
  exact ModRefinesOn.trans
    (ModRefinesOn.mono_adm (fun _ _ _ _ _ ha => ha.1) (ModRefines.toOn (unpackLoops_modRefines_own hX hU objects)))
    (ModRefinesOn.mono_adm (fun _ _ _ _ _ ha => ⟨ha.1.1, ha.2⟩)
      (optimizeModule_modRefinesOn_own_ranges S hX hCalls hN hSet hE hD spec range
        (by rw [unpackLoops_externSigs]; exact objects) hC))

theorem model2_det (m : Module) : ExternDet (progOf model2 m) := by
  intro fn args h Q1 Q2 h1 h2
  simp only [progOf, model2] at h1 h2 ⊢
  split at h1
  · next hf =>
    simp only [hf, ↓reduceIte] at h2 ⊢
    obtain ⟨a, w, v, o, rfl, hl, hr, hi, q1⟩ := h1
    obtain ⟨a', w', v', o', he, hl', -, -, q2⟩ := h2
    simp only [List.cons.injEq, Val.ptr.injEq, Val.word.injEq, true_and, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hl] at hl'; cases hl'
    exact ⟨a, w, v, o, rfl, hl, hr, hi, q1, q2⟩
  · next hf =>
    simp only [hf, ↓reduceIte] at h2 ⊢
    revert h1 h2
    unfold model'
    split <;> first | exact fun q1 q2 => ⟨q1, q2⟩ | exact fun q1 => q1.elim

/-- The functions of `loopModule` after the stage. -/
def loopFns : List String := (unpackLoops loopModule).decls.map (·.name)

/-- **The premises hold together** on a loop that the stage changes. The table is empty: no function outside is called. -/
theorem loop_own :
    pipeOwnOK (tableSig []) (unpackLoops loopModule) loopFns = true ∧
    ModRefinesOn (· ∈ loopFns) model2 (fun f ps r e h => pipeOwnAdm f ps r e h ∧ objAdm f ps r e h) loopModule
      (optimizeAll loopModule) :=
  have h : pipeOwnOK (tableSig []) (unpackLoops loopModule) loopFns = true := by decide +kernel
  ⟨h, optimizeAll_modRefinesOn_own _ (extRenameOn_all model2_rename) (.inr ⟨model2_store, rfl, extCallsIn_all _⟩)
    (extCallsIn_all _) model2_norm (.inl model2_setter) (extOwnSig_empty _) model2_det (model2_objExt _) h⟩

end LeanNative.Proofs.Passes.UnpackLoopsPass
