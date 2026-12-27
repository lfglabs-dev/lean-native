import LeanNative.Proofs.Passes.KnownCallsProofs
import LeanNative.Proofs.Passes.PipelineRefines

/-!
# The pipeline theorem for a module that passes the check (`LeanNative.Proofs.Passes.KnownPipeline`)

`optimizeModule_refines` asks its laws of every function outside the module. A module that passes `ObjTypes.typed` calls only
functions with a known signature, so the laws are needed for those alone (`optimizeModule_refines_known`). `mixed_firing`
shows the difference: with `ptrAddrUnsafe` among the functions the law `ExtRename` is false, and the theorem still applies.
-/

namespace LeanNative.Proofs.Passes.KnownPipeline

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform LeanNative.Analysis
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.PerceusUniq LeanNative.Proofs.Passes.PipelineRefines
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec admitted ref)
open LeanNative.Proofs.Passes.ObjTypes (ObjExt)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec entryAdm)
open LeanNative.Proofs.Passes.KnownCallsProofs

/-- All fifteen stages refine a module that passes the check, if the functions **with a known signature** keep the laws. -/
theorem optimizeModule_refines_known {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module} (T : ObjTypes.typed m = true)
    (hX : ∀ n₀ m', ExtRename n₀ (progOf (narrow (known m) ext) m')) (hN : ∀ m', ExtNorm (progOf (narrow (known m) ext) m'))
    (hSet : ScalarSetter.SetterSpec (narrow (known m) ext))
    (hInline : ModRefines (narrow (known m) ext) AdmI m (InlineCases.runModule m))
    (hT : TokenOK (narrow (known m) ext) m) (hLU : LocalUnique (SinkBoxDrop.runModule (tokens m)))
    (spec : NatShimSpec (narrow (known m) ext)) (range : RangeShimSpec (narrow (known m) ext))
    (objects : ObjExt m.externSigs ext) (hD : StoreOK (narrow (known m) ext) m) :
    ModRefines ext (fun f ps r e h => pipelineAdm AdmI f ps r e h ∧ admitted f ps r e h ∧ entryAdm f ps r e h)
      m (optimizeModule m).1 :=
  refines_of_narrow T (optimizeModule_refines hX hN hSet hInline hT hLU spec range (objExt_narrow objects) hD)

/-! ## With an address reader outside the module -/

/-- `ptrAddrUnsafe` next to the functions of `model'`. -/
def mixed : ExtOracle := fun f vs h Q => address f vs h Q ∨ model' f vs h Q

theorem mixed_not_rename (m : Module) : ¬ ExtRename 0 (progOf mixed m) := by
  intro hX
  refine address_not_rename m fun fn args args' hR hO ρ Q hc H hv => ?_
  rcases hX fn args args' hR hO ρ Q (.inl hc) H hv with h | h
  · exact h
  · obtain ⟨rfl, -⟩ := hc
    exact absurd h (by simp [model'])

theorem mixed_narrow : narrow (known ref) mixed = model' := by
  funext f vs h Q
  refine propext ⟨?_, fun hm => ⟨?_, .inr hm⟩⟩
  · rintro ⟨hk, ⟨rfl, -⟩ | hm⟩
    · exact absurd hk (by decide)
    · exact hm
  · unfold model' at hm
    split at hm <;> first
      | exact hm.elim
      | decide

theorem mixed_objExt : ObjExt ref.externSigs mixed := by
  rintro f s hs vs h Q hf hh (⟨rfl, -⟩ | hm)
  · exact absurd hs (by simp [show ObjTypes.outside ref.externSigs "lean_native_rt_ptr_addr" = none by decide])
  · exact Or.inr (model'_objExt _ f s hs vs h Q hf hh hm)

/-- The law fails for the functions as a whole, and the module that passes the check is refined all the same. -/
theorem mixed_firing : ¬ ExtRename 0 (progOf mixed ref) ∧ ObjTypes.typed ref = true ∧
    ModRefines mixed
      (fun f ps r e h => pipelineAdm (fun _ _ _ _ _ => True) f ps r e h ∧ admitted f ps r e h ∧ entryAdm f ps r e h)
      ref (optimizeModule ref).1 := by
  have T : ObjTypes.typed ref = true := by decide +kernel
  refine ⟨mixed_not_rename _, T, optimizeModule_refines_known T ?_ ?_ ?_ ?_ ?_ (by decide) ?_ ?_ mixed_objExt ?_⟩ <;>
    rw [mixed_narrow]
  · exact model'_rename
  · exact model'_norm
  · exact model'_setter
  · exact (show InlineCases.runModule ref = ref from rfl) ▸ ModRefines.refl _ _ _
  · exact .inl model'_frame
  · exact model'_spec
  · exact model'_range
  · exact .inl model'_store

end LeanNative.Proofs.Passes.KnownPipeline
