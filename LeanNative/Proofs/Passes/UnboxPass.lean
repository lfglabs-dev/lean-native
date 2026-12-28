import LeanNative.Proofs.Passes.UnboxSim
import LeanNative.Proofs.Passes.ModRefines

/-!
# UnboxScalarTuple pass soundness (`LeanNative.Proofs.Passes.UnboxPass`)

`unbox_passSound`: `UnboxScalarTuple.runModule` is `PassSound` on admitted configurations
(`unboxAdm`: well-formed heap, environment and roots below `nextAddr`, normalized words), for
every oracle that is

* address-insensitive: `∀ n₀ m, ExtRename n₀ (progOf ext m)` (the oracle commutes with heap
  renamings), and
* normalizing: `∀ m, ExtNorm (progOf ext m)`.

Both hypotheses are needed. `UnboxDeadTupleReject.unbox_not_passSound_addrExt` proves the pass
is not `PassSound` for an oracle that reads a heap address, and
`ValNorm.addZeroCases_unnormalized_not_refines` shows why unnormalized words are excluded.
`unbox_passSound_witness` instantiates the theorem with the oracle without external results.
-/

namespace LeanNative.Proofs.Passes.UnboxSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.ModRefines

/-- Admitted call configurations for `UnboxScalarTuple`. -/
def unboxAdm : DeclAdmitted := fun _ _ roots env h =>
  HeapWF h ∧ (∀ x a, env.lookup? x = some (.ptr a) → a < h.nextAddr) ∧
    (∀ r ∈ roots, r < h.nextAddr) ∧ EnvNorm env ∧ HeapNorm h

/-- **UnboxScalarTuple pass soundness** for a normalizing oracle that commutes with the renamings which keep the
    addresses below `N`. The renaming of the proof keeps all addresses below the `nextAddr` of the entry heap. -/
theorem unbox_passSoundFrom {ext : ExtOracle} {N : Nat} (hX : ∀ n₀, N ≤ n₀ → ∀ m, ExtRename n₀ (progOf ext m))
    (hN : ∀ m, ExtNorm (progOf ext m)) :
    PassSound ext (startsFrom N unboxAdm) (fun _ => True) LeanNative.Transform.UnboxScalarTuple.runModule := by
  intro m _
  refine ⟨trivial, ?_⟩
  intro fn d hd
  refine ⟨runDecl d, find_runDecl hd, rfl, ?_⟩
  rintro roots env h Q ⟨⟨hW, henv, hroots, hNe, hNh⟩, hle⟩ hQ hE
  have hS := unbox_sim (progR := progOf ext m) (progO := progOf ext (runModule m)) rfl rfl
    (hX h.nextAddr hle _) (hN _) hE { fuel := dropFuel d.body } (idBelow h.nextAddr) [] env [] h
    ⟨heapRel_init hW, envRel_init henv, fun _ hx => absurd hx List.not_mem_nil, ufacts_empty _ _ _,
      trivial, hNe, hNh, by simp [JpsNorm]⟩
  exact OmniEval.mono hS (fun _ _ hL => lift_obsClosed hQ hroots hL)

/-- **UnboxScalarTuple pass soundness** for an address-insensitive, normalizing oracle. -/
theorem unbox_passSound {ext : ExtOracle} (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m))
    (hN : ∀ m, ExtNorm (progOf ext m)) :
    PassSound ext unboxAdm (fun _ => True) LeanNative.Transform.UnboxScalarTuple.runModule := fun m hm =>
  ⟨trivial, fun fn d hd =>
    have ⟨d', hd', hp, hr⟩ := (unbox_passSoundFrom (N := 0) (fun n₀ _ => hX n₀) hN m hm).2 fn d hd
    ⟨d', hd', hp, fun roots env h Q hA => hr roots env h Q ⟨hA, Nat.zero_le _⟩⟩⟩

/-- The oracle without external results is address-insensitive. -/
theorem extRename_false (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf (fun _ _ _ _ => False) m) :=
  fun _ _ _ _ _ _ _ hF _ _ => hF

/-- Non-vacuity of the hypotheses: an instance of `unbox_passSound`. -/
theorem unbox_passSound_witness :
    PassSound (fun _ _ _ _ => False) unboxAdm (fun _ => True)
      LeanNative.Transform.UnboxScalarTuple.runModule :=
  unbox_passSound extRename_false (fun _ _ _ _ _ hF _ _ => hF)

end LeanNative.Proofs.Passes.UnboxSim
