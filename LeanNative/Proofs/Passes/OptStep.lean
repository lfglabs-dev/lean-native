import LeanNative.Proofs.Passes.InlComp
import LeanNative.Proofs.Passes.PipelineUp

/-!
# What the later steps need from the optimizer (`LeanNative.Proofs.Passes.OptStep`)

Lowering, emission and ingestion rename no address. From the optimizer they need only `OptStep`: a run of the source is a
run of the optimized module, for some states at entry `Adm` and some postconditions `K`. Two theorems give this:

* `optStep_own`: the ownership theorem. It asks for the ownership check and for the law `ExtRenameOn` at every `n₀`,
  which a function that returns a held object does not meet.
* `optStep_from`: the theorem for every module. It asks for the laws of `RuntimeLawsFrom`, which such functions meet.
-/

namespace LeanNative.Proofs.Passes.OptStep

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.PipelineUp
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec)
open LeanNative.Proofs.Passes.ObjTypes (ObjExt)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec)

/-- Runs of the declarations in `P` carry over from `m` to `m'`, for the entry states `Adm` and the postconditions `K`. -/
def OptStep (P : String → Prop) (ext : ExtOracle) (Adm : DeclAdmitted)
    (K : List Addr → (Val → Heap → Prop) → Prop) (m m' : Module) : Prop :=
  ∀ fn d, m.decls.find? (·.name == fn) = some d → P fn →
    ∃ d', m'.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
      ∀ roots env h Q, Adm fn d.params roots env h → K roots Q →
        OmniEval (progOf ext m) env [] h d.body Q → OmniEval (progOf ext m') env [] h d'.body Q

/-- The premises of `optimizeModule_refinesUpFrom` for the module `m`: laws of the runtime functions, and the decided
    check that `m` calls only functions for which the two laws about addresses are assumed. -/
structure RuntimeLawsFrom (A : String → Bool) (ext : ExtOracle) (N : Nat) (m : Module) : Prop where
  rename : ExtRenameFrom A ext N
  dead : ExtDeadOnFrom A ext N
  calls : callsLawful A m
  norm : ∀ m, ExtNorm (progOf ext m)
  setter : ScalarSetter.SetterSpec ext
  array : ArrayShim.ArrayShimSpec ext
  range : RangeShimSpec ext
  objects : ObjExt m.externSigs ext

theorem optStep_from {A : String → Bool} {ext : ExtOracle} {N : Nat} {m : Module} (L : RuntimeLawsFrom A ext N m) :
    OptStep (fun _ => True) ext (startsFrom N startAdm) ObsUp m (optimizeModule m).1 :=
  fun fn d hd _ =>
    optimizeModule_refinesUpFrom L.rename L.dead L.calls L.norm L.setter L.array L.range L.objects fn d hd

theorem optStep_own {ext : ExtOracle} {extSig : Sig} {m : Module} {S : List String}
    {A : String → Bool} (hX : ∀ n₀, ExtRenameOn A ext n₀) (hCalls : extCallsIn A m = true)
    (hN : ∀ m, ExtNorm (progOf ext m)) (hSet : PipelineRefines.InitOK ext (InlineGuard.runModule m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m)) (hC : pipeOwnOK extSig m S = true) :
    OptStep (· ∈ S) ext pipeOwnAdm ObsClosed m (optimizeModule m).1 :=
  optimizeModule_modRefinesOn_own S hX hCalls hN hSet hE hD hC

end LeanNative.Proofs.Passes.OptStep
