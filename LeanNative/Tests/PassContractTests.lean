import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Proofs.Passes.PassContract
import LeanNative.Proofs.Passes.PipelineRefines
import LeanNative.Proofs.Passes.PipelineUp

/-!
# Relation-Parametric `PassContract` Regression & Multi-Application Tests (`LeanNative.Tests.PassContractTests`)

Exercises `RelPassContract` (`PassContract` & `PassContractUp`) across four genuinely distinct applications:
1. Heterogeneous `PerceusReuse` (`LocalUnique (SinkBoxDrop.runModule m) → True`, `FusionFree → True`,
   `perceus_upFrom_contract` under `ModRefinesUp`, and two-sided rejection on `heapAliasModule`).
2. Fifteen-stage `PipelineRefines` (`postInline_contract`, `afterCountdown_contract`, `optimizeModule_refines`).
3. Fifteen-stage `PipelineUp` (`guardForward_up_contract`, `postForward_upFrom_contract`, `optimizeModule_refinesUp`).
4. Cross-subsystem composition of the fifteen-stage `LNIR0` pipeline with `DagLand.landDagModule`
   (`optimizeThenLandDag_refines` and `optimizeThenLandDag_refinesUp`), verified on a straight-line
   `i64` cone where both passes fire strictly.
-/

namespace LeanNative.Tests.PassContractTests

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes (PassContract PassContractUp)
open LeanNative.Proofs.Passes.PassContract
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.PipelineRefines
open LeanNative.Proofs.Passes.PipelineUp
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.PerceusUniq
open LeanNative.Proofs.Passes.PerceusHeapAliasReject

-- Application 1: PerceusReuse satisfies `LocalUnique → True` and `PassContractUp`, and rejects `Pre := True`.
example : ModRefines (fun _ _ _ _ => False) perceusAdm uniqModule (PerceusReuse.fuseModule uniqModule) :=
  (perceus_fuse_localUnique_contract perceus_extRename_false uniqModule uniqModule_localUnique).2

example : ¬ PassContract (fun _ _ _ _ => False)
    LeanNative.Proofs.Passes.PerceusReuseReject.strongAdm
    (fun _ => True) (fun _ => True) PerceusReuse.runModule :=
  perceus_not_contract_of_heapAlias _ _ _ trivial

-- Application 2, 3 & 4: `optimizeModule` composed with `DagLand.landDagModule` on a cone where
-- `optimizeModule` (`WordPeephole`) simplifies `x + 0 ⟶ copy x` AND `DagLand.produce`
-- subsequently eliminates the shift-amount low-mask `z << (y & 63) ⟶ z << y`.
private def shiftMaskCone : Module :=
  { moduleName := "shiftMaskCone"
    decls := [{
      name := "f"
      params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
      retTy := .scalar .i64
      body :=
        .letLit 2 (.scalar .i64) (.word .i64 0#64)
          (.letOp 3 (.scalar .i64) (.add .i64) [0, 2]
            (.letLit 4 (.scalar .i64) (.word .i64 63#64)
              (.letOp 5 (.scalar .i64) (.band .i64) [1, 4]
                (.letOp 6 (.scalar .i64) (.shl .i64) [3, 5] (.ret 6))))) }] }

-- Both `optimizeModule` (`shiftMaskCone → m1`) and `DagLand.landDagModule` (`m1 → m2`) fire strictly.
#guard
  let m1 := (optimizeModule shiftMaskCone).1
  let m2 := DagLand.landDagModule DagLand.produce [] true m1
  !Decl.exactEq shiftMaskCone.decls.head! m1.decls.head! &&
    !Decl.exactEq m1.decls.head! m2.decls.head!

-- Clause independence of `PostWF`: a refining identity pass still fails an unsatisfied `PostWF`.
example : ¬ PassContract (fun _ _ _ _ => False) (fun _ _ _ _ _ => True)
    (fun m => m = shiftMaskCone) (fun _ => False) (fun m => m) :=
  fun hc => (hc shiftMaskCone rfl).1

example : ModRefines model'
    (fun f ps r e h => pipelineAdm (fun _ _ _ _ _ => True) f ps r e h ∧
      LeanNative.Proofs.Passes.NatCountdownSpecProofs.admitted f ps r e h ∧
      LeanNative.Proofs.Passes.RangeSpecRules.entryAdm f ps r e h)
    shiftMaskCone
    (DagLand.landDagModule DagLand.produce [] true (optimizeModule shiftMaskCone).1) :=
  optimizeThenLandDag_refines DagLand.produce [] true
    (extRenameOn_all model'_rename) (extCallsIn_all _) model'_norm model'_setter
    (ModRefines.refl _ _ _) (by decide) model'_spec model'_range (model'_objExt _)

example : ModRefinesUp model' startAdm
    shiftMaskCone
    (DagLand.landDagModule DagLand.produce [] true (optimizeModule shiftMaskCone).1) :=
  optimizeThenLandDag_refinesUp DagLand.produce [] true
    (extRenameOn_all model'_rename) (extDeadOn_all model'_dead) (.inl (extCallsIn_all _))
    model'_norm model'_setter model'_spec model'_range (model'_objExt _)

example : ¬ PassContract (fun _ _ _ _ => False) (fun _ _ _ _ _ => True)
    (fun m => m = retLitModule 1#64) (fun _ => True) (fun _ => retLitModule 2#64) :=
  retLitMutant_not_contract

def auditedPassContractRoots : List Lean.Name :=
  [ ``PassContract.modRefines_mono_adm
  , ``PassContract.modRefinesUp_refl
  , ``PassContract.modRefinesLaw
  , ``PassContract.modRefinesUpLaw
  , ``PassContract.rel_id
  , ``PassContract.rel_ofPointwise
  , ``PassContract.rel_weaken
  , ``PassContract.rel_weakenAdm
  , ``PassContract.rel_seq
  , ``PassContract.rel_seqSame
  , ``PassContract.rel_seqGuarded
  , ``PassContract.rel_seqGuardedSame
  , ``PassContract.rel_onExtOn
  , ``PassContract.iff_passSound
  , ``PassContract.ofPassSound
  , ``PassContract.up
  , ``PassContract.id_contract
  , ``PassContract.ofPointwise
  , ``PassContract.weaken
  , ``PassContract.weakenAdm
  , ``PassContract.seq
  , ``PassContract.seqSame
  , ``PassContract.seqGuarded
  , ``PassContract.seqGuardedSame
  , ``PassContract.onExtOn
  , ``PassContract.up_weaken
  , ``PassContract.up_weakenAdm
  , ``PassContract.up_seq
  , ``PassContract.up_seqSame
  , ``PassContract.up_onExtOn
  , ``PassContract.perceus_fuse_localUnique_contract
  , ``PassContract.perceus_localUnique_contract
  , ``PassContract.perceus_fusionFree_contract
  , ``PassContract.perceus_upFrom_contract
  , ``PassContract.perceus_not_contract_of_heapAlias
  , ``PassContract.landDagModule_modRefines
  , ``PassContract.landDagModule_contract
  , ``PassContract.landDagModule_up_contract
  , ``PassContract.retLitMutant_not_contract
  , ``copyUnbox_contract
  , ``initializers_contract
  , ``twoRounds_contract
  , ``postPerceus_contract
  , ``postInline_contract
  , ``afterCountdown_contract
  , ``optimizeModule_refines
  , ``optimizeThenLandDag_refines
  , ``guardForward_up_contract
  , ``postForward_upFrom_contract
  , ``optimizeThenLandDag_refinesUp ]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let vs := LeanNative.Proofs.auditCone env auditedPassContractRoots
  unless vs.isEmpty do
    throwError "[PassContractTests] transitive axiom/flag cone violation: {vs}"

end LeanNative.Tests.PassContractTests
