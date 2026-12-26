import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Proofs.Passes.PassContract
import LeanNative.Proofs.Passes.PipelineRefines

/-!
# Relational `PassContract` Regression & Multi-Application Tests (`LeanNative.Tests.PassContractTests`)

Exercises `PassContract` across three genuinely distinct applications:
1. Heterogeneous `PerceusReuse` (`LocalUnique → True`) plus two-sided rejection on `heapAliasModule`.
2. Ten-stage default pipeline composition (`PipelineRefines.postInline_contract` and `optimizeModule_refines`).
3. Whole-module composition of the ten-stage `LNIR0` pipeline with `DagLand.landDagModule`
   (`optimizeThenLandDag_refines`), verified on a straight-line `i64` cone where both passes fire.
-/

namespace LeanNative.Tests.PassContractTests

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes (PassContract)
open LeanNative.Proofs.Passes.PassContract
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.PipelineRefines
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.PerceusUniq
open LeanNative.Proofs.Passes.PerceusHeapAliasReject

-- Application 1: PerceusReuse satisfies `LocalUnique → True`, and rejects `Pre := True`.
example : ModRefines (fun _ _ _ _ => False) perceusAdm uniqModule (PerceusReuse.runModule uniqModule) :=
  (perceus_localUnique_contract perceus_extRename_false uniqModule uniqModule_localUnique).2

example : ¬ PassContract (fun _ _ _ _ => False)
    LeanNative.Proofs.Passes.PerceusReuseReject.strongAdm
    (fun _ => True) (fun _ => True) PerceusReuse.runModule :=
  perceus_not_contract_of_heapAlias _ _ _ trivial

-- Application 2 & 3: `optimizeModule` composed with `DagLand.landDagModule` on a cone where
-- `optimizeModule` (`WordPeephole`) simplifies `x + 0 ⟶ copy x` AND `DagLand.produce`
-- subsequently eliminates the shift-amount low-mask `z << (y & 63) ⟶ z << y` (`shift_mask_elim`).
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
      LeanNative.Proofs.Passes.NatCountdownSpecProofs.admitted f ps r e h)
    shiftMaskCone
    (DagLand.landDagModule DagLand.produce [] true (optimizeModule shiftMaskCone).1) :=
  optimizeThenLandDag_refines DagLand.produce [] true
    model'_rename model'_norm model'_setter (ModRefines.refl _ _ _) (by decide) model'_spec

example : ¬ PassContract (fun _ _ _ _ => False) (fun _ _ _ _ _ => True)
    (fun m => m = retLitModule 1#64) (fun _ => True) (fun _ => retLitModule 2#64) :=
  retLitMutant_not_contract

def auditedPassContractRoots : List Lean.Name :=
  [ ``PassContract.iff_passSound
  , ``PassContract.ofPassSound
  , ``PassContract.id_contract
  , ``PassContract.ofPointwise
  , ``PassContract.weaken
  , ``PassContract.weakenAdm
  , ``PassContract.seq
  , ``PassContract.seqSame
  , ``PassContract.seqGuarded
  , ``PassContract.seqGuardedSame
  , ``PassContract.perceus_localUnique_contract
  , ``PassContract.perceus_fusionFree_contract
  , ``PassContract.perceus_not_contract_of_heapAlias
  , ``PassContract.landDagModule_modRefines
  , ``PassContract.landDagModule_contract
  , ``PassContract.retLitMutant_not_contract
  , ``copyUnbox_contract
  , ``initializers_contract
  , ``twoRounds_contract
  , ``postInline_contract
  , ``optimizeModule_refines
  , ``optimizeThenLandDag_refines ]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let vs := LeanNative.Proofs.auditCone env auditedPassContractRoots
  unless vs.isEmpty do
    throwError "[PassContractTests] transitive axiom/flag cone violation: {vs}"

end LeanNative.Tests.PassContractTests
