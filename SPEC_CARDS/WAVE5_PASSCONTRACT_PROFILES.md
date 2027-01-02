# Spec Card — Wave 5: Unified 16-Stage Pipeline, Relation-Parametric `PassContract` & Open-Corpus Callgrind `Ir` Attribution

- **Repository**: `lfglabs-dev/lean-native`
- **Sync Base Commit**: `9cde88d70da807a008f68ec08808447dc1b7207c`
- **Track**: Campaign 3 — Wave 5 (`feat/wave5-unified-stack-passcontract-profiles`)
- **Covered Files**:
  - `LeanNative/Proofs/Passes/PassContract.lean`
  - `LeanNative/Proofs/Passes/PipelineRefines.lean`, `LeanNative/Proofs/Passes/PipelineUp.lean`, `LeanNative/Proofs/Passes/PipelineInline.lean`, `LeanNative/Proofs/Passes/InlComp.lean`
  - `LeanNative/Transform/Pipeline.lean`, `LeanNative/Transform/Decision/Pipeline.lean`, `LeanNative/Transform/Eligible/Pipeline.lean`
  - `LeanNative/Tests/PassContractTests.lean`, `LeanNative/Proofs/AxiomAudit.lean`
  - `observatory/optimization_observatory.py`, `SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md`
  - Unified Waves 1–4 stack (`#422`, `#423`, `#425`, `#430`) integrated onto `9cde88d70da807a008f68ec08808447dc1b7207c`

## 1. Plain-Lean Domain Requirements

| Requirement | Lean / Python Declaration | Guarantee |
| :--- | :--- | :--- |
| **Relation-parametric heterogeneous pass contract** | `ModuleRelLaw`, `RelPassContract`, `PassContract`, `PassContractUp` (`PassContract.lean`) | A single contract interface `∀ m, PreWF m → PostWF (pass m) ∧ R ext Adm m (pass m)` abstracts over both `ModRefines` (`ObsClosed`) and `ModRefinesUp` (`ObsUp`), retiring manual `ModRefines.mono_adm` (`11 → 0`, `10` in stale pre-`03a68e30` committed snapshot) and `ModRefinesUp.mono_adm` (`6 → 0`) pipeline plumbing across `PipelineRefines.lean` and `PipelineUp.lean`. |
| **Guarded heterogeneous sequential composition** | `PassContract.rel_seq`, `rel_seqSame`, `rel_seqGuarded`, `rel_seqGuardedSame`, `seq`, `seqSame`, `seqGuarded`, `seqGuardedSame` (`PassContract.lean`) | Composes adjacent passes whose input/output module invariants (`W0 → W1 → W2`) and entry admissions (`conjAdm A1 A2`) differ, including intermediate decidable post-guards `WMid (p1 m)` (`LocalUnique (SinkBoxDrop.runModule (twoRounds m))`, `inlineForwardOK`). |
| **Refinement-mode lifting (`ObsClosed → ObsUp`)** | `PassContract.up` (`PassContract.lean`) | Lifts any `ModRefines` `PassContract` directly to `PassContractUp` without duplicating pass-composition proofs between `PipelineRefines.lean` and `PipelineUp.lean`. |
| **Rule-of-Two cross-subsystem instantiation (`≥ 2` distinct consumers)** | `PassContract.perceus_localUnique_contract`, `perceus_upFrom_contract`, `landDagModule_contract`, `landDagModule_up_contract` (`PassContract.lean`) | Discharges both the 16-stage `LNIR0` `PipelineRefines`/`PipelineUp` pass chain (`PerceusReuse`, `twoRounds`, `postPerceus`, `afterCountdown`) and `CongruenceDag`/`DagLand.landDagModule` (`optimizeThenLandDag_refines`, `optimizeThenLandDag_refinesUp`). |
| **Exact iterative Tarjan-SCC rational open-corpus Callgrind `Ir` attribution** | `parse_callgrind_profile`, `validate_profiles_dict`, `is_forbidden_holdout_name`, `collect_open_profiles` (`observatory/optimization_observatory.py`) | Parses deterministic Valgrind Callgrind (`--separate-callers=2`) dynamic instruction-fetch (`Ir`) counts on the 29 open corpus programs, absorbs non-local runtime/library `Ir` (including arbitrary-depth chains via iterative Tarjan SCC and arbitrary-size recursive runtime SCCs via exact Gaussian elimination over `ℚ`, with zero float fallback) backward into calling local `LNIR0`/LLVM declarations while conserving `sum(decls.values()) + unattributed_ir == samples`, and rejects any held-out program ID (including case/subpath/extension variants) fail-closed before reading any file. |

## 2. Reachable Concrete Positive Traces

1. **16-Stage Composed Pipeline**: `PipelineRefines.optimizeModule_refines` and `PipelineUp.optimizeModule_refinesUpFrom` compose all 16 live stages (`inline-cases`, `copy-forward`, `fold-scalar-init`, `scalar-join-args`, `unbox-scalar-tuple`, `unbox-scalar-array`, `bitpack-array`, `copy-forward`, `unbox-scalar-tuple`, `perceus-reuse`, `range-spec`, `kway-loop-reassoc`, `simd-loop-specialize`, `select-convert`, `word-peephole`, `signed-div-branch`) via `PassContract` / `PassContractUp` with `0` manual `mono_adm` calls.
2. **Cross-Subsystem `DagLand` Contract**: `PassContractTests` executes `landDagModule_contract`, `landDagModule_up_contract`, `optimizeThenLandDag_refines`, and `optimizeThenLandDag_refinesUp` alongside `perceus_localUnique_contract`.
3. **Open-Corpus Callgrind `Ir` Self-Test & Collection**: `optimization_observatory.py --self-test` verifies `profile_self_test` (direct attribution, 100-deep runtime chain absorption, slowly escaping cyclic runtime SCC absorption, closed unreachable runtime cycle isolation, repeated `calls=` under one `cfn=`, higher-order `lean_apply_1` caller/callback split, `bool` bypass rejection, and case/subpath/extension sealed-holdout firewall rejection).

## 3. Epistemic Partition

### Proved (`kernel-checked`, pure Lean kernel `[propext, Classical.choice, Quot.sound]`, registered in `AxiomAudit.lean`)
- `PassContract.modRefines_mono_adm`, `PassContract.modRefinesUp_refl`, `PassContract.modRefinesLaw`, `PassContract.modRefinesUpLaw`, `PassContract.rel_id`, `PassContract.rel_ofPointwise`, `PassContract.rel_weaken`, `PassContract.rel_weakenAdm`, `PassContract.rel_seq`, `PassContract.rel_seqSame`, `PassContract.rel_seqGuarded`, `PassContract.rel_seqGuardedSame`, `PassContract.rel_onExtOn`, `PassContract.iff_passSound`, `PassContract.ofPassSound`, `PassContract.up`, `PassContract.id_contract`, `PassContract.ofPointwise`, `PassContract.weaken`, `PassContract.weakenAdm`, `PassContract.seq`, `PassContract.seqSame`, `PassContract.seqGuarded`, `PassContract.seqGuardedSame`, `PassContract.onExtOn`, `PassContract.up_weaken`, `PassContract.up_weakenAdm`, `PassContract.up_seq`, `PassContract.up_seqSame`, `PassContract.up_onExtOn`, `PassContract.perceus_fuse_localUnique_contract`, `PassContract.perceus_localUnique_contract`, `PassContract.perceus_fusionFree_contract`, `PassContract.perceus_upFrom_contract`, `PassContract.perceus_not_contract_of_heapAlias`, `PassContract.landDagModule_modRefines`, `PassContract.landDagModule_contract`, `PassContract.landDagModule_up_contract`, `PassContract.retLitMutant_not_contract`, `PipelineRefines.optimizeModule_refines`, `PipelineUp.optimizeModule_refinesUpFrom`.

### Counterexample / Mutant-Refuted (`FALSE_GOAL` two-sided regressions)
- `PassContract.perceus_not_contract_of_heapAlias` (`PassContract.lean`): proves `∀ ext Pre Post, Pre heapAliasModule → ¬ PassContract ext strongAdm Pre Post PerceusReuse.runModule` (any precondition admitting `heapAliasModule` — including `Pre := fun _ => True` or `SlotUnread` — fails `ModRefines` for every external oracle because in-place reuse clobbers a heap-aliased live root).
- `PassContract.retLitMutant_not_contract` (`PassContract.lean`): proves `¬ PassContract ... (fun _ => retLitModule 2#64)` on `retLitModule 1#64`.

### Unchecked (Caller Obligations & TCB — `4/6` entries in `TRUSTED.md`; lines in `verification/continuity/TRUSTED_SIZE.md`)
- External C runtime shim laws (`ExtRenameFrom`, `ExtDeadOnFrom`, `RangeShimSpec`, `SetterSpec`, `ObjExt`, and `UnpackLawful` for the stage `unpackLoops`, which runs before them: for a module that it changes, `UnpackShims` (`ObjSetterSpec`, `ObjDeleteSpec`, `NatWordSpec`, `RangeShimSpec`), the two address laws also for the four functions of `UnpackLoops.reserved`, and calls only to functions of `A` before the stage) remain explicit theorem hypotheses as documented in `SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md`.
- Valgrind Callgrind `Ir` instruction-fetch counts (`profile_kind: "valgrind_callgrind_Ir"`) are deterministic hardware-independent dynamic instruction weights used strictly for open-corpus ranking in the Observatory (never labeled as wall-clock CPU sampling or latency claims).

### Outside Scope
- Profiling, reading, or inspecting any of the 8 sealed holdout `.lean` workloads (`calculator`, `edit_distance`, `hashmap_churn`, `priority_queue`, `records`, `rle`, `text_format`, `union_find`), which `is_forbidden_holdout_name` and `validate_profiles_dict` reject fail-closed.
