# Spec Card — Wave 9: `LCNF del` Ingestion, Certified Stdlib Loop Provenance, Generalized `RangePlan` & `NatCountdownSpec` Retirement

- **Repository**: `lfglabs-dev/lean-native`
- **Sync Base Commit**: `b039b78b770e0aef67736ab4f7edc7f25067018c`
- **Track**: Campaign 4 — Wave 9 (`feat/wave9-lcnf-del-stdlib-loops-rangespec`)
- **Covered Files**:
  - `runtime/lean_native_rt.c`, `LeanNative/Backend/RuntimeAbi.lean`, `LeanNative/Analysis/ObjTypes.lean`
  - `LeanNative/IR/LCNFIngest.lean`, `LeanNative/IR/IngestValidate.lean`, `LeanNative/Driver/BuildExe.lean`
  - `LeanNative/Semantics/LCNFEval.lean`, `LeanNative/Proofs/Ingest/IngestSimHeap.lean`, `LeanNative/Proofs/Ingest/IngestSimTyped.lean`, `LeanNative/Proofs/Ingest/IngestUnfold.lean`, `LeanNative/Proofs/Ingest/IngestUnfoldFrag.lean`, `LeanNative/Proofs/Ingest/IngestSoundness.lean`, `LeanNative/Proofs/Ingest/LCNFEvalWit.lean`, `LeanNative/Proofs/Continuity/IngestEmitContinuity.lean`
  - `LeanNative/Analysis/RangePlan.lean`, `LeanNative/Transform/RangeSpec.lean`, `LeanNative/Transform/Pipeline.lean`, `LeanNative/Transform/Decision/Pipeline.lean`, `LeanNative/Transform/Eligible/Pipeline.lean`
  - `LeanNative/Proofs/Passes/RangeSpecRules.lean`, `LeanNative/Proofs/Passes/RangeSpecProofs.lean`, `LeanNative/Proofs/Passes/RangeSpecWitness.lean`, `LeanNative/Proofs/Passes/PipelineRefines.lean`, `LeanNative/Proofs/Passes/PipelineUp.lean`, `LeanNative/Proofs/Passes/InlComp.lean`, `LeanNative/Proofs/Passes/OptStep.lean`, `LeanNative/Proofs/AxiomAudit.lean`
  - `LeanNative/Tests/Wave9CoverageTests.lean`, `LeanNative/Tests/IngestEmitSpecLock.lean`, `LeanNative/Tests/RuntimeLawTests.lean`

## 1. Plain-Lean Domain Requirements

| Requirement | Lean Declaration | Guarantee |
| :--- | :--- | :--- |
| **Shallow constructor cell deletion (`Code.del`) lowering & simulation** | `heapDelShallow`, `ShimAgree.del`, `lower_del_inv`, `inFrag_del`, `ingest_sound_final`, `del_keeps_field`, `del_lcnf_accepted_both` | `Code.del fv k` lowers to `.call unitV .unit "lean_native_rt_del_object" [vid] k'` (forwarding `<lean/lean.h>` `lean_del_object`: `!lean_is_scalar` guard + `lean_free_object`), independently validated by `IngestValidate.normCode`; erases live heap pointer cells without decrementing projected fields (`delPtr`) and is a no-op on tagged scalars (`delScalar`), preserving `HeapConf` and end-to-end `LCNFEval → OmniEval` simulation (`del_keeps_field` semantic trace; `del_lcnf_accepted_both` syntactic ingest+validator acceptance witness). |
| **Closed toolchain loop provenance (`while` + `Array`/`ByteArray` loops)** | `LCNFIngest.LoopTemplate`, `LCNFIngest.loopTemplates`, `LCNFIngest.loopRefusal?`, `BuildExe.loopTemplateOfCopy?`, `BuildExe.whileCopies` | Admits specialized `_at_` copies of the 8 toolchain loop templates (`Init.While.repeatM.erased`, `Array.{foldlMUnsafe.fold, foldrMUnsafe.fold, forIn'Unsafe.loop, mapMUnsafe.map, anyMUnsafe.any}`, `ByteArray.{forInUnsafe.loop, foldlMUnsafe.fold}`) only when a fresh compile of a safe kernel definition in a clean toolchain-only environment produces identical normalized LCNF code and matching `LoopTemplate` identity at every helper position. |
| **`RangeSpec` / `RangePlan` across allocating rounds, cyclic `.jp` loops & `2^63 - 1` countdowns** | `RangeSpec.litRule`, `RangeSpec.trDecl`, `RangePlan.Round`, `RangePlan.hasCyclicJp`, `RangePlan.loopTests`, `RangePlan.plans`, `RangeSpecRules.litRule_ok`, `RangeSpecProofs.enter_ok`, `RangeSpecRules.runModule_passSound` | Elides dead boxed `.letLit d .obj (.imm n)` inside unboxed loop arms (`litRule_ok`), keeps tail-recursive slow-arm re-entry (`enter_ok`) so `BigNat` countdown prefixes re-enter the specialized scalar loop once `< 2^63`, widens subtraction countdown entry `.small` tests to `2^63 - 1`, admits register-only allocating rounds (`Round.allocs`), and plans entry tests on cyclic internal `.jp` declarations (`hasCyclicJp`). Internal heuristic witness `RangeSpecWitness.fetched_planned` updated under Row 4 (`[0, 25] → [0, 25, 55]`) with unchanged `runModule_passSound` external refinement contract because dead `.imm` elision halves per-literal code duplication in `fetched n`. |
| **Via-Negativa retirement of `0/44`-firing `NatCountdownSpec` from `defaultPasses`** | `Transform.defaultPasses` (`15 → 14` stages), `PipelineRefines.optimizeModule_refines`, `PipelineUp.optimizeModule_refinesUpFrom`, `InlOwn.optimizeModule_modRefinesOn_own_ranges`, `OptStep.RuntimeLawsFrom`, `PipelineRefines.joint_firing` | Removes `NatCountdownSpec` from the live optimization pipeline and eliminates the `NatShimSpec` runtime assumption and `NatCountdownSpecProofs.admitted` entry obligation from `optimizeModule_refines*`, `optimizeModule_modRefinesOn_own_ranges`, and `RuntimeLawsFrom`, while proving `RangeSpec` itself specializes `NatCountdownSpec`'s canonical countdown witness (`joint_firing`). |

## 2. Reachable Concrete Positive Traces

1. **Shallow `Code.del` Field Survival (`LCNFEvalWit.del_keeps_field` & `del_ingest_lowered`)**: `let y := oproj[0] x; del x; return y` on `delHeap` (`x ↦ cell 0` holding `cell 1` with `rc = 1`) lowers to `.letOp 1 .obj (.projObj 0) [0] (.call 2 .unit "lean_native_rt_del_object" [0] (.ret 1))`, passes `IngestValidate.validateDecl`, and evaluates to `.ptr 1` with `cell 1` still live, whereas the `.rcDec` translation gets stuck (`del_as_rcDec_stuck`).
2. **Stdlib `Array`/`ByteArray` Loop Ingestion (`Wave9CoverageTests`)**: Safe `Array.foldl`, `for x in arr`, `Array.map`, `for b in bytes`, and `ByteArray.foldl` functions and their specialized `_at_` helper copies pass `acceptedCopies` with verified `LoopTemplate` identities and compile to native `LNIR0` declarations in `m.decls` with `0` safe-cone `unsafe declaration excluded by policy` fallbacks and `0` `lean_native_rt_array_propagate_mark` unresolved-callee fallbacks, while forged `LoopTemplate` definitions and `unsafeFold` helpers are rejected fail-closed.
3. **Allocating Tail-Recursive & Cyclic-`.jp` `RangeSpec` Demotion (`Wave9CoverageTests`)**: Both an allocating `MProd`/`Prod`-style tail-recursive `Nat` loop and a `no-self-tail-call` cyclic-`.jp` `Nat` loop receive accepted `RangeSpec.Plan`s eliminating `lean_native_rt_nat_add` / `lean_native_rt_nat_dec_lt` inside the fast loop body.

## 3. Epistemic Partition

### Proved (`kernel-checked`, pure Lean kernel `[propext, Classical.choice, Quot.sound]`, registered in `AxiomAudit.lean`)
- `Ingest.lower_del_inv`, `Ingest.inFrag_del`, `Ingest.ingest_sound_final`, `Ingest.ingest_sound_final_world`, `LCNFEvalWit.del_keeps_field`, `LCNFEvalWit.del_ingest_lowered`, `Continuity.del_lcnf_accepted_both`, `Decision.RangeSpec.choose_accepted`, `RangeSpecRules.runModule_passSound`, `PipelineRefines.optimizeModule_refines`, `PipelineRefines.joint_firing`, `PipelineUp.optimizeModule_refinesUp`, `PipelineUp.optimizeModule_refinesUpFrom`, `InlOwn.optimizeModule_modRefinesOn_own_ranges`.

### Counterexample / Mutant-Refuted (`FALSE_GOAL` two-sided regressions)
- `LCNFEvalWit.del_as_rcDec_stuck` & `Wave1BTests`: proves translating `Code.del` to `.rcDec` frees projected fields (`¬ OmniEval ...`) and fails `IngestValidate.validateDecl` in both directions (`validateDecl (rcFixture true) rcDecDecl = false` and `validateDecl (rcFixture false) delDecl = false`).
- `Continuity.strLit_lcnf_rejected_both`, `Ingest.lower_fun_rejected`, `Ingest.inFrag_fun`: proves unsupported LCNF constructs remain rejected by both `lowerImpureCode` and `inFragAux`.
- `Wave9CoverageTests` & `DecisionTests`: proves closure-calling rounds (`lean_native_rt_apply_1`) remain refused by `RangePlan` (`round-allocates-or-applies`), non-loop `Nat` bodies without literal bounds remain refused (`no-self-tail-call`), and unsafe user definitions reaching stdlib loops remain refused fail-closed (`copy: of no safe definition`).

### Unchecked (Caller Obligations & TCB — `TRUSTED.md` `4/6` entries)
- `ShimAgree.del` (linking `lean_native_rt_del_object` to `<lean/lean.h>` `lean_del_object`, tested via the `DelShallow` heap-transition law on exclusive parent + heap-allocated child constructors and the planted recursive-decrement mutant `bad_del_object_dec` in `RuntimeLawTests`), `RangeShimSpec`, `ObjExt`, and `BuildExe.whileCopies` fresh-compile provenance + toolchain `@[implemented_by]` bridges remain explicit `TRUSTED.md` / `ownership.json` / `map.json` boundaries.

### Outside Scope
- Unboxed flat scalar buffer representation for `Array UInt64` / `BitVec 64` finite-domain state packing (scheduled for Wave 10 `RepIso`).
