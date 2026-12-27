# Optimization Coverage Observatory & Consolidation Ledger

Schema: `lean-native.optimization_observatory.v1` · Anti-specialization firewall: `PASS` (`0` violations)

## 1. Six-Tier Optimization Knowledge Counts (Non-Conflated)

| Tier | Count |
| :--- | ---: |
| 1. Extracted examples | 14 |
| 2. Distinct rules | 67 |
| 3. Generalized theorem families | 14 |
| 4. Verified mathematical statements (`AxiomAudit`) | 2760 |
| 5. Integrated certified transformations | 14 |
| 6. Empirically profitable transformations (`benchmarkGate` passed) | 2 |

## 2. Consolidation & Via-Negativa Debt Ledger

| Metric | Current Value |
| :--- | ---: |
| Active algebra representations (target: consolidate 5 -> 1 shared bridge) | 5 |
| `WordPeephole.rewriteOp` monolithic dispatch arms | 13 |
| `CongruenceDag.DagStep` hardcoded algebraic constructors | 18 |
| `Driver/Optimize.lean` raw string-emitted helper theorems | 12 |
| `PipelineRefines.lean` manual `ModRefines.mono_adm` calls | 10 |
| Trusted entries (`TRUSTED.md`, hard cap `<= 6`) | 4 |
| Trusted files / total trusted LOC | 4 files / 3756 LOC |

## 3. Partitioned Corpus & 4-Stage Survival Funnel

- **Open discovery workloads**: `20`
- **Sealed held-out workload IDs (firewall-enforced)**: `8` (`calculator, edit_distance, hashmap_churn, priority_queue, records, rle, text_format, union_find`)
- **Real-world application modules**: `7`

| Artifact | Workload | 1. IR Fires | 2. Survives Lowering | 3. Improves Code | 4. Improves Time |
| :--- | :--- | :---: | :---: | :---: | :---: |
| `WL-CODEC-JSONTAPE.csimp-stock` | `WL-CODEC-JSONTAPE` | yes | yes | unmeasured | yes |
| `WL-CRYPTO-SIPROUND.backend-hybrid` | `WL-CRYPTO-SIPROUND` | unmeasured | yes | unmeasured | no |
| `WL-CRYPTO-SIPROUND.backend-lnir` | `WL-CRYPTO-SIPROUND` | no | no | no | no |
| `WL-CRYPTO-SIPROUND.optimize-pipeline` | `WL-CRYPTO-SIPROUND` | no | no | no | no |
| `WL-HASH-XXH64.csimp-stock` | `WL-HASH-XXH64` | yes | yes | unmeasured | yes |
| `WL-NUM-HOTPOLY.backend-hybrid` | `WL-NUM-HOTPOLY` | unmeasured | yes | unmeasured | yes |
| `WL-NUM-HOTPOLY.backend-lnir` | `WL-NUM-HOTPOLY` | no | no | no | no |
| `WL-NUM-HOTPOLY.optimize-pipeline` | `WL-NUM-HOTPOLY` | yes | yes | unmeasured | no |
| `WL-UI-SDF.csimp-stock` | `WL-UI-SDF` | yes | yes | unmeasured | yes |

## 4. Sites with and without a Rewrite

`emit-llvm --opt-facts` over 44 programs: 24 ordinary programs (8 held out, only in the sums), 13 of native-benchmarks (with its harness), 7 real modules. Compiler built from `855a45d42a50` (tree `252b0fb00843`, SHA-256 of the binary `57c305157b3d`), ordinary suite `855a45d42a50`, native-benchmarks `4ef5a692cbf1`. Later compiler changes show only after a new `--collect-decisions`.

**These are counts of code sites, not speed.** A reason is the answer of the pass's own decision, not an interpretation; `stopped-at-…` names the instruction where its walk ended. A pass that runs twice has two stages and counts a site in both.

The time columns say `no profile`: no CPU samples were taken for this collection.

| Stage | Pass | Runs | Considered | Applied | Not applied | Programs with a rewrite | Time in rewritten declarations |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| 0 | `inline-cases` | `InlineGuard.runModule` | 21215 | 2212 | 19003 | 44 of 44 | no profile |
| 1 | `copy-forward` | `CopyForward.runModule` | 5789 | 5789 | 0 | 44 of 44 | no profile |
| 2 | `fold-scalar-init` | `FoldScalarInit.runModule` | 2788 | 0 | 2788 | 0 of 44 | no profile |
| 3 | `scalar-join-args` | `ScalarJoinArgs.factorModule` | 5079 | 32 | 5047 | 7 of 44 | no profile |
| 4 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 15388 | 80 | 15308 | 9 of 44 | no profile |
| 5 | `copy-forward` | `CopyForward.runModule` | 42 | 42 | 0 | 7 of 44 | no profile |
| 6 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 15308 | 42 | 15266 | 7 of 44 | no profile |
| 7 | `perceus-reuse` | `PerceusReuse.runModule` | 14321 | 83 | 14238 | 28 of 44 | no profile |
| 8 | `word-peephole` | `WordPeephole.runModule` | 3655 | 117 | 3538 | 4 of 44 | no profile |
| 9 | `nat-countdown-spec` | `NatCountdownSpec.runModule` | 2230 | 0 | 2230 | 0 of 44 | no profile |
| 10 | `range-spec` | `RangeSpec.runModule Analysis.RangePlan.plan` | 2230 | 19 | 2211 | 12 of 44 | no profile |
| 11 | `signed-div-branch` | `SignedDivBranch.runModule` | 0 | 0 | 0 | 0 of 44 | no profile |

Programs: all (ordinary open / ordinary held out / native-benchmarks / real modules).

| Stage | Pass | Reason | Sites | Share of the stage's sites | Programs | Time in such declarations |
| ---: | :--- | :--- | ---: | ---: | :--- | ---: |
| 0 | `inline-cases` | `no-such-candidate` | 15108 | 71.2 % | 43 (16 / 8 / 13 / 6) | no profile |
| 0 | `inline-cases` | `scrutinee-unknown` | 3094 | 14.6 % | 44 (16 / 8 / 13 / 7) | no profile |
| 0 | `inline-cases` | `depth-limit` | 801 | 3.8 % | 33 (16 / 8 / 3 / 6) | no profile |
| 2 | `fold-scalar-init` | `no-write-next` | 2387 | 85.6 % | 44 (16 / 8 / 13 / 7) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-call` | 165 | 5.9 % | 9 (4 / 2 / 0 / 3) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-alloc` | 89 | 3.2 % | 4 (0 / 0 / 0 / 4) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-jump` | 65 | 2.3 % | 5 (3 / 0 / 0 / 2) | no profile |
| 2 | `fold-scalar-init` | `no-scalar-field` | 53 | 1.9 % | 21 (13 / 6 / 0 / 2) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-return` | 15 | 0.5 % | 5 (1 / 0 / 1 / 3) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-join` | 12 | 0.4 % | 3 (1 / 0 / 0 / 2) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-rc-dec` | 2 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 3 | `scalar-join-args` | `no-write-next` | 2387 | 47.0 % | 44 (16 / 8 / 13 / 7) | no profile |
| 3 | `scalar-join-args` | `no-new-object` | 1599 | 31.5 % | 43 (15 / 8 / 13 / 7) | no profile |
| 3 | `scalar-join-args` | `stopped-at-call` | 314 | 6.2 % | 28 (13 / 7 / 2 / 6) | no profile |
| 3 | `scalar-join-args` | `stopped-at-jump` | 225 | 4.4 % | 18 (9 / 5 / 0 / 4) | no profile |
| 3 | `scalar-join-args` | `stopped-at-return` | 184 | 3.6 % | 24 (9 / 6 / 3 / 6) | no profile |
| 3 | `scalar-join-args` | `stopped-at-alloc` | 179 | 3.5 % | 10 (4 / 1 / 0 / 5) | no profile |
| 3 | `scalar-join-args` | `stopped-at-join` | 89 | 1.8 % | 10 (4 / 2 / 0 / 4) | no profile |
| 3 | `scalar-join-args` | `no-scalar-field` | 53 | 1.0 % | 21 (13 / 6 / 0 / 2) | no profile |
| 3 | `scalar-join-args` | `stopped-at-cases` | 15 | 0.3 % | 3 (0 / 0 / 0 / 3) | no profile |
| 3 | `scalar-join-args` | `stopped-at-rc-dec` | 2 | 0.0 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `value-unknown` | 6130 | 39.8 % | 44 (16 / 8 / 13 / 7) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 3373 | 21.9 % | 43 (16 / 8 / 13 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-call` | 1994 | 13.0 % | 43 (16 / 8 / 13 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-alloc` | 1514 | 9.8 % | 38 (12 / 8 / 13 / 5) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-jump` | 931 | 6.1 % | 30 (13 / 7 / 4 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `still-used` | 563 | 3.7 % | 26 (4 / 4 / 12 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-return` | 449 | 2.9 % | 43 (16 / 7 / 13 / 7) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-join` | 232 | 1.5 % | 24 (12 / 6 / 0 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `count-not-one` | 99 | 0.6 % | 9 (2 / 1 / 2 / 4) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 12 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-operation` | 6 | 0.0 % | 1 (1 / 0 / 0 / 0) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-cases` | 5 | 0.0 % | 2 (0 / 1 / 0 / 1) | no profile |
| 6 | `unbox-scalar-tuple` | `value-unknown` | 6127 | 40.0 % | 44 (16 / 8 / 13 / 7) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 3337 | 21.8 % | 43 (16 / 8 / 13 / 6) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-call` | 1994 | 13.0 % | 43 (16 / 8 / 13 / 6) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-alloc` | 1514 | 9.9 % | 38 (12 / 8 / 13 / 5) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-jump` | 934 | 6.1 % | 30 (13 / 7 / 4 / 6) | no profile |
| 6 | `unbox-scalar-tuple` | `still-used` | 563 | 3.7 % | 26 (4 / 4 / 12 / 6) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-return` | 449 | 2.9 % | 43 (16 / 7 / 13 / 7) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-join` | 232 | 1.5 % | 24 (12 / 6 / 0 / 6) | no profile |
| 6 | `unbox-scalar-tuple` | `count-not-one` | 99 | 0.6 % | 9 (2 / 1 / 2 / 4) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 12 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-cases` | 5 | 0.0 % | 2 (0 / 1 / 0 / 1) | no profile |
| 7 | `perceus-reuse` | `not-known-as-boxed-number` | 8132 | 56.8 % | 44 (16 / 8 / 13 / 7) | no profile |
| 7 | `perceus-reuse` | `stopped-at-rc-dec` | 1957 | 13.7 % | 44 (16 / 8 / 13 / 7) | no profile |
| 7 | `perceus-reuse` | `stopped-at-rc-inc` | 1677 | 11.7 % | 32 (14 / 7 / 5 / 6) | no profile |
| 7 | `perceus-reuse` | `stopped-at-call` | 974 | 6.8 % | 43 (16 / 8 / 13 / 6) | no profile |
| 7 | `perceus-reuse` | `stopped-at-alloc` | 625 | 4.4 % | 36 (12 / 7 / 13 / 4) | no profile |
| 7 | `perceus-reuse` | `stopped-at-jump` | 557 | 3.9 % | 12 (3 / 2 / 2 / 5) | no profile |
| 7 | `perceus-reuse` | `stopped-at-return` | 170 | 1.2 % | 20 (4 / 2 / 10 / 4) | no profile |
| 7 | `perceus-reuse` | `stopped-at-join` | 141 | 1.0 % | 16 (7 / 3 / 0 / 6) | no profile |
| 7 | `perceus-reuse` | `stopped-at-cases` | 5 | 0.0 % | 2 (0 / 1 / 0 / 1) | no profile |
| 8 | `word-peephole` | `unchanged` | 3538 | 96.8 % | 34 (11 / 6 / 13 / 4) | no profile |
| 9 | `nat-countdown-spec` | `other-shape` | 2230 | 100.0 % | 44 (16 / 8 / 13 / 7) | no profile |
| 10 | `range-spec` | `no-nat-operation` | 1597 | 71.6 % | 44 (16 / 8 / 13 / 7) | no profile |
| 10 | `range-spec` | `no-self-tail-call` | 459 | 20.6 % | 37 (11 / 7 / 13 / 6) | no profile |
| 10 | `range-spec` | `too-many-calls` | 63 | 2.8 % | 35 (15 / 8 / 7 / 5) | no profile |
| 10 | `range-spec` | `round-allocates-or-applies` | 43 | 1.9 % | 26 (6 / 4 / 13 / 3) | no profile |
| 10 | `range-spec` | `too-large` | 31 | 1.4 % | 9 (1 / 1 / 1 / 6) | no profile |
| 10 | `range-spec` | `no-plan-pays` | 18 | 0.8 % | 10 (2 / 4 / 0 / 4) | no profile |

Reasons on the closed lists that no site had: `inline-cases`: `arm-fields`, `arm-names`, `module-check-failed`, `no-matching-arm`; `copy-forward`: `name-bound-again`, `not-one-source`, `source-bound-again`, `source-type`; `fold-scalar-init`: `too-many-fields`; `scalar-join-args`: `declaration-too-large`, `names-clash`, `parameter-not-owned`, `search-limit`, `still-used`, `too-many-fields`, `unit-parameter`; `unbox-scalar-tuple`: `other-type`, `search-limit`, `too-wide`; `perceus-reuse`: `count-not-one`; `nat-countdown-spec`: `object-types-not-certain`, `runtime-function-redefined`; `range-spec`: `object-types-not-certain`, `runtime-function-redefined`, `tag-already-read`; `signed-div-branch`: `divisor-is-a-nonzero-literal`.

Missed optimizations: every pass once more on the finished module. `signed-div-branch` is left out, because it finds its own division again behind its branch.

| Pass | Declarations it still changes | Programs |
| :--- | ---: | ---: |
| `copy-forward` | 3 | 1 of 44 |
| `fold-scalar-init` | 0 | 0 of 44 |
| `inline-cases` | 24 | 3 of 44 |
| `nat-countdown-spec` | 0 | 0 of 44 |
| `perceus-reuse` | 0 | 0 of 44 |
| `range-spec` | 0 | 0 of 44 |
| `scalar-join-args` | 0 | 0 of 44 |
| `unbox-scalar-tuple` | 0 | 0 of 44 |
| `word-peephole` | 1 | 1 of 44 |

### Functions left to stock Lean

No rewrite of any pass is in their machine code. Each function has one reason.

`never reached`: refused before the first pass. `fell back`: the passes ran, then the result was dropped.

| When | Reason | Functions | Programs | Time in them |
| :--- | :--- | ---: | ---: | ---: |
| never reached | `Float/Float32 C-ABI delegated to stock backend` | 12 | 2 | no profile |
| fell back | `calls_fallback_or_entry` | 47 | 27 | no profile |
| never reached | `nullary_or_closed_const` | 58 | 22 | no profile |
| never reached | `unsafe declaration excluded by policy` | 122 | 36 | no profile |
| never reached | `unsupported LCNF del` | 44 | 25 | no profile |

What the functions that fell back call and nothing provides. One can lack several, so these shares do not add up:

| Callee | Functions | Programs | Time in them |
| :--- | ---: | ---: | ---: |
| `lean_native_rt_array_propagate_mark` | 10 | 2 | no profile |
| `lean_native_rt_byte_array_data` | 2 | 1 | no profile |
| `lean_native_rt_float_array_size` | 2 | 1 | no profile |
| `lean_native_rt_mk_empty_float_array` | 7 | 1 | no profile |

### What clang's vectorizers did with this code

`build-exe --clang-remarks` (hybrid, `--no-kernel`), Lean functions only, those compiled by stock Lean included; the runtime is left out. `loop-vectorize`: a site is a loop. `slp-vectorizer`: a site is a group of scalar operations. `thin` is the default of a hybrid build; there the linker inlines first, so the loops are not the same ones as with `off`.

**These are counts of code sites, not speed.** The reasons are clang's names. A loop with several reasons has the call as its reason if one is there, else the first that clang gives. **So a call as the reason does not mean that the loop would be vectorized without it**: the second table counts every obstacle that clang names at a refused loop. The programs of native-benchmarks share a harness, and its functions count in each.

clang writes remarks and not loops. Where the remarks of a function do not say which loop they belong to, the group is under `Cannot tell` and in no other column. A loop about which clang writes nothing is not counted at all.

| Suite | LTO | Pass | Sites | Vectorized | Cannot tell | Functions with a refusal | Of these with a call | Refused sites with one obstacle only | Time in functions with a refusal |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ordinary (24) | off | `loop-vectorize` | 157 | 0 | 0 | 146 | 134 (92 %) | 5 of 157 | not measured |
| ordinary (24) | off | `slp-vectorizer` | 592 | 2 | 0 | 247 | does not apply | 590 of 590 | not measured |
| ordinary (24) | thin | `loop-vectorize` | 112 | 0 | 0 | 94 | 88 (94 %) | 7 of 112 | not measured |
| ordinary (24) | thin | `slp-vectorizer` | 460 | 6 | 0 | 117 | does not apply | 454 of 454 | not measured |
| native-benchmarks (13) | off | `loop-vectorize` | 135 | 4 | 0 | 115 | 112 (97 %) | 2 of 131 | not measured |
| native-benchmarks (13) | off | `slp-vectorizer` | 735 | 1 | 0 | 271 | does not apply | 734 of 734 | not measured |
| native-benchmarks (13) | thin | `loop-vectorize` | 95 | 4 | 0 | 77 | 54 (70 %) | 22 of 91 | not measured |
| native-benchmarks (13) | thin | `slp-vectorizer` | 309 | 1 | 0 | 105 | does not apply | 308 of 308 | not measured |

| Suite | LTO | Pass | Refused sites | Obstacles named, with the number of sites |
| :--- | :--- | :--- | ---: | :--- |
| ordinary | off | `loop-vectorize` | 157 | `NonReductionValueUsedOutsideLoop` 155, `CantVectorizeLibcall` 145, `CantComputeNumberOfIterations` 139, `NoInductionVariable` 139, `NoCFGForSelect` 133, `UnknownLatchExitCountEarlyExitLoop` 122, `UnsupportedUncountableLoop` 13, `CantVectorizeInstruction` 11, `EarlyExitTooManySuccessors` 4, `InterleavingNotBeneficial` 2, `VectorizationNotBeneficial` 2 |
| ordinary | off | `slp-vectorizer` | 590 | `NotBeneficial` 312, `NotPossible` 278 |
| ordinary | thin | `loop-vectorize` | 112 | `NonReductionValueUsedOutsideLoop` 112, `CantVectorizeLibcall` 104, `NoCFGForSelect` 96, `CantComputeNumberOfIterations` 93, `NoInductionVariable` 93, `UnknownLatchExitCountEarlyExitLoop` 79, `CantVectorizeInstruction` 12, `UnsupportedUncountableLoop` 10, `EarlyExitTooManySuccessors` 4 |
| ordinary | thin | `slp-vectorizer` | 454 | `NotBeneficial` 247, `NotPossible` 207 |
| native-benchmarks | off | `loop-vectorize` | 131 | `NonReductionValueUsedOutsideLoop` 127, `CantVectorizeLibcall` 122, `NoCFGForSelect` 86, `UnknownLatchExitCountEarlyExitLoop` 84, `CantComputeNumberOfIterations` 81, `NoInductionVariable` 78, `CantVectorizeInstruction` 44, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 1, `LoopContainsUnsupportedSwitch` 1, `UnsupportedUncountableLoop` 1 |
| native-benchmarks | off | `slp-vectorizer` | 734 | `NotPossible` 564, `NotBeneficial` 170 |
| native-benchmarks | thin | `loop-vectorize` | 91 | `NonReductionValueUsedOutsideLoop` 89, `CantVectorizeLibcall` 63, `NoCFGForSelect` 56, `CantComputeNumberOfIterations` 51, `NoInductionVariable` 50, `UnknownLatchExitCountEarlyExitLoop` 50, `CantVectorizeInstruction` 14, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 2, `InterleavingNotBeneficial` 2, `LoopContainsUnsupportedSwitch` 2, `UnsupportedUncountableLoop` 2, `VectorizationNotBeneficial` 2 |
| native-benchmarks | thin | `slp-vectorizer` | 308 | `NotPossible` 195, `NotBeneficial` 113 |

By the one reason of each site:

| Suite | LTO | Pass | Reason | Sites | Functions | Programs | Time in such functions |
| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| ordinary | off | `loop-vectorize` | `CantVectorizeLibcall` | 145 | 134 | 24 | not measured |
| ordinary | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 10 | 10 | 5 | not measured |
| ordinary | off | `loop-vectorize` | `VectorizationNotBeneficial` | 2 | 2 | 1 | not measured |
| ordinary | off | `slp-vectorizer` | `NotBeneficial` | 312 | 181 | 24 | not measured |
| ordinary | off | `slp-vectorizer` | `NotPossible` | 278 | 154 | 24 | not measured |
| ordinary | thin | `loop-vectorize` | `CantVectorizeLibcall` | 104 | 88 | 23 | not measured |
| ordinary | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 8 | 8 | 5 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotBeneficial` | 247 | 99 | 24 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotPossible` | 207 | 78 | 24 | not measured |
| native-benchmarks | off | `loop-vectorize` | `CantVectorizeLibcall` | 122 | 112 | 13 | not measured |
| native-benchmarks | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 6 | 6 | 4 | not measured |
| native-benchmarks | off | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 3 | not measured |
| native-benchmarks | off | `slp-vectorizer` | `NotPossible` | 564 | 212 | 13 | not measured |
| native-benchmarks | off | `slp-vectorizer` | `NotBeneficial` | 170 | 88 | 13 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `CantVectorizeLibcall` | 63 | 54 | 13 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 25 | 25 | 9 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `VectorizationNotBeneficial` | 2 | 2 | 2 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `LoopContainsUnsupportedSwitch` | 1 | 1 | 1 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotPossible` | 195 | 82 | 13 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotBeneficial` | 113 | 51 | 13 | not measured |
