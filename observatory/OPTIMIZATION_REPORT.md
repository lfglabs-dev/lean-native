# Optimization Coverage Observatory & Consolidation Ledger

Schema: `lean-native.optimization_observatory.v1` · Anti-specialization firewall: `PASS` (`0` violations)

## 1. Six-Tier Optimization Knowledge Counts (Non-Conflated)

| Tier | Count |
| :--- | ---: |
| 1. Extracted examples | 14 |
| 2. Distinct rules | 67 |
| 3. Generalized theorem families | 15 |
| 4. Verified mathematical statements (`AxiomAudit`) | 2882 |
| 5. Integrated certified transformations | 15 |
| 6. Empirically profitable transformations (`benchmarkGate` passed) | 2 |

## 2. Consolidation & Via-Negativa Debt Ledger

| Metric | Current Value |
| :--- | ---: |
| Active algebra representations (target: consolidate 5 -> 1 shared bridge) | 4 |
| `WordPeephole.rewriteOp` monolithic dispatch arms | 13 |
| `CongruenceDag.DagStep` hardcoded algebraic constructors | 18 |
| `Driver/Optimize.lean` raw string-emitted helper theorems | 12 |
| `PipelineRefines.lean` manual `ModRefines.mono_adm` calls | 11 |
| Trusted entries (`TRUSTED.md`, hard cap `<= 6`) | 4 |
| Trusted files / total trusted LOC | 4 files / 3966 LOC |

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

`emit-llvm --opt-facts` over 44 programs: 24 ordinary programs (8 held out, only in the sums), 13 of native-benchmarks (with its harness), 7 real modules. Compiler built from `e0b51b700e44` (tree `ad84be553e8c`, SHA-256 of the binary `7cdb48473c95`), ordinary suite `e0b51b700e44`, native-benchmarks `a480815be073`. Later compiler changes show only after a new `--collect-decisions`.

**These are counts of code sites, not speed.** A reason is the answer of the pass's own decision, not an interpretation; `stopped-at-…` names the instruction where its walk ended. A pass that runs twice has two stages and counts a site in both.

The time columns say `no profile`: no CPU samples were taken for this collection.

| Stage | Pass | Runs | Considered | Applied | Not applied | Programs with a rewrite | Time in rewritten declarations |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| 0 | `inline-cases` | `InlineGuard.runModule` | 21454 | 2217 | 19237 | 44 of 44 | no profile |
| 1 | `copy-forward` | `CopyForward.runModule` | 5813 | 5813 | 0 | 44 of 44 | no profile |
| 2 | `fold-scalar-init` | `FoldScalarInit.runModule` | 2860 | 0 | 2860 | 0 of 44 | no profile |
| 3 | `scalar-join-args` | `ScalarJoinArgs.factorModule` | 5214 | 32 | 5182 | 7 of 44 | no profile |
| 4 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 15569 | 80 | 15489 | 9 of 44 | no profile |
| 5 | `copy-forward` | `CopyForward.runModule` | 42 | 42 | 0 | 7 of 44 | no profile |
| 6 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 15489 | 42 | 15447 | 7 of 44 | no profile |
| 7 | `perceus-reuse` | `PerceusReuse.runModule` | 14438 | 87 | 14351 | 28 of 44 | no profile |
| 8 | `kway-loop-reassoc` | `KWayLoopReassoc.runModule` | 28 | 0 | 28 | 0 of 44 | no profile |
| 9 | `word-peephole` | `WordPeephole.runModule` | 3692 | 117 | 3575 | 4 of 44 | no profile |
| 10 | `nat-countdown-spec` | `NatCountdownSpec.runModule` | 2248 | 0 | 2248 | 0 of 44 | no profile |
| 11 | `range-spec` | `RangeSpec.runModule Analysis.RangePlan.plan` | 2248 | 19 | 2229 | 12 of 44 | no profile |
| 12 | `signed-div-branch` | `SignedDivBranch.runModule` | 0 | 0 | 0 | 0 of 44 | no profile |

Programs: all (ordinary open / ordinary held out / native-benchmarks / real modules).

| Stage | Pass | Reason | Sites | Share of the stage's sites | Programs | Time in such declarations |
| ---: | :--- | :--- | ---: | ---: | :--- | ---: |
| 0 | `inline-cases` | `no-such-candidate` | 15256 | 71.1 % | 43 (16 / 8 / 13 / 6) | no profile |
| 0 | `inline-cases` | `scrutinee-unknown` | 3180 | 14.8 % | 44 (16 / 8 / 13 / 7) | no profile |
| 0 | `inline-cases` | `depth-limit` | 801 | 3.7 % | 33 (16 / 8 / 3 / 6) | no profile |
| 2 | `fold-scalar-init` | `no-write-next` | 2455 | 85.8 % | 44 (16 / 8 / 13 / 7) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-call` | 169 | 5.9 % | 9 (4 / 2 / 0 / 3) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-alloc` | 89 | 3.1 % | 4 (0 / 0 / 0 / 4) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-jump` | 65 | 2.3 % | 5 (3 / 0 / 0 / 2) | no profile |
| 2 | `fold-scalar-init` | `no-scalar-field` | 53 | 1.9 % | 21 (13 / 6 / 0 / 2) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-return` | 15 | 0.5 % | 5 (1 / 0 / 1 / 3) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-join` | 12 | 0.4 % | 3 (1 / 0 / 0 / 2) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-rc-dec` | 2 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 3 | `scalar-join-args` | `no-write-next` | 2455 | 47.1 % | 44 (16 / 8 / 13 / 7) | no profile |
| 3 | `scalar-join-args` | `no-new-object` | 1626 | 31.2 % | 43 (15 / 8 / 13 / 7) | no profile |
| 3 | `scalar-join-args` | `stopped-at-call` | 331 | 6.3 % | 29 (13 / 8 / 2 / 6) | no profile |
| 3 | `scalar-join-args` | `stopped-at-jump` | 225 | 4.3 % | 18 (9 / 5 / 0 / 4) | no profile |
| 3 | `scalar-join-args` | `stopped-at-return` | 199 | 3.8 % | 25 (10 / 6 / 3 / 6) | no profile |
| 3 | `scalar-join-args` | `stopped-at-alloc` | 179 | 3.4 % | 10 (4 / 1 / 0 / 5) | no profile |
| 3 | `scalar-join-args` | `stopped-at-join` | 97 | 1.9 % | 13 (6 / 3 / 0 / 4) | no profile |
| 3 | `scalar-join-args` | `no-scalar-field` | 53 | 1.0 % | 21 (13 / 6 / 0 / 2) | no profile |
| 3 | `scalar-join-args` | `stopped-at-cases` | 15 | 0.3 % | 3 (0 / 0 / 0 / 3) | no profile |
| 3 | `scalar-join-args` | `stopped-at-rc-dec` | 2 | 0.0 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `value-unknown` | 6191 | 39.8 % | 44 (16 / 8 / 13 / 7) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 3404 | 21.9 % | 43 (16 / 8 / 13 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-call` | 2000 | 12.8 % | 43 (16 / 8 / 13 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-alloc` | 1534 | 9.9 % | 39 (13 / 8 / 13 / 5) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-jump` | 969 | 6.2 % | 30 (13 / 7 / 4 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `still-used` | 573 | 3.7 % | 26 (4 / 4 / 12 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-return` | 460 | 3.0 % | 44 (16 / 8 / 13 / 7) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-join` | 236 | 1.5 % | 24 (12 / 6 / 0 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `count-not-one` | 99 | 0.6 % | 9 (2 / 1 / 2 / 4) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 12 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-operation` | 6 | 0.0 % | 1 (1 / 0 / 0 / 0) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-cases` | 5 | 0.0 % | 2 (0 / 1 / 0 / 1) | no profile |
| 6 | `unbox-scalar-tuple` | `value-unknown` | 6188 | 40.0 % | 44 (16 / 8 / 13 / 7) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 3368 | 21.7 % | 43 (16 / 8 / 13 / 6) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-call` | 2000 | 12.9 % | 43 (16 / 8 / 13 / 6) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-alloc` | 1534 | 9.9 % | 39 (13 / 8 / 13 / 5) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-jump` | 972 | 6.3 % | 30 (13 / 7 / 4 / 6) | no profile |
| 6 | `unbox-scalar-tuple` | `still-used` | 573 | 3.7 % | 26 (4 / 4 / 12 / 6) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-return` | 460 | 3.0 % | 44 (16 / 8 / 13 / 7) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-join` | 236 | 1.5 % | 24 (12 / 6 / 0 / 6) | no profile |
| 6 | `unbox-scalar-tuple` | `count-not-one` | 99 | 0.6 % | 9 (2 / 1 / 2 / 4) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 12 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-cases` | 5 | 0.0 % | 2 (0 / 1 / 0 / 1) | no profile |
| 7 | `perceus-reuse` | `not-known-as-boxed-number` | 8198 | 56.8 % | 44 (16 / 8 / 13 / 7) | no profile |
| 7 | `perceus-reuse` | `stopped-at-rc-dec` | 1981 | 13.7 % | 44 (16 / 8 / 13 / 7) | no profile |
| 7 | `perceus-reuse` | `stopped-at-rc-inc` | 1692 | 11.7 % | 32 (14 / 7 / 5 / 6) | no profile |
| 7 | `perceus-reuse` | `stopped-at-call` | 974 | 6.7 % | 43 (16 / 8 / 13 / 6) | no profile |
| 7 | `perceus-reuse` | `stopped-at-alloc` | 625 | 4.3 % | 36 (12 / 7 / 13 / 4) | no profile |
| 7 | `perceus-reuse` | `stopped-at-jump` | 558 | 3.9 % | 13 (4 / 2 / 2 / 5) | no profile |
| 7 | `perceus-reuse` | `stopped-at-return` | 173 | 1.2 % | 21 (4 / 3 / 10 / 4) | no profile |
| 7 | `perceus-reuse` | `stopped-at-join` | 143 | 1.0 % | 16 (7 / 3 / 0 / 6) | no profile |
| 7 | `perceus-reuse` | `stopped-at-cases` | 7 | 0.0 % | 3 (0 / 2 / 0 / 1) | no profile |
| 8 | `kway-loop-reassoc` | `other-shape` | 28 | 100.0 % | 7 (1 / 0 / 0 / 6) | no profile |
| 9 | `word-peephole` | `unchanged` | 3575 | 96.8 % | 35 (11 / 7 / 13 / 4) | no profile |
| 10 | `nat-countdown-spec` | `other-shape` | 2248 | 100.0 % | 44 (16 / 8 / 13 / 7) | no profile |
| 11 | `range-spec` | `no-nat-operation` | 1597 | 71.0 % | 44 (16 / 8 / 13 / 7) | no profile |
| 11 | `range-spec` | `no-self-tail-call` | 467 | 20.8 % | 38 (12 / 7 / 13 / 6) | no profile |
| 11 | `range-spec` | `too-many-calls` | 70 | 3.1 % | 36 (16 / 8 / 7 / 5) | no profile |
| 11 | `range-spec` | `round-allocates-or-applies` | 46 | 2.0 % | 28 (6 / 6 / 13 / 3) | no profile |
| 11 | `range-spec` | `too-large` | 31 | 1.4 % | 9 (1 / 1 / 1 / 6) | no profile |
| 11 | `range-spec` | `no-plan-pays` | 18 | 0.8 % | 10 (2 / 4 / 0 / 4) | no profile |

Reasons on the closed lists that no site had: `inline-cases`: `arm-fields`, `arm-names`, `module-check-failed`, `no-matching-arm`; `copy-forward`: `name-bound-again`, `not-one-source`, `source-bound-again`, `source-type`; `fold-scalar-init`: `too-many-fields`; `scalar-join-args`: `declaration-too-large`, `names-clash`, `parameter-not-owned`, `search-limit`, `still-used`, `too-many-fields`, `unit-parameter`; `unbox-scalar-tuple`: `other-type`, `search-limit`, `too-wide`; `perceus-reuse`: `count-not-one`; `nat-countdown-spec`: `object-types-not-certain`, `runtime-function-redefined`; `range-spec`: `object-types-not-certain`, `runtime-function-redefined`, `tag-already-read`; `signed-div-branch`: `divisor-is-a-nonzero-literal`.

Missed optimizations: every pass once more on the finished module. `signed-div-branch` is left out, because it finds its own division again behind its branch.

| Pass | Declarations it still changes | Programs |
| :--- | ---: | ---: |
| `copy-forward` | 3 | 1 of 44 |
| `fold-scalar-init` | 0 | 0 of 44 |
| `inline-cases` | 24 | 3 of 44 |
| `kway-loop-reassoc` | 0 | 0 of 44 |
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
| never reached | `part_of_stock_loop` | 1 | 1 | no profile |
| never reached | `unsafe declaration excluded by policy` | 97 | 36 | no profile |
| never reached | `unsupported LCNF del` | 50 | 27 | no profile |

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
| ordinary (24) | off | `slp-vectorizer` | 588 | 1 | 0 | 247 | does not apply | 587 of 587 | not measured |
| ordinary (24) | thin | `loop-vectorize` | 111 | 0 | 0 | 93 | 87 (94 %) | 7 of 111 | not measured |
| ordinary (24) | thin | `slp-vectorizer` | 463 | 6 | 0 | 118 | does not apply | 457 of 457 | not measured |
| native-benchmarks (13) | off | `loop-vectorize` | 135 | 4 | 0 | 115 | 112 (97 %) | 2 of 131 | not measured |
| native-benchmarks (13) | off | `slp-vectorizer` | 736 | 1 | 0 | 271 | does not apply | 735 of 735 | not measured |
| native-benchmarks (13) | thin | `loop-vectorize` | 95 | 4 | 0 | 77 | 54 (70 %) | 22 of 91 | not measured |
| native-benchmarks (13) | thin | `slp-vectorizer` | 310 | 1 | 0 | 105 | does not apply | 309 of 309 | not measured |

| Suite | LTO | Pass | Refused sites | Obstacles named, with the number of sites |
| :--- | :--- | :--- | ---: | :--- |
| ordinary | off | `loop-vectorize` | 157 | `NonReductionValueUsedOutsideLoop` 155, `CantVectorizeLibcall` 145, `CantComputeNumberOfIterations` 139, `NoInductionVariable` 139, `NoCFGForSelect` 133, `UnknownLatchExitCountEarlyExitLoop` 122, `UnsupportedUncountableLoop` 13, `CantVectorizeInstruction` 11, `EarlyExitTooManySuccessors` 4, `InterleavingNotBeneficial` 2, `VectorizationNotBeneficial` 2 |
| ordinary | off | `slp-vectorizer` | 587 | `NotBeneficial` 311, `NotPossible` 276 |
| ordinary | thin | `loop-vectorize` | 111 | `NonReductionValueUsedOutsideLoop` 111, `CantVectorizeLibcall` 103, `NoCFGForSelect` 95, `CantComputeNumberOfIterations` 92, `NoInductionVariable` 92, `UnknownLatchExitCountEarlyExitLoop` 78, `CantVectorizeInstruction` 12, `UnsupportedUncountableLoop` 10, `EarlyExitTooManySuccessors` 4 |
| ordinary | thin | `slp-vectorizer` | 457 | `NotBeneficial` 249, `NotPossible` 208 |
| native-benchmarks | off | `loop-vectorize` | 131 | `NonReductionValueUsedOutsideLoop` 127, `CantVectorizeLibcall` 122, `NoCFGForSelect` 86, `UnknownLatchExitCountEarlyExitLoop` 84, `CantComputeNumberOfIterations` 81, `NoInductionVariable` 78, `CantVectorizeInstruction` 44, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 1, `LoopContainsUnsupportedSwitch` 1, `UnsupportedUncountableLoop` 1 |
| native-benchmarks | off | `slp-vectorizer` | 735 | `NotPossible` 565, `NotBeneficial` 170 |
| native-benchmarks | thin | `loop-vectorize` | 91 | `NonReductionValueUsedOutsideLoop` 89, `CantVectorizeLibcall` 63, `NoCFGForSelect` 56, `CantComputeNumberOfIterations` 51, `NoInductionVariable` 50, `UnknownLatchExitCountEarlyExitLoop` 50, `CantVectorizeInstruction` 14, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 2, `InterleavingNotBeneficial` 2, `LoopContainsUnsupportedSwitch` 2, `UnsupportedUncountableLoop` 2, `VectorizationNotBeneficial` 2 |
| native-benchmarks | thin | `slp-vectorizer` | 309 | `NotPossible` 196, `NotBeneficial` 113 |

By the one reason of each site:

| Suite | LTO | Pass | Reason | Sites | Functions | Programs | Time in such functions |
| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| ordinary | off | `loop-vectorize` | `CantVectorizeLibcall` | 145 | 134 | 24 | not measured |
| ordinary | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 10 | 10 | 5 | not measured |
| ordinary | off | `loop-vectorize` | `VectorizationNotBeneficial` | 2 | 2 | 1 | not measured |
| ordinary | off | `slp-vectorizer` | `NotBeneficial` | 311 | 182 | 24 | not measured |
| ordinary | off | `slp-vectorizer` | `NotPossible` | 276 | 152 | 24 | not measured |
| ordinary | thin | `loop-vectorize` | `CantVectorizeLibcall` | 103 | 87 | 23 | not measured |
| ordinary | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 8 | 8 | 5 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotBeneficial` | 249 | 100 | 24 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotPossible` | 208 | 76 | 24 | not measured |
| native-benchmarks | off | `loop-vectorize` | `CantVectorizeLibcall` | 122 | 112 | 13 | not measured |
| native-benchmarks | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 6 | 6 | 4 | not measured |
| native-benchmarks | off | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 3 | not measured |
| native-benchmarks | off | `slp-vectorizer` | `NotPossible` | 565 | 212 | 13 | not measured |
| native-benchmarks | off | `slp-vectorizer` | `NotBeneficial` | 170 | 88 | 13 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `CantVectorizeLibcall` | 63 | 54 | 13 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 25 | 25 | 9 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `VectorizationNotBeneficial` | 2 | 2 | 2 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `LoopContainsUnsupportedSwitch` | 1 | 1 | 1 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotPossible` | 196 | 82 | 13 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotBeneficial` | 113 | 51 | 13 | not measured |
