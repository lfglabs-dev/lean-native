# Optimization Coverage Observatory & Consolidation Ledger

Schema: `lean-native.optimization_observatory.v1` · Anti-specialization firewall: `PASS` (`0` violations)

## 1. Six-Tier Optimization Knowledge Counts (Non-Conflated)

| Tier | Count |
| :--- | ---: |
| 1. Extracted examples | 14 |
| 2. Distinct rules | 55 |
| 3. Generalized theorem families | 18 |
| 4. Verified mathematical statements (`AxiomAudit`) | 3547 |
| 5. Integrated certified transformations | 18 |
| 6. Empirically profitable transformations (`benchmarkGate` passed) | 2 |

## 2. Consolidation & Via-Negativa Debt Ledger

| Metric | Current Value |
| :--- | ---: |
| Active algebra representations (target: consolidate 5 -> 1 shared bridge) | 2 |
| `WordPeephole.rewriteOp` monolithic dispatch arms | 13 |
| `CongruenceDag.DagStep` hardcoded algebraic constructors | 6 |
| `Driver/Optimize.lean` raw string-emitted helper theorems | 0 |
| `PipelineRefines.lean` manual `ModRefines.mono_adm` calls | 0 |
| Trusted entries (`TRUSTED.md`, hard cap `<= 6`) | 4 |
| Trusted files / total trusted LOC | 4 files / 4265 LOC |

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

`emit-llvm --opt-facts` over 44 programs: 24 ordinary programs (8 held out, only in the sums), 13 of native-benchmarks (with its harness), 7 real modules. Compiler built from `5b3967866c3c` (tree `a9b372338fcc`, SHA-256 of the binary `8d115dbb6d34`), ordinary suite `5b3967866c3c`, native-benchmarks `9fc314315ed9`. Later compiler changes show only after a new `--collect-decisions`.

**These are counts of code sites, not speed.** A reason is the answer of the pass's own decision, not an interpretation; `stopped-at-…` names the instruction where its walk ended. A pass that runs twice has two stages and counts a site in both.

The Callgrind Ir columns say `no profile`: no Callgrind Ir profile was supplied for this collection.

| Stage | Pass | Runs | Considered | Applied | Not applied | Programs with a rewrite | Callgrind Ir in rewritten declarations |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| 0 | `inline-cases` | `InlineGuard.runModule` | 34329 | 3285 | 31044 | 44 of 44 | no profile |
| 1 | `copy-forward` | `CopyForward.runModule` | 7960 | 7960 | 0 | 44 of 44 | no profile |
| 2 | `fold-scalar-init` | `FoldScalarInit.runModule` | 4658 | 0 | 4658 | 0 of 44 | no profile |
| 3 | `scalar-join-args` | `ScalarJoinArgs.factorModule` | 9549 | 34 | 9515 | 7 of 44 | no profile |
| 4 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 22795 | 134 | 22661 | 15 of 44 | no profile |
| 5 | `unbox-scalar-array` | `UnboxScalarArray.runModule` | 1316 | 250 | 1066 | 1 of 44 | no profile |
| 6 | `bitpack-array` | `BitpackArray.runModule` | 31 | 0 | 31 | 0 of 44 | no profile |
| 7 | `copy-forward` | `CopyForward.runModule` | 45 | 45 | 0 | 12 of 44 | no profile |
| 8 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 22877 | 504 | 22373 | 7 of 44 | no profile |
| 9 | `perceus-reuse` | `PerceusReuse.runModule` | 23434 | 148 | 23286 | 37 of 44 | no profile |
| 10 | `kway-loop-reassoc` | `KWayLoopReassoc.runModule` | 50 | 0 | 50 | 0 of 44 | no profile |
| 11 | `simd-loop-specialize` | `SimdLoopSpecialize.runModule` | 0 | 0 | 0 | 0 of 44 | no profile |
| 12 | `select-convert` | `SelectConvert.runModule` | 7528 | 99 | 7429 | 6 of 44 | no profile |
| 13 | `word-peephole` | `WordPeephole.runModule` | 4932 | 121 | 4811 | 7 of 44 | no profile |
| 14 | `range-spec` | `RangeSpec.runModule Analysis.RangePlan.plan` | 2581 | 166 | 2415 | 30 of 44 | no profile |
| 15 | `signed-div-branch` | `SignedDivBranch.runModule` | 0 | 0 | 0 | 0 of 44 | no profile |

Programs: all (ordinary open / ordinary held out / native-benchmarks / real modules).

| Stage | Pass | Reason | Sites | Share of the stage's sites | Programs | Callgrind Ir in such declarations |
| ---: | :--- | :--- | ---: | ---: | :--- | ---: |
| 0 | `inline-cases` | `no-such-candidate` | 21849 | 63.6 % | 43 (16 / 8 / 13 / 6) | no profile |
| 0 | `inline-cases` | `scrutinee-unknown` | 7528 | 21.9 % | 44 (16 / 8 / 13 / 7) | no profile |
| 0 | `inline-cases` | `depth-limit` | 1667 | 4.9 % | 43 (16 / 8 / 13 / 6) | no profile |
| 2 | `fold-scalar-init` | `no-write-next` | 3979 | 85.4 % | 44 (16 / 8 / 13 / 7) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-call` | 317 | 6.8 % | 9 (4 / 2 / 0 / 3) | no profile |
| 2 | `fold-scalar-init` | `no-scalar-field` | 114 | 2.4 % | 23 (14 / 6 / 0 / 3) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-alloc` | 107 | 2.3 % | 4 (0 / 0 / 0 / 4) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-jump` | 71 | 1.5 % | 6 (3 / 1 / 0 / 2) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-join` | 43 | 0.9 % | 4 (1 / 0 / 0 / 3) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-return` | 25 | 0.5 % | 5 (1 / 0 / 1 / 3) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-rc-dec` | 2 | 0.0 % | 2 (0 / 0 / 0 / 2) | no profile |
| 3 | `scalar-join-args` | `no-write-next` | 3979 | 41.7 % | 44 (16 / 8 / 13 / 7) | no profile |
| 3 | `scalar-join-args` | `no-new-object` | 2328 | 24.4 % | 44 (16 / 8 / 13 / 7) | no profile |
| 3 | `scalar-join-args` | `declaration-too-large` | 1088 | 11.4 % | 1 (0 / 0 / 0 / 1) | no profile |
| 3 | `scalar-join-args` | `stopped-at-call` | 668 | 7.0 % | 41 (14 / 8 / 13 / 6) | no profile |
| 3 | `scalar-join-args` | `stopped-at-jump` | 407 | 4.3 % | 36 (11 / 7 / 13 / 5) | no profile |
| 3 | `scalar-join-args` | `stopped-at-return` | 329 | 3.4 % | 36 (11 / 6 / 13 / 6) | no profile |
| 3 | `scalar-join-args` | `stopped-at-join` | 279 | 2.9 % | 28 (6 / 4 / 13 / 5) | no profile |
| 3 | `scalar-join-args` | `stopped-at-alloc` | 242 | 2.5 % | 12 (4 / 3 / 0 / 5) | no profile |
| 3 | `scalar-join-args` | `no-scalar-field` | 114 | 1.2 % | 23 (14 / 6 / 0 / 3) | no profile |
| 3 | `scalar-join-args` | `stopped-at-cases` | 79 | 0.8 % | 8 (3 / 2 / 0 / 3) | no profile |
| 3 | `scalar-join-args` | `stopped-at-rc-dec` | 2 | 0.0 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `value-unknown` | 9278 | 40.7 % | 44 (16 / 8 / 13 / 7) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 4424 | 19.4 % | 43 (16 / 8 / 13 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-call` | 2626 | 11.5 % | 43 (16 / 8 / 13 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-alloc` | 2341 | 10.3 % | 39 (13 / 8 / 13 / 5) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-jump` | 1783 | 7.8 % | 42 (15 / 8 / 13 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `still-used` | 714 | 3.1 % | 26 (4 / 4 / 12 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-join` | 678 | 3.0 % | 37 (12 / 6 / 13 / 6) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-return` | 595 | 2.6 % | 44 (16 / 8 / 13 / 7) | no profile |
| 4 | `unbox-scalar-tuple` | `count-not-one` | 134 | 0.6 % | 20 (2 / 1 / 13 / 4) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-cases` | 53 | 0.2 % | 16 (0 / 1 / 13 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 16 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-operation` | 11 | 0.0 % | 6 (1 / 0 / 5 / 0) | no profile |
| 4 | `unbox-scalar-tuple` | `search-limit` | 8 | 0.0 % | 1 (0 / 0 / 0 / 1) | no profile |
| 5 | `unbox-scalar-array` | `slot-unknown` | 541 | 41.1 % | 28 (7 / 6 / 13 / 2) | no profile |
| 5 | `unbox-scalar-array` | `unexpected-signature` | 424 | 32.2 % | 26 (8 / 4 / 13 / 1) | no profile |
| 5 | `unbox-scalar-array` | `array-live` | 101 | 7.7 % | 3 (1 / 0 / 1 / 1) | no profile |
| 6 | `bitpack-array` | `non-constant-init` | 30 | 96.8 % | 8 (5 / 3 / 0 / 0) | no profile |
| 6 | `bitpack-array` | `region-unsupported` | 1 | 3.2 % | 1 (1 / 0 / 0 / 0) | no profile |
| 8 | `unbox-scalar-tuple` | `value-unknown` | 9059 | 39.6 % | 44 (16 / 8 / 13 / 7) | no profile |
| 8 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 4391 | 19.2 % | 43 (16 / 8 / 13 / 6) | no profile |
| 8 | `unbox-scalar-tuple` | `stopped-at-call` | 2626 | 11.5 % | 43 (16 / 8 / 13 / 6) | no profile |
| 8 | `unbox-scalar-tuple` | `stopped-at-alloc` | 2341 | 10.2 % | 39 (13 / 8 / 13 / 5) | no profile |
| 8 | `unbox-scalar-tuple` | `stopped-at-jump` | 1786 | 7.8 % | 42 (15 / 8 / 13 / 6) | no profile |
| 8 | `unbox-scalar-tuple` | `still-used` | 680 | 3.0 % | 26 (4 / 4 / 12 / 6) | no profile |
| 8 | `unbox-scalar-tuple` | `stopped-at-join` | 678 | 3.0 % | 37 (12 / 6 / 13 / 6) | no profile |
| 8 | `unbox-scalar-tuple` | `stopped-at-return` | 595 | 2.6 % | 44 (16 / 8 / 13 / 7) | no profile |
| 8 | `unbox-scalar-tuple` | `count-not-one` | 134 | 0.6 % | 20 (2 / 1 / 13 / 4) | no profile |
| 8 | `unbox-scalar-tuple` | `stopped-at-cases` | 53 | 0.2 % | 16 (0 / 1 / 13 / 2) | no profile |
| 8 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 16 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 8 | `unbox-scalar-tuple` | `search-limit` | 8 | 0.0 % | 1 (0 / 0 / 0 / 1) | no profile |
| 8 | `unbox-scalar-tuple` | `stopped-at-operation` | 6 | 0.0 % | 6 (0 / 0 / 5 / 1) | no profile |
| 9 | `perceus-reuse` | `not-known-as-boxed-number` | 10922 | 46.6 % | 44 (16 / 8 / 13 / 7) | no profile |
| 9 | `perceus-reuse` | `stopped-at-rc-dec` | 3302 | 14.1 % | 44 (16 / 8 / 13 / 7) | no profile |
| 9 | `perceus-reuse` | `stopped-at-call` | 2517 | 10.7 % | 43 (16 / 8 / 13 / 6) | no profile |
| 9 | `perceus-reuse` | `stopped-at-rc-inc` | 2195 | 9.4 % | 43 (16 / 8 / 13 / 6) | no profile |
| 9 | `perceus-reuse` | `stopped-at-jump` | 1923 | 8.2 % | 42 (15 / 8 / 13 / 6) | no profile |
| 9 | `perceus-reuse` | `stopped-at-alloc` | 1080 | 4.6 % | 36 (11 / 7 / 13 / 5) | no profile |
| 9 | `perceus-reuse` | `stopped-at-join` | 756 | 3.2 % | 38 (10 / 8 / 13 / 7) | no profile |
| 9 | `perceus-reuse` | `stopped-at-return` | 303 | 1.3 % | 36 (13 / 7 / 10 / 6) | no profile |
| 9 | `perceus-reuse` | `stopped-at-cases` | 277 | 1.2 % | 23 (3 / 3 / 13 / 4) | no profile |
| 9 | `perceus-reuse` | `stopped-at-operation` | 11 | 0.0 % | 2 (1 / 0 / 0 / 1) | no profile |
| 10 | `kway-loop-reassoc` | `other-shape` | 50 | 100.0 % | 15 (3 / 4 / 2 / 6) | no profile |
| 12 | `select-convert` | `unchanged` | 7429 | 98.7 % | 44 (16 / 8 / 13 / 7) | no profile |
| 13 | `word-peephole` | `unchanged` | 4811 | 97.5 % | 40 (12 / 8 / 13 / 7) | no profile |
| 14 | `range-spec` | `no-nat-operation` | 1775 | 68.8 % | 44 (16 / 8 / 13 / 7) | no profile |
| 14 | `range-spec` | `no-self-tail-call` | 427 | 16.5 % | 32 (8 / 5 / 13 / 6) | no profile |
| 14 | `range-spec` | `too-many-calls` | 92 | 3.6 % | 43 (16 / 8 / 13 / 6) | no profile |
| 14 | `range-spec` | `too-large` | 52 | 2.0 % | 10 (2 / 1 / 1 / 6) | no profile |
| 14 | `range-spec` | `no-plan-pays` | 41 | 1.6 % | 18 (7 / 7 / 0 / 4) | no profile |
| 14 | `range-spec` | `round-allocates-or-applies` | 28 | 1.1 % | 14 (0 / 0 / 13 / 1) | no profile |

Reasons on the closed lists that no site had: `inline-cases`: `arm-fields`, `arm-names`, `module-check-failed`, `no-matching-arm`; `copy-forward`: `name-bound-again`, `not-one-source`, `source-bound-again`, `source-type`; `fold-scalar-init`: `too-many-fields`; `scalar-join-args`: `names-clash`, `parameter-not-owned`, `search-limit`, `still-used`, `too-many-fields`, `unit-parameter`; `unbox-scalar-tuple`: `other-type`, `too-wide`; `unbox-scalar-array`: `shim-shadowed`; `bitpack-array`: `exceeds-64-bits`, `shim-shadowed`; `perceus-reuse`: `count-not-one`; `simd-loop-specialize`: `other-shape`; `range-spec`: `object-types-not-certain`, `runtime-function-redefined`, `tag-already-read`; `signed-div-branch`: `divisor-is-a-nonzero-literal`.

Missed optimizations: every pass once more on the finished module. `signed-div-branch` is left out, because it finds its own division again behind its branch.

| Pass | Declarations it still changes | Programs |
| :--- | ---: | ---: |
| `bitpack-array` | 0 | 0 of 44 |
| `copy-forward` | 5 | 2 of 44 |
| `fold-scalar-init` | 0 | 0 of 44 |
| `inline-cases` | 37 | 3 of 44 |
| `kway-loop-reassoc` | 0 | 0 of 44 |
| `perceus-reuse` | 0 | 0 of 44 |
| `range-spec` | 0 | 0 of 44 |
| `scalar-join-args` | 0 | 0 of 44 |
| `select-convert` | 4 | 4 of 44 |
| `simd-loop-specialize` | 0 | 0 of 44 |
| `unbox-scalar-array` | 0 | 0 of 44 |
| `unbox-scalar-tuple` | 0 | 0 of 44 |
| `word-peephole` | 13 | 6 of 44 |

### Functions left to stock Lean

No rewrite of any pass is in their machine code. Each function has one reason.

`never reached`: refused before the first pass. `fell back`: the passes ran, then the result was dropped.

| When | Reason | Functions | Programs | Callgrind Ir in them |
| :--- | :--- | ---: | ---: | ---: |
| never reached | `Float/Float32 C-ABI delegated to stock backend` | 12 | 2 | no profile |
| fell back | `calls_fallback_or_entry` | 50 | 40 | no profile |
| never reached | `nullary_or_closed_const` | 58 | 22 | no profile |
| never reached | `unsafe declaration excluded by policy` | 52 | 17 | no profile |

What the functions that fell back call and nothing provides. One can lack several, so these shares do not add up:

| Callee | Functions | Programs | Callgrind Ir in them |
| :--- | ---: | ---: | ---: |
| `lean_native_rt_byte_array_data` | 2 | 1 | no profile |
| `lean_native_rt_float_array_size` | 2 | 1 | no profile |
| `lean_native_rt_mk_empty_float_array` | 7 | 1 | no profile |

### What clang's vectorizers did with this code

`build-exe --clang-remarks` (hybrid, `--no-kernel`), Lean functions only, those compiled by stock Lean included; the runtime is left out. `loop-vectorize`: a site is a loop. `slp-vectorizer`: a site is a group of scalar operations. `thin` is the default of a hybrid build; there the linker inlines first, so the loops are not the same ones as with `off`.

**These are counts of code sites, not speed.** The reasons are clang's names. A loop with several reasons has the call as its reason if one is there, else the first that clang gives. **So a call as the reason does not mean that the loop would be vectorized without it**: the second table counts every obstacle that clang names at a refused loop. The programs of native-benchmarks share a harness, and its functions count in each.

clang writes remarks and not loops. Where the remarks of a function do not say which loop they belong to, the group is under `Cannot tell` and in no other column. A loop about which clang writes nothing is not counted at all.

| Suite | LTO | Pass | Sites | Vectorized | Cannot tell | Functions with a refusal | Of these with a call | Refused sites with one obstacle only | Callgrind Ir in functions with a refusal |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ordinary (24) | off | `loop-vectorize` | 189 | 0 | 0 | 172 | 144 (84 %) | 16 of 189 | not measured |
| ordinary (24) | off | `slp-vectorizer` | 768 | 2 | 0 | 269 | does not apply | 766 of 766 | not measured |
| ordinary (24) | thin | `loop-vectorize` | 92 | 0 | 0 | 62 | 58 (94 %) | 4 of 92 | not measured |
| ordinary (24) | thin | `slp-vectorizer` | 539 | 7 | 0 | 90 | does not apply | 532 of 532 | not measured |
| native-benchmarks (13) | off | `loop-vectorize` | 251 | 12 | 0 | 221 | 94 (43 %) | 127 of 239 | not measured |
| native-benchmarks (13) | off | `slp-vectorizer` | 924 | 1 | 0 | 383 | does not apply | 923 of 923 | not measured |
| native-benchmarks (13) | thin | `loop-vectorize` | 68 | 3 | 0 | 37 | 35 (95 %) | 8 of 65 | not measured |
| native-benchmarks (13) | thin | `slp-vectorizer` | 304 | 1 | 0 | 61 | does not apply | 303 of 303 | not measured |

| Suite | LTO | Pass | Refused sites | Obstacles named, with the number of sites |
| :--- | :--- | :--- | ---: | :--- |
| ordinary | off | `loop-vectorize` | 189 | `NonReductionValueUsedOutsideLoop` 186, `CantVectorizeLibcall` 160, `CantComputeNumberOfIterations` 149, `NoInductionVariable` 149, `NoCFGForSelect` 136, `UnknownLatchExitCountEarlyExitLoop` 130, `CantVectorizeInstruction` 21, `UnsupportedUncountableLoop` 15, `EarlyExitTooManySuccessors` 5, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `WritesInEarlyExitLoop` 1 |
| ordinary | off | `slp-vectorizer` | 766 | `NotPossible` 400, `NotBeneficial` 365, `HorSLPNotBeneficial` 1 |
| ordinary | thin | `loop-vectorize` | 92 | `NonReductionValueUsedOutsideLoop` 91, `CantVectorizeLibcall` 83, `CantComputeNumberOfIterations` 81, `NoInductionVariable` 81, `NoCFGForSelect` 77, `UnknownLatchExitCountEarlyExitLoop` 68, `UnsupportedUncountableLoop` 9, `CantVectorizeInstruction` 6, `EarlyExitTooManySuccessors` 5, `InterleavingNotBeneficial` 1, `VectorizationNotBeneficial` 1 |
| ordinary | thin | `slp-vectorizer` | 532 | `NotBeneficial` 272, `NotPossible` 259, `HorSLPNotBeneficial` 1 |
| native-benchmarks | off | `loop-vectorize` | 239 | `NonReductionValueUsedOutsideLoop` 235, `CantVectorizeLibcall` 105, `NoCFGForSelect` 95, `UnknownLatchExitCountEarlyExitLoop` 76, `CantComputeNumberOfIterations` 73, `NoInductionVariable` 70, `CantVectorizeInstruction` 35, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 1, `LoopContainsUnsupportedSwitch` 1, `UnsupportedUncountableLoop` 1 |
| native-benchmarks | off | `slp-vectorizer` | 923 | `NotPossible` 725, `NotBeneficial` 198 |
| native-benchmarks | thin | `loop-vectorize` | 65 | `NonReductionValueUsedOutsideLoop` 62, `CantVectorizeLibcall` 51, `NoCFGForSelect` 44, `CantComputeNumberOfIterations` 40, `NoInductionVariable` 39, `UnknownLatchExitCountEarlyExitLoop` 39, `CantVectorizeInstruction` 13, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `LoopContainsUnsupportedSwitch` 2, `UnsupportedUncountableLoop` 2, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 1 |
| native-benchmarks | thin | `slp-vectorizer` | 303 | `NotPossible` 192, `NotBeneficial` 111 |

By the one reason of each site:

| Suite | LTO | Pass | Reason | Sites | Functions | Programs | Callgrind Ir in such functions |
| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| ordinary | off | `loop-vectorize` | `CantVectorizeLibcall` | 160 | 144 | 24 | not measured |
| ordinary | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 26 | 26 | 7 | not measured |
| ordinary | off | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 1 | not measured |
| ordinary | off | `slp-vectorizer` | `NotPossible` | 400 | 180 | 24 | not measured |
| ordinary | off | `slp-vectorizer` | `NotBeneficial` | 365 | 195 | 24 | not measured |
| ordinary | off | `slp-vectorizer` | `HorSLPNotBeneficial` | 1 | 1 | 1 | not measured |
| ordinary | thin | `loop-vectorize` | `CantVectorizeLibcall` | 83 | 58 | 22 | not measured |
| ordinary | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 8 | 7 | 7 | not measured |
| ordinary | thin | `loop-vectorize` | `VectorizationNotBeneficial` | 1 | 1 | 1 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotBeneficial` | 272 | 85 | 24 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotPossible` | 259 | 54 | 24 | not measured |
| ordinary | thin | `slp-vectorizer` | `HorSLPNotBeneficial` | 1 | 1 | 1 | not measured |
| native-benchmarks | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 131 | 131 | 13 | not measured |
| native-benchmarks | off | `loop-vectorize` | `CantVectorizeLibcall` | 105 | 94 | 13 | not measured |
| native-benchmarks | off | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 3 | not measured |
| native-benchmarks | off | `slp-vectorizer` | `NotPossible` | 725 | 326 | 13 | not measured |
| native-benchmarks | off | `slp-vectorizer` | `NotBeneficial` | 198 | 89 | 13 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `CantVectorizeLibcall` | 51 | 35 | 13 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 10 | 10 | 9 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 3 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `LoopContainsUnsupportedSwitch` | 1 | 1 | 1 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotPossible` | 192 | 48 | 13 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotBeneficial` | 111 | 35 | 13 | not measured |
