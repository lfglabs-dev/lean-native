# Optimization Coverage Observatory & Consolidation Ledger

Schema: `lean-native.optimization_observatory.v1` · Anti-specialization firewall: `PASS` (`0` violations)

## 1. Six-Tier Optimization Knowledge Counts (Non-Conflated)

| Tier | Count |
| :--- | ---: |
| 1. Extracted examples | 14 |
| 2. Distinct rules | 55 |
| 3. Generalized theorem families | 18 |
| 4. Verified mathematical statements (`AxiomAudit`) | 3430 |
| 5. Integrated certified transformations | 17 |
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
| Trusted files / total trusted LOC | 4 files / 4149 LOC |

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

`emit-llvm --opt-facts` over 44 programs: 24 ordinary programs (8 held out, only in the sums), 13 of native-benchmarks (with its harness), 7 real modules. Compiler built from `35a5cb799b09` (tree `907874ff94ea`, SHA-256 of the binary `dc7a039ea15d`), ordinary suite `35a5cb799b09`, native-benchmarks `a480815be073`. Later compiler changes show only after a new `--collect-decisions`.

**These are counts of code sites, not speed.** A reason is the answer of the pass's own decision, not an interpretation; `stopped-at-…` names the instruction where its walk ended. A pass that runs twice has two stages and counts a site in both.

Callgrind Ir column: mean share of dynamic instructions (Valgrind Callgrind `Ir`, not wall-clock CPU sampling) in declarations that hold at least one such site, absorbed runtime calls included, over 29 profiled open programs. It measures deterministic instruction-fetch weight, is no wall-clock latency or gain estimate, and does not add up. No profile exists for 15 programs (the 8 sealed holdouts and the real modules, which have no `main`).

| Stage | Pass | Runs | Considered | Applied | Not applied | Programs with a rewrite | Callgrind Ir in rewritten declarations |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| 0 | `inline-cases` | `InlineGuard.runModule` | 23627 | 2415 | 21212 | 44 of 44 | 21.6 % |
| 1 | `copy-forward` | `CopyForward.runModule` | 6278 | 6278 | 0 | 44 of 44 | 21.6 % |
| 2 | `fold-scalar-init` | `FoldScalarInit.runModule` | 3372 | 0 | 3372 | 0 of 44 | 0.0 % |
| 3 | `scalar-join-args` | `ScalarJoinArgs.factorModule` | 6121 | 32 | 6089 | 7 of 44 | 4.4 % |
| 4 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 16279 | 132 | 16147 | 9 of 44 | 4.4 % |
| 5 | `copy-forward` | `CopyForward.runModule` | 42 | 42 | 0 | 7 of 44 | 4.4 % |
| 6 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 16147 | 42 | 16105 | 7 of 44 | 4.4 % |
| 7 | `perceus-reuse` | `PerceusReuse.runModule` | 14833 | 87 | 14746 | 28 of 44 | 3.5 % |
| 8 | `kway-loop-reassoc` | `KWayLoopReassoc.runModule` | 35 | 0 | 35 | 0 of 44 | 0.0 % |
| 9 | `simd-loop-specialize` | `SimdLoopSpecialize.runModule` | 0 | 0 | 0 | 0 of 44 | 0.0 % |
| 10 | `select-convert` | `SelectConvert.runModule` | 3734 | 80 | 3654 | 5 of 44 | 0.2 % |
| 11 | `word-peephole` | `WordPeephole.runModule` | 3830 | 117 | 3713 | 4 of 44 | 1.1 % |
| 12 | `nat-countdown-spec` | `NatCountdownSpec.runModule` | 2470 | 0 | 2470 | 0 of 44 | 0.0 % |
| 13 | `range-spec` | `RangeSpec.runModule Analysis.RangePlan.plan` | 2470 | 19 | 2451 | 12 of 44 | 19.0 % |
| 14 | `signed-div-branch` | `SignedDivBranch.runModule` | 0 | 0 | 0 | 0 of 44 | 0.0 % |

Programs: all (ordinary open / ordinary held out / native-benchmarks / real modules).

| Stage | Pass | Reason | Sites | Share of the stage's sites | Programs | Callgrind Ir in such declarations |
| ---: | :--- | :--- | ---: | ---: | :--- | ---: |
| 0 | `inline-cases` | `no-such-candidate` | 16610 | 70.3 % | 43 (16 / 8 / 13 / 6) | 59.8 % |
| 0 | `inline-cases` | `scrutinee-unknown` | 3734 | 15.8 % | 44 (16 / 8 / 13 / 7) | 56.8 % |
| 0 | `inline-cases` | `depth-limit` | 868 | 3.7 % | 33 (16 / 8 / 3 / 6) | 0.0 % |
| 2 | `fold-scalar-init` | `no-write-next` | 2814 | 83.5 % | 44 (16 / 8 / 13 / 7) | 31.8 % |
| 2 | `fold-scalar-init` | `stopped-at-call` | 304 | 9.0 % | 9 (4 / 2 / 0 / 3) | 2.6 % |
| 2 | `fold-scalar-init` | `stopped-at-alloc` | 95 | 2.8 % | 4 (0 / 0 / 0 / 4) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-jump` | 67 | 2.0 % | 5 (3 / 0 / 0 / 2) | 4.4 % |
| 2 | `fold-scalar-init` | `no-scalar-field` | 53 | 1.6 % | 21 (13 / 6 / 0 / 2) | 0.4 % |
| 2 | `fold-scalar-init` | `stopped-at-return` | 25 | 0.7 % | 5 (1 / 0 / 1 / 3) | 1.7 % |
| 2 | `fold-scalar-init` | `stopped-at-join` | 12 | 0.4 % | 3 (1 / 0 / 0 / 2) | 0.0 % |
| 2 | `fold-scalar-init` | `stopped-at-rc-dec` | 2 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 3 | `scalar-join-args` | `no-write-next` | 2814 | 46.0 % | 44 (16 / 8 / 13 / 7) | 31.8 % |
| 3 | `scalar-join-args` | `no-new-object` | 1871 | 30.6 % | 43 (15 / 8 / 13 / 7) | 29.2 % |
| 3 | `scalar-join-args` | `stopped-at-call` | 478 | 7.8 % | 29 (13 / 8 / 2 / 6) | 18.4 % |
| 3 | `scalar-join-args` | `stopped-at-jump` | 275 | 4.5 % | 18 (9 / 5 / 0 / 4) | 4.8 % |
| 3 | `scalar-join-args` | `stopped-at-return` | 224 | 3.7 % | 25 (10 / 6 / 3 / 6) | 7.1 % |
| 3 | `scalar-join-args` | `stopped-at-alloc` | 198 | 3.2 % | 10 (4 / 1 / 0 / 5) | 2.9 % |
| 3 | `scalar-join-args` | `stopped-at-join` | 143 | 2.3 % | 13 (6 / 3 / 0 / 4) | 3.4 % |
| 3 | `scalar-join-args` | `no-scalar-field` | 53 | 0.9 % | 21 (13 / 6 / 0 / 2) | 0.4 % |
| 3 | `scalar-join-args` | `stopped-at-cases` | 31 | 0.5 % | 3 (0 / 0 / 0 / 3) | no profile |
| 3 | `scalar-join-args` | `stopped-at-rc-dec` | 2 | 0.0 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `value-unknown` | 6217 | 38.2 % | 44 (16 / 8 / 13 / 7) | 51.4 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 3073 | 18.9 % | 43 (16 / 8 / 13 / 6) | 24.0 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-call` | 2205 | 13.5 % | 43 (16 / 8 / 13 / 6) | 19.7 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-alloc` | 2062 | 12.7 % | 39 (13 / 8 / 13 / 5) | 13.0 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-jump` | 1041 | 6.4 % | 30 (13 / 7 / 4 / 6) | 18.9 % |
| 4 | `unbox-scalar-tuple` | `still-used` | 645 | 4.0 % | 26 (4 / 4 / 12 / 6) | 7.7 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-return` | 524 | 3.2 % | 44 (16 / 8 / 13 / 7) | 11.4 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-join` | 258 | 1.6 % | 24 (12 / 6 / 0 / 6) | 10.0 % |
| 4 | `unbox-scalar-tuple` | `count-not-one` | 99 | 0.6 % | 9 (2 / 1 / 2 / 4) | 0.4 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 12 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-operation` | 6 | 0.0 % | 1 (1 / 0 / 0 / 0) | 2.1 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-cases` | 5 | 0.0 % | 2 (0 / 1 / 0 / 1) | no profile |
| 6 | `unbox-scalar-tuple` | `value-unknown` | 6214 | 38.5 % | 44 (16 / 8 / 13 / 7) | 51.4 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 3037 | 18.8 % | 43 (16 / 8 / 13 / 6) | 24.0 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-call` | 2205 | 13.7 % | 43 (16 / 8 / 13 / 6) | 19.7 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-alloc` | 2062 | 12.8 % | 39 (13 / 8 / 13 / 5) | 13.0 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-jump` | 1044 | 6.5 % | 30 (13 / 7 / 4 / 6) | 18.9 % |
| 6 | `unbox-scalar-tuple` | `still-used` | 645 | 4.0 % | 26 (4 / 4 / 12 / 6) | 7.7 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-return` | 524 | 3.2 % | 44 (16 / 8 / 13 / 7) | 11.4 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-join` | 258 | 1.6 % | 24 (12 / 6 / 0 / 6) | 10.0 % |
| 6 | `unbox-scalar-tuple` | `count-not-one` | 99 | 0.6 % | 9 (2 / 1 / 2 / 4) | 0.4 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 12 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-cases` | 5 | 0.0 % | 2 (0 / 1 / 0 / 1) | no profile |
| 7 | `perceus-reuse` | `not-known-as-boxed-number` | 8545 | 57.6 % | 44 (16 / 8 / 13 / 7) | 57.6 % |
| 7 | `perceus-reuse` | `stopped-at-rc-dec` | 1850 | 12.5 % | 44 (16 / 8 / 13 / 7) | 27.9 % |
| 7 | `perceus-reuse` | `stopped-at-rc-inc` | 1600 | 10.8 % | 32 (14 / 7 / 5 / 6) | 23.2 % |
| 7 | `perceus-reuse` | `stopped-at-call` | 982 | 6.6 % | 43 (16 / 8 / 13 / 6) | 12.8 % |
| 7 | `perceus-reuse` | `stopped-at-alloc` | 817 | 5.5 % | 36 (12 / 7 / 13 / 4) | 5.3 % |
| 7 | `perceus-reuse` | `stopped-at-jump` | 569 | 3.8 % | 13 (4 / 2 / 2 / 5) | 3.0 % |
| 7 | `perceus-reuse` | `stopped-at-return` | 229 | 1.5 % | 21 (4 / 3 / 10 / 4) | 4.0 % |
| 7 | `perceus-reuse` | `stopped-at-join` | 147 | 1.0 % | 16 (7 / 3 / 0 / 6) | 5.8 % |
| 7 | `perceus-reuse` | `stopped-at-cases` | 7 | 0.0 % | 3 (0 / 2 / 0 / 1) | no profile |
| 8 | `kway-loop-reassoc` | `other-shape` | 35 | 100.0 % | 7 (1 / 0 / 0 / 6) | 0.3 % |
| 10 | `select-convert` | `unchanged` | 3654 | 97.9 % | 44 (16 / 8 / 13 / 7) | 56.8 % |
| 11 | `word-peephole` | `unchanged` | 3713 | 96.9 % | 37 (11 / 7 / 13 / 6) | 39.5 % |
| 12 | `nat-countdown-spec` | `other-shape` | 2470 | 100.0 % | 44 (16 / 8 / 13 / 7) | 63.7 % |
| 13 | `range-spec` | `no-nat-operation` | 1753 | 71.0 % | 44 (16 / 8 / 13 / 7) | 9.6 % |
| 13 | `range-spec` | `no-self-tail-call` | 528 | 21.4 % | 38 (12 / 7 / 13 / 6) | 5.0 % |
| 13 | `range-spec` | `too-many-calls` | 71 | 2.9 % | 37 (16 / 8 / 7 / 6) | 14.6 % |
| 13 | `range-spec` | `round-allocates-or-applies` | 46 | 1.9 % | 28 (6 / 6 / 13 / 3) | 11.7 % |
| 13 | `range-spec` | `too-large` | 35 | 1.4 % | 9 (1 / 1 / 1 / 6) | 2.9 % |
| 13 | `range-spec` | `no-plan-pays` | 18 | 0.7 % | 10 (2 / 4 / 0 / 4) | 1.0 % |

Reasons on the closed lists that no site had: `inline-cases`: `arm-fields`, `arm-names`, `module-check-failed`, `no-matching-arm`; `copy-forward`: `name-bound-again`, `not-one-source`, `source-bound-again`, `source-type`; `fold-scalar-init`: `too-many-fields`; `scalar-join-args`: `declaration-too-large`, `names-clash`, `parameter-not-owned`, `search-limit`, `still-used`, `too-many-fields`, `unit-parameter`; `unbox-scalar-tuple`: `other-type`, `search-limit`, `too-wide`; `perceus-reuse`: `count-not-one`; `simd-loop-specialize`: `other-shape`; `nat-countdown-spec`: `object-types-not-certain`, `runtime-function-redefined`; `range-spec`: `object-types-not-certain`, `runtime-function-redefined`, `tag-already-read`; `signed-div-branch`: `divisor-is-a-nonzero-literal`.

Missed optimizations: every pass once more on the finished module. `signed-div-branch` is left out, because it finds its own division again behind its branch.

| Pass | Declarations it still changes | Programs |
| :--- | ---: | ---: |
| `copy-forward` | 3 | 1 of 44 |
| `fold-scalar-init` | 0 | 0 of 44 |
| `inline-cases` | 25 | 3 of 44 |
| `kway-loop-reassoc` | 0 | 0 of 44 |
| `nat-countdown-spec` | 0 | 0 of 44 |
| `perceus-reuse` | 0 | 0 of 44 |
| `range-spec` | 0 | 0 of 44 |
| `scalar-join-args` | 0 | 0 of 44 |
| `select-convert` | 2 | 2 of 44 |
| `simd-loop-specialize` | 0 | 0 of 44 |
| `unbox-scalar-tuple` | 0 | 0 of 44 |
| `word-peephole` | 1 | 1 of 44 |

### Functions left to stock Lean

No rewrite of any pass is in their machine code. Each function has one reason. They hold 16.2 % of the dynamic instructions (`Callgrind Ir`, mean over the 29 profiled open programs) and more than half in 4 of them. These shares add up. They bound dynamic instruction share, not wall-clock time or what a rewrite would gain.

`never reached`: refused before the first pass. `fell back`: the passes ran, then the result was dropped.

| When | Reason | Functions | Programs | Callgrind Ir in them |
| :--- | :--- | ---: | ---: | ---: |
| never reached | `unsupported LCNF del` | 50 | 27 | 7.7 % |
| never reached | `unsafe declaration excluded by policy` | 103 | 36 | 4.6 % |
| never reached | `Float/Float32 C-ABI delegated to stock backend` | 12 | 2 | 3.4 % |
| fell back | `calls_fallback_or_entry` | 47 | 27 | 0.6 % |
| never reached | `nullary_or_closed_const` | 58 | 22 | 0.0 % |
| never reached | `part_of_stock_loop` | 1 | 1 | 0.0 % |

What the functions that fell back call and nothing provides. One can lack several, so these shares do not add up:

| Callee | Functions | Programs | Callgrind Ir in them |
| :--- | ---: | ---: | ---: |
| `lean_native_rt_array_propagate_mark` | 10 | 2 | 0.2 % |
| `lean_native_rt_float_array_size` | 2 | 1 | 0.0 % |
| `lean_native_rt_mk_empty_float_array` | 7 | 1 | 0.0 % |
| `lean_native_rt_byte_array_data` | 2 | 1 | no profile |

By the library function they are copies of (0.1 % of Callgrind Ir or more; programs: all, then the four groups as above):

| Copy of | When | Reason | Functions | Programs | Callgrind Ir in them |
| :--- | :--- | :--- | ---: | :--- | ---: |
| `repeatM_erased` | never reached | `unsupported LCNF del` | 6 | 5 (3 / 1 / 0 / 1) | 3.9 % |
| `Std_Legacy_Range_forIn_x27_loop` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 11 | 1 (1 / 0 / 0 / 0) | 3.4 % |
| `Std_Legacy_Range_forIn_x27_loop` | never reached | `unsupported LCNF del` | 18 | 18 (1 / 4 / 13 / 0) | 2.9 % |
| `Array_foldlMUnsafe_fold` | never reached | `unsafe declaration excluded by policy` | 23 | 19 (3 / 3 / 13 / 0) | 2.8 % |
| `Array_forIn_x27Unsafe_loop` | never reached | `unsafe declaration excluded by policy` | 9 | 6 (3 / 1 / 0 / 2) | 1.0 % |
| `own code` | never reached | `unsupported LCNF del` | 23 | 18 (1 / 0 / 13 / 4) | 0.6 % |
| `Array_mapMUnsafe_map` | never reached | `unsafe declaration excluded by policy` | 7 | 6 (0 / 2 / 3 / 1) | 0.5 % |
| `own code` | fell back | `calls_fallback_or_entry` | 34 | 27 (16 / 8 / 0 / 3) | 0.3 % |
| `Std_DHashMap_Internal_Raw_u2080_insert` | fell back | `calls_fallback_or_entry` | 4 | 2 (1 / 1 / 0 / 0) | 0.2 % |
| `ByteArray_forInUnsafe_loop` | never reached | `unsafe declaration excluded by policy` | 2 | 2 (1 / 1 / 0 / 0) | 0.2 % |
| `List_filterTR_loop` | never reached | `unsupported LCNF del` | 1 | 1 (1 / 0 / 0 / 0) | 0.2 % |

Each such function with 1 % or more of its program's Callgrind Ir (open programs only):

| Program | Function | When | Reason | Callgrind Ir |
| :--- | :--- | :--- | :--- | ---: |
| `merge_sort` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00mergeRuns_spec__0___redArg` | never reached | `unsupported LCNF del` | 78.7 % |
| `kmeans` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00kmeans_spec__1___redArg` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 71.3 % |
| `knapsack` | `l___private_Init_While_0__repeatM_erased___at___00knapsack_spec__0___redArg` | never reached | `unsupported LCNF del` | 69.6 % |
| `poly_eval` | `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00horner_spec__0` | never reached | `unsafe declaration excluded by policy` | 59.1 % |
| `utf8_decode` | `l___private_Init_While_0__repeatM_erased___at___00decode_spec__0___redArg` | never reached | `unsupported LCNF del` | 41.2 % |
| `kmeans` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00kmeans_spec__2___redArg` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 24.0 % |
| `exceptions` | `l_price` | never reached | `unsupported LCNF del` | 17.0 % |
| `graph_bfs` | `l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00bfs_spec__0` | never reached | `unsafe declaration excluded by policy` | 15.5 % |
| `prefix_sums` | `l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00prefixSums_spec__0` | never reached | `unsafe declaration excluded by policy` | 14.7 % |
| `pipeline` | `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00pipeline_spec__3` | never reached | `unsafe declaration excluded by policy` | 9.7 % |
| `compaction` | `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00compact_spec__0` | never reached | `unsafe declaration excluded by policy` | 7.9 % |
| `pipeline` | `l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00pipeline_spec__2` | never reached | `unsafe declaration excluded by policy` | 7.9 % |
| `graph_bfs` | `_lean_main` | fell back | `calls_fallback_or_entry` | 6.5 % |
| `order_report` | `l_List_filterTR_loop___at___00report_spec__1` | never reached | `unsupported LCNF del` | 6.4 % |
| `string_builder` | `l_ByteArray_forInUnsafe_loop___at___00checksum_spec__0` | never reached | `unsafe declaration excluded by policy` | 6.1 % |
| `pipeline` | `l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00pipeline_spec__0` | never reached | `unsafe declaration excluded by policy` | 5.9 % |
| `wordcount` | `l_Std_DHashMap_Internal_Raw_u2080_insert___at___00count_spec__1___redArg` | fell back | `calls_fallback_or_entry` | 5.3 % |
| `kmeans` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00points_spec__0___redArg` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 3.4 % |
| `expr_trees` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | never reached | `unsupported LCNF del` | 3.2 % |
| `compaction` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | never reached | `unsupported LCNF del` | 3.0 % |
| `prefix_sums` | `_lean_main` | fell back | `calls_fallback_or_entry` | 2.1 % |
| `merge_sort` | `l___private_Init_While_0__repeatM_erased___at___00mergeSort_spec__0___redArg` | never reached | `unsupported LCNF del` | 2.0 % |
| `json_parse` | `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00total_spec__1` | never reached | `unsafe declaration excluded by policy` | 1.3 % |
| `wordcount` | `l_List_forIn_x27_loop___at___00count_spec__2___redArg` | fell back | `calls_fallback_or_entry` | 1.2 % |
| `chacha20` | `l_ByteArray_foldlMUnsafe_fold___at___00digBytes_spec__0` | never reached | `unsafe declaration excluded by policy` | 1.1 % |
| `compaction` | `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00digWords_spec__0` | never reached | `unsafe declaration excluded by policy` | 1.0 % |

### What clang's vectorizers did with this code

`build-exe --clang-remarks` (hybrid, `--no-kernel`), Lean functions only, those compiled by stock Lean included; the runtime is left out. `loop-vectorize`: a site is a loop. `slp-vectorizer`: a site is a group of scalar operations. `thin` is the default of a hybrid build; there the linker inlines first, so the loops are not the same ones as with `off`.

**These are counts of code sites, not speed.** The reasons are clang's names. A loop with several reasons has the call as its reason if one is there, else the first that clang gives. **So a call as the reason does not mean that the loop would be vectorized without it**: the second table counts every obstacle that clang names at a refused loop. The programs of native-benchmarks share a harness, and its functions count in each.

clang writes remarks and not loops. Where the remarks of a function do not say which loop they belong to, the group is under `Cannot tell` and in no other column. A loop about which clang writes nothing is not counted at all.

| Suite | LTO | Pass | Sites | Vectorized | Cannot tell | Functions with a refusal | Of these with a call | Refused sites with one obstacle only | Callgrind Ir in functions with a refusal |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ordinary (24) | off | `loop-vectorize` | 157 | 0 | 0 | 146 | 134 (92 %) | 5 of 157 | 75.2 % |
| ordinary (24) | off | `slp-vectorizer` | 588 | 1 | 0 | 247 | does not apply | 587 of 587 | 73.6 % |
| ordinary (24) | thin | `loop-vectorize` | 111 | 0 | 0 | 93 | 87 (94 %) | 7 of 111 | not measured |
| ordinary (24) | thin | `slp-vectorizer` | 463 | 6 | 0 | 118 | does not apply | 457 of 457 | not measured |
| native-benchmarks (13) | off | `loop-vectorize` | 135 | 4 | 0 | 115 | 112 (97 %) | 2 of 131 | 60.1 % |
| native-benchmarks (13) | off | `slp-vectorizer` | 736 | 1 | 0 | 271 | does not apply | 735 of 735 | 60.2 % |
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

| Suite | LTO | Pass | Reason | Sites | Functions | Programs | Callgrind Ir in such functions |
| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| ordinary | off | `loop-vectorize` | `CantVectorizeLibcall` | 145 | 134 | 24 | 71.1 % |
| ordinary | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 10 | 10 | 5 | 4.1 % |
| ordinary | off | `loop-vectorize` | `VectorizationNotBeneficial` | 2 | 2 | 1 | not measured |
| ordinary | off | `slp-vectorizer` | `NotBeneficial` | 311 | 182 | 24 | 59.6 % |
| ordinary | off | `slp-vectorizer` | `NotPossible` | 276 | 152 | 24 | 65.4 % |
| ordinary | thin | `loop-vectorize` | `CantVectorizeLibcall` | 103 | 87 | 23 | not measured |
| ordinary | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 8 | 8 | 5 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotBeneficial` | 249 | 100 | 24 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotPossible` | 208 | 76 | 24 | not measured |
| native-benchmarks | off | `loop-vectorize` | `CantVectorizeLibcall` | 122 | 112 | 13 | 59.2 % |
| native-benchmarks | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 6 | 6 | 4 | 14.2 % |
| native-benchmarks | off | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 3 | 8.3 % |
| native-benchmarks | off | `slp-vectorizer` | `NotPossible` | 565 | 212 | 13 | 59.9 % |
| native-benchmarks | off | `slp-vectorizer` | `NotBeneficial` | 170 | 88 | 13 | 28.1 % |
| native-benchmarks | thin | `loop-vectorize` | `CantVectorizeLibcall` | 63 | 54 | 13 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 25 | 25 | 9 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `VectorizationNotBeneficial` | 2 | 2 | 2 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `LoopContainsUnsupportedSwitch` | 1 | 1 | 1 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotPossible` | 196 | 82 | 13 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotBeneficial` | 113 | 51 | 13 | not measured |
