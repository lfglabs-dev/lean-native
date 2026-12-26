# Optimization Coverage Observatory & Consolidation Ledger

Schema: `lean-native.optimization_observatory.v1` · Anti-specialization firewall: `PASS` (`0` violations)

## 1. Six-Tier Optimization Knowledge Counts (Non-Conflated)

| Tier | Count |
| :--- | ---: |
| 1. Extracted examples | 14 |
| 2. Distinct rules | 67 |
| 3. Generalized theorem families | 13 |
| 4. Verified mathematical statements (`AxiomAudit`) | 2520 |
| 5. Integrated certified transformations | 12 |
| 6. Empirically profitable transformations (`benchmarkGate` passed) | 2 |

## 2. Consolidation & Via-Negativa Debt Ledger

| Metric | Current Value |
| :--- | ---: |
| Active algebra representations (target: consolidate 5 -> 1 shared bridge) | 5 |
| `WordPeephole.rewriteOp` monolithic dispatch arms | 13 |
| `CongruenceDag.DagStep` hardcoded algebraic constructors | 18 |
| `Driver/Optimize.lean` raw string-emitted helper theorems | 12 |
| `PipelineRefines.lean` manual `ModRefines.mono_adm` calls | 7 |
| Trusted entries (`TRUSTED.md`, hard cap `<= 6`) | 4 |
| Trusted files / total trusted LOC | 4 files / 3719 LOC |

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

## 4. Considered, Applied and Refused Sites

`emit-llvm --opt-facts` over 44 programs: 24 ordinary programs (8 held out, only in the sums), 13 of native-benchmarks (with its harness), 7 real modules. Compiler `5f1ebcbb6457`, ordinary suite `5f1ebcbb6457`, native-benchmarks `4ef5a692cbf1`. Later compiler changes show only after a new `--collect-decisions`.

**These are counts of code sites, not speed.** Refused: the shape was there and a condition stopped the rewrite. Not eligible: the shape was not there. A pass that runs twice has two stages and counts a site in both.

Time column: mean share of CPU samples in declarations that hold at least one such site, runtime calls included, over 37 profiled programs. It says where the code is hot, is no gain estimate, and does not add up. No profile exists for 7 programs (the real modules, which have no `main`).

| Stage | Pass | Considered | Applied | Refused | Not eligible | Programs with a rewrite | Time in rewritten declarations |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | `inline-cases` | 21107 | 2200 | 1276 | 17631 | 44 of 44 | 23.4 % |
| 1 | `copy-forward` | 5769 | 5769 | 0 | 0 | 44 of 44 | 23.4 % |
| 2 | `fold-scalar-init` | 2784 | 0 | 5 | 2779 | 0 of 44 | 0.0 % |
| 3 | `scalar-join-args` | 2287 | 0 | 0 | 2287 | 0 of 44 | 0.0 % |
| 4 | `unbox-scalar-tuple` | 9464 | 0 | 1345 | 8119 | 0 of 44 | 0.0 % |
| 5 | `copy-forward` | 0 | 0 | 0 | 0 | 0 of 44 | 0.0 % |
| 6 | `unbox-scalar-tuple` | 9464 | 0 | 1345 | 8119 | 0 of 44 | 0.0 % |
| 7 | `perceus-reuse` | 14270 | 331 | 5107 | 8832 | 43 of 44 | 17.2 % |
| 8 | `word-peephole` | 3650 | 117 | 1561 | 1972 | 4 of 44 | 0.6 % |
| 9 | `nat-countdown-spec` | 2230 | 0 | 0 | 2230 | 0 of 44 | 0.0 % |

Programs: all (ordinary open / ordinary held out / native-benchmarks / real modules).

| Stage | Pass | Reason | Outcome | Sites | Share of the stage's sites | Programs | Time in such declarations |
| ---: | :--- | :--- | :--- | ---: | ---: | :--- | ---: |
| 0 | `inline-cases` | `external-callee` | not eligible | 14283 | 67.7 % | 43 (16 / 8 / 13 / 6) | 64.0 % |
| 0 | `inline-cases` | `scrutinee-unknown` | not eligible | 3086 | 14.6 % | 44 (16 / 8 / 13 / 7) | 63.0 % |
| 0 | `inline-cases` | `recursive-callee` | refused | 1218 | 5.8 % | 43 (16 / 8 / 13 / 6) | 15.2 % |
| 0 | `inline-cases` | `self-call` | not eligible | 262 | 1.2 % | 43 (16 / 8 / 13 / 6) | 59.8 % |
| 0 | `inline-cases` | `depth-limit` | refused | 58 | 0.3 % | 3 (0 / 0 / 0 / 3) | no profile |
| 2 | `fold-scalar-init` | `no-scalar-fields` | not eligible | 2056 | 73.9 % | 43 (16 / 8 / 13 / 6) | 26.6 % |
| 2 | `fold-scalar-init` | `object-fields` | not eligible | 381 | 13.7 % | 7 (3 / 1 / 0 / 3) | 4.7 % |
| 2 | `fold-scalar-init` | `no-setter-follows` | not eligible | 342 | 12.3 % | 35 (10 / 7 / 13 / 5) | 12.9 % |
| 2 | `fold-scalar-init` | `object-used-otherwise` | refused | 5 | 0.2 % | 3 (1 / 0 / 1 / 1) | 0.8 % |
| 3 | `scalar-join-args` | `no-scalar-pair-built` | not eligible | 1590 | 69.5 % | 43 (15 / 8 / 13 / 7) | 27.0 % |
| 3 | `scalar-join-args` | `parameter-count` | not eligible | 697 | 30.5 % | 29 (13 / 7 / 3 / 6) | 26.1 % |
| 4 | `unbox-scalar-tuple` | `origin-unknown` | not eligible | 6095 | 64.4 % | 44 (16 / 8 / 13 / 7) | 51.8 % |
| 4 | `unbox-scalar-tuple` | `passed-to-call` | not eligible | 680 | 7.2 % | 42 (16 / 8 / 13 / 5) | 13.9 % |
| 4 | `unbox-scalar-tuple` | `stored-in-object` | not eligible | 612 | 6.5 % | 23 (8 / 6 / 4 / 5) | 4.7 % |
| 4 | `unbox-scalar-tuple` | `still-used` | refused | 563 | 5.9 % | 26 (4 / 4 / 12 / 6) | 7.3 % |
| 4 | `unbox-scalar-tuple` | `passed-to-join` | not eligible | 426 | 4.5 % | 30 (13 / 7 / 4 / 6) | 17.9 % |
| 4 | `unbox-scalar-tuple` | `call-before-release` | refused | 381 | 4.0 % | 26 (9 / 4 / 8 / 5) | 1.1 % |
| 4 | `unbox-scalar-tuple` | `retain-before-release` | refused | 298 | 3.1 % | 28 (6 / 5 / 13 / 4) | 5.3 % |
| 4 | `unbox-scalar-tuple` | `returned` | not eligible | 296 | 3.1 % | 43 (16 / 7 / 13 / 7) | 13.7 % |
| 4 | `unbox-scalar-tuple` | `branch-before-release` | refused | 49 | 0.5 % | 18 (9 / 5 / 0 / 4) | 5.1 % |
| 4 | `unbox-scalar-tuple` | `allocation-before-release` | refused | 32 | 0.3 % | 9 (4 / 4 / 0 / 1) | 1.0 % |
| 4 | `unbox-scalar-tuple` | `forgotten-at-call` | refused | 22 | 0.2 % | 3 (0 / 0 / 0 / 3) | no profile |
| 4 | `unbox-scalar-tuple` | `retained` | not eligible | 10 | 0.1 % | 1 (0 / 0 / 0 / 1) | no profile |
| 6 | `unbox-scalar-tuple` | same rows as stage 4 | | | | | |
| 7 | `perceus-reuse` | `no-allocation-follows` | not eligible | 8157 | 57.2 % | 44 (16 / 8 / 13 / 7) | 64.2 % |
| 7 | `perceus-reuse` | `other-release-first` | refused | 1866 | 13.1 % | 43 (16 / 8 / 13 / 6) | 23.2 % |
| 7 | `perceus-reuse` | `retain-before-release` | refused | 1668 | 11.7 % | 32 (14 / 7 / 5 / 6) | 23.4 % |
| 7 | `perceus-reuse` | `call-before-release` | refused | 811 | 5.7 % | 43 (16 / 8 / 13 / 6) | 13.8 % |
| 7 | `perceus-reuse` | `no-release` | not eligible | 675 | 4.7 % | 10 (3 / 0 / 3 / 4) | 2.0 % |
| 7 | `perceus-reuse` | `allocation-before-release` | refused | 635 | 4.4 % | 36 (12 / 7 / 13 / 4) | 8.5 % |
| 7 | `perceus-reuse` | `branch-before-release` | refused | 127 | 0.9 % | 12 (4 / 4 / 0 / 4) | 3.3 % |
| 8 | `word-peephole` | `no-identity` | refused | 1561 | 42.8 % | 31 (8 / 6 / 13 / 4) | 21.6 % |
| 8 | `word-peephole` | `operands-unknown` | not eligible | 1242 | 34.0 % | 28 (7 / 4 / 13 / 4) | 24.4 % |
| 8 | `word-peephole` | `no-rule` | not eligible | 730 | 20.0 % | 23 (4 / 3 / 13 / 3) | 23.2 % |
| 9 | `nat-countdown-spec` | `not-recursive` | not eligible | 2005 | 89.9 % | 44 (16 / 8 / 13 / 7) | 6.6 % |
| 9 | `nat-countdown-spec` | `no-nat-test` | not eligible | 225 | 10.1 % | 43 (16 / 8 / 13 / 6) | 60.3 % |

Reasons on the closed lists that no site had: `inline-cases`: `already-inlined-on-path`, `argument-count`, `arm-names-clash`, `arm-shape`, `no-matching-arm`, `return-type`; `copy-forward`: `malformed-copy`, `source-rebound-later`, `source-type-unknown`, `target-rebound-later`, `type-differs`; `fold-scalar-init`: `default-not-zero`, `name-reused`, `setter-for-another-object`, `setter-of-another-type`, `setter-out-of-order`, `setter-redefined`, `target-rebound`, `value-type-unknown`, `writes-stop-early`; `scalar-join-args`: `arms-differ`, `body-not-linear`, `body-reads-arm-local`, `duplicate-binders`, `field-size-order`, `object-used-otherwise`, `parameter-already-in-scope`, `parameter-not-owned-object`, `parameter-read-by-entry`; `unbox-scalar-tuple`: `field-released-first`, `forgotten-at-join`, `forgotten-at-rebinding`, `forgotten-at-release`, `forgotten-at-reuse`, `malformed`, `name-rebound`, `no-release`, `no-such-field`, `read-before-release`, `release-count`, `shared-test`, `too-wide`, `type-differs`, `used-after-release`; `perceus-reuse`: `name-rebound`, `release-count`, `release-smaller`, `shared-test`, `slot-is-field`, `slot-not-object`; `nat-countdown-spec`: `runtime-function-redefined`, `signature`, `step-not-scalar`.

Missed optimizations: every pass once more on the finished module.

| Pass | Declarations it still changes | Programs |
| :--- | ---: | ---: |
| `copy-forward` | 0 | 0 of 44 |
| `fold-scalar-init` | 0 | 0 of 44 |
| `inline-cases` | 24 | 3 of 44 |
| `nat-countdown-spec` | 0 | 0 of 44 |
| `perceus-reuse` | 0 | 0 of 44 |
| `scalar-join-args` | 0 | 0 of 44 |
| `unbox-scalar-tuple` | 0 | 0 of 44 |
| `word-peephole` | 0 | 0 of 44 |

### Functions left to stock Lean

No rewrite of any pass is in their machine code. They hold 35.5 % of the CPU samples (mean over the 37 profiled programs) and more than half in 12 of them. Each function has one reason, so these shares add up. They bound where time is spent, not what a rewrite would gain.

`never reached`: refused before the first pass. `fell back`: the passes ran, then the result was dropped.

| When | Reason | Functions | Programs | Time in them |
| :--- | :--- | ---: | ---: | ---: |
| never reached | `unsafe declaration excluded by policy` | 122 | 36 | 21.8 % |
| never reached | `unsupported LCNF del` | 44 | 25 | 7.1 % |
| fell back | `calls_fallback_or_entry` | 49 | 28 | 4.0 % |
| never reached | `Float/Float32 C-ABI delegated to stock backend` | 12 | 2 | 2.7 % |
| never reached | `nullary_or_closed_const` | 58 | 22 | 0.0 % |

What the functions that fell back call and nothing provides. One can lack several, so these shares do not add up:

| Callee | Functions | Programs | Time in them |
| :--- | ---: | ---: | ---: |
| `lean_native_rt_int32_to_int64` | 1 | 1 | 2.7 % |
| `lean_native_rt_int64_add` | 1 | 1 | 2.7 % |
| `lean_native_rt_int64_dec_lt` | 1 | 1 | 2.7 % |
| `lean_native_rt_array_propagate_mark` | 10 | 2 | 1.2 % |
| `lean_native_rt_float_array_size` | 2 | 1 | 0.0 % |
| `lean_native_rt_int32_sub` | 1 | 1 | 0.0 % |
| `lean_native_rt_mk_empty_float_array` | 7 | 1 | 0.0 % |
| `lean_native_rt_byte_array_data` | 2 | 1 | no profile |

By the library function they are copies of (0.1 % of the time or more; programs: all, then the four groups as above):

| Copy of | When | Reason | Functions | Programs | Time in them |
| :--- | :--- | :--- | ---: | :--- | ---: |
| `repeatM_erased` | never reached | `unsafe declaration excluded by policy` | 56 | 11 (6 / 4 / 0 / 1) | 14.7 % |
| `Std_Legacy_Range_forIn_x27_loop` | never reached | `unsupported LCNF del` | 18 | 18 (1 / 4 / 13 / 0) | 5.7 % |
| `Array_foldlMUnsafe_fold` | never reached | `unsafe declaration excluded by policy` | 23 | 19 (3 / 3 / 13 / 0) | 4.0 % |
| `own code` | fell back | `calls_fallback_or_entry` | 35 | 28 (16 / 8 / 1 / 3) | 2.8 % |
| `Std_Legacy_Range_forIn_x27_loop` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 11 | 1 (1 / 0 / 0 / 0) | 2.7 % |
| `Array_forIn_x27Unsafe_loop` | never reached | `unsafe declaration excluded by policy` | 9 | 6 (3 / 1 / 0 / 2) | 1.9 % |
| `List_forIn_x27_loop` | never reached | `unsupported LCNF del` | 1 | 1 (0 / 1 / 0 / 0) | 0.8 % |
| `ByteArray_forInUnsafe_loop` | never reached | `unsafe declaration excluded by policy` | 2 | 2 (1 / 1 / 0 / 0) | 0.7 % |
| `Std_DHashMap_Internal_Raw_u2080_insert` | fell back | `calls_fallback_or_entry` | 4 | 2 (1 / 1 / 0 / 0) | 0.6 % |
| `Std_Legacy_Range_forIn_x27_loop` | fell back | `calls_fallback_or_entry` | 4 | 2 (1 / 1 / 0 / 0) | 0.6 % |
| `Array_mapMUnsafe_map` | never reached | `unsafe declaration excluded by policy` | 7 | 6 (0 / 2 / 3 / 1) | 0.4 % |
| `own code` | never reached | `unsupported LCNF del` | 23 | 18 (1 / 0 / 13 / 4) | 0.3 % |
| `List_filterTR_loop` | never reached | `unsupported LCNF del` | 1 | 1 (1 / 0 / 0 / 0) | 0.2 % |

Each such function with 1 % or more of its program's samples (open programs only):

| Program | Function | When | Reason | Time |
| :--- | :--- | :--- | :--- | ---: |
| `max_subarray` | `l_bestFrom` | fell back | `calls_fallback_or_entry` | 99.3 % |
| `knapsack` | `l___private_Init_While_0__repeatM_erased___at___00knapsack_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 97.4 % |
| `poly_eval` | `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00horner_spec__0` | never reached | `unsafe declaration excluded by policy` | 96.9 % |
| `merge_sort` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00mergeRuns_spec__0___redArg` | never reached | `unsupported LCNF del` | 86.8 % |
| `bit_count` | `l___private_Init_While_0__repeatM_erased___at___00popcount_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 79.5 % |
| `kmeans` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00kmeans_spec__1___redArg` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 79.4 % |
| `utf8_decode` | `l___private_Init_While_0__repeatM_erased___at___00decode_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 56.9 % |
| `graph_bfs` | `l___private_Init_While_0__repeatM_erased___at___00bfs_spec__1___redArg` | never reached | `unsafe declaration excluded by policy` | 51.8 % |
| `utf8_decode` | `l___private_Init_While_0__repeatM_erased___at___00decode_spec__0___redArg___lam__1` | never reached | `unsafe declaration excluded by policy` | 41.0 % |
| `graph_bfs` | `l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00bfs_spec__0` | never reached | `unsafe declaration excluded by policy` | 31.9 % |
| `string_builder` | `l_ByteArray_forInUnsafe_loop___at___00checksum_spec__0` | never reached | `unsafe declaration excluded by policy` | 24.9 % |
| `compaction` | `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00compact_spec__0` | never reached | `unsafe declaration excluded by policy` | 23.6 % |
| `prefix_sums` | `l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00prefixSums_spec__0` | never reached | `unsafe declaration excluded by policy` | 21.5 % |
| `pipeline` | `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00pipeline_spec__3` | never reached | `unsafe declaration excluded by policy` | 20.9 % |
| `kmeans` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00kmeans_spec__2___redArg` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 19.4 % |
| `json_parse` | `l___private_Init_While_0__repeatM_erased___at___00parseStr_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 17.7 % |
| `exceptions` | `l_price` | never reached | `unsupported LCNF del` | 10.8 % |
| `expr_trees` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | never reached | `unsupported LCNF del` | 9.3 % |
| `pipeline` | `l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00pipeline_spec__2` | never reached | `unsafe declaration excluded by policy` | 9.3 % |
| `pipeline` | `l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00pipeline_spec__0` | never reached | `unsafe declaration excluded by policy` | 6.9 % |
| `json_parse` | `l___private_Init_While_0__repeatM_erased___at___00parseNum_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 6.8 % |
| `order_report` | `l_List_filterTR_loop___at___00report_spec__1` | never reached | `unsupported LCNF del` | 6.7 % |
| `json_parse` | `l___private_Init_While_0__repeatM_erased___at___00skipWs_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 6.4 % |
| `bit_count` | `l___private_Init_While_0__repeatM_erased___at___00trailingZeros_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 4.3 % |
| `wordcount` | `l_Std_DHashMap_Internal_Raw_u2080_insert___at___00count_spec__1___redArg` | fell back | `calls_fallback_or_entry` | 3.7 % |
| `compaction` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | never reached | `unsupported LCNF del` | 3.2 % |
| `json_parse` | `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00total_spec__1` | never reached | `unsafe declaration excluded by policy` | 3.1 % |
| `graph_bfs` | `_lean_main` | fell back | `calls_fallback_or_entry` | 1.7 % |
| `chacha20` | `l_ByteArray_foldlMUnsafe_fold___at___00digBytes_spec__0` | never reached | `unsafe declaration excluded by policy` | 1.3 % |

### What clang's vectorizers did with this code

`build-exe --clang-remarks` (hybrid, `--no-kernel`), Lean functions only, those compiled by stock Lean included; the runtime is left out. `loop-vectorize`: a site is a loop. `slp-vectorizer`: a site is a group of scalar operations. `thin` is the default of a hybrid build; there the linker inlines first, so the loops are not the same ones as with `off`.

**These are counts of code sites, not speed.** The reasons are clang's names. A loop with several reasons has the call as its reason if one is there, else the first that clang gives. **So a call as the reason does not mean that the loop would be vectorized without it**: the second table counts every obstacle that clang names. The programs of native-benchmarks share a harness, and its functions count in each.

| Suite | LTO | Pass | Sites | Vectorized | Functions with a refusal | Of these with a call | Refused sites with one obstacle only | Time in functions with a refusal |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| ordinary (24) | off | `loop-vectorize` | 155 | 0 | 146 | 134 (92 %) | 5 of 155 | 86.5 % |
| ordinary (24) | off | `slp-vectorizer` | 570 | 2 | 247 | does not apply | 568 of 568 | 89.0 % |
| ordinary (24) | thin | `loop-vectorize` | 110 | 0 | 94 | 88 (94 %) | 7 of 110 | not measured |
| ordinary (24) | thin | `slp-vectorizer` | 467 | 6 | 116 | does not apply | 461 of 461 | not measured |
| native-benchmarks (13) | off | `loop-vectorize` | 120 | 1 | 118 | 115 (97 %) | 0 of 119 | 84.8 % |
| native-benchmarks (13) | off | `slp-vectorizer` | 724 | 0 | 303 | does not apply | 724 of 724 | 79.9 % |
| native-benchmarks (13) | thin | `loop-vectorize` | 79 | 2 | 74 | 52 (70 %) | 21 of 77 | not measured |
| native-benchmarks (13) | thin | `slp-vectorizer` | 289 | 0 | 104 | does not apply | 289 of 289 | not measured |

| Suite | LTO | Pass | Refused sites | Obstacles named, with the number of sites |
| :--- | :--- | :--- | ---: | :--- |
| ordinary | off | `loop-vectorize` | 155 | `NonReductionValueUsedOutsideLoop` 153, `CantVectorizeLibcall` 143, `CantComputeNumberOfIterations` 137, `NoInductionVariable` 137, `NoCFGForSelect` 132, `UnknownLatchExitCountEarlyExitLoop` 120, `UnsupportedUncountableLoop` 13, `CantVectorizeInstruction` 11, `EarlyExitTooManySuccessors` 4, `InterleavingNotBeneficial` 2, `VectorizationNotBeneficial` 2 |
| ordinary | off | `slp-vectorizer` | 568 | `NotBeneficial` 298, `NotPossible` 270 |
| ordinary | thin | `loop-vectorize` | 110 | `NonReductionValueUsedOutsideLoop` 110, `CantVectorizeLibcall` 102, `NoCFGForSelect` 95, `CantComputeNumberOfIterations` 91, `NoInductionVariable` 91, `UnknownLatchExitCountEarlyExitLoop` 77, `CantVectorizeInstruction` 12, `UnsupportedUncountableLoop` 10, `EarlyExitTooManySuccessors` 4 |
| ordinary | thin | `slp-vectorizer` | 461 | `NotBeneficial` 239, `NotPossible` 222 |
| native-benchmarks | off | `loop-vectorize` | 119 | `NonReductionValueUsedOutsideLoop` 119, `CantVectorizeLibcall` 116, `NoCFGForSelect` 89, `CantComputeNumberOfIterations` 87, `UnknownLatchExitCountEarlyExitLoop` 86, `NoInductionVariable` 84, `CantVectorizeInstruction` 32, `LoopContainsUnsupportedSwitch` 1, `UnsupportedUncountableLoop` 1 |
| native-benchmarks | off | `slp-vectorizer` | 724 | `NotPossible` 575, `NotBeneficial` 149 |
| native-benchmarks | thin | `loop-vectorize` | 77 | `NonReductionValueUsedOutsideLoop` 77, `CantVectorizeLibcall` 55, `NoCFGForSelect` 54, `CantComputeNumberOfIterations` 48, `NoInductionVariable` 47, `UnknownLatchExitCountEarlyExitLoop` 47, `CantVectorizeInstruction` 8, `LoopContainsUnsupportedSwitch` 1, `UnsupportedUncountableLoop` 1 |
| native-benchmarks | thin | `slp-vectorizer` | 289 | `NotPossible` 198, `NotBeneficial` 91 |

By the one reason of each site:

| Suite | LTO | Pass | Reason | Sites | Functions | Programs | Time in such functions |
| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| ordinary | off | `loop-vectorize` | `CantVectorizeLibcall` | 143 | 134 | 24 | 76.9 % |
| ordinary | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 10 | 10 | 5 | 9.6 % |
| ordinary | off | `loop-vectorize` | `VectorizationNotBeneficial` | 2 | 2 | 1 | 0.0 % |
| ordinary | off | `slp-vectorizer` | `NotBeneficial` | 298 | 180 | 24 | 66.2 % |
| ordinary | off | `slp-vectorizer` | `NotPossible` | 270 | 159 | 24 | 83.4 % |
| ordinary | thin | `loop-vectorize` | `CantVectorizeLibcall` | 102 | 88 | 23 | not measured |
| ordinary | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 8 | 8 | 5 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotBeneficial` | 239 | 99 | 24 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotPossible` | 222 | 80 | 24 | not measured |
| native-benchmarks | off | `loop-vectorize` | `CantVectorizeLibcall` | 116 | 115 | 13 | 77.5 % |
| native-benchmarks | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 3 | 3 | 1 | 7.3 % |
| native-benchmarks | off | `slp-vectorizer` | `NotPossible` | 575 | 245 | 13 | 79.6 % |
| native-benchmarks | off | `slp-vectorizer` | `NotBeneficial` | 149 | 82 | 13 | 24.3 % |
| native-benchmarks | thin | `loop-vectorize` | `CantVectorizeLibcall` | 55 | 52 | 13 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 22 | 22 | 8 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotPossible` | 198 | 80 | 13 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotBeneficial` | 91 | 46 | 13 | not measured |
