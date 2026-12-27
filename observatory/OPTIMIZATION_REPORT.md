# Optimization Coverage Observatory & Consolidation Ledger

Schema: `lean-native.optimization_observatory.v1` · Anti-specialization firewall: `PASS` (`0` violations)

## 1. Six-Tier Optimization Knowledge Counts (Non-Conflated)

| Tier | Count |
| :--- | ---: |
| 1. Extracted examples | 14 |
| 2. Distinct rules | 67 |
| 3. Generalized theorem families | 14 |
| 4. Verified mathematical statements (`AxiomAudit`) | 2630 |
| 5. Integrated certified transformations | 14 |
| 6. Empirically profitable transformations (`benchmarkGate` passed) | 2 |

## 2. Consolidation & Via-Negativa Debt Ledger

| Metric | Current Value |
| :--- | ---: |
| Active algebra representations (target: consolidate 5 -> 1 shared bridge) | 5 |
| `WordPeephole.rewriteOp` monolithic dispatch arms | 13 |
| `CongruenceDag.DagStep` hardcoded algebraic constructors | 18 |
| `Driver/Optimize.lean` raw string-emitted helper theorems | 12 |
| `PipelineRefines.lean` manual `ModRefines.mono_adm` calls | 9 |
| Trusted entries (`TRUSTED.md`, hard cap `<= 6`) | 4 |
| Trusted files / total trusted LOC | 4 files / 3745 LOC |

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

`emit-llvm --opt-facts` over 44 programs: 24 ordinary programs (8 held out, only in the sums), 13 of native-benchmarks (with its harness), 7 real modules. Compiler `02cd86c0d1bd`, ordinary suite `02cd86c0d1bd`, native-benchmarks `4ef5a692cbf1`. Later compiler changes show only after a new `--collect-decisions`.

**These are counts of code sites, not speed.** A reason is the answer of the pass's own decision, not an interpretation; `stopped-at-…` names the instruction where its walk ended. A pass that runs twice has two stages and counts a site in both.

Time column: mean share of CPU samples in declarations that hold at least one such site, runtime calls included, over 37 profiled programs. It says where the code is hot, is no gain estimate, and does not add up. No profile exists for 7 programs (the real modules, which have no `main`).

| Stage | Pass | Considered | Applied | Not applied | Programs with a rewrite | Time in rewritten declarations |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| 0 | `inline-cases` | 21095 | 2200 | 18895 | 44 of 44 | 33.6 % |
| 1 | `copy-forward` | 5769 | 5769 | 0 | 44 of 44 | 33.6 % |
| 2 | `fold-scalar-init` | 2784 | 0 | 2784 | 0 of 44 | 0.0 % |
| 3 | `scalar-join-args` | 5071 | 32 | 5039 | 7 of 44 | 2.7 % |
| 4 | `unbox-scalar-tuple` | 15332 | 80 | 15252 | 9 of 44 | 2.7 % |
| 5 | `copy-forward` | 42 | 42 | 0 | 7 of 44 | 2.7 % |
| 6 | `unbox-scalar-tuple` | 15252 | 42 | 15210 | 7 of 44 | 0.0 % |
| 7 | `perceus-reuse` | 14253 | 83 | 14170 | 28 of 44 | 4.3 % |
| 8 | `word-peephole` | 3655 | 117 | 3538 | 4 of 44 | 0.3 % |
| 9 | `nat-countdown-spec` | 2230 | 0 | 2230 | 0 of 44 | 0.0 % |
| 10 | `range-spec` | 2230 | 41 | 2189 | 23 of 44 | 19.5 % |
| 11 | `signed-div-branch` | 0 | 0 | 0 | 0 of 44 | 0.0 % |

Programs: all (ordinary open / ordinary held out / native-benchmarks / real modules).

| Stage | Pass | Reason | Sites | Share of the stage's sites | Programs | Time in such declarations |
| ---: | :--- | :--- | ---: | ---: | :--- | ---: |
| 0 | `inline-cases` | `no-such-candidate` | 15012 | 71.2 % | 43 (16 / 8 / 13 / 6) | 67.1 % |
| 0 | `inline-cases` | `scrutinee-unknown` | 3086 | 14.6 % | 44 (16 / 8 / 13 / 7) | 65.8 % |
| 0 | `inline-cases` | `depth-limit` | 797 | 3.8 % | 33 (16 / 8 / 3 / 6) | 0.0 % |
| 2 | `fold-scalar-init` | `no-write-next` | 2383 | 85.6 % | 44 (16 / 8 / 13 / 7) | 44.1 % |
| 2 | `fold-scalar-init` | `stopped-at-call` | 165 | 5.9 % | 9 (4 / 2 / 0 / 3) | 1.1 % |
| 2 | `fold-scalar-init` | `stopped-at-alloc` | 89 | 3.2 % | 4 (0 / 0 / 0 / 4) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-jump` | 65 | 2.3 % | 5 (3 / 0 / 0 / 2) | 1.7 % |
| 2 | `fold-scalar-init` | `no-scalar-field` | 53 | 1.9 % | 21 (13 / 6 / 0 / 2) | 8.4 % |
| 2 | `fold-scalar-init` | `stopped-at-return` | 15 | 0.5 % | 5 (1 / 0 / 1 / 3) | 2.2 % |
| 2 | `fold-scalar-init` | `stopped-at-join` | 12 | 0.4 % | 3 (1 / 0 / 0 / 2) | 2.7 % |
| 2 | `fold-scalar-init` | `stopped-at-rc-dec` | 2 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 3 | `scalar-join-args` | `no-write-next` | 2383 | 47.0 % | 44 (16 / 8 / 13 / 7) | 44.1 % |
| 3 | `scalar-join-args` | `no-new-object` | 1595 | 31.5 % | 43 (15 / 8 / 13 / 7) | 28.1 % |
| 3 | `scalar-join-args` | `stopped-at-call` | 314 | 6.2 % | 28 (13 / 7 / 2 / 6) | 13.1 % |
| 3 | `scalar-join-args` | `stopped-at-jump` | 225 | 4.4 % | 18 (9 / 5 / 0 / 4) | 5.0 % |
| 3 | `scalar-join-args` | `stopped-at-return` | 184 | 3.6 % | 24 (9 / 6 / 3 / 6) | 6.0 % |
| 3 | `scalar-join-args` | `stopped-at-alloc` | 179 | 3.5 % | 10 (4 / 1 / 0 / 5) | 3.3 % |
| 3 | `scalar-join-args` | `stopped-at-join` | 89 | 1.8 % | 10 (4 / 2 / 0 / 4) | 5.2 % |
| 3 | `scalar-join-args` | `no-scalar-field` | 53 | 1.0 % | 21 (13 / 6 / 0 / 2) | 8.4 % |
| 3 | `scalar-join-args` | `stopped-at-cases` | 15 | 0.3 % | 3 (0 / 0 / 0 / 3) | no profile |
| 3 | `scalar-join-args` | `stopped-at-rc-dec` | 2 | 0.0 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `value-unknown` | 6110 | 39.9 % | 44 (16 / 8 / 13 / 7) | 51.8 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 3357 | 21.9 % | 43 (16 / 8 / 13 / 6) | 31.6 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-call` | 1982 | 12.9 % | 43 (16 / 8 / 13 / 6) | 39.1 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-alloc` | 1514 | 9.9 % | 38 (12 / 8 / 13 / 5) | 23.5 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-jump` | 923 | 6.0 % | 30 (13 / 7 / 4 / 6) | 15.6 % |
| 4 | `unbox-scalar-tuple` | `still-used` | 563 | 3.7 % | 26 (4 / 4 / 12 / 6) | 9.4 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-return` | 449 | 2.9 % | 43 (16 / 7 / 13 / 7) | 30.0 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-join` | 232 | 1.5 % | 24 (12 / 6 / 0 / 6) | 16.1 % |
| 4 | `unbox-scalar-tuple` | `count-not-one` | 99 | 0.6 % | 9 (2 / 1 / 2 / 4) | 1.6 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 12 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-operation` | 6 | 0.0 % | 1 (1 / 0 / 0 / 0) | 0.0 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-cases` | 5 | 0.0 % | 2 (0 / 1 / 0 / 1) | 0.2 % |
| 6 | `unbox-scalar-tuple` | `value-unknown` | 6107 | 40.0 % | 44 (16 / 8 / 13 / 7) | 51.8 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 3321 | 21.8 % | 43 (16 / 8 / 13 / 6) | 31.6 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-call` | 1982 | 13.0 % | 43 (16 / 8 / 13 / 6) | 39.1 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-alloc` | 1514 | 9.9 % | 38 (12 / 8 / 13 / 5) | 23.5 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-jump` | 926 | 6.1 % | 30 (13 / 7 / 4 / 6) | 15.6 % |
| 6 | `unbox-scalar-tuple` | `still-used` | 563 | 3.7 % | 26 (4 / 4 / 12 / 6) | 9.4 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-return` | 449 | 2.9 % | 43 (16 / 7 / 13 / 7) | 30.0 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-join` | 232 | 1.5 % | 24 (12 / 6 / 0 / 6) | 16.1 % |
| 6 | `unbox-scalar-tuple` | `count-not-one` | 99 | 0.6 % | 9 (2 / 1 / 2 / 4) | 1.6 % |
| 6 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 12 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 6 | `unbox-scalar-tuple` | `stopped-at-cases` | 5 | 0.0 % | 2 (0 / 1 / 0 / 1) | 0.2 % |
| 7 | `perceus-reuse` | `not-known-as-boxed-number` | 8096 | 56.8 % | 44 (16 / 8 / 13 / 7) | 66.2 % |
| 7 | `perceus-reuse` | `stopped-at-rc-dec` | 1953 | 13.7 % | 44 (16 / 8 / 13 / 7) | 34.3 % |
| 7 | `perceus-reuse` | `stopped-at-rc-inc` | 1665 | 11.7 % | 32 (14 / 7 / 5 / 6) | 29.3 % |
| 7 | `perceus-reuse` | `stopped-at-call` | 966 | 6.8 % | 43 (16 / 8 / 13 / 6) | 26.1 % |
| 7 | `perceus-reuse` | `stopped-at-alloc` | 625 | 4.4 % | 36 (12 / 7 / 13 / 4) | 21.0 % |
| 7 | `perceus-reuse` | `stopped-at-jump` | 549 | 3.9 % | 12 (3 / 2 / 2 / 5) | 1.6 % |
| 7 | `perceus-reuse` | `stopped-at-return` | 170 | 1.2 % | 20 (4 / 2 / 10 / 4) | 2.8 % |
| 7 | `perceus-reuse` | `stopped-at-join` | 141 | 1.0 % | 16 (7 / 3 / 0 / 6) | 7.1 % |
| 7 | `perceus-reuse` | `stopped-at-cases` | 5 | 0.0 % | 2 (0 / 1 / 0 / 1) | 0.2 % |
| 8 | `word-peephole` | `unchanged` | 3538 | 96.8 % | 34 (11 / 6 / 13 / 4) | 40.5 % |
| 9 | `nat-countdown-spec` | `other-shape` | 2230 | 100.0 % | 44 (16 / 8 / 13 / 7) | 69.8 % |
| 10 | `range-spec` | `no-nat-operation` | 1597 | 71.6 % | 44 (16 / 8 / 13 / 7) | 6.8 % |
| 10 | `range-spec` | `no-self-tail-call` | 459 | 20.6 % | 37 (11 / 7 / 13 / 6) | 6.5 % |
| 10 | `range-spec` | `round-allocates-or-applies` | 80 | 3.6 % | 41 (16 / 7 / 13 / 5) | 29.3 % |
| 10 | `range-spec` | `too-large` | 31 | 1.4 % | 9 (1 / 1 / 1 / 6) | 1.5 % |
| 10 | `range-spec` | `no-plan-pays` | 14 | 0.6 % | 10 (3 / 2 / 1 / 4) | 6.1 % |
| 10 | `range-spec` | `only-counts-down` | 8 | 0.4 % | 7 (1 / 2 / 2 / 2) | 0.1 % |

Reasons on the closed lists that no site had: `inline-cases`: `arm-fields`, `arm-names`, `no-matching-arm`; `copy-forward`: `name-bound-again`, `not-one-source`, `source-bound-again`, `source-type`; `fold-scalar-init`: `too-many-fields`; `scalar-join-args`: `declaration-too-large`, `names-clash`, `parameter-not-owned`, `search-limit`, `still-used`, `too-many-fields`, `unit-parameter`; `unbox-scalar-tuple`: `other-type`, `search-limit`, `too-wide`; `perceus-reuse`: `count-not-one`; `nat-countdown-spec`: `object-types-not-certain`, `runtime-function-redefined`; `range-spec`: `object-types-not-certain`, `runtime-function-redefined`, `tag-already-read`; `signed-div-branch`: `divisor-is-a-nonzero-literal`.

Missed optimizations: every pass once more on the finished module. `signed-div-branch` is left out, because it finds its own division again behind its branch.

| Pass | Declarations it still changes | Programs |
| :--- | ---: | ---: |
| `copy-forward` | 3 | 1 of 44 |
| `fold-scalar-init` | 0 | 0 of 44 |
| `inline-cases` | 25 | 4 of 44 |
| `nat-countdown-spec` | 0 | 0 of 44 |
| `perceus-reuse` | 0 | 0 of 44 |
| `range-spec` | 0 | 0 of 44 |
| `scalar-join-args` | 0 | 0 of 44 |
| `unbox-scalar-tuple` | 0 | 0 of 44 |
| `word-peephole` | 3 | 3 of 44 |

### Functions left to stock Lean

No rewrite of any pass is in their machine code. They hold 32.5 % of the CPU samples (mean over the 37 profiled programs) and more than half in 11 of them. Each function has one reason, so these shares add up. They bound where time is spent, not what a rewrite would gain.

`never reached`: refused before the first pass. `fell back`: the passes ran, then the result was dropped.

| When | Reason | Functions | Programs | Time in them |
| :--- | :--- | ---: | ---: | ---: |
| never reached | `unsafe declaration excluded by policy` | 122 | 36 | 19.5 % |
| never reached | `unsupported LCNF del` | 44 | 25 | 7.8 % |
| never reached | `Float/Float32 C-ABI delegated to stock backend` | 12 | 2 | 2.7 % |
| fell back | `calls_fallback_or_entry` | 47 | 27 | 2.5 % |
| never reached | `nullary_or_closed_const` | 58 | 22 | 0.0 % |

What the functions that fell back call and nothing provides. One can lack several, so these shares do not add up:

| Callee | Functions | Programs | Time in them |
| :--- | ---: | ---: | ---: |
| `lean_native_rt_array_propagate_mark` | 10 | 2 | 2.5 % |
| `lean_native_rt_float_array_size` | 2 | 1 | 0.0 % |
| `lean_native_rt_mk_empty_float_array` | 7 | 1 | 0.0 % |
| `lean_native_rt_byte_array_data` | 2 | 1 | no profile |

By the library function they are copies of (0.1 % of the time or more; programs: all, then the four groups as above):

| Copy of | When | Reason | Functions | Programs | Time in them |
| :--- | :--- | :--- | ---: | :--- | ---: |
| `repeatM_erased` | never reached | `unsafe declaration excluded by policy` | 56 | 11 (6 / 4 / 0 / 1) | 13.9 % |
| `Std_Legacy_Range_forIn_x27_loop` | never reached | `unsupported LCNF del` | 18 | 18 (1 / 4 / 13 / 0) | 6.0 % |
| `Array_mapMUnsafe_map` | never reached | `unsafe declaration excluded by policy` | 7 | 6 (0 / 2 / 3 / 1) | 3.0 % |
| `Std_Legacy_Range_forIn_x27_loop` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 11 | 1 (1 / 0 / 0 / 0) | 2.7 % |
| `Array_forIn_x27Unsafe_loop` | never reached | `unsafe declaration excluded by policy` | 9 | 6 (3 / 1 / 0 / 2) | 2.6 % |
| `Std_Legacy_Range_forIn_x27_loop` | fell back | `calls_fallback_or_entry` | 4 | 2 (1 / 1 / 0 / 0) | 1.5 % |
| `List_forIn_x27_loop` | never reached | `unsupported LCNF del` | 1 | 1 (0 / 1 / 0 / 0) | 1.0 % |
| `List_forIn_x27_loop` | fell back | `calls_fallback_or_entry` | 1 | 1 (1 / 0 / 0 / 0) | 0.7 % |
| `own code` | never reached | `unsupported LCNF del` | 23 | 18 (1 / 0 / 13 / 4) | 0.5 % |
| `Std_DHashMap_Internal_Raw_u2080_insert` | fell back | `calls_fallback_or_entry` | 4 | 2 (1 / 1 / 0 / 0) | 0.2 % |
| `List_filterTR_loop` | never reached | `unsupported LCNF del` | 1 | 1 (1 / 0 / 0 / 0) | 0.2 % |
| `Array_foldlMUnsafe_fold` | never reached | `unsafe declaration excluded by policy` | 23 | 19 (3 / 3 / 13 / 0) | 0.1 % |
| `other` | never reached | `unsupported LCNF del` | 1 | 1 (0 / 1 / 0 / 0) | 0.1 % |

Each such function with 1 % or more of its program's samples (open programs only):

| Program | Function | When | Reason | Time |
| :--- | :--- | :--- | :--- | ---: |
| `knapsack` | `l___private_Init_While_0__repeatM_erased___at___00knapsack_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 99.9 % |
| `kmeans` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00kmeans_spec__2___redArg` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 99.3 % |
| `lower_bound` | `l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00lowerBounds_spec__0` | never reached | `unsafe declaration excluded by policy` | 95.5 % |
| `merge_sort` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00mergeRuns_spec__0___redArg` | never reached | `unsupported LCNF del` | 82.7 % |
| `bit_count` | `l___private_Init_While_0__repeatM_erased___at___00popcount_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 67.7 % |
| `utf8_decode` | `l___private_Init_While_0__repeatM_erased___at___00decode_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 56.1 % |
| `graph_bfs` | `l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00bfs_spec__0` | never reached | `unsafe declaration excluded by policy` | 54.9 % |
| `utf8_decode` | `l___private_Init_While_0__repeatM_erased___at___00decode_spec__0___redArg___lam__1` | never reached | `unsafe declaration excluded by policy` | 43.0 % |
| `wordcount` | `l_List_forIn_x27_loop___at___00count_spec__2___redArg` | fell back | `calls_fallback_or_entry` | 27.5 % |
| `prefix_sums` | `l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00prefixSums_spec__0` | never reached | `unsafe declaration excluded by policy` | 25.2 % |
| `graph_bfs` | `l___private_Init_While_0__repeatM_erased___at___00bfs_spec__1___redArg` | never reached | `unsafe declaration excluded by policy` | 22.3 % |
| `json_parse` | `l___private_Init_While_0__repeatM_erased___at___00parseStr_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 20.7 % |
| `exceptions` | `l_price` | never reached | `unsupported LCNF del` | 20.3 % |
| `json_parse` | `l___private_Init_While_0__repeatM_erased___at___00parseNum_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 10.0 % |
| `pipeline` | `l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00pipeline_spec__2` | never reached | `unsafe declaration excluded by policy` | 9.9 % |
| `wordcount` | `l_Std_DHashMap_Internal_Raw_u2080_insert___at___00count_spec__1___redArg` | fell back | `calls_fallback_or_entry` | 8.1 % |
| `expr_trees` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | never reached | `unsupported LCNF del` | 8.0 % |
| `json_parse` | `l___private_Init_While_0__repeatM_erased___at___00skipWs_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 7.1 % |
| `compaction` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | never reached | `unsupported LCNF del` | 6.2 % |
| `chacha20` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | never reached | `unsupported LCNF del` | 6.0 % |
| `order_report` | `l_List_filterTR_loop___at___00report_spec__1` | never reached | `unsupported LCNF del` | 5.8 % |
| `pipeline` | `l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00pipeline_spec__0` | never reached | `unsafe declaration excluded by policy` | 5.1 % |
| `bit_count` | `l___private_Init_While_0__repeatM_erased___at___00trailingZeros_spec__0___redArg` | never reached | `unsafe declaration excluded by policy` | 5.0 % |
| `json_parse` | `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00total_spec__1` | never reached | `unsafe declaration excluded by policy` | 2.3 % |
| `matmul` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | never reached | `unsupported LCNF del` | 1.3 % |

### What clang's vectorizers did with this code

`build-exe --clang-remarks` (hybrid, `--no-kernel`), Lean functions only, those compiled by stock Lean included; the runtime is left out. `loop-vectorize`: a site is a loop. `slp-vectorizer`: a site is a group of scalar operations. `thin` is the default of a hybrid build; there the linker inlines first, so the loops are not the same ones as with `off`.

**These are counts of code sites, not speed.** The reasons are clang's names. A loop with several reasons has the call as its reason if one is there, else the first that clang gives. **So a call as the reason does not mean that the loop would be vectorized without it**: the second table counts every obstacle that clang names at a refused loop. The programs of native-benchmarks share a harness, and its functions count in each.

clang writes remarks and not loops. Where the remarks of a function do not say which loop they belong to, the group is under `Cannot tell` and in no other column. A loop about which clang writes nothing is not counted at all.

| Suite | LTO | Pass | Sites | Vectorized | Cannot tell | Functions with a refusal | Of these with a call | Refused sites with one obstacle only | Time in functions with a refusal |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ordinary (24) | off | `loop-vectorize` | 173 | 0 | 0 | 146 | 134 (92 %) | 5 of 173 | 86.7 % |
| ordinary (24) | off | `slp-vectorizer` | 709 | 2 | 0 | 247 | does not apply | 707 of 707 | 91.6 % |
| ordinary (24) | thin | `loop-vectorize` | 133 | 0 | 0 | 97 | 91 (94 %) | 10 of 133 | not measured |
| ordinary (24) | thin | `slp-vectorizer` | 562 | 5 | 0 | 120 | does not apply | 557 of 557 | not measured |
| native-benchmarks (13) | off | `loop-vectorize` | 147 | 4 | 0 | 120 | 117 (98 %) | 1 of 143 | 79.2 % |
| native-benchmarks (13) | off | `slp-vectorizer` | 741 | 1 | 0 | 271 | does not apply | 740 of 740 | 83.6 % |
| native-benchmarks (13) | thin | `loop-vectorize` | 104 | 4 | 0 | 79 | 56 (71 %) | 22 of 100 | not measured |
| native-benchmarks (13) | thin | `slp-vectorizer` | 318 | 1 | 0 | 107 | does not apply | 317 of 317 | not measured |

| Suite | LTO | Pass | Refused sites | Obstacles named, with the number of sites |
| :--- | :--- | :--- | ---: | :--- |
| ordinary | off | `loop-vectorize` | 173 | `NonReductionValueUsedOutsideLoop` 171, `CantVectorizeLibcall` 157, `CantComputeNumberOfIterations` 153, `NoInductionVariable` 152, `NoCFGForSelect` 142, `UnknownLatchExitCountEarlyExitLoop` 135, `UnsupportedUncountableLoop` 15, `CantVectorizeInstruction` 13, `EarlyExitTooManySuccessors` 5, `InterleavingNotBeneficial` 2, `VectorizationNotBeneficial` 2, `LoopContainsUnsupportedSwitch` 1 |
| ordinary | off | `slp-vectorizer` | 707 | `NotBeneficial` 364, `NotPossible` 343 |
| ordinary | thin | `loop-vectorize` | 133 | `NonReductionValueUsedOutsideLoop` 133, `CantVectorizeLibcall` 118, `CantComputeNumberOfIterations` 108, `NoInductionVariable` 107, `NoCFGForSelect` 106, `UnknownLatchExitCountEarlyExitLoop` 94, `CantVectorizeInstruction` 15, `UnsupportedUncountableLoop` 11, `EarlyExitTooManySuccessors` 5, `LoopContainsUnsupportedSwitch` 1 |
| ordinary | thin | `slp-vectorizer` | 557 | `NotBeneficial` 285, `NotPossible` 272 |
| native-benchmarks | off | `loop-vectorize` | 143 | `NonReductionValueUsedOutsideLoop` 139, `CantVectorizeLibcall` 135, `NoCFGForSelect` 95, `UnknownLatchExitCountEarlyExitLoop` 90, `CantComputeNumberOfIterations` 87, `NoInductionVariable` 84, `CantVectorizeInstruction` 51, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 1, `LoopContainsUnsupportedSwitch` 1, `UnsupportedUncountableLoop` 1 |
| native-benchmarks | off | `slp-vectorizer` | 740 | `NotPossible` 565, `NotBeneficial` 175 |
| native-benchmarks | thin | `loop-vectorize` | 100 | `NonReductionValueUsedOutsideLoop` 98, `CantVectorizeLibcall` 72, `NoCFGForSelect` 62, `CantComputeNumberOfIterations` 54, `NoInductionVariable` 53, `UnknownLatchExitCountEarlyExitLoop` 53, `CantVectorizeInstruction` 20, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 2, `InterleavingNotBeneficial` 2, `LoopContainsUnsupportedSwitch` 2, `UnsupportedUncountableLoop` 2, `VectorizationNotBeneficial` 2 |
| native-benchmarks | thin | `slp-vectorizer` | 317 | `NotPossible` 197, `NotBeneficial` 120 |

By the one reason of each site:

| Suite | LTO | Pass | Reason | Sites | Functions | Programs | Time in such functions |
| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| ordinary | off | `loop-vectorize` | `CantVectorizeLibcall` | 157 | 134 | 24 | 86.2 % |
| ordinary | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 14 | 14 | 8 | 1.4 % |
| ordinary | off | `loop-vectorize` | `VectorizationNotBeneficial` | 2 | 2 | 1 | 0.0 % |
| ordinary | off | `slp-vectorizer` | `NotBeneficial` | 364 | 181 | 24 | 74.9 % |
| ordinary | off | `slp-vectorizer` | `NotPossible` | 343 | 154 | 24 | 79.5 % |
| ordinary | thin | `loop-vectorize` | `CantVectorizeLibcall` | 118 | 91 | 23 | not measured |
| ordinary | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 15 | 11 | 8 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotBeneficial` | 285 | 100 | 24 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotPossible` | 272 | 82 | 24 | not measured |
| native-benchmarks | off | `loop-vectorize` | `CantVectorizeLibcall` | 135 | 117 | 13 | 71.5 % |
| native-benchmarks | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 5 | 5 | 3 | 15.3 % |
| native-benchmarks | off | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 3 | 7.7 % |
| native-benchmarks | off | `slp-vectorizer` | `NotPossible` | 565 | 212 | 13 | 78.8 % |
| native-benchmarks | off | `slp-vectorizer` | `NotBeneficial` | 175 | 93 | 13 | 53.8 % |
| native-benchmarks | thin | `loop-vectorize` | `CantVectorizeLibcall` | 72 | 56 | 13 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 25 | 25 | 9 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `VectorizationNotBeneficial` | 2 | 2 | 2 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `LoopContainsUnsupportedSwitch` | 1 | 1 | 1 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotPossible` | 197 | 84 | 13 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotBeneficial` | 120 | 56 | 13 | not measured |
