# Optimization Coverage Observatory & Consolidation Ledger

Schema: `lean-native.optimization_observatory.v1` · Anti-specialization firewall: `PASS` (`0` violations)

## 1. Six-Tier Optimization Knowledge Counts (Non-Conflated)

| Tier | Count |
| :--- | ---: |
| 1. Extracted examples | 14 |
| 2. Distinct rules | 42 |
| 3. Generalized theorem families | 25 |
| 4. Verified mathematical statements (`AxiomAudit`) | 3862 |
| 5. Integrated certified transformations | 18 |
| 6. Empirically profitable transformations (`benchmarkGate` passed) | 2 |

## 2. Consolidation & Via-Negativa Debt Ledger

| Metric | Current Value |
| :--- | ---: |
| Active algebra representations (target: consolidate 5 -> 1 shared bridge) | 1 |
| `WordPeephole.rewriteOp` monolithic dispatch arms | 0 |
| `CongruenceDag.DagStep` hardcoded algebraic constructors | 6 |
| `Driver/Optimize.lean` raw string-emitted helper theorems | 0 |
| `PipelineRefines.lean` manual `ModRefines.mono_adm` calls | 1 |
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

`emit-llvm --opt-facts` over 44 programs: 24 ordinary programs (8 held out, only in the sums), 13 of native-benchmarks (with its harness), 7 real modules. Compiler built from `4b9b7179fc19` (tree `4b3f85ff3006`, SHA-256 of the binary `7feb9940e694`), ordinary suite `4b9b7179fc19`, native-benchmarks `9fc314315ed9`. Later compiler changes show only after a new `--collect-decisions`.

**These are counts of code sites, not speed.** A reason is the answer of the pass's own decision, not an interpretation; `stopped-at-…` names the instruction where its walk ended. A pass that runs twice has two stages and counts a site in both.

Callgrind Ir column: mean share of dynamic instructions (Valgrind Callgrind `Ir`, not wall-clock CPU sampling) in declarations that hold at least one such site, absorbed runtime calls included, over 29 profiled open programs. It measures deterministic instruction-fetch weight, is no wall-clock latency or gain estimate, and does not add up. No profile exists for 15 programs (the 8 sealed holdouts and the real modules, which have no `main`).

| Stage | Pass | Runs | Considered | Applied | Not applied | Programs with a rewrite | Callgrind Ir in rewritten declarations |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| 0 | `inline-cases` | `InlineGuard.runModule` | 33918 | 3228 | 30690 | 44 of 44 | 27.4 % |
| 1 | `copy-forward` | `CopyForward.runModule` | 7793 | 7793 | 0 | 44 of 44 | 27.4 % |
| 2 | `fold-scalar-init` | `FoldScalarInit.runModule` | 4555 | 0 | 4555 | 0 of 44 | 0.0 % |
| 3 | `scalar-join-args` | `ScalarJoinArgs.factorModule` | 9384 | 34 | 9350 | 7 of 44 | 5.1 % |
| 4 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 22584 | 102 | 22482 | 15 of 44 | 5.3 % |
| 5 | `unbox-scalar-array` | `UnboxScalarArray.runModule` | 1316 | 250 | 1066 | 1 of 44 | 0.6 % |
| 6 | `bitpack-array` | `BitpackArray.runModule` | 31 | 0 | 31 | 0 of 44 | 0.0 % |
| 7 | `copy-forward` | `CopyForward.runModule` | 45 | 45 | 0 | 12 of 44 | 5.3 % |
| 8 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 22698 | 504 | 22194 | 7 of 44 | 5.7 % |
| 9 | `perceus-reuse` | `PerceusReuse.runModule` | 23468 | 148 | 23320 | 37 of 44 | 3.2 % |
| 10 | `range-spec` | `RangeSpec.runModule Analysis.RangePlan.plan` | 2489 | 166 | 2323 | 30 of 44 | 25.1 % |
| 11 | `kway-loop-reassoc` | `KWayLoopReassoc.runModule` | 78 | 1 | 77 | 1 of 44 | 0.0 % |
| 12 | `simd-loop-specialize` | `SimdLoopSpecialize.runModule` | 4 | 3 | 1 | 2 of 44 | 0.0 % |
| 13 | `select-convert` | `SelectConvert.runModule` | 7639 | 107 | 7532 | 9 of 44 | 3.3 % |
| 14 | `word-peephole` | `WordPeephole.runModule` | 6173 | 141 | 6032 | 11 of 44 | 3.7 % |
| 15 | `signed-div-branch` | `SignedDivBranch.runModule` | 0 | 0 | 0 | 0 of 44 | 0.0 % |

Programs: all (ordinary open / ordinary held out / native-benchmarks / real modules).

| Stage | Pass | Reason | Sites | Share of the stage's sites | Programs | Callgrind Ir in such declarations |
| ---: | :--- | :--- | ---: | ---: | :--- | ---: |
| 0 | `inline-cases` | `no-such-candidate` | 21563 | 63.6 % | 43 (16 / 8 / 13 / 6) | 71.1 % |
| 0 | `inline-cases` | `scrutinee-unknown` | 7460 | 22.0 % | 44 (16 / 8 / 13 / 7) | 70.2 % |
| 0 | `inline-cases` | `depth-limit` | 1667 | 4.9 % | 43 (16 / 8 / 13 / 6) | 2.6 % |
| 2 | `fold-scalar-init` | `no-write-next` | 3927 | 86.2 % | 44 (16 / 8 / 13 / 7) | 38.4 % |
| 2 | `fold-scalar-init` | `stopped-at-call` | 265 | 5.8 % | 9 (4 / 2 / 0 / 3) | 2.6 % |
| 2 | `fold-scalar-init` | `no-scalar-field` | 114 | 2.5 % | 23 (14 / 6 / 0 / 3) | 6.1 % |
| 2 | `fold-scalar-init` | `stopped-at-alloc` | 104 | 2.3 % | 4 (0 / 0 / 0 / 4) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-jump` | 71 | 1.6 % | 6 (3 / 1 / 0 / 2) | 4.4 % |
| 2 | `fold-scalar-init` | `stopped-at-join` | 46 | 1.0 % | 4 (1 / 0 / 0 / 3) | 0.0 % |
| 2 | `fold-scalar-init` | `stopped-at-return` | 26 | 0.6 % | 5 (1 / 0 / 1 / 3) | 1.7 % |
| 2 | `fold-scalar-init` | `stopped-at-rc-dec` | 2 | 0.0 % | 2 (0 / 0 / 0 / 2) | no profile |
| 3 | `scalar-join-args` | `no-write-next` | 3927 | 41.8 % | 44 (16 / 8 / 13 / 7) | 38.4 % |
| 3 | `scalar-join-args` | `no-new-object` | 2260 | 24.1 % | 44 (16 / 8 / 13 / 7) | 38.0 % |
| 3 | `scalar-join-args` | `declaration-too-large` | 1094 | 11.7 % | 1 (0 / 0 / 0 / 1) | no profile |
| 3 | `scalar-join-args` | `stopped-at-call` | 616 | 6.6 % | 41 (14 / 8 / 13 / 6) | 25.4 % |
| 3 | `scalar-join-args` | `stopped-at-jump` | 407 | 4.3 % | 36 (11 / 7 / 13 / 5) | 11.0 % |
| 3 | `scalar-join-args` | `stopped-at-return` | 330 | 3.5 % | 36 (11 / 6 / 13 / 6) | 5.1 % |
| 3 | `scalar-join-args` | `stopped-at-join` | 282 | 3.0 % | 28 (6 / 4 / 13 / 5) | 7.3 % |
| 3 | `scalar-join-args` | `stopped-at-alloc` | 239 | 2.5 % | 12 (4 / 3 / 0 / 5) | 4.1 % |
| 3 | `scalar-join-args` | `no-scalar-field` | 114 | 1.2 % | 23 (14 / 6 / 0 / 3) | 6.1 % |
| 3 | `scalar-join-args` | `stopped-at-cases` | 79 | 0.8 % | 8 (3 / 2 / 0 / 3) | 2.5 % |
| 3 | `scalar-join-args` | `stopped-at-rc-dec` | 2 | 0.0 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `value-unknown` | 9260 | 41.0 % | 44 (16 / 8 / 13 / 7) | 60.5 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 4439 | 19.7 % | 43 (16 / 8 / 13 / 6) | 29.8 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-call` | 2578 | 11.4 % | 43 (16 / 8 / 13 / 6) | 31.5 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-alloc` | 2185 | 9.7 % | 39 (13 / 8 / 13 / 5) | 14.0 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-jump` | 1859 | 8.2 % | 42 (15 / 8 / 13 / 6) | 23.7 % |
| 4 | `unbox-scalar-tuple` | `still-used` | 696 | 3.1 % | 26 (4 / 4 / 12 / 6) | 8.1 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-join` | 675 | 3.0 % | 37 (12 / 6 / 13 / 6) | 10.8 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-return` | 568 | 2.5 % | 44 (16 / 8 / 13 / 7) | 15.1 % |
| 4 | `unbox-scalar-tuple` | `count-not-one` | 134 | 0.6 % | 20 (2 / 1 / 13 / 4) | 0.5 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-cases` | 53 | 0.2 % | 16 (0 / 1 / 13 / 2) | 0.1 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 16 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-operation` | 11 | 0.0 % | 6 (1 / 0 / 5 / 0) | 2.2 % |
| 4 | `unbox-scalar-tuple` | `search-limit` | 8 | 0.0 % | 1 (0 / 0 / 0 / 1) | no profile |
| 5 | `unbox-scalar-array` | `slot-unknown` | 541 | 41.1 % | 28 (7 / 6 / 13 / 2) | 17.0 % |
| 5 | `unbox-scalar-array` | `unexpected-signature` | 424 | 32.2 % | 26 (8 / 4 / 13 / 1) | 15.9 % |
| 5 | `unbox-scalar-array` | `array-live` | 101 | 7.7 % | 3 (1 / 0 / 1 / 1) | 0.7 % |
| 6 | `bitpack-array` | `non-constant-init` | 30 | 96.8 % | 8 (5 / 3 / 0 / 0) | 0.8 % |
| 6 | `bitpack-array` | `region-unsupported` | 1 | 3.2 % | 1 (1 / 0 / 0 / 0) | 0.0 % |
| 8 | `unbox-scalar-tuple` | `value-unknown` | 9041 | 39.8 % | 44 (16 / 8 / 13 / 7) | 60.5 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 4406 | 19.4 % | 43 (16 / 8 / 13 / 6) | 29.8 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-call` | 2578 | 11.4 % | 43 (16 / 8 / 13 / 6) | 31.5 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-alloc` | 2185 | 9.6 % | 39 (13 / 8 / 13 / 5) | 14.0 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-jump` | 1862 | 8.2 % | 42 (15 / 8 / 13 / 6) | 23.7 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-join` | 675 | 3.0 % | 37 (12 / 6 / 13 / 6) | 10.8 % |
| 8 | `unbox-scalar-tuple` | `still-used` | 662 | 2.9 % | 26 (4 / 4 / 12 / 6) | 8.1 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-return` | 568 | 2.5 % | 44 (16 / 8 / 13 / 7) | 15.1 % |
| 8 | `unbox-scalar-tuple` | `count-not-one` | 134 | 0.6 % | 20 (2 / 1 / 13 / 4) | 0.5 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-cases` | 53 | 0.2 % | 16 (0 / 1 / 13 / 2) | 0.1 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 16 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 8 | `unbox-scalar-tuple` | `search-limit` | 8 | 0.0 % | 1 (0 / 0 / 0 / 1) | no profile |
| 8 | `unbox-scalar-tuple` | `stopped-at-operation` | 6 | 0.0 % | 6 (0 / 0 / 5 / 1) | 0.0 % |
| 9 | `perceus-reuse` | `not-known-as-boxed-number` | 10945 | 46.6 % | 44 (16 / 8 / 13 / 7) | 68.9 % |
| 9 | `perceus-reuse` | `stopped-at-rc-dec` | 3317 | 14.1 % | 44 (16 / 8 / 13 / 7) | 35.5 % |
| 9 | `perceus-reuse` | `stopped-at-call` | 2529 | 10.8 % | 43 (16 / 8 / 13 / 6) | 25.8 % |
| 9 | `perceus-reuse` | `stopped-at-rc-inc` | 2143 | 9.1 % | 43 (16 / 8 / 13 / 6) | 28.5 % |
| 9 | `perceus-reuse` | `stopped-at-jump` | 2025 | 8.6 % | 42 (15 / 8 / 13 / 6) | 26.7 % |
| 9 | `perceus-reuse` | `stopped-at-alloc` | 1028 | 4.4 % | 36 (11 / 7 / 13 / 5) | 5.6 % |
| 9 | `perceus-reuse` | `stopped-at-join` | 756 | 3.2 % | 38 (10 / 8 / 13 / 7) | 10.5 % |
| 9 | `perceus-reuse` | `stopped-at-return` | 289 | 1.2 % | 36 (13 / 7 / 10 / 6) | 5.1 % |
| 9 | `perceus-reuse` | `stopped-at-cases` | 277 | 1.2 % | 23 (3 / 3 / 13 / 4) | 2.6 % |
| 9 | `perceus-reuse` | `stopped-at-operation` | 11 | 0.0 % | 2 (1 / 0 / 0 / 1) | 0.0 % |
| 10 | `range-spec` | `no-nat-operation` | 1701 | 68.3 % | 44 (16 / 8 / 13 / 7) | 7.8 % |
| 10 | `range-spec` | `no-self-tail-call` | 409 | 16.4 % | 32 (8 / 5 / 13 / 6) | 2.5 % |
| 10 | `range-spec` | `too-many-calls` | 92 | 3.7 % | 43 (16 / 8 / 13 / 6) | 20.2 % |
| 10 | `range-spec` | `too-large` | 52 | 2.1 % | 10 (2 / 1 / 1 / 6) | 2.7 % |
| 10 | `range-spec` | `no-plan-pays` | 41 | 1.6 % | 18 (7 / 7 / 0 / 4) | 11.1 % |
| 10 | `range-spec` | `round-allocates-or-applies` | 28 | 1.1 % | 14 (0 / 0 / 13 / 1) | 5.5 % |
| 11 | `kway-loop-reassoc` | `other-shape` | 77 | 98.7 % | 29 (7 / 4 / 12 / 6) | 28.1 % |
| 12 | `simd-loop-specialize` | `other-shape` | 1 | 25.0 % | 1 (0 / 0 / 0 / 1) | no profile |
| 13 | `select-convert` | `unchanged` | 7532 | 98.6 % | 44 (16 / 8 / 13 / 7) | 70.2 % |
| 14 | `word-peephole` | `unchanged` | 6032 | 97.7 % | 42 (14 / 8 / 13 / 7) | 55.2 % |

Reasons on the closed lists that no site had: `inline-cases`: `arm-fields`, `arm-names`, `module-check-failed`, `no-matching-arm`; `copy-forward`: `name-bound-again`, `not-one-source`, `source-bound-again`, `source-type`; `fold-scalar-init`: `too-many-fields`; `scalar-join-args`: `names-clash`, `parameter-not-owned`, `search-limit`, `still-used`, `too-many-fields`, `unit-parameter`; `unbox-scalar-tuple`: `other-type`, `too-wide`; `unbox-scalar-array`: `shim-shadowed`; `bitpack-array`: `exceeds-64-bits`, `shim-shadowed`; `perceus-reuse`: `count-not-one`; `range-spec`: `object-types-not-certain`, `runtime-function-redefined`, `tag-already-read`; `signed-div-branch`: `divisor-is-a-nonzero-literal`.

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
| `select-convert` | 0 | 0 of 44 |
| `simd-loop-specialize` | 0 | 0 of 44 |
| `unbox-scalar-array` | 0 | 0 of 44 |
| `unbox-scalar-tuple` | 0 | 0 of 44 |
| `word-peephole` | 0 | 0 of 44 |

### Functions left to stock Lean

No rewrite of any pass is in their machine code. Each function has one reason. They hold 3.9 % of the dynamic instructions (`Callgrind Ir`, mean over the 29 profiled open programs) and more than half in 1 of them. These shares add up. They bound dynamic instruction share, not wall-clock time or what a rewrite would gain.

`never reached`: refused before the first pass. `fell back`: the passes ran, then the result was dropped.

| When | Reason | Functions | Programs | Callgrind Ir in them |
| :--- | :--- | ---: | ---: | ---: |
| never reached | `Float/Float32 C-ABI delegated to stock backend` | 12 | 2 | 3.4 % |
| fell back | `calls_fallback_or_entry` | 50 | 40 | 0.4 % |
| never reached | `unsafe declaration excluded by policy` | 49 | 17 | 0.1 % |
| never reached | `nullary_or_closed_const` | 58 | 22 | 0.0 % |

What the functions that fell back call and nothing provides. One can lack several, so these shares do not add up:

| Callee | Functions | Programs | Callgrind Ir in them |
| :--- | ---: | ---: | ---: |
| `lean_native_rt_float_array_size` | 2 | 1 | 0.0 % |
| `lean_native_rt_mk_empty_float_array` | 7 | 1 | 0.0 % |
| `lean_native_rt_byte_array_data` | 2 | 1 | no profile |

By the library function they are copies of (0.1 % of Callgrind Ir or more; programs: all, then the four groups as above):

| Copy of | When | Reason | Functions | Programs | Callgrind Ir in them |
| :--- | :--- | :--- | ---: | :--- | ---: |
| `Std_Legacy_Range_forIn_x27_loop` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 11 | 1 (1 / 0 / 0 / 0) | 3.4 % |
| `own code` | fell back | `calls_fallback_or_entry` | 47 | 40 (16 / 8 / 13 / 3) | 0.4 % |
| `Array_foldlMUnsafe_fold` | never reached | `unsafe declaration excluded by policy` | 2 | 1 (1 / 0 / 0 / 0) | 0.1 % |

Each such function with 1 % or more of its program's Callgrind Ir (open programs only):

| Program | Function | When | Reason | Callgrind Ir |
| :--- | :--- | :--- | :--- | ---: |
| `kmeans` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00kmeans_spec__1___redArg` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 71.3 % |
| `kmeans` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00kmeans_spec__2___redArg` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 24.0 % |
| `graph_bfs` | `_lean_main` | fell back | `calls_fallback_or_entry` | 6.5 % |
| `kmeans` | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00points_spec__0___redArg` | never reached | `Float/Float32 C-ABI delegated to stock backend` | 3.4 % |
| `prefix_sums` | `_lean_main` | fell back | `calls_fallback_or_entry` | 2.1 % |
| `json_parse` | `l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00total_spec__1` | never reached | `unsafe declaration excluded by policy` | 1.3 % |

### What clang's vectorizers did with this code

`build-exe --clang-remarks` (hybrid, `--no-kernel`), Lean functions only, those compiled by stock Lean included; the runtime is left out. `loop-vectorize`: a site is a loop. `slp-vectorizer`: a site is a group of scalar operations. `thin` is the default of a hybrid build; there the linker inlines first, so the loops are not the same ones as with `off`.

**These are counts of code sites, not speed.** The reasons are clang's names. A loop with several reasons has the call as its reason if one is there, else the first that clang gives. **So a call as the reason does not mean that the loop would be vectorized without it**: the second table counts every obstacle that clang names at a refused loop. The programs of native-benchmarks share a harness, and its functions count in each.

clang writes remarks and not loops. Where the remarks of a function do not say which loop they belong to, the group is under `Cannot tell` and in no other column. A loop about which clang writes nothing is not counted at all.

| Suite | LTO | Pass | Sites | Vectorized | Cannot tell | Functions with a refusal | Of these with a call | Refused sites with one obstacle only | Callgrind Ir in functions with a refusal |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ordinary (24) | off | `loop-vectorize` | 190 | 0 | 0 | 168 | 144 (86 %) | 21 of 190 | 77.3 % |
| ordinary (24) | off | `slp-vectorizer` | 793 | 2 | 0 | 265 | does not apply | 791 of 791 | 78.7 % |
| ordinary (24) | thin | `loop-vectorize` | 92 | 0 | 0 | 62 | 59 (95 %) | 5 of 92 | not measured |
| ordinary (24) | thin | `slp-vectorizer` | 542 | 7 | 0 | 90 | does not apply | 535 of 535 | not measured |
| native-benchmarks (13) | off | `loop-vectorize` | 252 | 12 | 0 | 221 | 94 (43 %) | 128 of 240 | 60.2 % |
| native-benchmarks (13) | off | `slp-vectorizer` | 958 | 2 | 0 | 385 | does not apply | 956 of 956 | 68.2 % |
| native-benchmarks (13) | thin | `loop-vectorize` | 68 | 3 | 0 | 37 | 35 (95 %) | 8 of 65 | not measured |
| native-benchmarks (13) | thin | `slp-vectorizer` | 315 | 1 | 0 | 61 | does not apply | 314 of 314 | not measured |

| Suite | LTO | Pass | Refused sites | Obstacles named, with the number of sites |
| :--- | :--- | :--- | ---: | :--- |
| ordinary | off | `loop-vectorize` | 190 | `NonReductionValueUsedOutsideLoop` 187, `CantVectorizeLibcall` 160, `CantComputeNumberOfIterations` 145, `NoInductionVariable` 145, `NoCFGForSelect` 136, `UnknownLatchExitCountEarlyExitLoop` 130, `CantVectorizeInstruction` 21, `UnsupportedUncountableLoop` 11, `EarlyExitTooManySuccessors` 5, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `WritesInEarlyExitLoop` 1 |
| ordinary | off | `slp-vectorizer` | 791 | `NotPossible` 421, `NotBeneficial` 369, `HorSLPNotBeneficial` 1 |
| ordinary | thin | `loop-vectorize` | 92 | `NonReductionValueUsedOutsideLoop` 91, `CantVectorizeLibcall` 84, `CantComputeNumberOfIterations` 80, `NoInductionVariable` 80, `NoCFGForSelect` 78, `UnknownLatchExitCountEarlyExitLoop` 69, `UnsupportedUncountableLoop` 7, `CantVectorizeInstruction` 6, `EarlyExitTooManySuccessors` 5, `InterleavingNotBeneficial` 1, `VectorizationNotBeneficial` 1 |
| ordinary | thin | `slp-vectorizer` | 535 | `NotBeneficial` 272, `NotPossible` 262, `HorSLPNotBeneficial` 1 |
| native-benchmarks | off | `loop-vectorize` | 240 | `NonReductionValueUsedOutsideLoop` 236, `CantVectorizeLibcall` 105, `NoCFGForSelect` 95, `UnknownLatchExitCountEarlyExitLoop` 76, `CantComputeNumberOfIterations` 73, `NoInductionVariable` 70, `CantVectorizeInstruction` 35, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 1, `LoopContainsUnsupportedSwitch` 1, `UnsupportedUncountableLoop` 1 |
| native-benchmarks | off | `slp-vectorizer` | 956 | `NotPossible` 728, `NotBeneficial` 216, `HorSLPNotBeneficial` 12 |
| native-benchmarks | thin | `loop-vectorize` | 65 | `NonReductionValueUsedOutsideLoop` 62, `CantVectorizeLibcall` 51, `NoCFGForSelect` 44, `CantComputeNumberOfIterations` 40, `NoInductionVariable` 39, `UnknownLatchExitCountEarlyExitLoop` 39, `CantVectorizeInstruction` 13, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `LoopContainsUnsupportedSwitch` 2, `UnsupportedUncountableLoop` 2, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 1 |
| native-benchmarks | thin | `slp-vectorizer` | 314 | `NotPossible` 193, `NotBeneficial` 117, `HorSLPNotBeneficial` 4 |

By the one reason of each site:

| Suite | LTO | Pass | Reason | Sites | Functions | Programs | Callgrind Ir in such functions |
| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| ordinary | off | `loop-vectorize` | `CantVectorizeLibcall` | 160 | 144 | 24 | 72.0 % |
| ordinary | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 27 | 22 | 6 | 6.0 % |
| ordinary | off | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 1 | not measured |
| ordinary | off | `slp-vectorizer` | `NotPossible` | 421 | 176 | 24 | 70.4 % |
| ordinary | off | `slp-vectorizer` | `NotBeneficial` | 369 | 197 | 24 | 74.8 % |
| ordinary | off | `slp-vectorizer` | `HorSLPNotBeneficial` | 1 | 1 | 1 | 3.3 % |
| ordinary | thin | `loop-vectorize` | `CantVectorizeLibcall` | 84 | 59 | 23 | not measured |
| ordinary | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 7 | 6 | 6 | not measured |
| ordinary | thin | `loop-vectorize` | `VectorizationNotBeneficial` | 1 | 1 | 1 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotBeneficial` | 272 | 85 | 24 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotPossible` | 262 | 54 | 24 | not measured |
| ordinary | thin | `slp-vectorizer` | `HorSLPNotBeneficial` | 1 | 1 | 1 | not measured |
| native-benchmarks | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 132 | 131 | 13 | 15.4 % |
| native-benchmarks | off | `loop-vectorize` | `CantVectorizeLibcall` | 105 | 94 | 13 | 59.3 % |
| native-benchmarks | off | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 3 | 8.3 % |
| native-benchmarks | off | `slp-vectorizer` | `NotPossible` | 728 | 328 | 13 | 68.2 % |
| native-benchmarks | off | `slp-vectorizer` | `NotBeneficial` | 216 | 92 | 13 | 30.9 % |
| native-benchmarks | off | `slp-vectorizer` | `HorSLPNotBeneficial` | 12 | 3 | 1 | 1.1 % |
| native-benchmarks | thin | `loop-vectorize` | `CantVectorizeLibcall` | 51 | 35 | 13 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 10 | 10 | 9 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 3 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `LoopContainsUnsupportedSwitch` | 1 | 1 | 1 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotPossible` | 193 | 48 | 13 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotBeneficial` | 117 | 35 | 13 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `HorSLPNotBeneficial` | 4 | 1 | 1 | not measured |
