# Optimization Coverage Observatory & Consolidation Ledger

Schema: `lean-native.optimization_observatory.v1` · Anti-specialization firewall: `PASS` (`0` violations)

## 1. Six-Tier Optimization Knowledge Counts (Non-Conflated)

| Tier | Count |
| :--- | ---: |
| 1. Extracted examples | 14 |
| 2. Distinct rules | 55 |
| 3. Generalized theorem families | 18 |
| 4. Verified mathematical statements (`AxiomAudit`) | 3503 |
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

`emit-llvm --opt-facts` over 44 programs: 24 ordinary programs (8 held out, only in the sums), 13 of native-benchmarks (with its harness), 7 real modules. Compiler built from `63f43a7045c8` (tree `6ae012c4a4ca`, SHA-256 of the binary `ef36701768f4`), ordinary suite `63f43a7045c8`, native-benchmarks `9fc314315ed9`. Later compiler changes show only after a new `--collect-decisions`.

**These are counts of code sites, not speed.** A reason is the answer of the pass's own decision, not an interpretation; `stopped-at-…` names the instruction where its walk ended. A pass that runs twice has two stages and counts a site in both.

Callgrind Ir column: mean share of dynamic instructions (Valgrind Callgrind `Ir`, not wall-clock CPU sampling) in declarations that hold at least one such site, absorbed runtime calls included, over 29 profiled open programs. It measures deterministic instruction-fetch weight, is no wall-clock latency or gain estimate, and does not add up. No profile exists for 15 programs (the 8 sealed holdouts and the real modules, which have no `main`).

| Stage | Pass | Runs | Considered | Applied | Not applied | Programs with a rewrite | Callgrind Ir in rewritten declarations |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| 0 | `inline-cases` | `InlineGuard.runModule` | 33417 | 3296 | 30121 | 44 of 44 | 31.7 % |
| 1 | `copy-forward` | `CopyForward.runModule` | 8005 | 8005 | 0 | 44 of 44 | 31.7 % |
| 2 | `fold-scalar-init` | `FoldScalarInit.runModule` | 4556 | 0 | 4556 | 0 of 44 | 0.0 % |
| 3 | `scalar-join-args` | `ScalarJoinArgs.factorModule` | 9355 | 40 | 9315 | 7 of 44 | 5.1 % |
| 4 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 22528 | 151 | 22377 | 15 of 44 | 5.3 % |
| 5 | `unbox-scalar-array` | `UnboxScalarArray.runModule` | 1315 | 250 | 1065 | 1 of 44 | 0.6 % |
| 6 | `bitpack-array` | `BitpackArray.runModule` | 31 | 0 | 31 | 0 of 44 | 0.0 % |
| 7 | `copy-forward` | `CopyForward.runModule` | 57 | 57 | 0 | 13 of 44 | 5.3 % |
| 8 | `unbox-scalar-tuple` | `UnboxScalarTuple.runModule` | 22593 | 516 | 22077 | 8 of 44 | 5.7 % |
| 9 | `perceus-reuse` | `PerceusReuse.runModule` | 23139 | 146 | 22993 | 37 of 44 | 4.9 % |
| 10 | `kway-loop-reassoc` | `KWayLoopReassoc.runModule` | 51 | 0 | 51 | 0 of 44 | 0.0 % |
| 11 | `simd-loop-specialize` | `SimdLoopSpecialize.runModule` | 0 | 0 | 0 | 0 of 44 | 0.0 % |
| 12 | `select-convert` | `SelectConvert.runModule` | 7314 | 99 | 7215 | 6 of 44 | 0.2 % |
| 13 | `word-peephole` | `WordPeephole.runModule` | 4588 | 121 | 4467 | 7 of 44 | 0.9 % |
| 14 | `range-spec` | `RangeSpec.runModule Analysis.RangePlan.plan` | 2572 | 165 | 2407 | 30 of 44 | 21.8 % |
| 15 | `signed-div-branch` | `SignedDivBranch.runModule` | 0 | 0 | 0 | 0 of 44 | 0.0 % |

Programs: all (ordinary open / ordinary held out / native-benchmarks / real modules).

| Stage | Pass | Reason | Sites | Share of the stage's sites | Programs | Callgrind Ir in such declarations |
| ---: | :--- | :--- | ---: | ---: | :--- | ---: |
| 0 | `inline-cases` | `no-such-candidate` | 21152 | 63.3 % | 43 (16 / 8 / 13 / 6) | 71.8 % |
| 0 | `inline-cases` | `scrutinee-unknown` | 7314 | 21.9 % | 44 (16 / 8 / 13 / 7) | 71.0 % |
| 0 | `inline-cases` | `depth-limit` | 1655 | 5.0 % | 43 (16 / 8 / 13 / 6) | 2.6 % |
| 2 | `fold-scalar-init` | `no-write-next` | 3937 | 86.4 % | 44 (16 / 8 / 13 / 7) | 43.7 % |
| 2 | `fold-scalar-init` | `stopped-at-call` | 317 | 7.0 % | 9 (4 / 2 / 0 / 3) | 2.6 % |
| 2 | `fold-scalar-init` | `stopped-at-alloc` | 107 | 2.3 % | 4 (0 / 0 / 0 / 4) | no profile |
| 2 | `fold-scalar-init` | `stopped-at-jump` | 71 | 1.6 % | 6 (3 / 1 / 0 / 2) | 4.4 % |
| 2 | `fold-scalar-init` | `no-scalar-field` | 54 | 1.2 % | 21 (13 / 6 / 0 / 2) | 0.9 % |
| 2 | `fold-scalar-init` | `stopped-at-join` | 43 | 0.9 % | 4 (1 / 0 / 0 / 3) | 0.0 % |
| 2 | `fold-scalar-init` | `stopped-at-return` | 25 | 0.5 % | 5 (1 / 0 / 1 / 3) | 1.7 % |
| 2 | `fold-scalar-init` | `stopped-at-rc-dec` | 2 | 0.0 % | 2 (0 / 0 / 0 / 2) | no profile |
| 3 | `scalar-join-args` | `no-write-next` | 3937 | 42.1 % | 44 (16 / 8 / 13 / 7) | 43.7 % |
| 3 | `scalar-join-args` | `no-new-object` | 2285 | 24.4 % | 44 (16 / 8 / 13 / 7) | 43.3 % |
| 3 | `scalar-join-args` | `declaration-too-large` | 1088 | 11.6 % | 1 (0 / 0 / 0 / 1) | no profile |
| 3 | `scalar-join-args` | `stopped-at-call` | 642 | 6.9 % | 41 (14 / 8 / 13 / 6) | 25.3 % |
| 3 | `scalar-join-args` | `stopped-at-jump` | 410 | 4.4 % | 36 (11 / 7 / 13 / 5) | 11.0 % |
| 3 | `scalar-join-args` | `stopped-at-return` | 332 | 3.5 % | 36 (11 / 6 / 13 / 6) | 13.6 % |
| 3 | `scalar-join-args` | `stopped-at-join` | 251 | 2.7 % | 29 (7 / 4 / 13 / 5) | 9.4 % |
| 3 | `scalar-join-args` | `stopped-at-alloc` | 238 | 2.5 % | 12 (4 / 3 / 0 / 5) | 2.9 % |
| 3 | `scalar-join-args` | `stopped-at-cases` | 76 | 0.8 % | 8 (3 / 2 / 0 / 3) | 8.1 % |
| 3 | `scalar-join-args` | `no-scalar-field` | 54 | 0.6 % | 21 (13 / 6 / 0 / 2) | 0.9 % |
| 3 | `scalar-join-args` | `stopped-at-rc-dec` | 2 | 0.0 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `value-unknown` | 9151 | 40.6 % | 44 (16 / 8 / 13 / 7) | 64.6 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 4398 | 19.5 % | 43 (16 / 8 / 13 / 6) | 36.0 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-call` | 2562 | 11.4 % | 43 (16 / 8 / 13 / 6) | 25.1 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-alloc` | 2348 | 10.4 % | 39 (13 / 8 / 13 / 5) | 19.9 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-jump` | 1742 | 7.7 % | 42 (15 / 8 / 13 / 6) | 31.0 % |
| 4 | `unbox-scalar-tuple` | `still-used` | 691 | 3.1 % | 26 (4 / 4 / 12 / 6) | 10.2 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-join` | 678 | 3.0 % | 37 (12 / 6 / 13 / 6) | 12.5 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-return` | 585 | 2.6 % | 44 (16 / 8 / 13 / 7) | 13.8 % |
| 4 | `unbox-scalar-tuple` | `count-not-one` | 134 | 0.6 % | 20 (2 / 1 / 13 / 4) | 0.5 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-cases` | 53 | 0.2 % | 16 (0 / 1 / 13 / 2) | 0.1 % |
| 4 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 16 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 4 | `unbox-scalar-tuple` | `stopped-at-operation` | 11 | 0.0 % | 6 (1 / 0 / 5 / 0) | 2.2 % |
| 4 | `unbox-scalar-tuple` | `search-limit` | 8 | 0.0 % | 1 (0 / 0 / 0 / 1) | no profile |
| 5 | `unbox-scalar-array` | `slot-unknown` | 507 | 38.6 % | 26 (7 / 5 / 13 / 1) | 16.8 % |
| 5 | `unbox-scalar-array` | `unexpected-signature` | 457 | 34.8 % | 28 (8 / 5 / 13 / 2) | 16.2 % |
| 5 | `unbox-scalar-array` | `array-live` | 101 | 7.7 % | 3 (1 / 0 / 1 / 1) | 0.7 % |
| 6 | `bitpack-array` | `non-constant-init` | 30 | 96.8 % | 8 (5 / 3 / 0 / 0) | 0.8 % |
| 6 | `bitpack-array` | `region-unsupported` | 1 | 3.2 % | 1 (1 / 0 / 0 / 0) | 0.0 % |
| 8 | `unbox-scalar-tuple` | `value-unknown` | 8932 | 39.5 % | 44 (16 / 8 / 13 / 7) | 64.6 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-rc-dec` | 4354 | 19.3 % | 43 (16 / 8 / 13 / 6) | 36.0 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-call` | 2562 | 11.3 % | 43 (16 / 8 / 13 / 6) | 25.1 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-alloc` | 2348 | 10.4 % | 39 (13 / 8 / 13 / 5) | 19.9 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-jump` | 1745 | 7.7 % | 42 (15 / 8 / 13 / 6) | 31.0 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-join` | 678 | 3.0 % | 37 (12 / 6 / 13 / 6) | 12.5 % |
| 8 | `unbox-scalar-tuple` | `still-used` | 657 | 2.9 % | 26 (4 / 4 / 12 / 6) | 10.2 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-return` | 585 | 2.6 % | 44 (16 / 8 / 13 / 7) | 13.8 % |
| 8 | `unbox-scalar-tuple` | `count-not-one` | 134 | 0.6 % | 20 (2 / 1 / 13 / 4) | 0.5 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-cases` | 53 | 0.2 % | 16 (0 / 1 / 13 / 2) | 0.1 % |
| 8 | `unbox-scalar-tuple` | `stopped-at-rc-inc` | 16 | 0.1 % | 2 (0 / 0 / 0 / 2) | no profile |
| 8 | `unbox-scalar-tuple` | `search-limit` | 8 | 0.0 % | 1 (0 / 0 / 0 / 1) | no profile |
| 8 | `unbox-scalar-tuple` | `stopped-at-operation` | 5 | 0.0 % | 5 (0 / 0 / 5 / 0) | 0.0 % |
| 9 | `perceus-reuse` | `not-known-as-boxed-number` | 10709 | 46.3 % | 44 (16 / 8 / 13 / 7) | 66.8 % |
| 9 | `perceus-reuse` | `stopped-at-rc-dec` | 3267 | 14.1 % | 44 (16 / 8 / 13 / 7) | 39.9 % |
| 9 | `perceus-reuse` | `stopped-at-call` | 2499 | 10.8 % | 43 (16 / 8 / 13 / 6) | 28.6 % |
| 9 | `perceus-reuse` | `stopped-at-rc-inc` | 2174 | 9.4 % | 43 (16 / 8 / 13 / 6) | 35.8 % |
| 9 | `perceus-reuse` | `stopped-at-jump` | 1920 | 8.3 % | 42 (15 / 8 / 13 / 6) | 33.9 % |
| 9 | `perceus-reuse` | `stopped-at-alloc` | 1095 | 4.7 % | 37 (12 / 7 / 13 / 5) | 6.1 % |
| 9 | `perceus-reuse` | `stopped-at-join` | 762 | 3.3 % | 38 (10 / 8 / 13 / 7) | 9.3 % |
| 9 | `perceus-reuse` | `stopped-at-return` | 304 | 1.3 % | 36 (13 / 7 / 10 / 6) | 9.6 % |
| 9 | `perceus-reuse` | `stopped-at-cases` | 263 | 1.1 % | 22 (3 / 3 / 13 / 3) | 2.6 % |
| 10 | `kway-loop-reassoc` | `other-shape` | 51 | 100.0 % | 16 (4 / 4 / 2 / 6) | 6.4 % |
| 12 | `select-convert` | `unchanged` | 7215 | 98.6 % | 44 (16 / 8 / 13 / 7) | 71.0 % |
| 13 | `word-peephole` | `unchanged` | 4467 | 97.4 % | 40 (12 / 8 / 13 / 7) | 48.5 % |
| 14 | `range-spec` | `no-nat-operation` | 1771 | 68.9 % | 44 (16 / 8 / 13 / 7) | 9.7 % |
| 14 | `range-spec` | `no-self-tail-call` | 427 | 16.6 % | 32 (8 / 5 / 13 / 6) | 2.5 % |
| 14 | `range-spec` | `too-many-calls` | 91 | 3.5 % | 43 (16 / 8 / 13 / 6) | 16.9 % |
| 14 | `range-spec` | `too-large` | 50 | 1.9 % | 10 (2 / 1 / 1 / 6) | 4.8 % |
| 14 | `range-spec` | `no-plan-pays` | 40 | 1.6 % | 18 (7 / 7 / 0 / 4) | 14.5 % |
| 14 | `range-spec` | `round-allocates-or-applies` | 28 | 1.1 % | 14 (0 / 0 / 13 / 1) | 5.5 % |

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

No rewrite of any pass is in their machine code. Each function has one reason. They hold 3.9 % of the dynamic instructions (`Callgrind Ir`, mean over the 29 profiled open programs) and more than half in 1 of them. These shares add up. They bound dynamic instruction share, not wall-clock time or what a rewrite would gain.

`never reached`: refused before the first pass. `fell back`: the passes ran, then the result was dropped.

| When | Reason | Functions | Programs | Callgrind Ir in them |
| :--- | :--- | ---: | ---: | ---: |
| never reached | `Float/Float32 C-ABI delegated to stock backend` | 12 | 2 | 3.4 % |
| fell back | `calls_fallback_or_entry` | 50 | 40 | 0.4 % |
| never reached | `unsafe declaration excluded by policy` | 52 | 17 | 0.1 % |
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
| ordinary (24) | off | `loop-vectorize` | 182 | 0 | 0 | 166 | 142 (86 %) | 16 of 182 | 80.6 % |
| ordinary (24) | off | `slp-vectorizer` | 733 | 2 | 0 | 262 | does not apply | 731 of 731 | 71.9 % |
| ordinary (24) | thin | `loop-vectorize` | 92 | 0 | 0 | 64 | 61 (95 %) | 4 of 92 | not measured |
| ordinary (24) | thin | `slp-vectorizer` | 522 | 7 | 0 | 90 | does not apply | 515 of 515 | not measured |
| native-benchmarks (13) | off | `loop-vectorize` | 251 | 12 | 0 | 221 | 94 (43 %) | 127 of 239 | 60.3 % |
| native-benchmarks (13) | off | `slp-vectorizer` | 924 | 1 | 0 | 383 | does not apply | 923 of 923 | 68.3 % |
| native-benchmarks (13) | thin | `loop-vectorize` | 68 | 3 | 0 | 37 | 35 (95 %) | 8 of 65 | not measured |
| native-benchmarks (13) | thin | `slp-vectorizer` | 304 | 1 | 0 | 61 | does not apply | 303 of 303 | not measured |

| Suite | LTO | Pass | Refused sites | Obstacles named, with the number of sites |
| :--- | :--- | :--- | ---: | :--- |
| ordinary | off | `loop-vectorize` | 182 | `NonReductionValueUsedOutsideLoop` 179, `CantVectorizeLibcall` 157, `CantComputeNumberOfIterations` 142, `NoInductionVariable` 142, `NoCFGForSelect` 133, `UnknownLatchExitCountEarlyExitLoop` 127, `CantVectorizeInstruction` 21, `UnsupportedUncountableLoop` 11, `EarlyExitTooManySuccessors` 5, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `WritesInEarlyExitLoop` 1 |
| ordinary | off | `slp-vectorizer` | 731 | `NotPossible` 379, `NotBeneficial` 352 |
| ordinary | thin | `loop-vectorize` | 92 | `NonReductionValueUsedOutsideLoop` 91, `CantVectorizeLibcall` 85, `CantComputeNumberOfIterations` 81, `NoInductionVariable` 81, `NoCFGForSelect` 79, `UnknownLatchExitCountEarlyExitLoop` 70, `UnsupportedUncountableLoop` 7, `CantVectorizeInstruction` 6, `EarlyExitTooManySuccessors` 5, `InterleavingNotBeneficial` 1, `VectorizationNotBeneficial` 1 |
| ordinary | thin | `slp-vectorizer` | 515 | `NotBeneficial` 265, `NotPossible` 250 |
| native-benchmarks | off | `loop-vectorize` | 239 | `NonReductionValueUsedOutsideLoop` 235, `CantVectorizeLibcall` 105, `NoCFGForSelect` 95, `UnknownLatchExitCountEarlyExitLoop` 76, `CantComputeNumberOfIterations` 73, `NoInductionVariable` 70, `CantVectorizeInstruction` 35, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 1, `LoopContainsUnsupportedSwitch` 1, `UnsupportedUncountableLoop` 1 |
| native-benchmarks | off | `slp-vectorizer` | 923 | `NotPossible` 725, `NotBeneficial` 198 |
| native-benchmarks | thin | `loop-vectorize` | 65 | `NonReductionValueUsedOutsideLoop` 62, `CantVectorizeLibcall` 51, `NoCFGForSelect` 44, `CantComputeNumberOfIterations` 40, `NoInductionVariable` 39, `UnknownLatchExitCountEarlyExitLoop` 39, `CantVectorizeInstruction` 13, `InterleavingNotBeneficial` 3, `VectorizationNotBeneficial` 3, `LoopContainsUnsupportedSwitch` 2, `UnsupportedUncountableLoop` 2, `EarlyExitLoopWithStridedFaultOnlyFirstLoad` 1 |
| native-benchmarks | thin | `slp-vectorizer` | 303 | `NotPossible` 192, `NotBeneficial` 111 |

By the one reason of each site:

| Suite | LTO | Pass | Reason | Sites | Functions | Programs | Callgrind Ir in such functions |
| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| ordinary | off | `loop-vectorize` | `CantVectorizeLibcall` | 157 | 142 | 24 | 75.6 % |
| ordinary | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 22 | 22 | 6 | 5.8 % |
| ordinary | off | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 1 | not measured |
| ordinary | off | `slp-vectorizer` | `NotPossible` | 379 | 174 | 24 | 66.8 % |
| ordinary | off | `slp-vectorizer` | `NotBeneficial` | 352 | 192 | 24 | 62.7 % |
| ordinary | thin | `loop-vectorize` | `CantVectorizeLibcall` | 85 | 61 | 23 | not measured |
| ordinary | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 6 | 6 | 6 | not measured |
| ordinary | thin | `loop-vectorize` | `VectorizationNotBeneficial` | 1 | 1 | 1 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotBeneficial` | 265 | 83 | 24 | not measured |
| ordinary | thin | `slp-vectorizer` | `NotPossible` | 250 | 55 | 24 | not measured |
| native-benchmarks | off | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 131 | 131 | 13 | 15.4 % |
| native-benchmarks | off | `loop-vectorize` | `CantVectorizeLibcall` | 105 | 94 | 13 | 59.3 % |
| native-benchmarks | off | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 3 | 8.3 % |
| native-benchmarks | off | `slp-vectorizer` | `NotPossible` | 725 | 326 | 13 | 68.2 % |
| native-benchmarks | off | `slp-vectorizer` | `NotBeneficial` | 198 | 89 | 13 | 29.8 % |
| native-benchmarks | thin | `loop-vectorize` | `CantVectorizeLibcall` | 51 | 35 | 13 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `NonReductionValueUsedOutsideLoop` | 10 | 10 | 9 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `VectorizationNotBeneficial` | 3 | 3 | 3 | not measured |
| native-benchmarks | thin | `loop-vectorize` | `LoopContainsUnsupportedSwitch` | 1 | 1 | 1 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotPossible` | 192 | 48 | 13 | not measured |
| native-benchmarks | thin | `slp-vectorizer` | `NotBeneficial` | 111 | 35 | 13 | not measured |
