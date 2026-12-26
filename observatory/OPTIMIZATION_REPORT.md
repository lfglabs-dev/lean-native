# Optimization Coverage Observatory & Consolidation Ledger

Schema: `lean-native.optimization_observatory.v1` · Anti-specialization firewall: `PASS` (`0` violations)

## 1. Six-Tier Optimization Knowledge Counts (Non-Conflated)

| Tier | Count |
| :--- | ---: |
| 1. Extracted examples | 14 |
| 2. Distinct rules | 67 |
| 3. Generalized theorem families | 13 |
| 4. Verified mathematical statements (`AxiomAudit`) | 2504 |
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
| Trusted files / total trusted LOC | 4 files / 3634 LOC |

## 3. Partitioned Corpus & 4-Stage Survival Funnel

- **Open discovery workloads**: `4`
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

`emit-llvm --opt-facts` over 44 programs: 24 ordinary programs (8 held out, only in the sums), 13 of native-benchmarks (with its harness), 7 real modules. Compiler `fd2cd55eaf68`, ordinary suite `a0b4e2ccf1e5`, native-benchmarks `4ef5a692cbf1`. Later compiler changes show only after a new `--collect-decisions`.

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

Declarations that never reached a pass (stock Lean compiles them):

| Reason | Ordinary open | Ordinary held out | native-benchmarks | Real modules |
| :--- | ---: | ---: | ---: | ---: |
| `Float/Float32 C-ABI delegated to stock backend` | 11 | 0 | 0 | 1 |
| `nullary_or_closed_const` | 4 | 3 | 39 | 12 |
| `unsafe declaration excluded by policy` | 34 | 34 | 34 | 20 |
| `unsupported LCNF del` | 3 | 6 | 27 | 8 |
