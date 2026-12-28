# lean-native cumulative performance report

**Author timings, one shared VM, commit 673e96b9, not today's main** (aeff7292 was not measured). They are not independent results.

## Method

- Machine: AMD EPYC (x86_64, family 26, model 2), 16 logical CPUs, hypervisor KVM, Linux 7.0.0-44-generic.
- CPU features (full list in results.json): fma, sse4_1, sse4_2, popcnt, avx, sse4a, bmi1, avx2, bmi2, avx512f, avx512dq, avx512ifma, avx512cd, avx512bw, avx512vl, avx_vnni, avx512_bf16, avx512vbmi, avx512_vbmi2, avx512_vnni, avx512_bitalg, avx512_vpopcntdq, avx512_vp2intersect.
- Commits: d918 `d918b0120405281d218a20fafde21a0037234847`, r8954 `8954f5bd48bd1502c85a725e532c5a48ba10a8e4`, main `673e96b9b2a77957dc2104fe984d542d8ee7f7d3`, feat `f37749a18ec66ce7fb275d8d2f110d61b309a5a2`, native-benchmarks `07b3a06f67ec73dab13b543903ee57e16b0aa499`.
- Compilers: Lean 4.37.1 (clang version 23.1.3 bundled); system Ubuntu clang version 18.1.3 (1ubuntu1); clang version 23.1.5 (official release).
- Flags: every lean-native build is `--backend=hybrid` plus the variant's options (LLVM only = `--no-kernel`); stock is `lean -c, leanc -O3 -DNDEBUG`; ordinary C is `-O3 -march=native -flto (+ -ffp-contract=off for kmeans); C18 system clang, C23 official LLVM 23.1.5`; native-benchmarks C is `LLVM 23.1.5 clang -O3 -march=native -pthread -lm`. `LEAN_NATIVE_TELEMETRY=off`.
- Function order: in a private copy of the toolchain `ld.lld` is a wrapper that does the normal link and then one more per seed (8 seeds) with `--shuffle-sections=.text*=SEED`; code is built with `-ffunction-sections`. C builds go through the same wrapper. Each round uses the next order.
- Timing: one pinned core (CPU 15), variants alternate within a round; 11 or 16 rounds per cell (11 where 16 would pass 20 minutes), after one warm-up round. 1-minute load when cells finished: 0.96 to 1.90.
- main has since moved to `aeff7292` (#502, #505, #506; no speed change expected). It was not measured: every figure for main here is 673e96b9.

## Answers

Every binary built and checked printed what stock Lean printed, at every checked size and in all 8 orders (37 programs).

All 13 programs of native-benchmarks build from unchanged source in every variant; none had to be left out.

**The expert C of native-benchmarks disagrees with stock Lean outside the suite's sizes** (this is that C, not lean-native; at every measured size it agrees, so it is still used as E). Smallest checked example of each:

- nb_walsh_hadamard `1025 2`: stock prints 2050 0 4471691008442904795, the expert C exits with status -6.
- nb_chacha20 `1 2`: stock prints 2 0 12638153115695167455, the expert C prints 2 0 14723292624896174623.
- nb_life `1 2`: stock prints 2 0 3380518537481086435, the expert C prints 2 0 2598386438619580165.

## The large ratios against the expert C: cause and check

**Cause: the expert C uses a different algorithm and data layout from the program Lean compiles.** Examples: `divisor_sum` factorizes n (trial division, then Pollard's rho) where the Lean program divides by every number up to n; `walsh_hadamard` uses butterflies (n log n) where it sums n terms for each of n outputs; `max_subarray` makes one SIMD pass where it tries every start; `life` packs one cell per bit where it stores a byte per cell. native-benchmarks publishes factors of the same size for lean-native LLVM only against its expert C. Its factors of about 1 to 3 are in the column `special kernels (prototype)`, a lean-native branch that is not among the revisions compared here.

The three other explanations were tested and do not hold: the expert C does more work when asked for more (table below); E and C1 get the same arguments; and the native-benchmarks times are not process times but the program's own clock readings around each call, summed over the calls after the first and divided by their number, which is that suite's method (8 calls at small sizes, 3 at large ones, the same rule for Lean and C, a volatile function pointer in C so that no call can be dropped).

The split per program into naive C, expert C and lean-native is under the native-benchmarks table of the geometric means.

### Check: twice the work, twice the time

E and C1 were run with 1, 2 and 4 times the timed work at the same input size (native-benchmarks: 1x, 2x, 4x the timed calls; ordinary: 1x, 2x, 4x the repetition argument, which also leaves any one-time setup in place). 7 alternating runs each (3 when a set of six takes over 20 s), function order 0.

A cell passes when, for both E and C1, the average factor per doubling is 1.8 to 2.2 (exponent 0.85 to 1.14; 1.00 is proportional), and E is at or above the lower bound. This rule was fixed after seeing the data.

**Lower bound per cell:** native-benchmarks, 100 ns for one timed call of E (an empty timed interval measures 20 ns here); ordinary, 3 ms for the process of E (an empty process takes 0.31 ms). The clock is still inside each timed call, so just above the bound E reads up to 20 % high and the ratio against E reads low.

**42 of 43 cells pass.** Left out of every geometric mean and count:

- `nb_divisor_sum/small`: E's time is multiplied by 1.77 and then 1.59 when the work is doubled twice.

Cells that pass on the average although one of the two doublings is outside the range: `utf8_decode` E 1.76 then 1.93; `nb_pipeline/large` C1 1.79 then 2.10; `nb_life/large` E 1.98 then 2.30; `nb_compaction/large` C1 1.75 then 1.99; `nb_crc32c/large` E 2.18 then 1.75.

`divisor_sum` small: E takes 80 ns per call over 7 timed calls and 49 ns over 100,000 calls (each call has another n). With so few calls the suite's method measures a processor that is still warming up and a clock reading of comparable size. With the lower figure the ratio would be larger, not smaller.

Times are those of one whole run's timed work at 1x (native-benchmarks: sum of the timed calls; ordinary: the process).

| cell | E at 1x, ms | E 2x/1x | E 4x/2x | E exponent | C1 2x/1x | C1 4x/2x | C1 exponent | passes |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| bignum_fib | 74.1077 | 2.02 | 1.98 | 1.00 | 1.95 | 2.07 | 1.01 | yes |
| bit_count | 47.2572 | 1.97 | 2.00 | 0.99 | 2.07 | 1.96 | 1.01 | yes |
| bst_insert | 223.7958 | 2.00 | 1.98 | 0.99 | 2.00 | 1.99 | 1.00 | yes |
| calculator | 25.9435 | 1.90 | 1.93 | 0.94 | 1.92 | 2.01 | 0.97 | yes |
| edit_distance | 78.2290 | 2.01 | 1.99 | 1.00 | 2.01 | 1.99 | 1.00 | yes |
| exceptions | 8.5924 | 1.90 | 1.99 | 0.96 | 2.00 | 2.04 | 1.01 | yes |
| graph_bfs | 48.2053 | 1.89 | 1.94 | 0.93 | 1.87 | 1.94 | 0.93 | yes |
| hashmap_churn | 79.5243 | 1.95 | 1.96 | 0.97 | 2.01 | 1.98 | 1.00 | yes |
| json_parse | 60.6890 | 1.92 | 2.00 | 0.97 | 1.96 | 2.01 | 0.99 | yes |
| kmeans | 119.5832 | 1.97 | 2.00 | 0.99 | 1.98 | 1.98 | 0.99 | yes |
| knapsack | 49.6523 | 1.97 | 2.01 | 0.99 | 2.02 | 1.96 | 0.99 | yes |
| merge_sort | 25.8344 | 1.93 | 1.97 | 0.96 | 1.97 | 1.99 | 0.98 | yes |
| order_report | 17.7578 | 1.90 | 1.96 | 0.95 | 1.99 | 1.99 | 0.99 | yes |
| poly_eval | 20.5250 | 1.95 | 1.99 | 0.98 | 2.01 | 1.99 | 1.00 | yes |
| prefix_sums | 43.6360 | 2.00 | 1.99 | 1.00 | 2.04 | 2.00 | 1.01 | yes |
| priority_queue | 19.6689 | 1.92 | 1.98 | 0.96 | 1.97 | 1.98 | 0.98 | yes |
| records | 17.3886 | 1.92 | 1.99 | 0.97 | 2.05 | 2.03 | 1.03 | yes |
| rle | 58.6375 | 2.00 | 1.99 | 1.00 | 1.90 | 2.02 | 0.97 | yes |
| state_monad | 27.5972 | 2.02 | 1.99 | 1.00 | 2.00 | 2.00 | 1.00 | yes |
| string_builder | 159.0420 | 2.00 | 1.98 | 1.00 | 2.00 | 1.97 | 0.99 | yes |
| text_format | 16.3970 | 1.96 | 1.99 | 0.98 | 1.98 | 2.00 | 0.99 | yes |
| union_find | 33.3487 | 1.95 | 1.97 | 0.97 | 1.93 | 2.01 | 0.98 | yes |
| utf8_decode | 12.5534 | 1.76 | 1.93 | 0.88 | 1.97 | 1.97 | 0.98 | yes |
| wordcount | 29.5579 | 1.91 | 1.99 | 0.96 | 2.00 | 1.98 | 0.99 | yes |
| nb_divisor_sum/small | 0.0006 | 1.77 | 1.59 | 0.74 | 2.00 | 2.00 | 1.00 | **no** |
| nb_walsh_hadamard/small | 0.0013 | 1.90 | 1.95 | 0.95 | 1.99 | 2.00 | 1.00 | yes |
| nb_max_subarray/small | 0.0014 | 1.96 | 1.98 | 0.98 | 2.00 | 2.00 | 1.00 | yes |
| nb_pipeline/small | 0.0347 | 1.99 | 2.00 | 1.00 | 1.98 | 2.00 | 0.99 | yes |
| nb_pipeline/large | 3.3187 | 2.00 | 2.00 | 1.00 | 1.79 | 2.10 | 0.95 | yes |
| nb_chacha20/small | 0.0153 | 1.95 | 2.04 | 1.00 | 1.98 | 1.99 | 0.99 | yes |
| nb_chacha20/large | 18.2950 | 2.01 | 1.99 | 1.00 | 2.00 | 2.00 | 1.00 | yes |
| nb_matmul/small | 0.0828 | 2.01 | 2.04 | 1.02 | 2.02 | 1.97 | 0.99 | yes |
| nb_life/small | 0.0010 | 1.95 | 1.98 | 0.97 | 2.00 | 2.00 | 1.00 | yes |
| nb_life/large | 2.1557 | 1.98 | 2.30 | 1.09 | 2.02 | 2.01 | 1.01 | yes |
| nb_histogram/small | 0.0273 | 1.94 | 1.99 | 0.97 | 2.01 | 2.00 | 1.00 | yes |
| nb_compaction/small | 0.0341 | 1.95 | 2.06 | 1.00 | 2.02 | 2.00 | 1.01 | yes |
| nb_compaction/large | 5.0791 | 1.89 | 1.93 | 0.93 | 1.75 | 1.99 | 0.90 | yes |
| nb_lower_bound/small | 0.0352 | 1.99 | 2.04 | 1.01 | 1.93 | 2.02 | 0.98 | yes |
| nb_crc32c/small | 0.0021 | 1.96 | 1.98 | 0.98 | 2.01 | 1.99 | 1.00 | yes |
| nb_crc32c/large | 2.9037 | 2.18 | 1.75 | 0.97 | 1.98 | 2.01 | 1.00 | yes |
| nb_nqueens/small | 0.0032 | 1.85 | 1.90 | 0.91 | 1.95 | 1.83 | 0.92 | yes |
| nb_expr_trees/small | 0.0084 | 1.99 | 1.99 | 0.99 | 2.13 | 1.94 | 1.03 | yes |
| nb_expr_trees/large | 7.6352 | 1.81 | 2.07 | 0.95 | 2.06 | 1.99 | 1.02 | yes |

## Variants

| name | meaning |
|---|---|
| E | fastest expert C of the cell (by median) |
| stock | stock Lean 4.37.1, `leanc -O3` (the A reference) |
| d918, r8954 | B: d918b012 and 8954f5bd, LLVM, their default link (LTO off); `-thin` = `--lto=thin` |
| C1 | main 673e96b9, `--no-kernel`, ThinLTO (default) |
| C2 | main, hybrid with proved kernels (default build) |
| D1, D2 | feat/eligibility f37749a1, same two configurations |
| -ltooff, -cpunative | `--lto=off`, `--cpu=native` |
| AA | the C1 binary run a second time |

All ratios are time over time: **above 1 is slower**. Ordinary programs: wall time of the process. native-benchmarks: the time the program itself measures around the computation, as that suite does. User CPU and wall ratios of every cell are in results.json. Intervals are 95 % order-statistic intervals of the median of per-round ratios.

Link difference between revisions: d918b012 and 8954f5bd executables load Lean's runtime from the shared `libleanshared.so`; stock Lean and main link it statically. This is part of what B against C measures, it makes B's executables far smaller, and the function order of B does not move the runtime's functions.

## Noise (A/A)

Same binary twice, per cell: median |ratio-1| 0.53%, largest 2.01%; 0 of 43 cells above 3 %.
Steal time on the pinned core during timed runs: 0.46 s of 7009 s. No timed round was dropped; round 0 of each cell is a warm-up and is not used.

## Geometric means

Per round the geometric mean over the cells, then median and interval over rounds. Only cells that pass the check (twice the work, twice the time, and long enough) are averaged; **the pass rule was fixed after seeing the data**.

### ordinary programs (24 of 24 cells)

The expert C uses other algorithms and data layouts than the Lean programs (in native-benchmarks as the split under its table shows; among the ordinary programs at least in `bit_count`, `knapsack` and `state_monad`), so a ratio against it measures more than the compiler.

| variant | time / E | time / stock | cells with whole interval >= 99 % of E | cells |
|---|---|---|---:|---:|
| stock | 10.661 [9.556, 10.908] | 1.000 [1.000, 1.000] | 0 | 24 |
| d918 | 12.505 [12.346, 12.590] | 1.168 [1.146, 1.309] | 0 | 24 |
| d918-thin | 12.296 [12.143, 12.472] | 1.146 [1.122, 1.292] | 0 | 24 |
| r8954 | 10.329 [10.267, 10.411] | 0.964 [0.954, 1.084] | 0 | 24 |
| r8954-thin | 10.243 [10.160, 10.419] | 0.967 [0.938, 1.083] | 0 | 24 |
| C1 | 9.046 [8.957, 10.260] | 0.937 [0.833, 0.961] | 0 | 24 |
| C1-ltooff | 10.252 [9.198, 10.447] | 0.960 [0.953, 0.969] | 0 | 24 |
| C1-cpunative | 10.147 [9.098, 10.374] | 0.951 [0.946, 0.966] | 0 | 24 |
| C2 | 9.046 [8.957, 10.260] | 0.937 [0.833, 0.961] | 0 | 24 |
| C2-ltooff | 10.252 [9.198, 10.447] | 0.960 [0.953, 0.969] | 0 | 24 |
| C2-cpunative | 10.147 [9.098, 10.374] | 0.951 [0.946, 0.966] | 0 | 24 |
| D1 | 9.046 [8.957, 10.260] | 0.937 [0.833, 0.961] | 0 | 24 |
| D1-ltooff | 10.252 [9.198, 10.447] | 0.960 [0.953, 0.969] | 0 | 24 |
| D1-cpunative | 10.147 [9.098, 10.374] | 0.951 [0.946, 0.966] | 0 | 24 |
| D2 | 9.046 [8.957, 10.260] | 0.937 [0.833, 0.961] | 0 | 24 |
| D2-ltooff | 10.252 [9.198, 10.447] | 0.960 [0.953, 0.969] | 0 | 24 |
| D2-cpunative | 10.147 [9.098, 10.374] | 0.951 [0.946, 0.966] | 0 | 24 |
| AA | 9.104 [8.983, 10.231] | 0.944 [0.834, 0.957] | 0 | 24 |

General gains and kernel gains (new time / old time):

| comparison | geometric mean | cells faster | cells slower | not proven | same |
|---|---|---:|---:|---:|---:|
| C (LLVM only) against d918b012 as it defaults (LTO off) | 0.727 [0.717, 0.820] | 19 | 0 | 4 | 1 |
| C (LLVM only) against d918b012 with --lto=thin | 0.740 [0.727, 0.838] | 20 | 0 | 3 | 1 |
| C (LLVM only) against 8954f5bd as it defaults (LTO off) | 0.876 [0.863, 0.998] | 8 | 0 | 12 | 4 |
| C (LLVM only) against 8954f5bd with --lto=thin | 0.884 [0.869, 1.002] | 7 | 0 | 13 | 4 |
| C (LLVM only, LTO off) against d918b012 (LTO off) | 0.821 [0.729, 0.837] | 16 | 0 | 6 | 2 |
| C (LLVM only, LTO off) against 8954f5bd (LTO off) | 1.000 [0.885, 1.005] | 7 | 0 | 6 | 11 |
| Kernel gain: C hybrid against C LLVM only | 1.000 [1.000, 1.000] | 0 | 0 | 0 | 24 |
| Kernel gain with --lto=off | 1.000 [1.000, 1.000] | 0 | 0 | 0 | 24 |
| --lto=off against ThinLTO (C, LLVM only) | 1.019 [1.000, 1.155] | 0 | 7 | 6 | 11 |
| --cpu=native against the default CPU level (C, LLVM only) | 1.015 [0.991, 1.152] | 0 | 1 | 7 | 16 |
| D against C (LLVM only) | 1.000 [1.000, 1.000] | 0 | 0 | 0 | 24 |
| D against C (hybrid) | 1.000 [1.000, 1.000] | 0 | 0 | 0 | 24 |

open (16): time / E: stock 12.581 [11.605, 12.839], C1 10.729 [10.573, 11.795], C2 10.729 [10.573, 11.795] (the expert C uses other algorithms, see above)

held out (8): time / E: stock 6.538 [6.461, 7.654], C1 6.484 [6.428, 6.630], C2 6.484 [6.428, 6.630] (the expert C uses other algorithms, see above)

### native-benchmarks (18 of 19 cells)

The expert C uses other algorithms and data layouts than the Lean programs (in native-benchmarks as the split under its table shows; among the ordinary programs at least in `bit_count`, `knapsack` and `state_monad`), so a ratio against it measures more than the compiler.

| variant | time / E | time / stock | cells with whole interval >= 99 % of E | cells |
|---|---|---|---:|---:|
| stock | 286.370 [280.233, 296.407] | 1.000 [1.000, 1.000] | 0 | 18 |
| d918 | 368.262 [341.499, 377.508] | 1.269 [1.246, 1.312] | 0 | 18 |
| d918-thin | 349.486 [329.470, 357.052] | 1.216 [1.182, 1.233] | 0 | 18 |
| r8954 | 285.872 [277.871, 297.871] | 1.002 [0.980, 1.026] | 0 | 18 |
| r8954-thin | 278.308 [265.958, 285.652] | 0.975 [0.949, 0.990] | 0 | 18 |
| C1 | 181.791 [171.537, 196.763] | 0.644 [0.612, 0.673] | 0 | 18 |
| C1-ltooff | 210.787 [187.696, 215.250] | 0.720 [0.682, 0.748] | 0 | 18 |
| C1-cpunative | 149.512 [140.740, 154.003] | 0.519 [0.499, 0.537] | 0 | 18 |
| C1-dataflow | 181.791 [171.537, 196.763] | 0.644 [0.612, 0.673] | 0 | 18 |
| C2 | 181.791 [171.537, 196.763] | 0.644 [0.612, 0.673] | 0 | 18 |
| C2-ltooff | 210.787 [187.696, 215.250] | 0.720 [0.682, 0.748] | 0 | 18 |
| C2-cpunative | 149.512 [140.740, 154.003] | 0.519 [0.499, 0.537] | 0 | 18 |
| D1 | 181.791 [171.537, 196.763] | 0.644 [0.612, 0.673] | 0 | 18 |
| D1-ltooff | 210.787 [187.696, 215.250] | 0.720 [0.682, 0.748] | 0 | 18 |
| D1-cpunative | 149.512 [140.740, 154.003] | 0.519 [0.499, 0.537] | 0 | 18 |
| D2 | 181.791 [171.537, 196.763] | 0.644 [0.612, 0.673] | 0 | 18 |
| D2-ltooff | 210.787 [187.696, 215.250] | 0.720 [0.682, 0.748] | 0 | 18 |
| D2-cpunative | 149.512 [140.740, 154.003] | 0.519 [0.499, 0.537] | 0 | 18 |
| AA | 186.296 [168.870, 195.097] | 0.639 [0.614, 0.680] | 0 | 18 |

#### The split: naive C, expert C, lean-native (small size)

Time per call in microseconds. `naive C` is the suite's `naive.c`, the naive algorithm written in C (clang, one function order, 7 alternating runs). `lean-native` is main with `--no-kernel` (C1). lean-native / expert = (naive / expert) x (lean-native / naive) up to measurement noise. The two `published` columns are the suite's own figures from its x86-64 machine (lean.ci), against the same expert C.

| program (small) | naive C | expert C | lean-native | naive C / expert | lean-native / naive C | lean-native / expert | published LLVM only / expert | published special kernels / expert |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| divisor_sum (left out of means) | 1517.4 | 0.100 | 1377.1 | 16,316.6 | 1.00 | 13,741.2 | 13,176.2 | 1.25 |
| walsh_hadamard | 58.8 | 0.181 | 1154.7 | 289.6 | 21.99 | 6,389.7 | 6,496.2 | 3.29 |
| max_subarray | 794.7 | 0.198 | 1381.8 | 3,701.0 | 1.93 | 6,973.6 | 8,873.7 | 1.27 |
| pipeline | 228.5 | 4.592 | 565.9 | 46.0 | 2.63 | 123.2 | 128.6 | 1.16 |
| chacha20 | 39.1 | 2.014 | 114.8 | 17.3 | 3.32 | 57.0 | 56.8 | 1.05 |
| matmul | 235.5 | 11.225 | 644.5 | 18.5 | 3.64 | 57.4 | 55.6 | 1.33 |
| life | 378.5 | 0.136 | 768.2 | 2,404.2 | 2.43 | 5,657.3 | 5,795.8 | 2.45 |
| histogram | 167.3 | 3.488 | 403.4 | 42.1 | 2.17 | 115.6 | 98.5 | 0.92 |
| compaction | 332.9 | 4.260 | 370.1 | 44.7 | 1.21 | 86.9 | 66.5 | 1.70 |
| lower_bound | 566.3 | 4.457 | 541.1 | 112.6 | 1.09 | 121.4 | 121.5 | 1.14 |
| crc32c | 34.5 | 0.269 | 93.7 | 112.7 | 3.14 | 348.5 | 438.4 | 1.10 |
| nqueens | 6.9 | 0.438 | 12.3 | 13.7 | 1.98 | 28.2 | 26.7 | 0.97 |
| expr_trees | 162.4 | 1.170 | 36.3 | 111.4 | 0.30 | 31.0 | 31.3 | 0.86 |

Geometric means over the 12 programs that pass the check: naive C / expert 102.7 (algorithm and hand-written C), lean-native / naive C 2.26 (the compiler on the same algorithm). The expert C uses other algorithms and data layouts than the Lean programs (in native-benchmarks as the split under its table shows; among the ordinary programs at least in `bit_count`, `knapsack` and `state_monad`), so a ratio against it measures more than the compiler.

Left out, failed the check above: nb_divisor_sum/small.

General gains and kernel gains (new time / old time):

| comparison | geometric mean | cells faster | cells slower | not proven | same |
|---|---|---:|---:|---:|---:|
| C (LLVM only) against d918b012 as it defaults (LTO off) | 0.502 [0.487, 0.533] | 14 | 0 | 0 | 4 |
| C (LLVM only) against d918b012 with --lto=thin | 0.526 [0.513, 0.551] | 13 | 0 | 1 | 4 |
| C (LLVM only) against 8954f5bd as it defaults (LTO off) | 0.632 [0.617, 0.671] | 9 | 0 | 6 | 3 |
| C (LLVM only) against 8954f5bd with --lto=thin | 0.653 [0.642, 0.695] | 9 | 0 | 5 | 4 |
| C (LLVM only, LTO off) against d918b012 (LTO off) | 0.570 [0.540, 0.593] | 14 | 0 | 1 | 3 |
| C (LLVM only, LTO off) against 8954f5bd (LTO off) | 0.718 [0.675, 0.750] | 10 | 0 | 5 | 3 |
| Kernel gain: C hybrid against C LLVM only | 1.000 [1.000, 1.000] | 0 | 0 | 0 | 18 |
| Kernel gain with --lto=off | 1.000 [1.000, 1.000] | 0 | 0 | 0 | 18 |
| --lto=off against ThinLTO (C, LLVM only) | 1.113 [1.070, 1.159] | 0 | 3 | 3 | 12 |
| --cpu=native against the default CPU level (C, LLVM only) | 0.817 [0.761, 0.840] | 3 | 4 | 2 | 9 |
| D against C (LLVM only) | 1.000 [1.000, 1.000] | 0 | 0 | 0 | 18 |
| D against C (hybrid) | 1.000 [1.000, 1.000] | 0 | 0 | 0 | 18 |

## Regressions

A regression is proven when the interval excludes 1 and all 8 function orders agree (7 are enough from 10 % on). Differences under 2 % are not listed. With this many comparisons at 95 %, a few false entries are expected.

### C (LLVM only, LTO off) against 8954f5bd (LTO off)

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| kmeans | 1.030 [0.950, 1.100] | 0.996 to 1.287 | not proven slower |
| wordcount | 1.030 [0.946, 1.092] | 0.976 to 1.089 | not proven slower |

### d918 slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| edit_distance | 2.779 [2.577, 2.905] | 2.644 to 2.813 | slower |
| nb_matmul/small | 1.712 [1.698, 1.724] | 1.669 to 1.746 | slower |
| nb_chacha20/small | 1.673 [1.650, 1.723] | 1.614 to 1.724 | slower |
| poly_eval | 1.655 [1.534, 1.754] | 1.558 to 1.691 | slower |
| nb_chacha20/large | 1.650 [1.629, 1.689] | 1.609 to 1.723 | slower |
| nb_histogram/small | 1.581 [1.578, 1.588] | 1.571 to 1.595 | slower |
| priority_queue | 1.528 [1.293, 1.564] | 1.340 to 1.710 | slower |
| nb_max_subarray/small | 1.480 [1.463, 1.490] | 1.465 to 1.488 | slower |
| nb_nqueens/small | 1.475 [1.426, 1.527] | 1.012 to 1.587 | slower |
| json_parse | 1.445 [1.351, 1.471] | 1.387 to 1.468 | slower |
| knapsack | 1.420 [1.405, 1.453] | 1.373 to 1.453 | slower |
| nb_lower_bound/small | 1.410 [1.384, 1.422] | 1.305 to 1.444 | slower |
| records | 1.401 [1.026, 1.456] | 1.199 to 1.463 | slower |
| prefix_sums | 1.353 [1.182, 1.431] | 1.232 to 1.457 | slower |
| rle | 1.335 [1.152, 1.373] | 1.216 to 1.437 | slower |
| nb_pipeline/small | 1.330 [1.275, 1.352] | 1.199 to 1.388 | slower |
| merge_sort | 1.318 [1.271, 1.346] | 1.242 to 1.358 | slower |
| nb_pipeline/large | 1.282 [1.246, 1.406] | 1.188 to 1.454 | slower |
| exceptions | 1.257 [1.120, 1.306] | 1.203 to 1.294 | slower |
| state_monad | 1.252 [1.244, 1.289] | 1.229 to 1.308 | slower |
| utf8_decode | 1.244 [1.155, 1.338] | 1.191 to 1.296 | slower |
| graph_bfs | 1.244 [1.047, 1.318] | 1.057 to 1.323 | slower |
| nb_walsh_hadamard/small | 1.242 [1.196, 1.350] | 1.162 to 1.352 | slower |
| kmeans | 1.230 [1.141, 1.279] | 1.154 to 1.252 | slower |
| nb_life/small | 1.196 [1.185, 1.209] | 1.181 to 1.272 | slower |
| union_find | 1.193 [1.019, 1.228] | 1.058 to 1.243 | slower |
| nb_life/large | 1.191 [1.169, 1.201] | 1.169 to 1.201 | slower |
| hashmap_churn | 1.159 [1.012, 1.185] | 1.079 to 1.196 | slower |
| bit_count | 1.154 [1.116, 1.224] | 1.116 to 1.257 | slower |
| calculator | 1.135 [1.012, 1.161] | 1.069 to 1.147 | slower |
| order_report | 1.118 [1.002, 1.152] | 1.016 to 1.134 | slower |
| nb_compaction/small | 1.118 [1.076, 1.154] | 1.058 to 1.402 | slower |
| bst_insert | 1.066 [1.000, 1.113] | 1.035 to 1.096 | slower |
| nb_compaction/large | 1.116 [0.964, 1.192] | 0.925 to 1.222 | not proven slower |
| wordcount | 1.072 [0.952, 1.131] | 0.981 to 1.109 | not proven slower |
| string_builder | 1.054 [0.985, 1.116] | 0.993 to 1.128 | not proven slower |
| nb_expr_trees/small | 1.048 [1.001, 1.082] | 0.984 to 1.097 | not proven slower |
| text_format | 1.045 [0.954, 1.073] | 0.994 to 1.056 | not proven slower |
| nb_divisor_sum/small | 1.039 [1.035, 1.042] | 0.973 to 1.043 | not proven slower |

### d918-thin slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| edit_distance | 2.721 [2.610, 2.860] | 2.547 to 2.828 | slower |
| nb_chacha20/small | 1.647 [1.625, 1.682] | 1.620 to 1.700 | slower |
| nb_chacha20/large | 1.646 [1.612, 1.672] | 1.575 to 1.699 | slower |
| poly_eval | 1.640 [1.488, 1.718] | 1.535 to 1.664 | slower |
| nb_max_subarray/small | 1.484 [1.471, 1.493] | 1.474 to 1.492 | slower |
| priority_queue | 1.484 [1.279, 1.555] | 1.357 to 1.542 | slower |
| nb_histogram/small | 1.476 [1.464, 1.488] | 1.453 to 1.610 | slower |
| nb_matmul/small | 1.467 [1.451, 1.473] | 1.441 to 1.472 | slower |
| knapsack | 1.435 [1.396, 1.475] | 1.351 to 1.468 | slower |
| json_parse | 1.406 [1.321, 1.431] | 1.342 to 1.423 | slower |
| nb_lower_bound/small | 1.404 [1.378, 1.423] | 1.355 to 1.445 | slower |
| records | 1.392 [1.031, 1.437] | 1.206 to 1.436 | slower |
| nb_pipeline/small | 1.328 [1.268, 1.359] | 1.169 to 1.392 | slower |
| merge_sort | 1.321 [1.280, 1.342] | 1.260 to 1.370 | slower |
| nb_pipeline/large | 1.263 [1.244, 1.323] | 1.232 to 1.366 | slower |
| rle | 1.262 [1.080, 1.302] | 1.159 to 1.364 | slower |
| utf8_decode | 1.254 [1.148, 1.348] | 1.195 to 1.290 | slower |
| exceptions | 1.253 [1.113, 1.303] | 1.185 to 1.305 | slower |
| nb_nqueens/small | 1.248 [1.106, 1.307] | 0.840 to 1.348 | slower |
| state_monad | 1.245 [1.186, 1.270] | 1.157 to 1.506 | slower |
| graph_bfs | 1.234 [1.050, 1.298] | 1.066 to 1.311 | slower |
| kmeans | 1.234 [1.129, 1.263] | 1.177 to 1.240 | slower |
| nb_walsh_hadamard/small | 1.232 [1.183, 1.277] | 1.173 to 1.310 | slower |
| bit_count | 1.182 [1.099, 1.246] | 1.057 to 1.249 | slower |
| union_find | 1.171 [1.011, 1.202] | 1.040 to 1.233 | slower |
| prefix_sums | 1.166 [1.007, 1.216] | 1.039 to 1.260 | slower |
| hashmap_churn | 1.157 [1.004, 1.174] | 1.080 to 1.188 | slower |
| calculator | 1.132 [1.013, 1.151] | 1.071 to 1.132 | slower |
| nb_compaction/small | 1.126 [1.092, 1.136] | 1.098 to 1.154 | slower |
| nb_compaction/large | 1.105 [1.089, 1.233] | 1.020 to 1.202 | slower |
| order_report | 1.100 [0.983, 1.166] | 0.998 to 1.140 | not proven slower |
| nb_expr_trees/small | 1.056 [0.984, 1.088] | 0.976 to 1.120 | not proven slower |
| bst_insert | 1.056 [0.984, 1.106] | 1.012 to 1.079 | not proven slower |
| string_builder | 1.047 [0.975, 1.105] | 1.000 to 1.110 | not proven slower |
| text_format | 1.047 [0.957, 1.082] | 0.980 to 1.070 | not proven slower |
| nb_divisor_sum/small | 1.045 [1.036, 1.056] | 0.976 to 1.061 | not proven slower |
| wordcount | 1.037 [0.967, 1.141] | 0.961 to 1.090 | not proven slower |
| nb_expr_trees/large | 1.022 [1.003, 1.069] | 0.990 to 1.102 | not proven slower |

### r8954 slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| edit_distance | 1.592 [1.465, 1.632] | 1.519 to 1.632 | slower |
| state_monad | 1.211 [1.173, 1.271] | 1.109 to 1.298 | slower |
| nb_matmul/small | 1.153 [1.143, 1.161] | 1.137 to 1.178 | slower |
| json_parse | 1.096 [1.025, 1.123] | 1.045 to 1.130 | slower |
| merge_sort | 1.060 [1.037, 1.067] | 1.002 to 1.080 | slower |
| nb_life/small | 1.051 [1.045, 1.058] | 1.034 to 1.221 | slower |
| knapsack | 1.046 [1.036, 1.085] | 1.001 to 1.098 | slower |
| nb_life/large | 1.045 [1.024, 1.055] | 1.013 to 1.055 | slower |
| bit_count | 1.094 [1.023, 1.180] | 0.982 to 1.179 | not proven slower |
| rle | 1.090 [0.915, 1.135] | 0.997 to 1.142 | not proven slower |
| exceptions | 1.078 [0.985, 1.111] | 1.031 to 1.085 | not proven slower |
| calculator | 1.062 [0.940, 1.074] | 0.995 to 1.062 | not proven slower |
| nb_pipeline/small | 1.061 [0.993, 1.124] | 0.931 to 1.121 | not proven slower |
| utf8_decode | 1.059 [0.961, 1.105] | 1.007 to 1.130 | not proven slower |
| nb_compaction/small | 1.046 [1.013, 1.062] | 0.983 to 1.087 | not proven slower |
| string_builder | 1.043 [0.947, 1.122] | 0.990 to 1.135 | not proven slower |
| nb_divisor_sum/small | 1.039 [1.033, 1.042] | 0.970 to 1.132 | not proven slower |
| order_report | 1.036 [0.912, 1.083] | 0.945 to 1.068 | not proven slower |
| nb_nqueens/small | 1.034 [0.946, 1.078] | 0.722 to 1.124 | not proven slower |
| priority_queue | 1.033 [0.879, 1.092] | 0.948 to 1.109 | not proven slower |
| text_format | 1.029 [0.927, 1.062] | 0.966 to 1.045 | not proven slower |
| nb_pipeline/large | 1.026 [0.992, 1.069] | 0.952 to 1.135 | not proven slower |
| nb_expr_trees/large | 1.025 [0.986, 1.069] | 0.954 to 1.120 | not proven slower |
| hashmap_churn | 1.021 [0.883, 1.040] | 0.949 to 1.035 | not proven slower |
| union_find | 1.020 [0.894, 1.058] | 0.907 to 1.099 | not proven slower |
| nb_expr_trees/small | 1.020 [0.975, 1.062] | 0.885 to 1.109 | not proven slower |

### r8954-thin slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| edit_distance | 1.559 [1.465, 1.635] | 1.492 to 1.628 | slower |
| state_monad | 1.194 [1.080, 1.317] | 1.010 to 1.337 | slower |
| nb_matmul/small | 1.124 [1.117, 1.139] | 1.109 to 1.149 | slower |
| bit_count | 1.085 [1.026, 1.175] | 1.003 to 1.180 | slower |
| nb_compaction/small | 1.053 [1.021, 1.093] | 1.014 to 1.233 | slower |
| knapsack | 1.035 [1.025, 1.054] | 1.020 to 1.060 | slower |
| rle | 1.074 [0.916, 1.127] | 0.981 to 1.139 | not proven slower |
| exceptions | 1.072 [0.959, 1.109] | 1.024 to 1.072 | not proven slower |
| json_parse | 1.072 [0.994, 1.121] | 1.014 to 1.106 | not proven slower |
| nb_pipeline/small | 1.061 [0.983, 1.164] | 0.970 to 1.151 | not proven slower |
| merge_sort | 1.058 [1.031, 1.068] | 0.993 to 1.084 | not proven slower |
| string_builder | 1.051 [0.975, 1.111] | 0.994 to 1.126 | not proven slower |
| utf8_decode | 1.040 [0.946, 1.116] | 0.994 to 1.251 | not proven slower |
| nb_divisor_sum/small | 1.039 [1.033, 1.045] | 0.966 to 1.133 | not proven slower |
| nb_compaction/large | 1.038 [1.011, 1.050] | 0.873 to 1.124 | not proven slower |
| calculator | 1.037 [0.940, 1.074] | 0.975 to 1.052 | not proven slower |
| nb_expr_trees/large | 1.025 [0.999, 1.069] | 0.991 to 1.100 | not proven slower |
| priority_queue | 1.024 [0.873, 1.090] | 0.943 to 1.072 | not proven slower |
| nb_walsh_hadamard/small | 1.024 [0.940, 1.124] | 0.926 to 1.141 | not proven slower |
| nb_expr_trees/small | 1.022 [0.988, 1.060] | 0.946 to 1.135 | not proven slower |
| text_format | 1.021 [0.937, 1.073] | 0.966 to 1.033 | not proven slower |
| order_report | 1.021 [0.896, 1.087] | 0.937 to 1.093 | not proven slower |

### C1 slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| order_report | 1.041 [0.887, 1.059] | 0.948 to 1.112 | not proven slower |
| nb_expr_trees/large | 1.026 [0.997, 1.077] | 0.982 to 1.087 | not proven slower |

### C1-ltooff slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| edit_distance | 1.152 [1.133, 1.173] | 1.057 to 1.199 | slower |
| rle | 1.053 [1.019, 1.093] | 1.005 to 1.121 | slower |
| string_builder | 1.052 [1.032, 1.068] | 1.010 to 1.084 | slower |
| order_report | 1.040 [1.024, 1.063] | 1.017 to 1.064 | slower |
| json_parse | 1.049 [1.016, 1.060] | 0.993 to 1.079 | not proven slower |
| wordcount | 1.031 [0.973, 1.049] | 0.946 to 1.083 | not proven slower |

### C1-cpunative slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| order_report | 1.063 [1.030, 1.093] | 1.010 to 1.111 | slower |
| records | 1.050 [1.025, 1.075] | 1.011 to 1.112 | slower |
| edit_distance | 1.039 [1.019, 1.063] | 1.013 to 1.071 | slower |
| rle | 1.038 [0.998, 1.056] | 0.987 to 1.060 | not proven slower |
| nb_compaction/small | 1.034 [0.992, 1.069] | 0.972 to 1.086 | not proven slower |
| nb_expr_trees/small | 1.024 [0.993, 1.044] | 0.950 to 1.094 | not proven slower |

### C1-dataflow slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| nb_expr_trees/large | 1.026 [0.997, 1.077] | 0.982 to 1.087 | not proven slower |

### C2 slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| order_report | 1.041 [0.887, 1.059] | 0.948 to 1.112 | not proven slower |
| nb_expr_trees/large | 1.026 [0.997, 1.077] | 0.982 to 1.087 | not proven slower |

### C2-ltooff slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| edit_distance | 1.152 [1.133, 1.173] | 1.057 to 1.199 | slower |
| rle | 1.053 [1.019, 1.093] | 1.005 to 1.121 | slower |
| string_builder | 1.052 [1.032, 1.068] | 1.010 to 1.084 | slower |
| order_report | 1.040 [1.024, 1.063] | 1.017 to 1.064 | slower |
| json_parse | 1.049 [1.016, 1.060] | 0.993 to 1.079 | not proven slower |
| wordcount | 1.031 [0.973, 1.049] | 0.946 to 1.083 | not proven slower |

### C2-cpunative slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| order_report | 1.063 [1.030, 1.093] | 1.010 to 1.111 | slower |
| records | 1.050 [1.025, 1.075] | 1.011 to 1.112 | slower |
| edit_distance | 1.039 [1.019, 1.063] | 1.013 to 1.071 | slower |
| rle | 1.038 [0.998, 1.056] | 0.987 to 1.060 | not proven slower |
| nb_compaction/small | 1.034 [0.992, 1.069] | 0.972 to 1.086 | not proven slower |
| nb_expr_trees/small | 1.024 [0.993, 1.044] | 0.950 to 1.094 | not proven slower |

### D1 slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| order_report | 1.041 [0.887, 1.059] | 0.948 to 1.112 | not proven slower |
| nb_expr_trees/large | 1.026 [0.997, 1.077] | 0.982 to 1.087 | not proven slower |

### D1-ltooff slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| edit_distance | 1.152 [1.133, 1.173] | 1.057 to 1.199 | slower |
| rle | 1.053 [1.019, 1.093] | 1.005 to 1.121 | slower |
| string_builder | 1.052 [1.032, 1.068] | 1.010 to 1.084 | slower |
| order_report | 1.040 [1.024, 1.063] | 1.017 to 1.064 | slower |
| json_parse | 1.049 [1.016, 1.060] | 0.993 to 1.079 | not proven slower |
| wordcount | 1.031 [0.973, 1.049] | 0.946 to 1.083 | not proven slower |

### D1-cpunative slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| order_report | 1.063 [1.030, 1.093] | 1.010 to 1.111 | slower |
| records | 1.050 [1.025, 1.075] | 1.011 to 1.112 | slower |
| edit_distance | 1.039 [1.019, 1.063] | 1.013 to 1.071 | slower |
| rle | 1.038 [0.998, 1.056] | 0.987 to 1.060 | not proven slower |
| nb_compaction/small | 1.034 [0.992, 1.069] | 0.972 to 1.086 | not proven slower |
| nb_expr_trees/small | 1.024 [0.993, 1.044] | 0.950 to 1.094 | not proven slower |

### D2 slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| order_report | 1.041 [0.887, 1.059] | 0.948 to 1.112 | not proven slower |
| nb_expr_trees/large | 1.026 [0.997, 1.077] | 0.982 to 1.087 | not proven slower |

### D2-ltooff slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| edit_distance | 1.152 [1.133, 1.173] | 1.057 to 1.199 | slower |
| rle | 1.053 [1.019, 1.093] | 1.005 to 1.121 | slower |
| string_builder | 1.052 [1.032, 1.068] | 1.010 to 1.084 | slower |
| order_report | 1.040 [1.024, 1.063] | 1.017 to 1.064 | slower |
| json_parse | 1.049 [1.016, 1.060] | 0.993 to 1.079 | not proven slower |
| wordcount | 1.031 [0.973, 1.049] | 0.946 to 1.083 | not proven slower |

### D2-cpunative slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| order_report | 1.063 [1.030, 1.093] | 1.010 to 1.111 | slower |
| records | 1.050 [1.025, 1.075] | 1.011 to 1.112 | slower |
| edit_distance | 1.039 [1.019, 1.063] | 1.013 to 1.071 | slower |
| rle | 1.038 [0.998, 1.056] | 0.987 to 1.060 | not proven slower |
| nb_compaction/small | 1.034 [0.992, 1.069] | 0.972 to 1.086 | not proven slower |
| nb_expr_trees/small | 1.024 [0.993, 1.044] | 0.950 to 1.094 | not proven slower |

## C against D

- D1 vs C1: 37 programs; LLVM text differs in 0; executable differs in 0.
- D2 vs C2: 37 programs; LLVM text differs in 0; executable differs in 0.
- D1-ltooff vs C1-ltooff: 37 programs; LLVM text differs in 0; executable differs in 0.
- D2-ltooff vs C2-ltooff: 37 programs; LLVM text differs in 0; executable differs in 0.
- D1-cpunative vs C1-cpunative: 37 programs; LLVM text differs in 0; executable differs in 0.
- D2-cpunative vs C2-cpunative: 37 programs; LLVM text differs in 0; executable differs in 0.

Identical executables are timed once and share the figures.

Programs where the hybrid build differs from LLVM only: nb_divisor_sum.

native-benchmarks passes `--enable-dataflow` for its LLVM-only lane; it changes the LLVM text in: no program.

## Build time and size (24 ordinary programs)

| variant | build wall s (sum of medians) | build CPU s | executable bytes (sum) | stripped | programs |
|---|---:|---:|---:|---:|---:|
| stock | 19.7 | 23.0 | 148209344 | 104314304 | 24 |
| d918 | 21.3 | 22.0 | 1144288 | 968752 | 24 |
| d918-thin | 20.6 | 21.3 | 802104 | 682856 | 24 |
| r8954 | 19.7 | 20.4 | 794744 | 612896 | 24 |
| r8954-thin | 19.2 | 19.8 | 599152 | 472920 | 24 |
| C1 | 19.2 | 27.6 | 148252528 | 104355920 | 24 |
| C2 | 19.4 | 27.6 | 148252528 | 104355920 | 24 |
| D1 | 19.5 | 27.8 | 148252528 | 104355920 | 24 |
| D2 | 19.4 | 27.9 | 148252528 | 104355920 | 24 |

Built with the unmodified toolchain, one at a time, median of 3, not pinned. Sizes are of those executables (they differ from the timed ones only by the function order).

## What these figures do not show

- They are author timings. Nobody independent has reproduced them.
- One x86_64 machine; on a shared virtual machine the host can change clocks and caches without showing steal time.
- One pinned core. Nothing about parallel speed-up, memory use, or larger inputs.
- 8 function orders sample placement; they do not cover data layout, stack or environment effects.
- The timed binaries are built with `-ffunction-sections` and a shuffled `.text`, so that order can be varied. Lean's precompiled runtime is shuffled too where it is linked statically; a shared `libleanshared` is not.
- Speed says nothing about whether the proofs cover a program; kernel installs are as the build receipt says.
- native-benchmarks' expert C is built with the official LLVM 23.1.5 release it pins on lean.ci, with -march=native.

## Per program

`spread` is the slowest function order over the fastest (each from the rounds that used it). `= X` means the same executable as X.

### bignum_fib (args 40000 35; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 337.750 | 334.7 | 337.8 | 5.083 [5.026, 5.499] | 1.000 [1.000, 1.000] | 1.06 |
| d918 | 338.427 | 334.8 | 338.4 | 5.073 [5.061, 5.100] | 1.001 [0.931, 1.009] | 1.01 |
| d918-thin | 339.889 | 337.2 | 339.9 | 5.096 [5.048, 5.157] | 1.002 [0.922, 1.017] | 1.02 |
| r8954 | 337.392 | 333.9 | 337.4 | 5.067 [5.046, 5.091] | 0.997 [0.922, 1.004] | 1.02 |
| r8954-thin | 338.226 | 334.3 | 338.2 | 5.084 [5.051, 5.120] | 0.998 [0.927, 1.007] | 1.02 |
| C1 | 337.221 | 335.5 | 337.2 | 5.075 [5.010, 5.229] | 0.992 [0.952, 1.004] | 1.06 |
| C1-ltooff | 339.853 | 335.1 | 339.9 | 5.124 [5.029, 5.439] | 1.003 [0.994, 1.013] | 1.07 |
| C1-cpunative | 341.066 | 338.2 | 341.1 | 5.118 [5.035, 5.464] | 1.001 [0.998, 1.011] | 1.06 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 91.110 | 90.5 | 91.1 | 1.368 [1.361, 1.373] | 0.268 [0.249, 0.272] | 1.01 |
| C18-v2 | 236.764 | 236.0 | 236.8 | 3.554 [3.547, 3.570] | 0.700 [0.646, 0.706] | 1.01 |
| C23-v1 | 66.637 | 66.1 | 66.6 | 1.000 [1.000, 1.000] | 0.197 [0.182, 0.199] | 1.04 |
| C23-v2 | 341.358 | 340.4 | 341.4 | 5.123 [5.098, 5.147] | 1.012 [0.927, 1.021] | 1.01 |
| AA | 338.337 | 335.2 | 338.3 | 5.071 [5.018, 5.407] | 1.000 [0.992, 1.014] | 1.06 |

### bit_count (args 3000000 17; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 19170.887 | 19145.9 | 19170.9 | 390.675 [352.116, 403.664] | 1.000 [1.000, 1.000] | 1.11 |
| d918 | 22644.293 | 22632.5 | 22644.3 | 451.927 [435.847, 465.935] | 1.154 [1.116, 1.224] | 1.11 |
| d918-thin | 22736.414 | 22730.5 | 22736.4 | 450.410 [431.238, 463.879] | 1.182 [1.099, 1.246] | 1.10 |
| r8954 | 20956.789 | 20949.5 | 20956.8 | 419.912 [409.503, 430.060] | 1.094 [1.023, 1.180] | 1.10 |
| r8954-thin | 21017.061 | 21010.1 | 21017.1 | 417.047 [405.945, 428.528] | 1.085 [1.026, 1.175] | 1.09 |
| C1 | 17932.383 | 17911.6 | 17932.4 | 357.222 [347.521, 372.040] | 0.914 [0.866, 1.015] | 1.14 |
| C1-ltooff | 18173.801 | 18156.1 | 18173.8 | 367.671 [337.182, 386.939] | 0.952 [0.899, 1.024] | 1.13 |
| C1-cpunative | 18671.070 | 18665.9 | 18671.1 | 365.285 [342.255, 410.877] | 0.990 [0.867, 1.037] | 1.19 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 49.550 | 48.9 | 49.6 | 0.998 [0.982, 1.005] | 0.003 [0.002, 0.003] | 1.06 |
| C18-v2 | 53.954 | 53.4 | 54.0 | 1.089 [1.066, 1.096] | 0.003 [0.003, 0.003] | 1.05 |
| C23-v1 | 49.452 | 49.1 | 49.5 | 1.000 [1.000, 1.000] | 0.003 [0.002, 0.003] | 1.06 |
| C23-v2 | 53.425 | 52.9 | 53.4 | 1.073 [1.046, 1.159] | 0.003 [0.003, 0.003] | 1.12 |
| C18-loop | 898.828 | 898.2 | 898.8 | 18.089 [17.730, 18.360] | 0.047 [0.044, 0.050] | 1.11 |
| C23-loop | 855.918 | 854.7 | 855.9 | 17.308 [16.744, 17.485] | 0.044 [0.042, 0.048] | 1.10 |
| AA | 18229.898 | 18227.0 | 18229.9 | 370.813 [343.565, 375.390] | 0.953 [0.873, 0.999] | 1.15 |

### bst_insert (args 200000 6; E = C18-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 274.275 | 267.1 | 274.3 | 1.286 [1.228, 1.348] | 1.000 [1.000, 1.000] | 1.09 |
| d918 | 289.168 | 285.1 | 289.2 | 1.358 [1.326, 1.393] | 1.066 [1.000, 1.113] | 1.11 |
| d918-thin | 286.774 | 282.3 | 286.8 | 1.349 [1.315, 1.359] | 1.056 [0.984, 1.106] | 1.08 |
| r8954 | 274.053 | 269.3 | 274.1 | 1.267 [1.244, 1.313] | 1.004 [0.922, 1.054] | 1.07 |
| r8954-thin | 268.291 | 265.3 | 268.3 | 1.255 [1.242, 1.277] | 0.983 [0.939, 1.030] | 1.07 |
| C1 | 268.844 | 265.6 | 268.8 | 1.254 [1.226, 1.279] | 1.002 [0.923, 1.022] | 1.07 |
| C1-ltooff | 276.399 | 270.8 | 276.4 | 1.304 [1.255, 1.363] | 1.007 [0.999, 1.021] | 1.07 |
| C1-cpunative | 273.936 | 266.1 | 273.9 | 1.290 [1.227, 1.355] | 0.994 [0.982, 1.017] | 1.09 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 230.583 | 229.8 | 230.6 | 1.076 [1.057, 1.089] | 0.839 [0.803, 0.855] | 1.06 |
| C18-v2 | 214.908 | 212.3 | 214.9 | 1.000 [1.000, 1.000] | 0.778 [0.742, 0.814] | 1.07 |
| C23-v1 | 229.870 | 228.0 | 229.9 | 1.074 [1.058, 1.092] | 0.840 [0.800, 0.879] | 1.08 |
| C23-v2 | 218.484 | 215.6 | 218.5 | 1.017 [1.005, 1.044] | 0.803 [0.756, 0.839] | 1.07 |
| AA | 265.935 | 263.4 | 265.9 | 1.265 [1.216, 1.310] | 0.980 [0.954, 1.014] | 1.09 |

### calculator (args 2000 20; E = C18-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 246.424 | 245.2 | 246.4 | 10.184 [9.849, 11.377] | 1.000 [1.000, 1.000] | 1.09 |
| d918 | 276.812 | 273.2 | 276.8 | 11.410 [11.274, 11.572] | 1.135 [1.012, 1.161] | 1.04 |
| d918-thin | 276.231 | 272.3 | 276.2 | 11.374 [11.233, 11.619] | 1.132 [1.013, 1.151] | 1.06 |
| r8954 | 259.022 | 254.9 | 259.0 | 10.592 [10.460, 10.819] | 1.062 [0.940, 1.074] | 1.03 |
| r8954-thin | 255.455 | 251.3 | 255.5 | 10.578 [10.439, 10.648] | 1.037 [0.940, 1.074] | 1.03 |
| C1 | 236.083 | 233.2 | 236.1 | 9.728 [9.568, 10.143] | 0.955 [0.882, 0.987] | 1.06 |
| C1-ltooff | 239.344 | 237.1 | 239.3 | 9.863 [9.641, 10.934] | 0.969 [0.958, 0.995] | 1.11 |
| C1-cpunative | 240.701 | 240.0 | 240.7 | 9.954 [9.552, 11.118] | 0.971 [0.938, 0.999] | 1.14 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 31.246 | 30.7 | 31.2 | 1.293 [1.280, 1.319] | 0.127 [0.113, 0.132] | 1.05 |
| C18-v2 | 24.268 | 23.9 | 24.3 | 1.000 [1.000, 1.000] | 0.098 [0.088, 0.102] | 1.03 |
| C23-v1 | 32.692 | 32.1 | 32.7 | 1.348 [1.344, 1.358] | 0.132 [0.119, 0.138] | 1.03 |
| C23-v2 | 24.411 | 23.6 | 24.4 | 1.005 [0.993, 1.022] | 0.098 [0.090, 0.104] | 1.04 |
| AA | 237.372 | 236.2 | 237.4 | 9.741 [9.489, 10.637] | 0.971 [0.923, 0.982] | 1.16 |

### edit_distance (args 2000 15; E = C18-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 359.810 | 359.5 | 359.8 | 6.237 [5.920, 6.560] | 1.000 [1.000, 1.000] | 1.07 |
| d918 | 997.235 | 994.0 | 997.2 | 17.303 [16.991, 17.341] | 2.779 [2.577, 2.905] | 1.03 |
| d918-thin | 991.754 | 988.5 | 991.8 | 17.159 [16.633, 17.435] | 2.721 [2.610, 2.860] | 1.06 |
| r8954 | 572.915 | 570.0 | 572.9 | 9.897 [9.749, 9.951] | 1.592 [1.465, 1.632] | 1.04 |
| r8954-thin | 569.946 | 566.3 | 569.9 | 9.830 [9.682, 9.887] | 1.559 [1.465, 1.635] | 1.05 |
| C1 | 370.538 | 369.0 | 370.5 | 6.349 [6.128, 6.497] | 1.015 [0.966, 1.075] | 1.11 |
| C1-ltooff | 416.612 | 414.3 | 416.6 | 7.218 [7.106, 7.574] | 1.152 [1.133, 1.173] | 1.08 |
| C1-cpunative | 367.813 | 366.7 | 367.8 | 6.354 [6.293, 6.890] | 1.039 [1.019, 1.063] | 1.05 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 58.025 | 57.5 | 58.0 | 1.000 [1.000, 1.000] | 0.160 [0.152, 0.169] | 1.02 |
| C18-v2 | 85.973 | 85.8 | 86.0 | 1.488 [1.482, 1.491] | 0.238 [0.226, 0.251] | 1.02 |
| C23-v1 | 120.886 | 120.4 | 120.9 | 2.090 [2.079, 2.095] | 0.335 [0.317, 0.353] | 1.02 |
| C23-v2 | 179.561 | 179.4 | 179.6 | 3.111 [3.074, 3.187] | 0.500 [0.471, 0.515] | 1.05 |
| AA | 367.794 | 366.1 | 367.8 | 6.357 [6.095, 6.509] | 1.029 [0.958, 1.064] | 1.12 |

### exceptions (args 1000000 10; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 212.548 | 210.9 | 212.5 | 27.094 [25.889, 29.828] | 1.000 [1.000, 1.000] | 1.06 |
| d918 | 268.377 | 265.4 | 268.4 | 33.689 [33.146, 34.366] | 1.257 [1.120, 1.306] | 1.03 |
| d918-thin | 265.631 | 263.3 | 265.6 | 33.532 [32.811, 33.775] | 1.253 [1.113, 1.303] | 1.05 |
| r8954 | 229.519 | 226.9 | 229.5 | 29.100 [28.216, 29.592] | 1.078 [0.985, 1.111] | 1.04 |
| r8954-thin | 229.228 | 226.1 | 229.2 | 28.851 [28.301, 29.241] | 1.072 [0.959, 1.109] | 1.04 |
| C1 | 163.423 | 162.6 | 163.4 | 20.440 [20.127, 20.786] | 0.787 [0.717, 0.798] | 1.11 |
| C1-ltooff | 174.414 | 173.4 | 174.4 | 21.714 [21.285, 24.855] | 0.819 [0.802, 0.835] | 1.14 |
| C1-cpunative | 171.746 | 170.3 | 171.7 | 21.761 [21.019, 25.161] | 0.824 [0.799, 0.850] | 1.10 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 22.860 | 22.7 | 22.9 | 2.887 [2.801, 2.916] | 0.107 [0.097, 0.111] | 1.01 |
| C18-v2 | 33.028 | 32.9 | 33.0 | 4.159 [4.075, 4.209] | 0.155 [0.139, 0.160] | 1.01 |
| C23-v1 | 8.053 | 8.0 | 8.1 | 1.013 [0.997, 1.021] | 0.038 [0.033, 0.039] | 1.02 |
| C23-v2 | 7.959 | 7.8 | 8.0 | 1.000 [1.000, 1.000] | 0.037 [0.034, 0.039] | 1.04 |
| AA | 163.875 | 162.9 | 163.9 | 20.619 [20.333, 23.271] | 0.785 [0.754, 0.801] | 1.12 |

### graph_bfs (args 100000 20; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 143.341 | 141.4 | 143.3 | 3.351 [3.188, 3.976] | 1.000 [1.000, 1.000] | 1.29 |
| d918 | 180.010 | 177.2 | 180.0 | 4.174 [4.114, 4.254] | 1.244 [1.047, 1.318] | 1.07 |
| d918-thin | 180.130 | 174.5 | 180.1 | 4.157 [4.055, 4.229] | 1.234 [1.050, 1.298] | 1.05 |
| r8954 | 141.862 | 137.8 | 141.9 | 3.276 [3.223, 3.341] | 0.973 [0.833, 1.030] | 1.10 |
| r8954-thin | 143.464 | 139.2 | 143.5 | 3.302 [3.193, 3.408] | 0.982 [0.826, 1.027] | 1.09 |
| C1 | 139.980 | 138.0 | 140.0 | 3.236 [3.142, 3.299] | 0.975 [0.844, 0.990] | 1.20 |
| C1-ltooff | 140.004 | 137.3 | 140.0 | 3.273 [3.181, 3.938] | 0.999 [0.973, 1.004] | 1.24 |
| C1-cpunative | 147.822 | 145.5 | 147.8 | 3.435 [3.188, 3.905] | 0.987 [0.969, 1.021] | 1.19 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 47.623 | 45.4 | 47.6 | 1.100 [1.072, 1.119] | 0.326 [0.275, 0.340] | 1.03 |
| C18-v2 | 45.566 | 43.6 | 45.6 | 1.057 [1.043, 1.066] | 0.315 [0.267, 0.333] | 1.09 |
| C23-v1 | 43.339 | 42.0 | 43.3 | 1.000 [1.000, 1.000] | 0.298 [0.251, 0.314] | 1.04 |
| C23-v2 | 45.491 | 44.4 | 45.5 | 1.058 [1.043, 1.075] | 0.315 [0.261, 0.331] | 1.11 |
| AA | 140.661 | 137.8 | 140.7 | 3.256 [3.165, 3.928] | 0.993 [0.867, 1.006] | 1.18 |

### hashmap_churn (args 400000 16; E = C18-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 216.210 | 214.5 | 216.2 | 2.952 [2.907, 3.401] | 1.000 [1.000, 1.000] | 1.12 |
| d918 | 250.747 | 247.8 | 250.7 | 3.449 [3.423, 3.474] | 1.159 [1.012, 1.185] | 1.04 |
| d918-thin | 248.354 | 245.0 | 248.4 | 3.424 [3.392, 3.456] | 1.157 [1.004, 1.174] | 1.04 |
| r8954 | 219.419 | 216.0 | 219.4 | 3.024 [2.997, 3.040] | 1.021 [0.883, 1.040] | 1.05 |
| r8954-thin | 217.961 | 215.1 | 218.0 | 3.004 [2.977, 3.035] | 1.005 [0.881, 1.027] | 1.03 |
| C1 | 205.101 | 203.9 | 205.1 | 2.825 [2.794, 2.947] | 0.963 [0.852, 0.982] | 1.14 |
| C1-ltooff | 215.838 | 214.2 | 215.8 | 2.977 [2.926, 3.462] | 1.015 [0.996, 1.025] | 1.11 |
| C1-cpunative | 207.436 | 206.3 | 207.4 | 2.870 [2.801, 3.286] | 0.964 [0.953, 0.972] | 1.10 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 82.375 | 80.1 | 82.4 | 1.133 [1.126, 1.150] | 0.381 [0.332, 0.393] | 1.04 |
| C18-v2 | 72.558 | 70.6 | 72.6 | 1.000 [1.000, 1.000] | 0.339 [0.294, 0.344] | 1.07 |
| C23-v1 | 79.009 | 76.9 | 79.0 | 1.089 [1.077, 1.094] | 0.369 [0.318, 0.376] | 1.03 |
| C23-v2 | 73.178 | 71.1 | 73.2 | 1.007 [0.996, 1.017] | 0.340 [0.295, 0.348] | 1.02 |
| AA | 205.149 | 204.2 | 205.1 | 2.836 [2.802, 3.049] | 0.965 [0.935, 0.981] | 1.12 |

### json_parse (args 20000 55; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 378.270 | 375.5 | 378.3 | 6.905 [6.709, 7.239] | 1.000 [1.000, 1.000] | 1.06 |
| d918 | 547.162 | 543.5 | 547.2 | 9.890 [9.694, 10.087] | 1.445 [1.351, 1.471] | 1.01 |
| d918-thin | 532.644 | 528.9 | 532.6 | 9.612 [9.447, 9.907] | 1.406 [1.321, 1.431] | 1.02 |
| r8954 | 416.667 | 413.2 | 416.7 | 7.537 [7.283, 7.739] | 1.096 [1.025, 1.123] | 1.03 |
| r8954-thin | 407.358 | 402.6 | 407.4 | 7.340 [7.184, 7.614] | 1.072 [0.994, 1.121] | 1.04 |
| C1 | 362.654 | 361.4 | 362.7 | 6.713 [6.368, 6.813] | 0.967 [0.912, 1.002] | 1.09 |
| C1-ltooff | 393.534 | 390.8 | 393.5 | 7.207 [6.816, 7.609] | 1.049 [1.016, 1.060] | 1.07 |
| C1-cpunative | 373.387 | 371.2 | 373.4 | 6.871 [6.581, 7.312] | 0.989 [0.972, 1.016] | 1.08 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 65.114 | 62.9 | 65.1 | 1.177 [1.123, 1.230] | 0.173 [0.161, 0.177] | 1.09 |
| C18-v2 | 58.748 | 56.6 | 58.7 | 1.051 [0.965, 1.112] | 0.153 [0.142, 0.158] | 1.14 |
| C23-v1 | 65.377 | 62.7 | 65.4 | 1.179 [1.150, 1.204] | 0.171 [0.161, 0.177] | 1.07 |
| C23-v2 | 55.461 | 53.7 | 55.5 | 1.000 [1.000, 1.000] | 0.145 [0.138, 0.149] | 1.06 |
| AA | 367.195 | 364.5 | 367.2 | 6.703 [6.408, 6.883] | 0.962 [0.937, 0.979] | 1.08 |

### kmeans (args 100000 5; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 302.174 | 298.7 | 302.2 | 2.567 [2.513, 2.806] | 1.000 [1.000, 1.000] | 1.05 |
| d918 | 366.489 | 363.3 | 366.5 | 3.174 [3.150, 3.230] | 1.230 [1.141, 1.279] | 1.06 |
| d918-thin | 364.106 | 360.9 | 364.1 | 3.179 [3.141, 3.208] | 1.234 [1.129, 1.263] | 1.05 |
| r8954 | 300.320 | 296.6 | 300.3 | 2.663 [2.570, 2.689] | 1.003 [0.942, 1.059] | 1.08 |
| r8954-thin | 303.292 | 300.0 | 303.3 | 2.636 [2.583, 2.708] | 1.009 [0.927, 1.055] | 1.09 |
| C1 | 287.805 | 286.0 | 287.8 | 2.504 [2.433, 2.574] | 0.975 [0.888, 0.996] | 1.11 |
| C1-ltooff | 308.944 | 305.7 | 308.9 | 2.755 [2.555, 2.900] | 1.014 [1.001, 1.043] | 1.34 |
| C1-cpunative | 296.751 | 296.0 | 296.8 | 2.539 [2.470, 2.848] | 0.995 [0.973, 1.013] | 1.12 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 121.845 | 120.1 | 121.8 | 1.065 [1.047, 1.069] | 0.407 [0.381, 0.426] | 1.03 |
| C18-v2 | 122.769 | 121.1 | 122.8 | 1.062 [1.054, 1.070] | 0.411 [0.380, 0.424] | 1.04 |
| C23-v1 | 118.439 | 117.3 | 118.4 | 1.023 [1.020, 1.025] | 0.400 [0.364, 0.408] | 1.05 |
| C23-v2 | 115.397 | 114.1 | 115.4 | 1.000 [1.000, 1.000] | 0.390 [0.356, 0.398] | 1.04 |
| AA | 289.350 | 289.1 | 289.3 | 2.491 [2.443, 2.754] | 0.981 [0.930, 0.999] | 1.10 |

### knapsack (args 10000 500; E = C18-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 4462.473 | 4459.8 | 4462.5 | 92.312 [91.126, 94.952] | 1.000 [1.000, 1.000] | 1.08 |
| d918 | 6347.519 | 6343.0 | 6347.5 | 130.972 [128.404, 134.327] | 1.420 [1.405, 1.453] | 1.07 |
| d918-thin | 6375.180 | 6369.9 | 6375.2 | 132.509 [127.379, 136.580] | 1.435 [1.396, 1.475] | 1.08 |
| r8954 | 4709.395 | 4706.1 | 4709.4 | 98.128 [94.155, 99.640] | 1.046 [1.036, 1.085] | 1.10 |
| r8954-thin | 4651.539 | 4646.8 | 4651.5 | 95.988 [93.834, 97.795] | 1.035 [1.025, 1.054] | 1.08 |
| C1 | 4456.867 | 4453.6 | 4456.9 | 90.948 [89.609, 96.185] | 0.987 [0.974, 1.034] | 1.12 |
| C1-ltooff | 4437.464 | 4433.1 | 4437.5 | 90.412 [89.074, 93.657] | 0.984 [0.969, 1.008] | 1.08 |
| C1-cpunative | 4498.648 | 4496.3 | 4498.6 | 92.636 [89.797, 94.521] | 1.003 [0.979, 1.017] | 1.10 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 183.754 | 183.2 | 183.8 | 3.781 [3.702, 3.910] | 0.041 [0.040, 0.043] | 1.08 |
| C18-v2 | 48.663 | 48.3 | 48.7 | 1.000 [1.000, 1.000] | 0.011 [0.011, 0.011] | 1.11 |
| C23-v1 | 202.903 | 201.7 | 202.9 | 4.146 [4.082, 4.286] | 0.045 [0.044, 0.046] | 1.06 |
| C23-v2 | 49.028 | 48.5 | 49.0 | 1.007 [0.989, 1.018] | 0.011 [0.011, 0.011] | 1.09 |
| C18-loop | = C18-v1 | | | | | |
| C23-loop | = C23-v1 | | | | | |
| AA | 4498.164 | 4495.5 | 4498.2 | 91.977 [90.103, 94.568] | 1.003 [0.982, 1.026] | 1.08 |

### merge_sort (args 200000 3; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 156.784 | 154.6 | 156.8 | 6.016 [5.948, 6.103] | 1.000 [1.000, 1.000] | 1.13 |
| d918 | 205.119 | 202.4 | 205.1 | 7.922 [7.867, 8.062] | 1.318 [1.271, 1.346] | 1.09 |
| d918-thin | 205.589 | 201.7 | 205.6 | 7.930 [7.808, 8.052] | 1.321 [1.280, 1.342] | 1.06 |
| r8954 | 166.572 | 161.1 | 166.6 | 6.379 [6.295, 6.439] | 1.060 [1.037, 1.067] | 1.06 |
| r8954-thin | 165.454 | 161.6 | 165.5 | 6.320 [6.285, 6.497] | 1.058 [1.031, 1.068] | 1.05 |
| C1 | 154.478 | 151.8 | 154.5 | 5.939 [5.880, 6.063] | 0.990 [0.965, 1.014] | 1.32 |
| C1-ltooff | 155.776 | 153.4 | 155.8 | 6.008 [5.901, 6.132] | 0.999 [0.975, 1.021] | 1.06 |
| C1-cpunative | 155.361 | 152.3 | 155.4 | 5.940 [5.876, 6.018] | 0.990 [0.972, 1.005] | 1.07 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 26.483 | 24.6 | 26.5 | 1.011 [1.000, 1.027] | 0.168 [0.165, 0.172] | 1.08 |
| C18-v2 | 26.416 | 25.1 | 26.4 | 1.009 [1.005, 1.016] | 0.168 [0.165, 0.170] | 1.07 |
| C23-v1 | 26.133 | 24.9 | 26.1 | 1.000 [1.000, 1.000] | 0.166 [0.164, 0.168] | 1.05 |
| C23-v2 | 26.245 | 25.0 | 26.2 | 1.006 [0.994, 1.023] | 0.168 [0.164, 0.169] | 1.03 |
| AA | 155.634 | 153.9 | 155.6 | 5.941 [5.887, 6.079] | 0.993 [0.976, 1.008] | 1.10 |

### order_report (args 100000 100; E = C18-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 306.112 | 304.4 | 306.1 | 17.328 [16.497, 19.860] | 1.000 [1.000, 1.000] | 1.17 |
| d918 | 343.221 | 338.5 | 343.2 | 19.773 [18.951, 20.391] | 1.118 [1.002, 1.152] | 1.06 |
| d918-thin | 341.566 | 336.4 | 341.6 | 19.567 [18.701, 20.090] | 1.100 [0.983, 1.166] | 1.05 |
| r8954 | 321.877 | 317.6 | 321.9 | 18.422 [17.688, 18.745] | 1.036 [0.912, 1.083] | 1.04 |
| r8954-thin | 318.682 | 313.8 | 318.7 | 18.270 [17.292, 18.544] | 1.021 [0.896, 1.087] | 1.03 |
| C1 | 315.080 | 314.0 | 315.1 | 17.820 [17.280, 20.284] | 1.041 [0.887, 1.059] | 1.14 |
| C1-ltooff | 318.350 | 316.1 | 318.4 | 18.384 [17.233, 20.823] | 1.040 [1.024, 1.063] | 1.18 |
| C1-cpunative | 325.815 | 322.6 | 325.8 | 18.825 [17.694, 21.139] | 1.063 [1.030, 1.093] | 1.10 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 17.437 | 16.3 | 17.4 | 1.000 [1.000, 1.000] | 0.058 [0.050, 0.061] | 1.11 |
| C18-v2 | 19.504 | 18.3 | 19.5 | 1.123 [1.108, 1.135] | 0.064 [0.056, 0.067] | 1.27 |
| C23-v1 | 19.063 | 18.0 | 19.1 | 1.091 [1.060, 1.129] | 0.062 [0.055, 0.064] | 1.04 |
| C23-v2 | 25.122 | 23.8 | 25.1 | 1.436 [1.366, 1.485] | 0.083 [0.073, 0.085] | 1.24 |
| AA | 318.642 | 316.4 | 318.6 | 18.054 [17.378, 18.879] | 1.041 [0.994, 1.066] | 1.16 |

### poly_eval (args 100000 83; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 312.450 | 310.7 | 312.4 | 15.533 [14.861, 16.850] | 1.000 [1.000, 1.000] | 1.11 |
| d918 | 519.491 | 515.3 | 519.5 | 25.969 [25.270, 26.535] | 1.655 [1.534, 1.754] | 1.09 |
| d918-thin | 502.724 | 499.6 | 502.7 | 25.226 [24.114, 26.131] | 1.640 [1.488, 1.718] | 1.10 |
| r8954 | 301.846 | 299.0 | 301.8 | 15.037 [14.943, 15.369] | 0.994 [0.899, 1.020] | 1.07 |
| r8954-thin | 303.247 | 299.9 | 303.2 | 15.220 [14.924, 15.412] | 0.997 [0.909, 1.028] | 1.07 |
| C1 | 295.967 | 294.7 | 296.0 | 14.965 [14.587, 15.860] | 0.980 [0.934, 0.997] | 1.10 |
| C1-ltooff | 302.702 | 300.5 | 302.7 | 15.200 [14.993, 17.182] | 1.014 [1.003, 1.033] | 1.11 |
| C1-cpunative | 299.879 | 298.6 | 299.9 | 15.010 [14.667, 16.603] | 0.985 [0.965, 0.995] | 1.11 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 36.824 | 35.9 | 36.8 | 1.865 [1.836, 1.871] | 0.120 [0.110, 0.124] | 1.02 |
| C18-v2 | 135.343 | 134.9 | 135.3 | 6.781 [6.703, 7.001] | 0.440 [0.400, 0.470] | 1.06 |
| C23-v1 | 36.585 | 35.6 | 36.6 | 1.847 [1.822, 1.863] | 0.120 [0.109, 0.124] | 1.03 |
| C23-v2 | 19.863 | 19.2 | 19.9 | 1.000 [1.000, 1.000] | 0.064 [0.059, 0.067] | 1.03 |
| AA | 295.121 | 292.5 | 295.1 | 14.767 [14.597, 16.469] | 0.983 [0.921, 0.996] | 1.08 |

### prefix_sums (args 200000 143; E = C18-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 269.754 | 266.9 | 269.8 | 6.064 [5.804, 7.107] | 1.000 [1.000, 1.000] | 1.24 |
| d918 | 374.051 | 370.3 | 374.1 | 8.402 [8.134, 8.522] | 1.353 [1.182, 1.431] | 1.04 |
| d918-thin | 320.466 | 317.0 | 320.5 | 7.148 [6.868, 7.377] | 1.166 [1.007, 1.216] | 1.03 |
| r8954 | 279.552 | 276.8 | 279.6 | 6.267 [6.095, 6.445] | 1.007 [0.871, 1.075] | 1.07 |
| r8954-thin | 271.002 | 268.6 | 271.0 | 6.090 [5.742, 6.273] | 0.986 [0.864, 1.035] | 1.08 |
| C1 | 178.952 | 177.7 | 179.0 | 4.045 [3.930, 4.316] | 0.667 [0.604, 0.698] | 1.19 |
| C1-ltooff | 193.605 | 190.9 | 193.6 | 4.297 [4.077, 4.953] | 0.702 [0.677, 0.734] | 1.17 |
| C1-cpunative | 196.846 | 194.0 | 196.8 | 4.158 [3.964, 4.903] | 0.686 [0.663, 0.706] | 1.12 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 97.814 | 96.1 | 97.8 | 2.197 [2.155, 2.240] | 0.357 [0.314, 0.371] | 1.08 |
| C18-v2 | 44.223 | 43.1 | 44.2 | 1.000 [1.000, 1.000] | 0.165 [0.141, 0.172] | 1.20 |
| C23-v1 | 98.803 | 98.1 | 98.8 | 2.233 [2.173, 2.258] | 0.363 [0.319, 0.371] | 1.08 |
| C23-v2 | 44.598 | 43.0 | 44.6 | 1.004 [0.960, 1.020] | 0.163 [0.142, 0.168] | 1.07 |
| AA | 183.819 | 182.6 | 183.8 | 4.098 [4.024, 4.342] | 0.681 [0.645, 0.723] | 1.33 |

### priority_queue (args 200000 2; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 160.802 | 158.2 | 160.8 | 8.596 [8.275, 10.234] | 1.000 [1.000, 1.000] | 1.19 |
| d918 | 241.965 | 238.3 | 242.0 | 13.005 [12.576, 13.213] | 1.528 [1.293, 1.564] | 1.25 |
| d918-thin | 241.169 | 237.0 | 241.2 | 12.871 [12.566, 13.084] | 1.484 [1.279, 1.555] | 1.05 |
| r8954 | 169.103 | 165.1 | 169.1 | 8.955 [8.862, 9.315] | 1.033 [0.879, 1.092] | 1.04 |
| r8954-thin | 168.569 | 164.7 | 168.6 | 8.995 [8.791, 9.174] | 1.024 [0.873, 1.090] | 1.06 |
| C1 | 155.846 | 154.1 | 155.8 | 8.284 [8.040, 8.727] | 0.976 [0.828, 1.035] | 1.25 |
| C1-ltooff | 161.501 | 159.8 | 161.5 | 8.691 [8.217, 10.273] | 0.995 [0.981, 1.013] | 1.20 |
| C1-cpunative | 159.706 | 157.0 | 159.7 | 8.647 [8.159, 10.217] | 0.996 [0.975, 1.048] | 1.25 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 28.156 | 27.0 | 28.2 | 1.499 [1.467, 1.526] | 0.174 [0.149, 0.180] | 1.06 |
| C18-v2 | 27.706 | 27.1 | 27.7 | 1.493 [1.458, 1.573] | 0.170 [0.144, 0.178] | 1.11 |
| C23-v1 | 19.239 | 19.0 | 19.2 | 1.031 [1.020, 1.049] | 0.119 [0.101, 0.126] | 1.04 |
| C23-v2 | 18.565 | 18.0 | 18.6 | 1.000 [1.000, 1.000] | 0.116 [0.098, 0.121] | 1.05 |
| AA | 153.568 | 151.9 | 153.6 | 8.274 [7.977, 9.760] | 0.971 [0.930, 1.013] | 1.21 |

### records (args 100000 150; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 143.294 | 141.6 | 143.3 | 8.842 [8.460, 11.552] | 1.000 [1.000, 1.000] | 1.24 |
| d918 | 199.917 | 195.8 | 199.9 | 12.294 [12.017, 12.478] | 1.401 [1.026, 1.456] | 1.02 |
| d918-thin | 200.590 | 197.2 | 200.6 | 12.185 [11.983, 12.447] | 1.392 [1.031, 1.437] | 1.02 |
| r8954 | 142.948 | 139.2 | 142.9 | 8.718 [8.617, 8.889] | 0.997 [0.737, 1.028] | 1.03 |
| r8954-thin | 142.387 | 138.5 | 142.4 | 8.692 [8.526, 8.844] | 0.987 [0.738, 1.023] | 1.03 |
| C1 | 141.933 | 140.7 | 141.9 | 8.730 [8.423, 9.357] | 1.011 [0.781, 1.041] | 1.23 |
| C1-ltooff | 141.209 | 139.0 | 141.2 | 8.670 [8.323, 11.164] | 0.985 [0.938, 1.002] | 1.22 |
| C1-cpunative | 155.156 | 153.6 | 155.2 | 9.636 [9.011, 11.936] | 1.050 [1.025, 1.075] | 1.17 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 23.433 | 22.8 | 23.4 | 1.441 [1.409, 1.503] | 0.161 [0.121, 0.171] | 1.06 |
| C18-v2 | 26.486 | 25.4 | 26.5 | 1.611 [1.583, 1.652] | 0.184 [0.136, 0.191] | 1.04 |
| C23-v1 | 22.590 | 21.5 | 22.6 | 1.376 [1.347, 1.407] | 0.157 [0.116, 0.163] | 1.03 |
| C23-v2 | 16.255 | 15.5 | 16.3 | 1.000 [1.000, 1.000] | 0.113 [0.087, 0.118] | 1.05 |
| AA | 143.478 | 142.8 | 143.5 | 8.898 [8.633, 11.377] | 1.013 [0.951, 1.072] | 1.25 |

### rle (args 1000000 48; E = C18-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 225.693 | 224.3 | 225.7 | 4.254 [4.039, 4.867] | 1.000 [1.000, 1.000] | 1.17 |
| d918 | 306.009 | 301.0 | 306.0 | 5.621 [5.493, 5.777] | 1.335 [1.152, 1.373] | 1.03 |
| d918-thin | 289.970 | 286.7 | 290.0 | 5.302 [5.265, 5.456] | 1.262 [1.080, 1.302] | 1.08 |
| r8954 | 246.094 | 242.3 | 246.1 | 4.572 [4.450, 4.618] | 1.090 [0.915, 1.135] | 1.03 |
| r8954-thin | 244.226 | 240.0 | 244.2 | 4.505 [4.421, 4.568] | 1.074 [0.916, 1.127] | 1.02 |
| C1 | 222.655 | 221.4 | 222.7 | 4.140 [4.006, 4.334] | 0.975 [0.851, 0.988] | 1.12 |
| C1-ltooff | 245.921 | 244.0 | 245.9 | 4.574 [4.286, 5.130] | 1.053 [1.019, 1.093] | 1.16 |
| C1-cpunative | 235.133 | 231.5 | 235.1 | 4.446 [4.184, 5.118] | 1.038 [0.998, 1.056] | 1.14 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 54.666 | 53.5 | 54.7 | 1.014 [1.000, 1.027] | 0.244 [0.205, 0.248] | 1.11 |
| C18-v2 | 54.223 | 53.2 | 54.2 | 1.000 [1.000, 1.000] | 0.235 [0.205, 0.248] | 1.04 |
| C23-v1 | 56.957 | 56.1 | 57.0 | 1.044 [1.022, 1.082] | 0.249 [0.214, 0.261] | 1.09 |
| C23-v2 | 57.389 | 56.7 | 57.4 | 1.044 [1.030, 1.079] | 0.255 [0.216, 0.261] | 1.12 |
| AA | 221.973 | 219.9 | 222.0 | 4.119 [4.002, 4.713] | 0.976 [0.939, 0.995] | 1.11 |

### state_monad (args 1000000 195; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 3183.466 | 3182.1 | 3183.5 | 120.381 [116.476, 122.118] | 1.000 [1.000, 1.000] | 1.05 |
| d918 | 4014.742 | 4012.2 | 4014.7 | 150.433 [149.704, 152.378] | 1.252 [1.244, 1.289] | 1.05 |
| d918-thin | 3924.879 | 3920.8 | 3924.9 | 146.650 [141.154, 150.232] | 1.245 [1.186, 1.270] | 1.30 |
| r8954 | 3900.326 | 3896.3 | 3900.3 | 147.019 [141.021, 150.105] | 1.211 [1.173, 1.271] | 1.12 |
| r8954-thin | 3695.085 | 3691.6 | 3695.1 | 138.020 [125.850, 162.541] | 1.194 [1.080, 1.317] | 1.34 |
| C1 | 1675.875 | 1673.6 | 1675.9 | 63.649 [60.555, 72.281] | 0.527 [0.504, 0.593] | 1.27 |
| C1-ltooff | 1614.604 | 1613.3 | 1614.6 | 59.602 [56.780, 62.387] | 0.511 [0.475, 0.528] | 1.21 |
| C1-cpunative | 1764.307 | 1763.4 | 1764.3 | 67.137 [63.533, 72.733] | 0.559 [0.526, 0.605] | 1.32 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 144.336 | 143.4 | 144.3 | 5.423 [5.356, 5.479] | 0.045 [0.045, 0.046] | 1.02 |
| C18-v2 | 45.716 | 45.3 | 45.7 | 1.726 [1.698, 1.756] | 0.014 [0.014, 0.015] | 1.08 |
| C23-v1 | 183.146 | 182.0 | 183.1 | 6.858 [6.509, 7.034] | 0.057 [0.055, 0.059] | 1.12 |
| C23-v2 | 26.591 | 26.2 | 26.6 | 1.000 [1.000, 1.000] | 0.008 [0.008, 0.009] | 1.05 |
| C18-loop | = C18-v1 | | | | | |
| C23-loop | = C23-v1 | | | | | |
| AA | 1682.261 | 1680.2 | 1682.3 | 62.980 [60.963, 70.458] | 0.528 [0.513, 0.598] | 1.30 |

### string_builder (args 100000 79; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 291.083 | 287.9 | 291.1 | 1.917 [1.825, 2.093] | 1.000 [1.000, 1.000] | 1.13 |
| d918 | 307.580 | 302.9 | 307.6 | 2.029 [2.017, 2.059] | 1.054 [0.985, 1.116] | 1.05 |
| d918-thin | 305.745 | 301.6 | 305.7 | 2.004 [1.973, 2.030] | 1.047 [0.975, 1.105] | 1.04 |
| r8954 | 306.632 | 301.4 | 306.6 | 2.009 [1.987, 2.041] | 1.043 [0.947, 1.122] | 1.03 |
| r8954-thin | 307.857 | 304.9 | 307.9 | 2.009 [1.998, 2.027] | 1.051 [0.975, 1.111] | 1.03 |
| C1 | 288.400 | 286.6 | 288.4 | 1.893 [1.854, 1.932] | 1.006 [0.959, 1.039] | 1.10 |
| C1-ltooff | 299.595 | 297.4 | 299.6 | 1.983 [1.910, 2.187] | 1.052 [1.032, 1.068] | 1.08 |
| C1-cpunative | 296.394 | 293.7 | 296.4 | 1.950 [1.855, 2.075] | 1.017 [0.964, 1.052] | 1.04 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 153.641 | 152.0 | 153.6 | 1.009 [1.005, 1.020] | 0.531 [0.485, 0.552] | 1.02 |
| C18-v2 | 294.384 | 293.0 | 294.4 | 1.939 [1.930, 1.952] | 1.012 [0.936, 1.070] | 1.03 |
| C23-v1 | 152.069 | 151.4 | 152.1 | 1.000 [1.000, 1.000] | 0.522 [0.478, 0.548] | 1.02 |
| C23-v2 | 292.194 | 290.5 | 292.2 | 1.919 [1.909, 1.926] | 0.995 [0.916, 1.066] | 1.03 |
| AA | 290.837 | 288.1 | 290.8 | 1.898 [1.869, 2.023] | 1.035 [0.967, 1.049] | 1.08 |

### text_format (args 20000 25; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 268.291 | 267.2 | 268.3 | 17.635 [17.186, 18.987] | 1.000 [1.000, 1.000] | 1.10 |
| d918 | 281.910 | 279.0 | 281.9 | 18.391 [18.249, 18.546] | 1.045 [0.954, 1.073] | 1.04 |
| d918-thin | 282.762 | 279.8 | 282.8 | 18.414 [18.154, 18.525] | 1.047 [0.957, 1.082] | 1.01 |
| r8954 | 277.760 | 274.0 | 277.8 | 18.159 [18.001, 18.247] | 1.029 [0.927, 1.062] | 1.03 |
| r8954-thin | 277.804 | 275.2 | 277.8 | 18.075 [17.797, 18.409] | 1.021 [0.937, 1.073] | 1.03 |
| C1 | 263.235 | 262.9 | 263.2 | 17.301 [16.666, 17.570] | 0.994 [0.916, 1.019] | 1.12 |
| C1-ltooff | 274.211 | 273.1 | 274.2 | 17.871 [17.475, 18.939] | 1.010 [0.987, 1.039] | 1.09 |
| C1-cpunative | 265.057 | 263.5 | 265.1 | 17.240 [16.937, 18.334] | 0.977 [0.955, 0.995] | 1.09 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 15.596 | 15.3 | 15.6 | 1.015 [1.009, 1.028] | 0.058 [0.054, 0.059] | 1.05 |
| C18-v2 | 53.522 | 53.4 | 53.5 | 3.513 [3.426, 3.543] | 0.201 [0.182, 0.205] | 1.02 |
| C23-v1 | 15.255 | 15.1 | 15.3 | 1.000 [1.000, 1.000] | 0.057 [0.053, 0.058] | 1.06 |
| C23-v2 | 53.944 | 53.4 | 53.9 | 3.522 [3.498, 3.547] | 0.200 [0.185, 0.206] | 1.02 |
| AA | 266.456 | 265.1 | 266.5 | 17.414 [17.112, 17.876] | 0.991 [0.965, 1.016] | 1.10 |

### union_find (args 300000 7; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 119.286 | 118.2 | 119.3 | 3.647 [3.508, 4.124] | 1.000 [1.000, 1.000] | 1.19 |
| d918 | 138.290 | 135.1 | 138.3 | 4.306 [4.222, 4.372] | 1.193 [1.019, 1.228] | 1.04 |
| d918-thin | 137.445 | 134.1 | 137.4 | 4.223 [4.178, 4.341] | 1.171 [1.011, 1.202] | 1.11 |
| r8954 | 119.669 | 117.0 | 119.7 | 3.721 [3.665, 3.826] | 1.020 [0.894, 1.058] | 1.04 |
| r8954-thin | 120.209 | 116.6 | 120.2 | 3.712 [3.640, 3.803] | 1.007 [0.908, 1.061] | 1.10 |
| C1 | 116.856 | 115.2 | 116.9 | 3.588 [3.403, 3.934] | 0.994 [0.897, 1.056] | 1.29 |
| C1-ltooff | 119.980 | 118.3 | 120.0 | 3.752 [3.448, 4.356] | 1.001 [0.966, 1.045] | 1.17 |
| C1-cpunative | 120.085 | 118.4 | 120.1 | 3.641 [3.527, 4.343] | 1.018 [0.969, 1.053] | 1.12 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 32.191 | 31.5 | 32.2 | 0.999 [0.992, 1.014] | 0.273 [0.242, 0.291] | 1.06 |
| C18-v2 | 33.973 | 33.1 | 34.0 | 1.054 [1.045, 1.063] | 0.289 [0.254, 0.307] | 1.06 |
| C23-v1 | 32.184 | 31.7 | 32.2 | 1.000 [1.000, 1.000] | 0.274 [0.242, 0.285] | 1.05 |
| C23-v2 | 34.372 | 33.4 | 34.4 | 1.063 [1.055, 1.077] | 0.295 [0.255, 0.302] | 1.04 |
| AA | 122.744 | 121.3 | 122.7 | 3.715 [3.627, 4.284] | 1.048 [0.939, 1.083] | 1.21 |

### utf8_decode (args 500000 27; E = C18-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 242.964 | 240.8 | 243.0 | 20.262 [18.717, 22.753] | 1.000 [1.000, 1.000] | 1.05 |
| d918 | 305.454 | 301.0 | 305.5 | 25.465 [25.099, 26.521] | 1.244 [1.155, 1.338] | 1.05 |
| d918-thin | 304.418 | 302.2 | 304.4 | 25.553 [25.068, 26.721] | 1.254 [1.148, 1.348] | 1.04 |
| r8954 | 250.588 | 246.6 | 250.6 | 20.781 [20.422, 21.719] | 1.059 [0.961, 1.105] | 1.14 |
| r8954-thin | 250.609 | 246.4 | 250.6 | 20.879 [20.598, 21.717] | 1.040 [0.946, 1.116] | 1.28 |
| C1 | 228.636 | 226.6 | 228.6 | 19.453 [18.821, 21.502] | 0.984 [0.923, 1.001] | 1.12 |
| C1-ltooff | 238.448 | 236.2 | 238.4 | 19.889 [19.207, 22.515] | 0.995 [0.977, 1.026] | 1.08 |
| C1-cpunative | 229.518 | 227.3 | 229.5 | 19.717 [18.640, 23.042] | 0.998 [0.979, 1.009] | 1.24 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 11.867 | 11.6 | 11.9 | 1.000 [1.000, 1.000] | 0.049 [0.044, 0.053] | 1.07 |
| C18-v2 | 16.985 | 16.0 | 17.0 | 1.432 [1.394, 1.462] | 0.070 [0.064, 0.075] | 1.03 |
| C23-v1 | 11.975 | 11.3 | 12.0 | 0.993 [0.958, 1.042] | 0.048 [0.046, 0.051] | 1.05 |
| C23-v2 | 17.096 | 16.6 | 17.1 | 1.441 [1.406, 1.496] | 0.070 [0.065, 0.076] | 1.03 |
| AA | 226.376 | 225.0 | 226.4 | 19.260 [18.621, 22.417] | 0.981 [0.964, 1.006] | 1.13 |

### wordcount (args 100000 27; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 258.110 | 256.0 | 258.1 | 8.945 [8.539, 10.048] | 1.000 [1.000, 1.000] | 1.19 |
| d918 | 264.399 | 259.2 | 264.4 | 9.694 [9.589, 9.749] | 1.072 [0.952, 1.131] | 1.04 |
| d918-thin | 263.275 | 258.2 | 263.3 | 9.639 [9.324, 9.831] | 1.037 [0.967, 1.141] | 1.06 |
| r8954 | 252.932 | 249.7 | 252.9 | 9.314 [8.834, 9.381] | 0.986 [0.918, 1.094] | 1.03 |
| r8954-thin | 256.472 | 252.6 | 256.5 | 9.340 [8.826, 9.581] | 1.004 [0.929, 1.097] | 1.04 |
| C1 | 236.099 | 233.9 | 236.1 | 8.680 [8.467, 9.197] | 0.996 [0.869, 1.029] | 1.11 |
| C1-ltooff | 266.549 | 264.0 | 266.5 | 9.378 [8.830, 9.966] | 1.031 [0.973, 1.049] | 1.12 |
| C1-cpunative | 259.019 | 255.4 | 259.0 | 8.867 [8.607, 10.258] | 0.993 [0.969, 1.031] | 1.22 |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| C18-v1 | 27.361 | 26.1 | 27.4 | 0.982 [0.975, 1.011] | 0.107 [0.098, 0.115] | 1.09 |
| C18-v2 | 32.097 | 31.8 | 32.1 | 1.186 [1.174, 1.193] | 0.132 [0.115, 0.139] | 1.09 |
| C23-v1 | 27.149 | 26.8 | 27.1 | 1.000 [1.000, 1.000] | 0.112 [0.100, 0.117] | 1.09 |
| C23-v2 | 32.522 | 31.6 | 32.5 | 1.178 [1.162, 1.202] | 0.129 [0.114, 0.139] | 1.08 |
| AA | 239.332 | 237.6 | 239.3 | 8.716 [8.551, 9.261] | 0.983 [0.922, 1.024] | 1.18 |

### nb_divisor_sum/small (args 1000000 8; E = expert)

No ratio against E: E's time is multiplied by 1.77 and then 1.59 when the work is doubled twice.

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 9.722 | 13.8 | 14.4 | left out | 1.000 [1.000, 1.000] | 1.08 |
| d918 | 10.087 | 13.7 | 15.9 | left out | 1.039 [1.035, 1.042] | 1.01 |
| d918-thin | 10.123 | 13.1 | 15.7 | left out | 1.045 [1.036, 1.056] | 1.03 |
| r8954 | 10.076 | 12.8 | 15.6 | left out | 1.039 [1.033, 1.042] | 1.10 |
| r8954-thin | 10.086 | 12.6 | 15.6 | left out | 1.039 [1.033, 1.045] | 1.10 |
| C1 | 9.639 | 12.3 | 13.5 | left out | 0.993 [0.989, 0.997] | 1.01 |
| C1-ltooff | 9.631 | 12.5 | 14.1 | left out | 0.992 [0.990, 0.994] | 1.01 |
| C1-cpunative | 9.629 | 12.9 | 13.5 | left out | 0.992 [0.990, 0.993] | 1.01 |
| C1-dataflow | = C1 | | | | | |
| C2 | 9.630 | 13.0 | 13.4 | left out | 0.991 [0.990, 0.992] | 1.01 |
| C2-ltooff | = C2 | | | | | |
| C2-cpunative | 9.643 | 12.9 | 13.6 | left out | 0.991 [0.990, 0.993] | 1.01 |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C2 | | | | | |
| D2-ltooff | = C2 | | | | | |
| D2-cpunative | = C2-cpunative | | | | | |
| expert | 0.001 | 0.3 | 0.5 | left out | 0.000 [0.000, 0.000] | 1.53 |
| AA | 9.645 | 12.9 | 13.3 | left out | 0.993 [0.991, 0.997] | 1.01 |

### nb_walsh_hadamard/small (args 1024 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 12.752 | 17.3 | 17.4 | 10145.802 [9644.005, 10388.377] | 1.000 [1.000, 1.000] | 1.06 |
| d918 | 15.925 | 19.4 | 22.3 | 12626.348 [12135.089, 13343.555] | 1.242 [1.196, 1.350] | 1.11 |
| d918-thin | 15.745 | 18.7 | 21.8 | 12568.243 [11891.290, 12765.759] | 1.232 [1.183, 1.277] | 1.07 |
| r8954 | 12.933 | 16.5 | 18.5 | 10198.071 [9900.284, 10363.902] | 1.013 [0.981, 1.029] | 1.04 |
| r8954-thin | 13.304 | 17.0 | 19.1 | 10279.164 [9836.888, 11278.360] | 1.024 [0.940, 1.124] | 1.17 |
| C1 | 8.083 | 10.5 | 11.4 | 6424.417 [6168.556, 6528.614] | 0.633 [0.606, 0.640] | 1.16 |
| C1-ltooff | 8.106 | 11.3 | 11.5 | 6473.597 [6291.678, 6581.785] | 0.636 [0.614, 0.644] | 1.16 |
| C1-cpunative | 1.426 | 3.6 | 3.9 | 1124.466 [1087.137, 1145.522] | 0.111 [0.107, 0.113] | 1.01 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.001 | 0.4 | 0.5 | 1.000 [1.000, 1.000] | 0.000 [0.000, 0.000] | 1.11 |
| AA | 8.088 | 10.4 | 11.3 | 6398.150 [6161.484, 6497.187] | 0.635 [0.609, 0.639] | 1.00 |

### nb_max_subarray/small (args 2000 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 11.904 | 16.0 | 16.2 | 8626.964 [8470.785, 8737.871] | 1.000 [1.000, 1.000] | 1.01 |
| d918 | 17.645 | 21.4 | 24.9 | 12749.975 [12611.371, 12937.718] | 1.480 [1.463, 1.490] | 1.02 |
| d918-thin | 17.693 | 22.4 | 24.9 | 12740.906 [12570.666, 12913.569] | 1.484 [1.471, 1.493] | 1.01 |
| r8954 | 11.958 | 15.6 | 18.3 | 8616.932 [8518.241, 8781.017] | 1.005 [0.992, 1.009] | 1.01 |
| r8954-thin | 11.944 | 15.2 | 18.1 | 8638.084 [8519.008, 8723.360] | 1.004 [0.996, 1.007] | 1.01 |
| C1 | 9.672 | 13.2 | 13.6 | 6974.676 [6894.561, 7097.748] | 0.812 [0.808, 0.814] | 1.01 |
| C1-ltooff | 9.686 | 13.3 | 13.8 | 6990.204 [6876.298, 7092.171] | 0.811 [0.807, 0.815] | 1.02 |
| C1-cpunative | 5.088 | 8.3 | 8.5 | 3667.441 [3627.408, 3726.767] | 0.427 [0.425, 0.429] | 1.01 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.001 | 0.5 | 0.7 | 1.000 [1.000, 1.000] | 0.000 [0.000, 0.000] | 3.53 |
| AA | 9.687 | 12.4 | 13.5 | 6987.175 [6873.759, 7082.176] | 0.812 [0.808, 0.817] | 1.01 |

### nb_pipeline/small (args 100000 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 4.080 | 12.1 | 14.2 | 126.848 [122.931, 129.530] | 1.000 [1.000, 1.000] | 1.28 |
| d918 | 5.330 | 15.0 | 18.4 | 166.200 [161.962, 170.880] | 1.330 [1.275, 1.352] | 1.11 |
| d918-thin | 5.312 | 15.4 | 18.4 | 165.487 [160.515, 171.033] | 1.328 [1.268, 1.359] | 1.08 |
| r8954 | 4.341 | 13.4 | 16.7 | 135.527 [124.654, 136.763] | 1.061 [0.993, 1.124] | 1.21 |
| r8954-thin | 4.312 | 14.2 | 17.0 | 129.268 [126.772, 143.719] | 1.061 [0.983, 1.164] | 1.17 |
| C1 | 3.961 | 11.9 | 13.4 | 123.114 [116.810, 134.680] | 0.961 [0.912, 1.065] | 1.25 |
| C1-ltooff | 3.987 | 12.2 | 13.7 | 124.255 [116.513, 128.903] | 1.004 [0.948, 1.038] | 1.26 |
| C1-cpunative | 3.961 | 12.0 | 13.7 | 122.032 [118.662, 126.768] | 0.975 [0.933, 1.014] | 1.18 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.032 | 0.4 | 0.9 | 1.000 [1.000, 1.000] | 0.008 [0.008, 0.008] | 1.18 |
| AA | 3.936 | 12.0 | 13.3 | 120.369 [117.718, 126.336] | 0.976 [0.921, 1.021] | 1.17 |

### nb_pipeline/large (args 16777216 3; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 203.945 | 639.9 | 667.5 | 63.129 [59.319, 65.585] | 1.000 [1.000, 1.000] | 1.10 |
| d918 | 263.223 | 803.2 | 849.5 | 81.632 [76.767, 89.528] | 1.282 [1.246, 1.406] | 1.15 |
| d918-thin | 257.566 | 791.1 | 819.5 | 79.506 [77.726, 80.273] | 1.263 [1.244, 1.323] | 1.10 |
| r8954 | 208.885 | 710.3 | 737.2 | 63.954 [61.344, 67.948] | 1.026 [0.992, 1.069] | 1.17 |
| r8954-thin | 199.191 | 701.3 | 729.7 | 61.840 [59.015, 64.304] | 0.986 [0.972, 1.032] | 1.10 |
| C1 | 195.888 | 634.6 | 658.1 | 60.513 [57.598, 62.595] | 0.954 [0.940, 0.993] | 1.16 |
| C1-ltooff | 199.518 | 634.8 | 666.9 | 60.740 [58.625, 67.710] | 0.991 [0.944, 1.044] | 1.13 |
| C1-cpunative | 195.815 | 637.5 | 667.0 | 59.858 [58.985, 62.227] | 0.968 [0.940, 1.011] | 1.07 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 3.259 | 10.9 | 15.0 | 1.000 [1.000, 1.000] | 0.016 [0.015, 0.017] | 1.12 |
| AA | 197.136 | 634.0 | 676.4 | 61.446 [58.997, 67.524] | 0.972 [0.938, 1.120] | 1.25 |

### nb_chacha20/small (args 16384 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 1.277 | 4.5 | 4.7 | 91.598 [90.001, 92.329] | 1.000 [1.000, 1.000] | 1.06 |
| d918 | 2.129 | 5.4 | 7.8 | 152.403 [150.552, 155.199] | 1.673 [1.650, 1.723] | 1.04 |
| d918-thin | 2.106 | 5.2 | 7.4 | 150.839 [148.698, 153.197] | 1.647 [1.625, 1.682] | 1.02 |
| r8954 | 1.031 | 3.9 | 6.2 | 74.348 [72.721, 75.568] | 0.802 [0.795, 0.832] | 1.02 |
| r8954-thin | 1.008 | 4.0 | 6.1 | 71.566 [70.496, 74.717] | 0.787 [0.768, 0.816] | 1.07 |
| C1 | 0.804 | 3.0 | 4.0 | 57.848 [56.932, 61.010] | 0.636 [0.618, 0.673] | 1.08 |
| C1-ltooff | 0.819 | 3.5 | 4.1 | 59.008 [58.008, 60.217] | 0.645 [0.623, 0.654] | 1.07 |
| C1-cpunative | 0.856 | 4.1 | 4.4 | 61.349 [60.444, 62.899] | 0.675 [0.662, 0.686] | 1.04 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.014 | 0.5 | 0.7 | 1.000 [1.000, 1.000] | 0.011 [0.011, 0.011] | 1.03 |
| AA | 0.798 | 2.9 | 3.9 | 57.845 [56.371, 59.373] | 0.629 [0.616, 0.646] | 1.05 |

### nb_chacha20/large (args 67108864 3; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 1499.247 | 3852.9 | 3907.8 | 91.310 [89.570, 92.564] | 1.000 [1.000, 1.000] | 1.07 |
| d918 | 2479.938 | 5578.5 | 5628.6 | 151.133 [149.393, 152.637] | 1.650 [1.629, 1.689] | 1.02 |
| d918-thin | 2453.321 | 5556.8 | 5595.5 | 149.311 [148.387, 150.953] | 1.646 [1.612, 1.672] | 1.06 |
| r8954 | 1200.552 | 3539.0 | 3569.9 | 72.982 [72.040, 74.712] | 0.792 [0.783, 0.834] | 1.07 |
| r8954-thin | 1157.156 | 3471.7 | 3540.1 | 70.813 [69.789, 71.470] | 0.777 [0.769, 0.797] | 1.04 |
| C1 | 949.798 | 3023.7 | 3073.2 | 57.798 [56.725, 59.818] | 0.636 [0.628, 0.654] | 1.07 |
| C1-ltooff | 963.622 | 3008.4 | 3065.3 | 58.392 [56.700, 59.497] | 0.636 [0.616, 0.657] | 1.04 |
| C1-cpunative | 999.500 | 3087.0 | 3137.6 | 60.895 [60.330, 61.980] | 0.666 [0.658, 0.696] | 1.07 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 16.430 | 229.5 | 233.3 | 1.000 [1.000, 1.000] | 0.011 [0.011, 0.011] | 1.02 |
| AA | 941.190 | 2968.5 | 3025.3 | 57.288 [56.606, 57.548] | 0.627 [0.611, 0.634] | 1.02 |

### nb_matmul/small (args 96 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 18.735 | 24.6 | 24.9 | 238.553 [232.555, 239.194] | 1.000 [1.000, 1.000] | 1.02 |
| d918 | 32.007 | 40.2 | 42.3 | 404.785 [393.949, 412.014] | 1.712 [1.698, 1.724] | 1.04 |
| d918-thin | 27.319 | 34.1 | 36.4 | 346.979 [343.554, 350.966] | 1.467 [1.451, 1.473] | 1.01 |
| r8954 | 21.481 | 27.7 | 29.7 | 274.032 [269.974, 276.013] | 1.153 [1.143, 1.161] | 1.02 |
| r8954-thin | 21.123 | 27.0 | 29.2 | 268.513 [262.692, 269.972] | 1.124 [1.117, 1.139] | 1.04 |
| C1 | 4.512 | 8.2 | 8.4 | 57.100 [56.397, 63.011] | 0.243 [0.237, 0.264] | 1.13 |
| C1-ltooff | 14.185 | 20.8 | 21.4 | 173.976 [170.587, 189.462] | 0.757 [0.718, 0.805] | 1.17 |
| C1-cpunative | 5.297 | 10.0 | 10.5 | 65.514 [64.711, 75.782] | 0.283 [0.273, 0.339] | 1.27 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.079 | 0.6 | 0.7 | 1.000 [1.000, 1.000] | 0.004 [0.004, 0.004] | 1.07 |
| AA | 4.503 | 7.9 | 8.4 | 57.192 [55.942, 62.987] | 0.240 [0.237, 0.264] | 1.14 |

### nb_life/small (args 64 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 12.779 | 16.6 | 17.0 | 13446.832 [13333.344, 13707.559] | 1.000 [1.000, 1.000] | 1.02 |
| d918 | 15.281 | 19.2 | 21.5 | 16203.077 [16049.697, 16329.744] | 1.196 [1.185, 1.209] | 1.08 |
| d918-thin | 12.134 | 15.4 | 17.5 | 12772.631 [12584.930, 12957.773] | 0.950 [0.941, 0.953] | 1.01 |
| r8954 | 13.397 | 16.9 | 18.9 | 14166.624 [13878.508, 14419.626] | 1.051 [1.045, 1.058] | 1.17 |
| r8954-thin | 11.329 | 14.3 | 16.8 | 12006.642 [11752.525, 12120.470] | 0.884 [0.881, 0.893] | 1.15 |
| C1 | 5.377 | 7.3 | 8.3 | 5647.554 [5574.319, 5774.084] | 0.421 [0.415, 0.425] | 1.02 |
| C1-ltooff | 6.126 | 9.2 | 9.6 | 6482.977 [6350.671, 6584.087] | 0.480 [0.477, 0.484] | 1.14 |
| C1-cpunative | 5.424 | 7.6 | 8.6 | 5707.710 [5596.690, 5819.500] | 0.422 [0.421, 0.428] | 1.02 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.001 | 0.4 | 0.4 | 1.000 [1.000, 1.000] | 0.000 [0.000, 0.000] | 1.04 |
| AA | 5.364 | 7.5 | 8.3 | 5645.965 [5574.948, 5803.867] | 0.421 [0.418, 0.424] | 1.02 |

### nb_life/large (args 4096 3; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 15072.023 | 23050.8 | 23060.8 | 5509.758 [4994.178, 6902.108] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 17898.117 | 27436.0 | 27442.9 | 6415.120 [6022.471, 8271.010] | 1.191 [1.169, 1.201] | 1.05 |
| d918-thin | 14216.007 | 21755.5 | 21763.8 | 5132.076 [4732.503, 6627.934] | 0.947 [0.925, 0.960] | 1.02 |
| r8954 | 15714.885 | 24026.4 | 24035.8 | 5685.470 [5147.220, 7274.429] | 1.045 [1.024, 1.055] | 1.03 |
| r8954-thin | 13318.751 | 20459.4 | 20472.9 | 4810.210 [4443.775, 6085.991] | 0.882 [0.870, 0.891] | 1.03 |
| C1 | 6275.512 | 9801.7 | 9807.0 | 2273.274 [2081.432, 2890.935] | 0.417 [0.409, 0.422] | 1.02 |
| C1-ltooff | 7154.760 | 11135.6 | 11145.8 | 2635.623 [2368.956, 3312.418] | 0.476 [0.469, 0.488] | 1.03 |
| C1-cpunative | 6333.495 | 9908.5 | 9917.7 | 2318.695 [2097.062, 2893.806] | 0.422 [0.417, 0.432] | 1.05 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 2.764 | 55.9 | 58.6 | 1.000 [1.000, 1.000] | 0.000 [0.000, 0.000] | 1.52 |
| AA | 6270.563 | 9826.9 | 9829.8 | 2273.543 [2100.152, 2870.380] | 0.416 [0.408, 0.421] | 1.07 |

### nb_histogram/small (args 16384 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 20.787 | 26.4 | 27.2 | 850.548 [836.158, 861.476] | 1.000 [1.000, 1.000] | 1.01 |
| d918 | 32.881 | 40.7 | 43.1 | 1348.494 [1326.483, 1375.563] | 1.581 [1.578, 1.588] | 1.01 |
| d918-thin | 30.723 | 38.0 | 40.4 | 1250.879 [1230.992, 1297.557] | 1.476 [1.464, 1.488] | 1.10 |
| r8954 | 20.809 | 26.3 | 29.1 | 849.694 [838.909, 860.643] | 1.001 [0.999, 1.003] | 1.00 |
| r8954-thin | 18.885 | 25.3 | 27.2 | 774.809 [764.103, 1107.239] | 0.910 [0.904, 1.287] | 1.43 |
| C1 | 2.824 | 6.0 | 6.8 | 95.018 [91.615, 140.647] | 0.136 [0.107, 0.164] | 2.75 |
| C1-ltooff | 2.246 | 5.1 | 5.8 | 94.056 [91.621, 358.910] | 0.108 [0.106, 0.423] | 2.50 |
| C1-cpunative | 0.377 | 3.5 | 3.8 | 15.426 [14.949, 15.620] | 0.018 [0.018, 0.018] | 1.35 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.024 | 0.0 | 0.6 | 1.000 [1.000, 1.000] | 0.001 [0.001, 0.001] | 1.27 |
| AA | 2.822 | 5.1 | 6.3 | 93.865 [90.785, 141.066] | 0.135 [0.107, 0.165] | 2.48 |

### nb_compaction/small (args 100000 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 2.541 | 10.9 | 11.8 | 85.349 [67.756, 87.405] | 1.000 [1.000, 1.000] | 1.05 |
| d918 | 2.867 | 12.1 | 15.0 | 93.238 [77.261, 97.492] | 1.118 [1.076, 1.154] | 1.31 |
| d918-thin | 2.888 | 12.2 | 14.7 | 93.761 [76.518, 102.050] | 1.126 [1.092, 1.136] | 1.06 |
| r8954 | 2.668 | 11.7 | 14.0 | 89.321 [69.417, 92.627] | 1.046 [1.013, 1.062] | 1.08 |
| r8954-thin | 2.708 | 12.4 | 14.6 | 88.711 [70.822, 93.941] | 1.053 [1.021, 1.093] | 1.19 |
| C1 | 2.591 | 10.6 | 11.6 | 85.679 [67.493, 89.916] | 0.995 [0.977, 1.050] | 1.09 |
| C1-ltooff | 2.630 | 11.5 | 12.1 | 85.753 [64.866, 91.639] | 1.008 [0.972, 1.045] | 1.13 |
| C1-cpunative | 2.670 | 10.9 | 12.1 | 87.061 [67.572, 93.007] | 1.034 [0.992, 1.069] | 1.12 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.030 | 0.8 | 1.0 | 1.000 [1.000, 1.000] | 0.012 [0.011, 0.015] | 1.47 |
| AA | 2.584 | 10.4 | 11.4 | 86.923 [67.411, 90.367] | 1.006 [0.979, 1.038] | 1.08 |

### nb_compaction/large (args 16777216 3; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 127.059 | 557.2 | 575.7 | 27.899 [25.398, 28.819] | 1.000 [1.000, 1.000] | 1.22 |
| d918 | 141.934 | 643.8 | 669.9 | 30.072 [28.126, 32.223] | 1.116 [0.964, 1.192] | 1.15 |
| d918-thin | 142.771 | 652.1 | 684.3 | 31.121 [28.157, 32.953] | 1.105 [1.089, 1.233] | 1.11 |
| r8954 | 129.332 | 609.1 | 630.9 | 27.395 [25.994, 29.333] | 1.010 [0.912, 1.058] | 1.11 |
| r8954-thin | 132.103 | 623.5 | 648.2 | 27.991 [26.482, 29.751] | 1.038 [1.011, 1.050] | 1.14 |
| C1 | 129.496 | 559.1 | 578.6 | 28.029 [24.784, 30.905] | 0.997 [0.965, 1.030] | 1.13 |
| C1-ltooff | 130.670 | 561.3 | 585.2 | 27.470 [25.847, 29.884] | 1.020 [0.904, 1.160] | 1.15 |
| C1-cpunative | 130.711 | 563.1 | 580.6 | 27.674 [25.793, 30.191] | 1.008 [0.903, 1.084] | 1.18 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 4.821 | 28.6 | 34.3 | 1.000 [1.000, 1.000] | 0.036 [0.035, 0.039] | 1.43 |
| AA | 128.405 | 558.0 | 576.9 | 27.797 [25.541, 28.588] | 1.007 [0.913, 1.088] | 1.16 |

### nb_lower_bound/small (args 4096 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 13.137 | 17.2 | 17.6 | 420.716 [410.751, 427.310] | 1.000 [1.000, 1.000] | 1.05 |
| d918 | 18.493 | 22.8 | 24.8 | 591.014 [585.218, 595.553] | 1.410 [1.384, 1.422] | 1.06 |
| d918-thin | 18.495 | 22.5 | 24.7 | 590.321 [585.596, 599.092] | 1.404 [1.378, 1.423] | 1.07 |
| r8954 | 13.154 | 16.7 | 18.7 | 421.289 [417.529, 424.935] | 1.000 [0.988, 1.014] | 1.03 |
| r8954-thin | 13.158 | 16.4 | 18.9 | 422.180 [416.677, 423.310] | 0.999 [0.983, 1.008] | 1.02 |
| C1 | 3.788 | 6.3 | 6.5 | 121.604 [120.167, 122.035] | 0.289 [0.285, 0.293] | 1.02 |
| C1-ltooff | 3.818 | 6.4 | 6.6 | 122.296 [121.864, 123.902] | 0.292 [0.288, 0.294] | 1.26 |
| C1-cpunative | 5.337 | 8.2 | 8.4 | 171.049 [169.663, 172.687] | 0.407 [0.401, 0.414] | 1.03 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.031 | 0.5 | 0.6 | 1.000 [1.000, 1.000] | 0.002 [0.002, 0.002] | 1.02 |
| AA | 3.788 | 6.2 | 6.4 | 121.265 [120.425, 122.235] | 0.290 [0.283, 0.298] | 1.07 |

### nb_crc32c/small (args 16384 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 0.662 | 3.7 | 4.1 | 351.173 [346.697, 461.607] | 1.000 [1.000, 1.000] | 1.34 |
| d918 | 0.654 | 3.7 | 5.6 | 348.193 [344.842, 360.754] | 0.983 [0.785, 1.018] | 1.36 |
| d918-thin | 0.656 | 3.6 | 5.5 | 348.651 [345.546, 371.742] | 0.991 [0.764, 1.072] | 1.39 |
| r8954 | 0.700 | 3.0 | 5.5 | 371.612 [346.762, 447.601] | 1.009 [0.830, 1.281] | 1.35 |
| r8954-thin | 0.658 | 3.0 | 5.5 | 347.315 [342.823, 355.243] | 0.979 [0.769, 1.014] | 1.02 |
| C1 | 0.656 | 3.3 | 3.8 | 347.897 [344.763, 352.675] | 0.996 [0.765, 1.007] | 1.08 |
| C1-ltooff | 0.653 | 3.7 | 3.8 | 347.271 [344.716, 348.955] | 0.983 [0.790, 0.999] | 1.02 |
| C1-cpunative | 0.654 | 3.7 | 3.9 | 347.273 [343.909, 351.522] | 0.987 [0.763, 1.007] | 1.07 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.002 | 0.4 | 0.5 | 1.000 [1.000, 1.000] | 0.003 [0.002, 0.003] | 1.03 |
| AA | 0.655 | 3.4 | 3.7 | 348.566 [346.261, 367.832] | 0.987 [0.800, 1.011] | 1.07 |

### nb_crc32c/large (args 67108864 3; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 764.185 | 2537.8 | 2551.3 | 285.365 [271.483, 365.260] | 1.000 [1.000, 1.000] | 1.38 |
| d918 | 765.065 | 2762.6 | 2774.6 | 285.628 [271.707, 290.388] | 1.002 [0.760, 1.016] | 1.32 |
| d918-thin | 763.882 | 2775.6 | 2783.5 | 283.577 [271.866, 290.243] | 1.000 [0.758, 1.012] | 1.32 |
| r8954 | 782.512 | 2792.1 | 2802.0 | 289.075 [277.998, 354.832] | 1.016 [0.759, 1.277] | 1.28 |
| r8954-thin | 764.822 | 2739.7 | 2752.8 | 281.737 [269.467, 287.553] | 0.999 [0.759, 1.005] | 1.01 |
| C1 | 764.474 | 2520.8 | 2529.2 | 280.928 [269.983, 288.147] | 1.000 [0.766, 1.003] | 1.01 |
| C1-ltooff | 762.519 | 2523.4 | 2532.8 | 280.497 [269.518, 287.217] | 0.999 [0.757, 1.000] | 1.00 |
| C1-cpunative | 762.743 | 2506.6 | 2514.6 | 280.575 [269.078, 286.920] | 0.999 [0.758, 1.002] | 1.00 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 2.717 | 25.1 | 29.7 | 1.000 [1.000, 1.000] | 0.004 [0.003, 0.004] | 1.07 |
| AA | 762.264 | 2504.7 | 2520.3 | 280.516 [268.927, 287.623] | 0.998 [0.760, 1.000] | 1.00 |

### nb_nqueens/small (args 7 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 0.092 | 2.1 | 2.2 | 30.092 [28.987, 32.498] | 1.000 [1.000, 1.000] | 1.62 |
| d918 | 0.138 | 1.5 | 3.7 | 44.469 [42.537, 48.001] | 1.475 [1.426, 1.527] | 1.16 |
| d918-thin | 0.115 | 1.7 | 3.5 | 37.127 [35.141, 37.899] | 1.248 [1.106, 1.307] | 1.09 |
| r8954 | 0.097 | 1.1 | 3.5 | 31.516 [28.963, 32.760] | 1.034 [0.946, 1.078] | 1.15 |
| r8954-thin | 0.091 | 1.1 | 3.6 | 30.130 [28.691, 32.148] | 0.983 [0.934, 1.056] | 1.32 |
| C1 | 0.086 | 1.4 | 2.1 | 28.597 [26.349, 30.881] | 0.954 [0.823, 1.052] | 1.20 |
| C1-ltooff | 0.094 | 2.0 | 2.2 | 30.115 [28.857, 31.501] | 0.991 [0.913, 1.066] | 1.15 |
| C1-cpunative | 0.090 | 2.0 | 2.2 | 28.892 [28.411, 31.636] | 0.970 [0.928, 1.010] | 1.46 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.003 | 0.3 | 0.4 | 1.000 [1.000, 1.000] | 0.033 [0.031, 0.034] | 1.07 |
| AA | 0.089 | 1.4 | 2.0 | 29.240 [26.512, 30.883] | 0.956 [0.840, 1.084] | 1.40 |

### nb_expr_trees/small (args 10 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 0.246 | 2.5 | 2.6 | 30.243 [28.994, 31.684] | 1.000 [1.000, 1.000] | 1.14 |
| d918 | 0.260 | 2.2 | 4.6 | 32.035 [29.350, 33.248] | 1.048 [1.001, 1.082] | 1.16 |
| d918-thin | 0.258 | 1.9 | 4.2 | 32.129 [30.340, 32.945] | 1.056 [0.984, 1.088] | 1.08 |
| r8954 | 0.252 | 2.1 | 4.2 | 30.524 [29.514, 31.716] | 1.020 [0.975, 1.062] | 1.11 |
| r8954-thin | 0.253 | 2.0 | 4.4 | 31.112 [29.955, 32.382] | 1.022 [0.988, 1.060] | 1.15 |
| C1 | 0.254 | 1.6 | 2.6 | 30.498 [29.846, 32.823] | 1.018 [0.981, 1.059] | 1.10 |
| C1-ltooff | 0.250 | 2.6 | 2.7 | 31.134 [29.610, 32.319] | 1.001 [0.972, 1.120] | 1.20 |
| C1-cpunative | 0.257 | 2.4 | 2.7 | 31.359 [30.267, 31.996] | 1.024 [0.993, 1.044] | 1.10 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 0.008 | 0.6 | 0.7 | 1.000 [1.000, 1.000] | 0.033 [0.032, 0.034] | 1.14 |
| AA | 0.258 | 2.1 | 2.7 | 31.510 [30.069, 33.504] | 1.042 [0.974, 1.099] | 1.30 |

### nb_expr_trees/large (args 20 3; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 134.690 | 283.1 | 291.1 | 21.711 [21.136, 23.032] | 1.000 [1.000, 1.000] | 1.06 |
| d918 | 138.457 | 296.7 | 303.4 | 22.228 [21.218, 23.362] | 1.019 [1.000, 1.055] | 1.18 |
| d918-thin | 139.142 | 295.3 | 301.8 | 22.436 [22.209, 22.594] | 1.022 [1.003, 1.069] | 1.08 |
| r8954 | 138.753 | 293.4 | 299.8 | 22.412 [21.796, 23.213] | 1.025 [0.986, 1.069] | 1.11 |
| r8954-thin | 138.249 | 293.5 | 299.2 | 22.252 [22.040, 23.441] | 1.025 [0.999, 1.069] | 1.06 |
| C1 | 139.370 | 290.8 | 293.4 | 22.759 [21.609, 23.790] | 1.026 [0.997, 1.077] | 1.10 |
| C1-ltooff | 137.894 | 287.1 | 293.4 | 22.105 [21.733, 23.325] | 1.016 [0.991, 1.050] | 1.09 |
| C1-cpunative | 137.373 | 286.8 | 294.1 | 22.278 [21.326, 23.587] | 1.016 [0.993, 1.046] | 1.09 |
| C1-dataflow | = C1 | | | | | |
| C2 | = C1 | | | | | |
| C2-ltooff | = C1-ltooff | | | | | |
| C2-cpunative | = C1-cpunative | | | | | |
| D1 | = C1 | | | | | |
| D1-ltooff | = C1-ltooff | | | | | |
| D1-cpunative | = C1-cpunative | | | | | |
| D2 | = C1 | | | | | |
| D2-ltooff | = C1-ltooff | | | | | |
| D2-cpunative | = C1-cpunative | | | | | |
| expert | 6.195 | 113.8 | 118.6 | 1.000 [1.000, 1.000] | 0.046 [0.043, 0.047] | 1.07 |
| AA | 138.434 | 292.1 | 298.0 | 22.559 [21.712, 24.143] | 1.025 [0.998, 1.055] | 1.12 |

