# lean-native cumulative performance report

**Author timings, one machine, commit 9d91d4a3 (main on 28 December 2026).** They are not independent results.

**Shortened run.** Left out by choice: programs or cells bit_count, nb_life.large; variants d918-thin, r8954-thin, C1-cpunative, C2-ltooff, C2-cpunative, C1-dataflow, D1, D1-ltooff, D1-cpunative, D2, D2-ltooff, D2-cpunative, C18-loop, C23-loop.

## Method

- Machine: Cortex-X925 (aarch64, family -, model 1), 20 logical CPUs, hypervisor none reported, Linux 6.14.0-1015-nvidia.
- CPU features (full list in results.json): asimd, atomics, asimdhp, asimdrdm, asimddp, sve, asimdfhm, sve2, sveaes, svepmull, svebitperm, svesha3, svesm4, svei8mm, svebf16.
- Commits: d918 `d918b0120405281d218a20fafde21a0037234847`, r8954 `8954f5bd48bd1502c85a725e532c5a48ba10a8e4`, main `9d91d4a3ccfbee0b15dda9d55bc1cd2968b090ea`, feat `f37749a18ec66ce7fb275d8d2f110d61b309a5a2`, native-benchmarks `07b3a06f67ec73dab13b543903ee57e16b0aa499`.
- Compilers: Lean 4.37.1 (clang version 23.1.3 bundled); system Ubuntu clang version 18.1.3 (1ubuntu1); clang version 23.1.5 (official release).
- Flags: every lean-native build is `--backend=hybrid` plus the variant's options (LLVM only = `--no-kernel`); stock is `lean -c, leanc -O3 -DNDEBUG`; ordinary C is `-O3 -mcpu=native -flto (+ -ffp-contract=off for kmeans); C18 system clang, C23 official LLVM 23.1.5`; native-benchmarks C is `LLVM 23.1.5 clang -O3 -mcpu=native -pthread -lm`. `LEAN_NATIVE_TELEMETRY=off`.
- Function order: in a private copy of the toolchain `ld.lld` is a wrapper that does the normal link and then one more per seed (8 seeds) with `--shuffle-sections=.text*=SEED`; code is built with `-ffunction-sections`. C builds go through the same wrapper. Each round uses the next order.
- Timing: one pinned core (CPU 19), variants alternate within a round; 11 rounds per cell (11 where 16 would pass 20 minutes), after one warm-up round. 1-minute load when cells finished: 1.46 to 2.65.
- main is 9d91d4a3, the head of the branch on 28 December 2026.

## Answers

Every binary built and checked printed what stock Lean printed, at every checked size and in all 8 orders (36 programs).

All 13 programs of native-benchmarks build from unchanged source in every variant; none had to be left out.

**The expert C of native-benchmarks disagrees with stock Lean outside the suite's sizes** (this is that C, not lean-native; at every measured size it agrees, so it is still used as E). Smallest checked example of each:

- nb_walsh_hadamard `1025 2`: stock prints 2050 0 4471691008442904795, the expert C exits with status -6.
- nb_chacha20 `1 2`: stock prints 2 0 12638153115695167455, the expert C prints 2 0 14723292624896174623.
- nb_life `1 2`: stock prints 2 0 3380518537481086435, the expert C prints 2 0 2598386438619580165.

Did not build:

- bignum_fib C18-v1: `20 errors generated.`
- bignum_fib C18-v2: `20 errors generated.`
- bignum_fib C23-v1: `20 errors generated.`
- bignum_fib C23-v2: `20 errors generated.`

## The large ratios against the expert C: cause and check

**Cause: the expert C uses a different algorithm and data layout from the program Lean compiles.** Examples: `divisor_sum` factorizes n (trial division, then Pollard's rho) where the Lean program divides by every number up to n; `walsh_hadamard` uses butterflies (n log n) where it sums n terms for each of n outputs; `max_subarray` makes one SIMD pass where it tries every start; `life` packs one cell per bit where it stores a byte per cell. native-benchmarks publishes factors of the same size for lean-native LLVM only against its expert C. Its factors of about 1 to 3 are in the column `special kernels (prototype)`, a lean-native branch that is not among the revisions compared here.

The three other explanations were tested and do not hold: the expert C does more work when asked for more (table below); E and C1 get the same arguments; and the native-benchmarks times are not process times but the program's own clock readings around each call, summed over the calls after the first and divided by their number, which is that suite's method (8 calls at small sizes, 3 at large ones, the same rule for Lean and C, a volatile function pointer in C so that no call can be dropped).

The split per program into naive C, expert C and lean-native is under the native-benchmarks table of the geometric means.

### Check: twice the work, twice the time

E and C1 were run with 1, 2 and 4 times the timed work at the same input size (native-benchmarks: 1x, 2x, 4x the timed calls; ordinary: 1x, 2x, 4x the repetition argument, which also leaves any one-time setup in place). 7 alternating runs each (3 when a set of six takes over 20 s), function order 0.

A cell passes when, for both E and C1, the average factor per doubling is 1.8 to 2.2 (exponent 0.85 to 1.14; 1.00 is proportional), and E is at or above the lower bound. This rule was fixed after seeing the data.

**Lower bound per cell:** native-benchmarks, 100 ns for one timed call of E (an empty timed interval measures 24 ns here); ordinary, 3 ms for the process of E (an empty process takes 0.23 ms). The clock is still inside each timed call, so just above the bound E reads up to 20 % high and the ratio against E reads low.

**40 of 41 cells pass.** Left out of every geometric mean and count:

- `bignum_fib`: no expert C.

Cells that pass on the average although one of the two doublings is outside the range: `nb_divisor_sum/small` E 2.26 then 1.72.

`divisor_sum` small: E takes 130 ns per call over 7 timed calls and 100 ns over 100,000 calls (each call has another n). With so few calls the suite's method measures a processor that is still warming up and a clock reading of comparable size. With the lower figure the ratio would be larger, not smaller.

Times are those of one whole run's timed work at 1x (native-benchmarks: sum of the timed calls; ordinary: the process).

| cell | E at 1x, ms | E 2x/1x | E 4x/2x | E exponent | C1 2x/1x | C1 4x/2x | C1 exponent | passes |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| bst_insert | 157.1515 | 2.02 | 1.99 | 1.00 | 2.00 | 2.01 | 1.00 | yes |
| calculator | 15.7692 | 1.87 | 1.95 | 0.94 | 1.98 | 1.99 | 0.99 | yes |
| edit_distance | 51.5096 | 1.99 | 2.00 | 1.00 | 1.99 | 2.00 | 1.00 | yes |
| exceptions | 13.5934 | 1.98 | 1.99 | 0.99 | 1.99 | 2.00 | 1.00 | yes |
| graph_bfs | 32.8091 | 1.86 | 1.94 | 0.93 | 1.91 | 1.94 | 0.95 | yes |
| hashmap_churn | 48.2968 | 1.97 | 1.98 | 0.98 | 1.99 | 1.99 | 0.99 | yes |
| json_parse | 57.6337 | 1.93 | 1.97 | 0.96 | 2.00 | 1.99 | 1.00 | yes |
| kmeans | 17.4751 | 1.93 | 1.98 | 0.97 | 1.98 | 2.00 | 0.99 | yes |
| knapsack | 51.7580 | 2.03 | 1.95 | 0.99 | 2.00 | 2.00 | 1.00 | yes |
| merge_sort | 20.3050 | 1.92 | 1.96 | 0.95 | 2.00 | 1.98 | 0.99 | yes |
| order_report | 10.3549 | 1.89 | 1.95 | 0.94 | 1.99 | 2.00 | 0.99 | yes |
| poly_eval | 43.8671 | 2.00 | 1.97 | 0.99 | 2.00 | 2.00 | 1.00 | yes |
| prefix_sums | 44.2937 | 1.96 | 2.00 | 0.98 | 2.00 | 1.98 | 0.99 | yes |
| priority_queue | 16.8740 | 1.95 | 1.97 | 0.97 | 1.98 | 1.98 | 0.99 | yes |
| records | 12.8943 | 1.94 | 1.95 | 0.96 | 1.98 | 2.00 | 1.00 | yes |
| rle | 59.6589 | 1.99 | 1.99 | 0.99 | 1.96 | 1.99 | 0.98 | yes |
| state_monad | 30.8464 | 1.98 | 1.99 | 0.99 | 1.99 | 2.00 | 1.00 | yes |
| string_builder | 125.5223 | 1.99 | 1.99 | 0.99 | 1.99 | 2.00 | 1.00 | yes |
| text_format | 15.3155 | 1.98 | 1.97 | 0.98 | 1.98 | 2.01 | 1.00 | yes |
| union_find | 31.3618 | 1.96 | 1.98 | 0.98 | 1.98 | 1.98 | 0.99 | yes |
| utf8_decode | 16.5219 | 1.83 | 1.92 | 0.91 | 1.98 | 1.99 | 0.99 | yes |
| wordcount | 23.2520 | 1.92 | 1.96 | 0.95 | 1.96 | 1.97 | 0.97 | yes |
| nb_divisor_sum/small | 0.0009 | 2.26 | 1.72 | 0.98 | 2.00 | 1.99 | 1.00 | yes |
| nb_walsh_hadamard/small | 0.0018 | 1.99 | 2.00 | 1.00 | 2.02 | 2.00 | 1.01 | yes |
| nb_max_subarray/small | 0.0016 | 2.01 | 1.99 | 1.00 | 2.01 | 1.99 | 1.00 | yes |
| nb_pipeline/small | 0.0683 | 1.96 | 2.01 | 0.99 | 1.99 | 1.98 | 0.99 | yes |
| nb_pipeline/large | 4.0171 | 2.02 | 2.01 | 1.01 | 2.01 | 1.99 | 1.00 | yes |
| nb_chacha20/small | 0.0240 | 2.00 | 2.01 | 1.00 | 2.01 | 2.07 | 1.03 | yes |
| nb_chacha20/large | 30.1376 | 1.84 | 2.19 | 1.00 | 1.97 | 2.03 | 1.00 | yes |
| nb_matmul/small | 0.1239 | 1.99 | 2.00 | 1.00 | 2.00 | 2.00 | 1.00 | yes |
| nb_life/small | 0.0044 | 1.97 | 2.04 | 1.01 | 1.99 | 2.02 | 1.00 | yes |
| nb_histogram/small | 0.0287 | 1.95 | 1.98 | 0.97 | 2.01 | 2.00 | 1.00 | yes |
| nb_compaction/small | 0.0791 | 1.97 | 2.03 | 1.00 | 2.02 | 1.98 | 1.00 | yes |
| nb_compaction/large | 4.8635 | 1.97 | 2.02 | 1.00 | 1.99 | 2.03 | 1.01 | yes |
| nb_lower_bound/small | 0.0230 | 2.01 | 1.99 | 1.00 | 1.99 | 2.02 | 1.00 | yes |
| nb_crc32c/small | 0.0013 | 2.00 | 1.98 | 0.99 | 2.00 | 2.05 | 1.02 | yes |
| nb_crc32c/large | 3.3564 | 1.99 | 1.99 | 0.99 | 2.00 | 1.99 | 0.99 | yes |
| nb_nqueens/small | 0.0032 | 1.88 | 1.86 | 0.90 | 1.95 | 1.92 | 0.95 | yes |
| nb_expr_trees/small | 0.0074 | 1.97 | 1.98 | 0.99 | 2.01 | 2.01 | 1.01 | yes |
| nb_expr_trees/large | 4.6866 | 1.94 | 2.00 | 0.98 | 1.99 | 1.99 | 1.00 | yes |

## Variants

| name | meaning |
|---|---|
| E | fastest expert C of the cell (by median) |
| stock | stock Lean 4.37.1, `leanc -O3` (the A reference) |
| d918, r8954 | B: d918b012 and 8954f5bd, LLVM, their default link (LTO off); `-thin` = `--lto=thin` |
| C1 | main 9d91d4a3, `--no-kernel`, ThinLTO (default) |
| C2 | main, hybrid with proved kernels (default build) |
| D1, D2 | feat/eligibility f37749a1, same two configurations |
| -ltooff, -cpunative | `--lto=off`, `--cpu=native` |
| AA | the C1 binary run a second time |

All ratios are time over time: **above 1 is slower**. Ordinary programs: wall time of the process. native-benchmarks: the time the program itself measures around the computation, as that suite does. User CPU and wall ratios of every cell are in results.json. Intervals are 95 % order-statistic intervals of the median of per-round ratios.

Link difference between revisions: d918b012 and 8954f5bd executables load Lean's runtime from the shared `libleanshared.so`; stock Lean and main link it statically. This is part of what B against C measures, it makes B's executables far smaller, and the function order of B does not move the runtime's functions.

## Noise (A/A)

Same binary twice, per cell: median |ratio-1| 0.20%, largest 1.98%; 0 of 41 cells above 3 %.
Steal time on the pinned core during timed runs: 0.00 s of 1515 s. No timed round was dropped; round 0 of each cell is a warm-up and is not used.

## Geometric means

Per round the geometric mean over the cells, then median and interval over rounds. Only cells that pass the check (twice the work, twice the time, and long enough) are averaged; **the pass rule was fixed after seeing the data**.

### ordinary programs (22 of 23 cells)

The expert C uses other algorithms and data layouts than the Lean programs (in native-benchmarks as the split under its table shows; among the ordinary programs at least in `bit_count`, `knapsack` and `state_monad`), so a ratio against it measures more than the compiler.

| variant | time / E | time / stock | cells with whole interval >= 99 % of E | cells |
|---|---|---|---:|---:|
| stock | 9.336 [9.251, 9.467] | 1.000 [1.000, 1.000] | 0 | 22 |
| d918 | 12.085 [12.046, 12.169] | 1.291 [1.283, 1.310] | 0 | 22 |
| r8954 | 10.062 [9.985, 10.147] | 1.072 [1.065, 1.087] | 0 | 22 |
| C1 | 8.769 [8.681, 8.818] | 0.935 [0.929, 0.946] | 0 | 22 |
| C1-ltooff | 8.782 [8.724, 8.856] | 0.940 [0.933, 0.949] | 0 | 22 |
| C2 | 8.769 [8.681, 8.818] | 0.935 [0.929, 0.946] | 0 | 22 |
| AA | 8.775 [8.688, 8.833] | 0.938 [0.932, 0.945] | 0 | 22 |

Left out, failed the check above: bignum_fib.

General gains and kernel gains (new time / old time):

| comparison | geometric mean | cells faster | cells slower | not proven | same |
|---|---|---:|---:|---:|---:|
| C (LLVM only) against d918b012 as it defaults (LTO off) | 0.723 [0.720, 0.731] | 22 | 0 | 0 | 0 |
| C (LLVM only) against 8954f5bd as it defaults (LTO off) | 0.872 [0.862, 0.876] | 17 | 0 | 1 | 4 |
| C (LLVM only, LTO off) against d918b012 (LTO off) | 0.726 [0.718, 0.733] | 22 | 0 | 0 | 0 |
| C (LLVM only, LTO off) against 8954f5bd (LTO off) | 0.874 [0.865, 0.879] | 15 | 0 | 3 | 4 |
| Kernel gain: C hybrid against C LLVM only | 1.000 [1.000, 1.000] | 0 | 0 | 0 | 22 |
| --lto=off against ThinLTO (C, LLVM only) | 1.003 [0.995, 1.014] | 2 | 3 | 2 | 15 |

open (14): time / E: stock 10.867 [10.826, 11.019], C1 9.864 [9.766, 9.918], C2 9.864 [9.766, 9.918] (the expert C uses other algorithms, see above)

held out (8): time / E: stock 7.143 [7.026, 7.258], C1 7.130 [7.069, 7.181], C2 7.130 [7.069, 7.181] (the expert C uses other algorithms, see above)

### native-benchmarks (18 of 18 cells)

The expert C uses other algorithms and data layouts than the Lean programs (in native-benchmarks as the split under its table shows; among the ordinary programs at least in `bit_count`, `knapsack` and `state_monad`), so a ratio against it measures more than the compiler.

| variant | time / E | time / stock | cells with whole interval >= 99 % of E | cells |
|---|---|---|---:|---:|
| stock | 192.871 [190.572, 195.454] | 1.000 [1.000, 1.000] | 0 | 18 |
| d918 | 236.827 [231.025, 241.612] | 1.228 [1.223, 1.250] | 0 | 18 |
| r8954 | 189.163 [179.245, 189.951] | 0.977 [0.960, 0.993] | 0 | 18 |
| C1 | 127.304 [122.267, 129.252] | 0.658 [0.644, 0.664] | 0 | 18 |
| C1-ltooff | 127.548 [124.581, 129.578] | 0.664 [0.651, 0.669] | 0 | 18 |
| C2 | 127.230 [122.274, 129.155] | 0.658 [0.644, 0.664] | 0 | 18 |
| AA | 127.008 [120.455, 128.743] | 0.658 [0.640, 0.667] | 0 | 18 |

#### The split: naive C, expert C, lean-native (small size)

Time per call in microseconds. `naive C` is the suite's `naive.c`, the naive algorithm written in C (clang, one function order, 7 alternating runs). `lean-native` is main with `--no-kernel` (C1). lean-native / expert = (naive / expert) x (lean-native / naive) up to measurement noise. The two `published` columns are the suite's own figures from its x86-64 machine (lean.ci), against the same expert C.

| program (small) | naive C | expert C | lean-native | naive C / expert | lean-native / naive C | lean-native / expert | published LLVM only / expert | published special kernels / expert |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| divisor_sum | 925.0 | 0.144 | 1565.6 | 6,977.6 | 1.69 | 10,872.1 | 13,176.2 | 1.25 |
| walsh_hadamard | 178.2 | 0.258 | 521.2 | 696.0 | 2.93 | 2,018.0 | 6,496.2 | 3.29 |
| max_subarray | 1024.5 | 0.235 | 1041.9 | 4,309.8 | 0.99 | 4,425.6 | 8,873.7 | 1.27 |
| pipeline | 112.4 | 9.758 | 439.0 | 11.5 | 4.02 | 45.0 | 128.6 | 1.16 |
| chacha20 | 17.3 | 3.424 | 117.6 | 5.0 | 6.73 | 34.3 | 56.8 | 1.05 |
| matmul | 159.7 | 17.662 | 987.0 | 9.2 | 6.17 | 55.9 | 55.6 | 1.33 |
| life | 285.0 | 0.635 | 672.3 | 460.2 | 2.32 | 1,058.0 | 5,795.8 | 2.45 |
| histogram | 541.2 | 4.229 | 204.3 | 125.9 | 0.38 | 48.3 | 98.5 | 0.92 |
| compaction | 157.8 | 11.294 | 244.8 | 14.0 | 1.59 | 21.7 | 66.5 | 1.70 |
| lower_bound | 545.9 | 3.282 | 689.5 | 166.1 | 1.27 | 210.1 | 121.5 | 1.14 |
| crc32c | 29.4 | 0.190 | 105.9 | 153.3 | 3.59 | 558.0 | 438.4 | 1.10 |
| nqueens | 6.0 | 0.491 | 13.5 | 12.7 | 2.23 | 27.5 | 26.7 | 0.97 |
| expr_trees | 161.2 | 1.056 | 27.5 | 154.6 | 0.16 | 26.0 | 31.3 | 0.86 |

Geometric means over the 13 programs that pass the check: naive C / expert 112.3 (algorithm and hand-written C), lean-native / naive C 1.78 (the compiler on the same algorithm). The expert C uses other algorithms and data layouts than the Lean programs (in native-benchmarks as the split under its table shows; among the ordinary programs at least in `bit_count`, `knapsack` and `state_monad`), so a ratio against it measures more than the compiler.

General gains and kernel gains (new time / old time):

| comparison | geometric mean | cells faster | cells slower | not proven | same |
|---|---|---:|---:|---:|---:|
| C (LLVM only) against d918b012 as it defaults (LTO off) | 0.535 [0.525, 0.538] | 15 | 0 | 1 | 2 |
| C (LLVM only) against 8954f5bd as it defaults (LTO off) | 0.676 [0.660, 0.684] | 11 | 0 | 3 | 4 |
| C (LLVM only, LTO off) against d918b012 (LTO off) | 0.537 [0.529, 0.543] | 15 | 0 | 0 | 3 |
| C (LLVM only, LTO off) against 8954f5bd (LTO off) | 0.678 [0.666, 0.692] | 12 | 0 | 3 | 3 |
| Kernel gain: C hybrid against C LLVM only | 1.000 [0.999, 1.000] | 0 | 0 | 0 | 18 |
| --lto=off against ThinLTO (C, LLVM only) | 1.009 [0.990, 1.021] | 2 | 1 | 2 | 13 |

## Regressions

A regression is proven when the interval excludes 1 and all 8 function orders agree (7 are enough from 10 % on). Differences under 2 % are not listed. With this many comparisons at 95 %, a few false entries are expected.

### d918 slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| edit_distance | 2.958 [2.926, 2.979] | 2.868 to 3.016 | slower |
| nb_matmul/small | 2.436 [2.388, 2.526] | 2.388 to 2.529 | slower |
| nb_chacha20/large | 1.748 [1.691, 1.791] | 1.681 to 1.808 | slower |
| nb_chacha20/small | 1.702 [1.668, 1.855] | 1.668 to 1.876 | slower |
| records | 1.491 [1.460, 1.518] | 1.448 to 1.542 | slower |
| graph_bfs | 1.454 [1.241, 1.572] | 1.231 to 1.847 | slower |
| json_parse | 1.438 [1.397, 1.465] | 1.393 to 1.471 | slower |
| knapsack | 1.414 [1.388, 1.425] | 1.384 to 1.426 | slower |
| exceptions | 1.391 [1.365, 1.418] | 1.369 to 1.429 | slower |
| poly_eval | 1.390 [1.307, 1.410] | 1.320 to 1.430 | slower |
| priority_queue | 1.378 [1.366, 1.390] | 1.366 to 1.390 | slower |
| nb_nqueens/small | 1.369 [1.239, 1.519] | 1.180 to 1.641 | slower |
| merge_sort | 1.342 [1.322, 1.351] | 1.320 to 1.352 | slower |
| kmeans | 1.316 [1.295, 1.349] | 1.295 to 1.356 | slower |
| rle | 1.296 [1.270, 1.334] | 1.271 to 1.334 | slower |
| nb_expr_trees/small | 1.260 [1.241, 1.429] | 1.241 to 2.524 | slower |
| utf8_decode | 1.229 [1.132, 1.342] | 1.130 to 1.344 | slower |
| prefix_sums | 1.222 [1.210, 1.233] | 1.210 to 1.237 | slower |
| nb_histogram/small | 1.217 [1.197, 1.241] | 1.188 to 1.243 | slower |
| nb_walsh_hadamard/small | 1.216 [1.161, 1.228] | 1.157 to 1.339 | slower |
| union_find | 1.202 [1.182, 1.221] | 1.075 to 1.222 | slower |
| nb_expr_trees/large | 1.171 [1.152, 1.191] | 1.142 to 1.186 | slower |
| hashmap_churn | 1.166 [1.145, 1.181] | 1.145 to 1.192 | slower |
| nb_compaction/small | 1.142 [1.086, 1.167] | 1.053 to 1.169 | slower |
| calculator | 1.135 [1.124, 1.143] | 1.122 to 1.143 | slower |
| state_monad | 1.134 [1.126, 1.147] | 1.110 to 1.165 | slower |
| nb_max_subarray/small | 1.119 [1.106, 1.132] | 1.105 to 1.132 | slower |
| nb_compaction/large | 1.111 [1.072, 1.311] | 0.950 to 1.425 | slower |
| nb_life/small | 1.107 [1.096, 1.123] | 1.099 to 1.138 | slower |
| wordcount | 1.105 [1.077, 1.125] | 1.073 to 1.125 | slower |
| nb_lower_bound/small | 1.095 [1.074, 1.124] | 1.072 to 1.140 | slower |
| nb_pipeline/small | 1.082 [1.021, 1.115] | 1.017 to 1.117 | slower |
| order_report | 1.070 [1.059, 1.076] | 1.057 to 1.078 | slower |
| text_format | 1.068 [1.056, 1.071] | 1.039 to 1.079 | slower |
| string_builder | 1.083 [0.979, 1.099] | 0.927 to 1.098 | not proven slower |
| bst_insert | 1.070 [1.061, 1.077] | 0.949 to 1.096 | not proven slower |
| nb_pipeline/large | 1.049 [1.006, 1.091] | 0.879 to 1.091 | not proven slower |

### r8954 slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| edit_distance | 1.545 [1.522, 1.610] | 1.517 to 1.643 | slower |
| exceptions | 1.186 [1.164, 1.201] | 1.163 to 1.204 | slower |
| utf8_decode | 1.178 [1.043, 1.230] | 1.042 to 1.279 | slower |
| knapsack | 1.118 [1.110, 1.122] | 1.103 to 1.144 | slower |
| priority_queue | 1.092 [1.075, 1.115] | 1.074 to 1.118 | slower |
| merge_sort | 1.079 [1.063, 1.094] | 1.060 to 1.096 | slower |
| nb_matmul/small | 1.077 [1.025, 1.118] | 1.022 to 1.134 | slower |
| json_parse | 1.076 [1.056, 1.085] | 1.055 to 1.102 | slower |
| kmeans | 1.074 [1.065, 1.111] | 1.065 to 1.111 | slower |
| hashmap_churn | 1.067 [1.050, 1.075] | 1.041 to 1.102 | slower |
| records | 1.061 [1.043, 1.112] | 1.034 to 1.129 | slower |
| rle | 1.059 [1.029, 1.077] | 1.043 to 1.089 | slower |
| prefix_sums | 1.053 [1.047, 1.075] | 1.046 to 1.070 | slower |
| text_format | 1.046 [1.013, 1.054] | 1.011 to 1.053 | slower |
| calculator | 1.042 [1.032, 1.063] | 1.032 to 1.057 | slower |
| order_report | 1.037 [1.030, 1.052] | 1.026 to 1.053 | slower |
| nb_crc32c/large | 1.022 [1.008, 1.044] | 1.006 to 1.044 | slower |
| string_builder | 1.054 [0.990, 1.091] | 0.926 to 1.091 | not proven slower |
| union_find | 1.051 [1.032, 1.067] | 0.944 to 1.069 | not proven slower |
| graph_bfs | 1.050 [0.979, 1.232] | 0.904 to 1.366 | not proven slower |
| nb_compaction/large | 1.031 [0.985, 1.131] | 0.824 to 1.179 | not proven slower |
| nb_compaction/small | 1.031 [0.995, 1.055] | 0.967 to 1.067 | not proven slower |
| nb_nqueens/small | 1.029 [0.934, 1.167] | 0.934 to 2.479 | not proven slower |
| nb_crc32c/small | 1.026 [0.867, 1.061] | 0.934 to 1.137 | not proven slower |
| poly_eval | 1.026 [0.959, 1.036] | 0.966 to 1.037 | not proven slower |

### C1 slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| rle | 1.067 [1.061, 1.073] | 1.064 to 1.073 | slower |
| records | 1.053 [1.040, 1.075] | 1.034 to 1.104 | slower |
| json_parse | 1.038 [1.029, 1.070] | 1.030 to 1.055 | slower |
| order_report | 1.023 [1.016, 1.040] | 1.007 to 1.053 | slower |
| edit_distance | 1.026 [1.002, 1.161] | 0.997 to 1.162 | not proven slower |
| poly_eval | 1.022 [0.956, 1.026] | 0.962 to 1.027 | not proven slower |

### C1-ltooff slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| knapsack | 1.098 [1.086, 1.109] | 1.083 to 1.114 | slower |
| edit_distance | 1.040 [1.017, 1.176] | 1.008 to 1.178 | slower |
| hashmap_churn | 1.038 [1.025, 1.072] | 1.018 to 1.072 | slower |
| order_report | 1.035 [1.021, 1.045] | 1.010 to 1.048 | slower |
| json_parse | 1.026 [0.998, 1.055] | 0.986 to 1.053 | not proven slower |
| poly_eval | 1.020 [0.964, 1.028] | 0.965 to 1.061 | not proven slower |

### C2 slower than stock Lean

| cell | new/old | across the 8 orders | verdict |
|---|---|---|---|
| rle | 1.067 [1.061, 1.073] | 1.064 to 1.073 | slower |
| records | 1.053 [1.040, 1.075] | 1.034 to 1.104 | slower |
| json_parse | 1.038 [1.029, 1.070] | 1.030 to 1.055 | slower |
| order_report | 1.023 [1.016, 1.040] | 1.007 to 1.053 | slower |
| edit_distance | 1.026 [1.002, 1.161] | 0.997 to 1.162 | not proven slower |
| poly_eval | 1.022 [0.956, 1.026] | 0.962 to 1.027 | not proven slower |

## C against D

- D1 vs C1: not built in this run.
- D2 vs C2: not built in this run.
- D1-ltooff vs C1-ltooff: not built in this run.
- D2-ltooff vs C2-ltooff: not built in this run.
- D1-cpunative vs C1-cpunative: not built in this run.
- D2-cpunative vs C2-cpunative: not built in this run.

Identical executables are timed once and share the figures.

Programs where the hybrid build differs from LLVM only: nb_divisor_sum.

## Build time and size (24 ordinary programs)

| variant | build wall s (sum of medians) | build CPU s | executable bytes (sum) | stripped | programs |
|---|---:|---:|---:|---:|---:|
| stock | 20.9 | 23.5 | 150256504 | 95752320 | 23 |
| d918 | 21.0 | 21.4 | 1187776 | 980472 | 23 |
| r8954 | 20.3 | 20.7 | 869936 | 654360 | 23 |
| C1 | 23.4 | 31.0 | 150300224 | 95782800 | 23 |
| C2 | 23.4 | 31.4 | 150300224 | 95782800 | 23 |

Built with the unmodified toolchain, one at a time, median of 3, not pinned. Sizes are of those executables (they differ from the timed ones only by the function order).

## What these figures do not show

- They are author timings. Nobody independent has reproduced them.
- One aarch64 machine; on a shared virtual machine the host can change clocks and caches without showing steal time.
- One pinned core. Nothing about parallel speed-up, memory use, or larger inputs.
- 8 function orders sample placement; they do not cover data layout, stack or environment effects.
- The timed binaries are built with `-ffunction-sections` and a shuffled `.text`, so that order can be varied. Lean's precompiled runtime is shuffled too where it is linked statically; a shared `libleanshared` is not.
- Speed says nothing about whether the proofs cover a program; kernel installs are as the build receipt says.
- native-benchmarks' expert C is built with the official LLVM 23.1.5 release it pins on lean.ci, with -mcpu=native.

## Per program

`spread` is the slowest function order over the fastest (each from the rounds that used it). `= X` means the same executable as X.

### bignum_fib (args 40000 35; E = None)

No ratio against E: no expert C.

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 298.743 | 294.0 | 298.7 | left out | 1.000 [1.000, 1.000] | 1.02 |
| d918 | 299.464 | 294.7 | 299.5 | left out | 1.007 [0.999, 1.016] | 1.02 |
| r8954 | 299.193 | 294.8 | 299.2 | left out | 1.008 [1.001, 1.018] | 1.04 |
| C1 | 297.739 | 295.6 | 297.7 | left out | 1.000 [0.996, 1.019] | 1.01 |
| C1-ltooff | 297.980 | 294.7 | 298.0 | left out | 1.000 [0.996, 1.007] | 1.02 |
| C2 | = C1 | | | | | |
| AA | 297.952 | 296.3 | 298.0 | left out | 1.001 [0.993, 1.012] | 1.02 |

### bst_insert (args 200000 6; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 214.631 | 212.0 | 214.6 | 1.351 [1.304, 1.367] | 1.000 [1.000, 1.000] | 1.16 |
| d918 | 228.989 | 225.7 | 229.0 | 1.437 [1.426, 1.459] | 1.070 [1.061, 1.077] | 1.02 |
| r8954 | 214.297 | 209.1 | 214.3 | 1.349 [1.322, 1.366] | 0.999 [0.987, 1.013] | 1.03 |
| C1 | 207.222 | 205.9 | 207.2 | 1.303 [1.284, 1.319] | 0.971 [0.959, 0.978] | 1.02 |
| C1-ltooff | 207.738 | 205.8 | 207.7 | 1.303 [1.291, 1.328] | 0.968 [0.954, 0.991] | 1.03 |
| C2 | = C1 | | | | | |
| C18-v1 | 208.263 | 206.3 | 208.3 | 1.303 [1.273, 1.326] | 0.959 [0.941, 0.978] | 1.04 |
| C18-v2 | 165.973 | 164.7 | 166.0 | 1.043 [1.034, 1.059] | 0.777 [0.764, 0.791] | 1.04 |
| C23-v1 | 189.887 | 188.2 | 189.9 | 1.193 [1.177, 1.201] | 0.884 [0.868, 0.900] | 1.02 |
| C23-v2 | 159.139 | 157.4 | 159.1 | 1.000 [1.000, 1.000] | 0.740 [0.731, 0.767] | 1.02 |
| AA | 208.238 | 205.7 | 208.2 | 1.306 [1.294, 1.354] | 0.969 [0.954, 0.999] | 1.04 |

### calculator (args 2000 20; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 227.720 | 226.3 | 227.7 | 14.590 [14.188, 14.740] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 258.795 | 254.7 | 258.8 | 16.509 [16.241, 16.698] | 1.135 [1.124, 1.143] | 1.03 |
| r8954 | 238.425 | 233.2 | 238.4 | 15.124 [14.881, 15.517] | 1.042 [1.032, 1.063] | 1.02 |
| C1 | 222.713 | 221.4 | 222.7 | 14.330 [13.929, 14.542] | 0.980 [0.979, 0.992] | 1.03 |
| C1-ltooff | 224.396 | 223.6 | 224.4 | 14.499 [14.068, 14.862] | 0.995 [0.984, 1.000] | 1.04 |
| C2 | = C1 | | | | | |
| C18-v1 | 21.965 | 21.2 | 22.0 | 1.401 [1.354, 1.436] | 0.096 [0.095, 0.098] | 1.04 |
| C18-v2 | 18.100 | 18.0 | 18.1 | 1.145 [1.129, 1.173] | 0.079 [0.078, 0.080] | 1.05 |
| C23-v1 | 20.177 | 19.4 | 20.2 | 1.292 [1.250, 1.304] | 0.088 [0.088, 0.089] | 1.03 |
| C23-v2 | 15.704 | 14.8 | 15.7 | 1.000 [1.000, 1.000] | 0.069 [0.068, 0.070] | 1.05 |
| AA | 224.646 | 222.1 | 224.6 | 14.346 [13.958, 14.622] | 0.990 [0.974, 0.997] | 1.04 |

### edit_distance (args 2000 15; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 300.767 | 298.5 | 300.8 | 5.725 [5.624, 5.816] | 1.000 [1.000, 1.000] | 1.04 |
| d918 | 886.305 | 881.7 | 886.3 | 16.907 [16.755, 17.063] | 2.958 [2.926, 2.979] | 1.04 |
| r8954 | 465.270 | 461.1 | 465.3 | 8.854 [8.710, 9.131] | 1.545 [1.522, 1.610] | 1.07 |
| C1 | 307.964 | 307.0 | 308.0 | 5.907 [5.755, 6.659] | 1.026 [1.002, 1.161] | 1.18 |
| C1-ltooff | 312.613 | 310.0 | 312.6 | 5.977 [5.822, 6.630] | 1.040 [1.017, 1.176] | 1.15 |
| C2 | = C1 | | | | | |
| C18-v1 | 59.068 | 58.3 | 59.1 | 1.124 [1.114, 1.132] | 0.196 [0.194, 0.199] | 1.04 |
| C18-v2 | 62.729 | 62.6 | 62.7 | 1.193 [1.190, 1.199] | 0.208 [0.204, 0.214] | 1.03 |
| C23-v1 | 52.593 | 52.5 | 52.6 | 1.000 [1.000, 1.000] | 0.175 [0.172, 0.178] | 1.03 |
| C23-v2 | 66.637 | 65.5 | 66.6 | 1.266 [1.261, 1.280] | 0.221 [0.218, 0.223] | 1.03 |
| AA | 307.192 | 305.0 | 307.2 | 5.849 [5.763, 6.524] | 1.025 [1.005, 1.140] | 1.17 |

### exceptions (args 1000000 10; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 201.773 | 200.1 | 201.8 | 14.573 [14.460, 14.662] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 281.396 | 278.6 | 281.4 | 20.166 [19.875, 20.734] | 1.391 [1.365, 1.418] | 1.03 |
| r8954 | 238.985 | 233.7 | 239.0 | 17.230 [16.958, 17.414] | 1.186 [1.164, 1.201] | 1.03 |
| C1 | 174.407 | 172.7 | 174.4 | 12.511 [12.472, 12.757] | 0.864 [0.856, 0.871] | 1.04 |
| C1-ltooff | 170.356 | 167.7 | 170.4 | 12.248 [12.131, 12.410] | 0.841 [0.835, 0.849] | 1.06 |
| C2 | = C1 | | | | | |
| C18-v1 | 15.377 | 15.3 | 15.4 | 1.110 [1.094, 1.137] | 0.076 [0.075, 0.078] | 1.04 |
| C18-v2 | 25.342 | 24.8 | 25.3 | 1.825 [1.808, 1.831] | 0.125 [0.124, 0.126] | 1.03 |
| C23-v1 | 15.786 | 15.5 | 15.8 | 1.141 [1.117, 1.146] | 0.078 [0.077, 0.079] | 1.03 |
| C23-v2 | 13.881 | 13.7 | 13.9 | 1.000 [1.000, 1.000] | 0.069 [0.068, 0.069] | 1.04 |
| AA | 175.017 | 172.6 | 175.0 | 12.568 [12.432, 12.727] | 0.864 [0.853, 0.877] | 1.04 |

### graph_bfs (args 100000 20; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 145.061 | 141.8 | 145.1 | 4.517 [4.305, 5.052] | 1.000 [1.000, 1.000] | 1.18 |
| d918 | 208.880 | 204.6 | 208.9 | 6.561 [5.623, 7.726] | 1.454 [1.241, 1.572] | 1.46 |
| r8954 | 152.349 | 149.1 | 152.3 | 4.744 [4.446, 6.223] | 1.050 [0.979, 1.232] | 1.40 |
| C1 | 148.160 | 144.2 | 148.2 | 4.662 [4.379, 4.742] | 1.014 [0.944, 1.060] | 1.14 |
| C1-ltooff | 150.638 | 148.7 | 150.6 | 4.628 [4.287, 4.868] | 1.007 [0.855, 1.086] | 1.18 |
| C2 | = C1 | | | | | |
| C18-v1 | 33.815 | 31.3 | 33.8 | 1.057 [1.031, 1.084] | 0.235 [0.209, 0.246] | 1.06 |
| C18-v2 | 32.423 | 31.3 | 32.4 | 1.023 [1.014, 1.036] | 0.229 [0.202, 0.237] | 1.07 |
| C23-v1 | 31.730 | 30.0 | 31.7 | 1.000 [1.000, 1.000] | 0.221 [0.198, 0.232] | 1.05 |
| C23-v2 | 32.087 | 30.0 | 32.1 | 1.006 [0.994, 1.042] | 0.225 [0.199, 0.235] | 1.06 |
| AA | 144.482 | 143.9 | 144.5 | 4.552 [4.325, 5.283] | 1.020 [0.975, 1.093] | 1.26 |

### hashmap_churn (args 400000 16; E = C18-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 187.909 | 185.5 | 187.9 | 3.808 [3.695, 3.886] | 1.000 [1.000, 1.000] | 1.04 |
| d918 | 219.010 | 214.6 | 219.0 | 4.434 [4.360, 4.483] | 1.166 [1.145, 1.181] | 1.02 |
| r8954 | 200.368 | 195.3 | 200.4 | 4.064 [4.014, 4.111] | 1.067 [1.050, 1.075] | 1.02 |
| C1 | 185.610 | 183.5 | 185.6 | 3.752 [3.718, 3.799] | 0.988 [0.969, 0.998] | 1.03 |
| C1-ltooff | 195.796 | 193.5 | 195.8 | 3.976 [3.925, 4.003] | 1.038 [1.025, 1.072] | 1.04 |
| C2 | = C1 | | | | | |
| C18-v1 | 54.497 | 53.3 | 54.5 | 1.113 [1.101, 1.124] | 0.290 [0.286, 0.296] | 1.04 |
| C18-v2 | 49.324 | 47.9 | 49.3 | 1.000 [1.000, 1.000] | 0.263 [0.257, 0.271] | 1.03 |
| C23-v1 | 62.963 | 61.7 | 63.0 | 1.279 [1.267, 1.302] | 0.334 [0.330, 0.346] | 1.05 |
| C23-v2 | 58.827 | 57.3 | 58.8 | 1.193 [1.172, 1.202] | 0.313 [0.304, 0.320] | 1.07 |
| AA | 185.072 | 181.9 | 185.1 | 3.752 [3.673, 3.781] | 0.987 [0.962, 1.001] | 1.03 |

### json_parse (args 20000 55; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 408.266 | 405.5 | 408.3 | 7.069 [6.897, 7.173] | 1.000 [1.000, 1.000] | 1.05 |
| d918 | 583.937 | 581.0 | 583.9 | 10.106 [9.844, 10.345] | 1.438 [1.397, 1.465] | 1.07 |
| r8954 | 439.372 | 435.0 | 439.4 | 7.618 [7.284, 7.751] | 1.076 [1.056, 1.085] | 1.07 |
| C1 | 426.189 | 423.1 | 426.2 | 7.364 [7.111, 7.471] | 1.038 [1.029, 1.070] | 1.06 |
| C1-ltooff | 419.459 | 416.2 | 419.5 | 7.255 [7.031, 7.372] | 1.026 [0.998, 1.055] | 1.05 |
| C2 | = C1 | | | | | |
| C18-v1 | 68.907 | 64.8 | 68.9 | 1.184 [1.158, 1.225] | 0.168 [0.166, 0.171] | 1.07 |
| C18-v2 | 59.017 | 57.7 | 59.0 | 1.023 [1.000, 1.096] | 0.145 [0.142, 0.152] | 1.13 |
| C23-v1 | 69.237 | 66.5 | 69.2 | 1.201 [1.179, 1.240] | 0.170 [0.167, 0.174] | 1.12 |
| C23-v2 | 58.052 | 55.2 | 58.1 | 1.000 [1.000, 1.000] | 0.141 [0.139, 0.145] | 1.04 |
| AA | 421.690 | 418.3 | 421.7 | 7.270 [7.163, 7.368] | 1.032 [1.019, 1.043] | 1.03 |

### kmeans (args 100000 5; E = C18-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 253.244 | 249.9 | 253.2 | 14.400 [14.053, 14.707] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 333.248 | 329.1 | 333.2 | 18.962 [18.728, 19.178] | 1.316 [1.295, 1.349] | 1.03 |
| r8954 | 273.686 | 267.9 | 273.7 | 15.617 [15.337, 15.852] | 1.074 [1.065, 1.111] | 1.04 |
| C1 | 255.145 | 252.9 | 255.1 | 14.347 [14.285, 14.695] | 1.004 [0.994, 1.019] | 1.03 |
| C1-ltooff | 252.633 | 251.1 | 252.6 | 14.372 [14.129, 15.223] | 1.002 [0.994, 1.038] | 1.10 |
| C2 | = C1 | | | | | |
| C18-v1 | 17.642 | 16.8 | 17.6 | 1.002 [0.998, 1.028] | 0.069 [0.068, 0.073] | 1.07 |
| C18-v2 | 17.574 | 16.5 | 17.6 | 1.000 [1.000, 1.000] | 0.069 [0.068, 0.071] | 1.03 |
| C23-v1 | 17.990 | 17.0 | 18.0 | 1.019 [1.012, 1.030] | 0.071 [0.069, 0.073] | 1.03 |
| C23-v2 | 18.158 | 17.8 | 18.2 | 1.032 [1.017, 1.051] | 0.072 [0.069, 0.073] | 1.04 |
| AA | 255.383 | 253.5 | 255.4 | 14.426 [14.266, 14.771] | 1.005 [0.996, 1.019] | 1.04 |

### knapsack (args 10000 500; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 5083.341 | 5079.7 | 5083.3 | 97.224 [96.369, 98.105] | 1.000 [1.000, 1.000] | 1.02 |
| d918 | 7169.162 | 7162.6 | 7169.2 | 136.789 [135.769, 138.251] | 1.414 [1.388, 1.425] | 1.03 |
| r8954 | 5682.661 | 5676.6 | 5682.7 | 108.187 [107.902, 109.565] | 1.118 [1.110, 1.122] | 1.02 |
| C1 | 5114.147 | 5106.8 | 5114.1 | 97.377 [96.656, 98.112] | 0.999 [0.994, 1.016] | 1.03 |
| C1-ltooff | 5581.525 | 5574.3 | 5581.5 | 106.731 [105.671, 108.172] | 1.098 [1.086, 1.109] | 1.01 |
| C2 | = C1 | | | | | |
| C18-v1 | 174.241 | 174.1 | 174.2 | 3.330 [3.254, 3.690] | 0.034 [0.034, 0.038] | 1.15 |
| C18-v2 | 65.426 | 64.5 | 65.4 | 1.242 [1.116, 1.253] | 0.013 [0.011, 0.013] | 1.13 |
| C23-v1 | 173.428 | 173.3 | 173.4 | 3.308 [3.291, 3.392] | 0.034 [0.034, 0.035] | 1.06 |
| C23-v2 | 52.526 | 51.8 | 52.5 | 1.000 [1.000, 1.000] | 0.010 [0.010, 0.010] | 1.03 |
| AA | 5115.846 | 5111.6 | 5115.8 | 97.526 [96.585, 98.233] | 1.003 [0.992, 1.012] | 1.01 |

### merge_sort (args 200000 3; E = C18-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 157.387 | 154.6 | 157.4 | 7.736 [7.605, 7.926] | 1.000 [1.000, 1.000] | 1.02 |
| d918 | 211.262 | 208.0 | 211.3 | 10.433 [10.196, 10.716] | 1.342 [1.322, 1.351] | 1.03 |
| r8954 | 170.696 | 166.4 | 170.7 | 8.402 [8.149, 8.660] | 1.079 [1.063, 1.094] | 1.04 |
| C1 | 154.871 | 153.9 | 154.9 | 7.696 [7.502, 7.964] | 0.983 [0.976, 1.007] | 1.05 |
| C1-ltooff | 155.751 | 154.4 | 155.8 | 7.720 [7.482, 7.940] | 0.987 [0.978, 1.008] | 1.05 |
| C2 | = C1 | | | | | |
| C18-v1 | 20.669 | 19.7 | 20.7 | 1.015 [0.992, 1.036] | 0.131 [0.127, 0.135] | 1.10 |
| C18-v2 | 20.109 | 19.3 | 20.1 | 1.000 [1.000, 1.000] | 0.129 [0.126, 0.131] | 1.07 |
| C23-v1 | 22.137 | 21.0 | 22.1 | 1.101 [1.069, 1.105] | 0.140 [0.139, 0.144] | 1.06 |
| C23-v2 | 22.597 | 21.0 | 22.6 | 1.114 [1.091, 1.146] | 0.143 [0.140, 0.147] | 1.09 |
| AA | 154.938 | 152.8 | 154.9 | 7.627 [7.503, 7.950] | 0.982 [0.977, 1.003] | 1.03 |

### order_report (args 100000 100; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 322.570 | 321.4 | 322.6 | 31.812 [31.023, 32.668] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 345.696 | 340.6 | 345.7 | 34.038 [32.980, 34.711] | 1.070 [1.059, 1.076] | 1.03 |
| r8954 | 334.551 | 330.3 | 334.6 | 32.929 [32.090, 34.017] | 1.037 [1.030, 1.052] | 1.03 |
| C1 | 330.418 | 328.2 | 330.4 | 32.462 [31.722, 33.195] | 1.023 [1.016, 1.040] | 1.07 |
| C1-ltooff | 333.693 | 330.7 | 333.7 | 32.938 [31.952, 33.557] | 1.035 [1.021, 1.045] | 1.06 |
| C2 | = C1 | | | | | |
| C18-v1 | 14.646 | 14.0 | 14.6 | 1.432 [1.375, 1.506] | 0.046 [0.044, 0.047] | 1.12 |
| C18-v2 | 15.677 | 14.7 | 15.7 | 1.557 [1.521, 1.569] | 0.049 [0.048, 0.050] | 1.07 |
| C23-v1 | 10.140 | 9.1 | 10.1 | 1.000 [1.000, 1.000] | 0.031 [0.031, 0.032] | 1.07 |
| C23-v2 | 10.707 | 9.7 | 10.7 | 1.051 [1.036, 1.080] | 0.033 [0.032, 0.034] | 1.08 |
| AA | 329.886 | 328.8 | 329.9 | 32.381 [31.765, 33.388] | 1.021 [1.005, 1.034] | 1.04 |

### poly_eval (args 100000 83; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 302.359 | 300.5 | 302.4 | 6.980 [6.831, 7.337] | 1.000 [1.000, 1.000] | 1.09 |
| d918 | 422.059 | 417.8 | 422.1 | 9.594 [9.551, 9.782] | 1.390 [1.307, 1.410] | 1.03 |
| r8954 | 310.217 | 306.0 | 310.2 | 7.040 [6.985, 7.186] | 1.026 [0.959, 1.036] | 1.03 |
| C1 | 308.269 | 306.7 | 308.3 | 7.015 [6.961, 7.145] | 1.022 [0.956, 1.026] | 1.02 |
| C1-ltooff | 309.110 | 306.5 | 309.1 | 7.003 [6.883, 7.171] | 1.020 [0.964, 1.028] | 1.03 |
| C2 | = C1 | | | | | |
| C18-v1 | 211.996 | 211.5 | 212.0 | 4.808 [4.788, 4.872] | 0.700 [0.657, 0.705] | 1.03 |
| C18-v2 | 79.890 | 79.7 | 79.9 | 1.820 [1.809, 1.826] | 0.263 [0.248, 0.266] | 1.03 |
| C23-v1 | 84.472 | 84.0 | 84.5 | 1.916 [1.912, 1.926] | 0.277 [0.262, 0.281] | 1.03 |
| C23-v2 | 43.995 | 43.9 | 44.0 | 1.000 [1.000, 1.000] | 0.143 [0.136, 0.146] | 1.03 |
| AA | 309.118 | 306.9 | 309.1 | 7.018 [6.999, 7.130] | 1.025 [0.958, 1.029] | 1.03 |

### prefix_sums (args 200000 143; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 251.955 | 249.8 | 252.0 | 5.711 [5.557, 5.740] | 1.000 [1.000, 1.000] | 1.01 |
| d918 | 306.776 | 303.5 | 306.8 | 6.944 [6.770, 7.043] | 1.222 [1.210, 1.233] | 1.02 |
| r8954 | 265.478 | 261.9 | 265.5 | 6.007 [5.965, 6.067] | 1.053 [1.047, 1.075] | 1.01 |
| C1 | 177.688 | 176.5 | 177.7 | 4.034 [3.979, 4.064] | 0.708 [0.703, 0.716] | 1.01 |
| C1-ltooff | 179.545 | 177.3 | 179.5 | 4.078 [4.014, 4.129] | 0.713 [0.711, 0.724] | 1.02 |
| C2 | = C1 | | | | | |
| C18-v1 | 96.787 | 95.3 | 96.8 | 2.193 [2.105, 2.204] | 0.384 [0.383, 0.386] | 1.02 |
| C18-v2 | 49.071 | 48.1 | 49.1 | 1.107 [1.094, 1.123] | 0.195 [0.192, 0.198] | 1.03 |
| C23-v1 | 91.711 | 90.6 | 91.7 | 2.080 [2.011, 2.090] | 0.364 [0.362, 0.367] | 1.02 |
| C23-v2 | 44.117 | 42.7 | 44.1 | 1.000 [1.000, 1.000] | 0.175 [0.174, 0.180] | 1.03 |
| AA | 178.114 | 175.9 | 178.1 | 4.031 [3.986, 4.051] | 0.708 [0.702, 0.719] | 1.02 |

### priority_queue (args 200000 2; E = C18-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 168.973 | 166.6 | 169.0 | 10.338 [10.158, 10.472] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 232.808 | 229.0 | 232.8 | 14.219 [14.032, 14.427] | 1.378 [1.366, 1.390] | 1.03 |
| r8954 | 184.207 | 180.7 | 184.2 | 11.289 [11.150, 11.387] | 1.092 [1.075, 1.115] | 1.02 |
| C1 | 145.286 | 143.3 | 145.3 | 8.886 [8.767, 8.998] | 0.861 [0.852, 0.872] | 1.02 |
| C1-ltooff | 145.198 | 143.3 | 145.2 | 8.909 [8.790, 8.944] | 0.859 [0.851, 0.874] | 1.02 |
| C2 | = C1 | | | | | |
| C18-v1 | 17.808 | 17.7 | 17.8 | 1.088 [1.082, 1.108] | 0.106 [0.104, 0.107] | 1.03 |
| C18-v2 | 16.347 | 16.2 | 16.3 | 1.000 [1.000, 1.000] | 0.097 [0.095, 0.098] | 1.02 |
| C23-v1 | 17.869 | 17.8 | 17.9 | 1.085 [1.080, 1.095] | 0.105 [0.105, 0.107] | 1.02 |
| C23-v2 | 16.410 | 15.5 | 16.4 | 1.003 [0.991, 1.011] | 0.097 [0.095, 0.099] | 1.04 |
| AA | 145.241 | 143.9 | 145.2 | 8.908 [8.773, 9.024] | 0.862 [0.851, 0.873] | 1.02 |

### records (args 100000 150; E = C23-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 128.346 | 126.2 | 128.3 | 10.046 [9.584, 10.189] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 189.072 | 185.9 | 189.1 | 14.808 [14.627, 15.063] | 1.491 [1.460, 1.518] | 1.05 |
| r8954 | 136.004 | 132.4 | 136.0 | 10.590 [10.477, 10.915] | 1.061 [1.043, 1.112] | 1.08 |
| C1 | 135.094 | 133.6 | 135.1 | 10.563 [10.164, 10.699] | 1.053 [1.040, 1.075] | 1.04 |
| C1-ltooff | 129.754 | 127.8 | 129.8 | 10.134 [9.707, 10.249] | 1.015 [1.002, 1.021] | 1.03 |
| C2 | = C1 | | | | | |
| C18-v1 | 18.120 | 17.1 | 18.1 | 1.405 [1.380, 1.434] | 0.140 [0.139, 0.144] | 1.03 |
| C18-v2 | 17.500 | 17.3 | 17.5 | 1.367 [1.343, 1.383] | 0.136 [0.135, 0.140] | 1.04 |
| C23-v1 | 17.899 | 17.6 | 17.9 | 1.403 [1.390, 1.415] | 0.139 [0.138, 0.146] | 1.05 |
| C23-v2 | 12.756 | 12.3 | 12.8 | 1.000 [1.000, 1.000] | 0.100 [0.098, 0.104] | 1.04 |
| AA | 134.907 | 133.8 | 134.9 | 10.594 [10.139, 10.772] | 1.056 [1.042, 1.071] | 1.04 |

### rle (args 1000000 48; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 204.868 | 201.5 | 204.9 | 3.415 [3.281, 3.473] | 1.000 [1.000, 1.000] | 1.02 |
| d918 | 263.417 | 258.2 | 263.4 | 4.398 [4.253, 4.508] | 1.296 [1.270, 1.334] | 1.07 |
| r8954 | 214.228 | 210.5 | 214.2 | 3.566 [3.484, 3.716] | 1.059 [1.029, 1.077] | 1.06 |
| C1 | 217.836 | 215.7 | 217.8 | 3.635 [3.514, 3.727] | 1.067 [1.061, 1.073] | 1.03 |
| C1-ltooff | 205.665 | 203.5 | 205.7 | 3.463 [3.329, 3.515] | 1.015 [1.004, 1.025] | 1.03 |
| C2 | = C1 | | | | | |
| C18-v1 | 64.009 | 62.6 | 64.0 | 1.061 [1.042, 1.076] | 0.313 [0.309, 0.318] | 1.03 |
| C18-v2 | 63.300 | 62.3 | 63.3 | 1.050 [1.027, 1.071] | 0.309 [0.305, 0.315] | 1.04 |
| C23-v1 | 60.097 | 59.0 | 60.1 | 1.000 [1.000, 1.000] | 0.293 [0.288, 0.305] | 1.05 |
| C23-v2 | 60.644 | 59.1 | 60.6 | 1.010 [0.999, 1.023] | 0.298 [0.288, 0.304] | 1.05 |
| AA | 217.404 | 215.4 | 217.4 | 3.645 [3.501, 3.742] | 1.077 [1.045, 1.081] | 1.05 |

### state_monad (args 1000000 195; E = C18-v2)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 3790.798 | 3789.0 | 3790.8 | 124.564 [122.664, 126.078] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 4317.833 | 4300.6 | 4317.8 | 141.069 [139.593, 144.632] | 1.134 [1.126, 1.147] | 1.02 |
| r8954 | 3481.899 | 3465.0 | 3481.9 | 113.601 [111.793, 116.612] | 0.916 [0.909, 0.921] | 1.03 |
| C1 | 1571.516 | 1570.0 | 1571.5 | 51.524 [50.252, 52.640] | 0.413 [0.410, 0.422] | 1.04 |
| C1-ltooff | 1508.936 | 1506.5 | 1508.9 | 50.232 [48.711, 52.257] | 0.401 [0.389, 0.425] | 1.11 |
| C2 | = C1 | | | | | |
| C18-v1 | 115.921 | 115.5 | 115.9 | 3.853 [3.772, 3.924] | 0.031 [0.030, 0.032] | 1.31 |
| C18-v2 | 30.639 | 30.6 | 30.6 | 1.000 [1.000, 1.000] | 0.008 [0.008, 0.008] | 1.04 |
| C23-v1 | 147.518 | 146.4 | 147.5 | 4.813 [3.733, 5.081] | 0.039 [0.030, 0.040] | 1.42 |
| C23-v2 | 65.947 | 65.8 | 65.9 | 2.150 [2.128, 2.205] | 0.017 [0.017, 0.018] | 1.04 |
| AA | 1574.954 | 1573.3 | 1575.0 | 51.582 [50.841, 52.196] | 0.414 [0.408, 0.419] | 1.02 |

### string_builder (args 100000 79; E = C18-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 292.253 | 290.0 | 292.3 | 2.339 [2.298, 2.469] | 1.000 [1.000, 1.000] | 1.14 |
| d918 | 314.414 | 310.0 | 314.4 | 2.505 [2.422, 2.555] | 1.083 [0.979, 1.099] | 1.06 |
| r8954 | 304.747 | 300.3 | 304.7 | 2.447 [2.422, 2.508] | 1.054 [0.990, 1.091] | 1.06 |
| C1 | 292.734 | 291.4 | 292.7 | 2.343 [2.323, 2.374] | 1.002 [0.961, 1.014] | 1.05 |
| C1-ltooff | 294.934 | 293.2 | 294.9 | 2.367 [2.304, 2.410] | 1.008 [0.964, 1.018] | 1.05 |
| C2 | = C1 | | | | | |
| C18-v1 | 125.066 | 123.8 | 125.1 | 1.000 [1.000, 1.000] | 0.428 [0.405, 0.435] | 1.02 |
| C18-v2 | 292.400 | 291.1 | 292.4 | 2.337 [2.325, 2.356] | 0.999 [0.946, 1.025] | 1.01 |
| C23-v1 | 125.800 | 124.6 | 125.8 | 1.005 [1.000, 1.021] | 0.430 [0.408, 0.438] | 1.01 |
| C23-v2 | 290.418 | 289.5 | 290.4 | 2.326 [2.315, 2.344] | 0.995 [0.942, 1.010] | 1.02 |
| AA | 293.057 | 291.5 | 293.1 | 2.354 [2.333, 2.382] | 1.004 [0.953, 1.015] | 1.04 |

### text_format (args 20000 25; E = C18-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 239.466 | 237.8 | 239.5 | 15.497 [15.318, 15.601] | 1.000 [1.000, 1.000] | 1.04 |
| d918 | 255.798 | 251.5 | 255.8 | 16.548 [16.166, 16.695] | 1.068 [1.056, 1.071] | 1.03 |
| r8954 | 249.135 | 244.9 | 249.1 | 16.142 [15.700, 16.353] | 1.046 [1.013, 1.054] | 1.03 |
| C1 | 239.987 | 237.8 | 240.0 | 15.615 [15.129, 15.696] | 1.002 [0.978, 1.015] | 1.03 |
| C1-ltooff | 238.729 | 236.5 | 238.7 | 15.381 [15.106, 15.700] | 0.994 [0.986, 1.005] | 1.03 |
| C2 | = C1 | | | | | |
| C18-v1 | 15.501 | 15.4 | 15.5 | 1.000 [1.000, 1.000] | 0.065 [0.064, 0.065] | 1.03 |
| C18-v2 | 59.402 | 59.3 | 59.4 | 3.838 [3.790, 3.873] | 0.248 [0.246, 0.249] | 1.02 |
| C23-v1 | 15.630 | 15.6 | 15.6 | 1.008 [0.994, 1.015] | 0.065 [0.064, 0.066] | 1.02 |
| C23-v2 | 57.819 | 57.7 | 57.8 | 3.740 [3.689, 3.766] | 0.241 [0.238, 0.243] | 1.02 |
| AA | 240.565 | 239.4 | 240.6 | 15.563 [15.264, 15.791] | 1.003 [0.987, 1.026] | 1.03 |

### union_find (args 300000 7; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 122.281 | 120.0 | 122.3 | 3.916 [3.883, 4.020] | 1.000 [1.000, 1.000] | 1.12 |
| d918 | 147.666 | 143.0 | 147.7 | 4.735 [4.646, 4.839] | 1.202 [1.182, 1.221] | 1.02 |
| r8954 | 128.558 | 124.2 | 128.6 | 4.096 [4.069, 4.249] | 1.051 [1.032, 1.067] | 1.02 |
| C1 | 122.454 | 122.1 | 122.5 | 3.946 [3.905, 4.024] | 1.006 [1.000, 1.015] | 1.04 |
| C1-ltooff | 123.022 | 120.9 | 123.0 | 3.948 [3.877, 4.011] | 1.005 [0.986, 1.011] | 1.06 |
| C2 | = C1 | | | | | |
| C18-v1 | 31.651 | 30.6 | 31.7 | 1.011 [1.002, 1.027] | 0.260 [0.250, 0.262] | 1.04 |
| C18-v2 | 34.502 | 33.5 | 34.5 | 1.103 [1.090, 1.117] | 0.280 [0.274, 0.286] | 1.05 |
| C23-v1 | 31.296 | 30.4 | 31.3 | 1.000 [1.000, 1.000] | 0.255 [0.249, 0.258] | 1.04 |
| C23-v2 | 34.341 | 33.4 | 34.3 | 1.095 [1.081, 1.114] | 0.279 [0.273, 0.283] | 1.03 |
| AA | 123.061 | 120.4 | 123.1 | 3.936 [3.855, 4.061] | 1.002 [0.990, 1.013] | 1.13 |

### utf8_decode (args 500000 27; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 266.071 | 264.8 | 266.1 | 16.235 [15.040, 17.722] | 1.000 [1.000, 1.000] | 1.16 |
| d918 | 327.777 | 322.6 | 327.8 | 20.180 [19.977, 20.485] | 1.229 [1.132, 1.342] | 1.05 |
| r8954 | 300.906 | 295.7 | 300.9 | 18.759 [17.856, 19.461] | 1.178 [1.043, 1.230] | 1.09 |
| C1 | 241.854 | 239.3 | 241.9 | 14.844 [14.549, 16.245] | 0.914 [0.840, 1.003] | 1.21 |
| C1-ltooff | 241.898 | 240.7 | 241.9 | 15.003 [14.594, 17.502] | 0.936 [0.857, 1.076] | 1.20 |
| C2 | = C1 | | | | | |
| C18-v1 | 16.276 | 15.7 | 16.3 | 1.001 [0.991, 1.018] | 0.061 [0.056, 0.067] | 1.05 |
| C18-v2 | 22.860 | 22.7 | 22.9 | 1.414 [1.387, 1.426] | 0.087 [0.079, 0.093] | 1.04 |
| C23-v1 | 16.245 | 15.3 | 16.2 | 1.000 [1.000, 1.000] | 0.062 [0.056, 0.066] | 1.03 |
| C23-v2 | 22.805 | 22.2 | 22.8 | 1.398 [1.392, 1.418] | 0.087 [0.079, 0.093] | 1.03 |
| AA | 240.895 | 238.9 | 240.9 | 15.008 [14.532, 16.318] | 0.925 [0.850, 1.016] | 1.19 |

### wordcount (args 100000 27; E = C23-v1)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 179.818 | 177.8 | 179.8 | 7.992 [7.822, 8.175] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 198.247 | 193.1 | 198.2 | 8.824 [8.720, 8.979] | 1.105 [1.077, 1.125] | 1.03 |
| r8954 | 182.629 | 177.5 | 182.6 | 8.117 [8.002, 8.245] | 1.013 [0.991, 1.036] | 1.03 |
| C1 | 178.582 | 176.4 | 178.6 | 7.902 [7.725, 8.016] | 0.989 [0.966, 1.005] | 1.03 |
| C1-ltooff | 182.645 | 180.0 | 182.6 | 8.090 [7.989, 8.346] | 1.015 [1.001, 1.026] | 1.06 |
| C2 | = C1 | | | | | |
| C18-v1 | 22.596 | 21.9 | 22.6 | 1.006 [0.989, 1.018] | 0.125 [0.122, 0.128] | 1.03 |
| C18-v2 | 32.327 | 32.1 | 32.3 | 1.438 [1.417, 1.440] | 0.180 [0.175, 0.182] | 1.02 |
| C23-v1 | 22.458 | 22.3 | 22.5 | 1.000 [1.000, 1.000] | 0.125 [0.122, 0.128] | 1.02 |
| C23-v2 | 33.404 | 32.8 | 33.4 | 1.487 [1.469, 1.504] | 0.185 [0.181, 0.190] | 1.04 |
| AA | 180.211 | 176.0 | 180.2 | 8.020 [7.681, 8.094] | 0.988 [0.975, 1.007] | 1.05 |

### nb_divisor_sum/small (args 1000000 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 11.165 | 13.7 | 15.8 | 11204.115 [9226.069, 11934.208] | 1.000 [1.000, 1.000] | 1.02 |
| d918 | 11.154 | 14.2 | 17.7 | 11142.590 [9363.201, 11753.430] | 1.001 [0.984, 1.015] | 1.04 |
| r8954 | 11.161 | 14.0 | 17.6 | 11222.353 [9361.714, 11974.360] | 1.003 [0.981, 1.016] | 1.03 |
| C1 | 10.959 | 13.4 | 14.9 | 10917.304 [9106.699, 11389.594] | 0.983 [0.963, 0.987] | 1.01 |
| C1-ltooff | 10.963 | 13.7 | 16.0 | 10884.795 [8998.593, 11681.002] | 0.979 [0.970, 0.984] | 1.02 |
| C2 | 10.903 | 13.3 | 14.8 | 10833.113 [8984.015, 11549.867] | 0.974 [0.957, 0.981] | 1.01 |
| expert | 0.001 | 0.3 | 0.4 | 1.000 [1.000, 1.000] | 0.000 [0.000, 0.000] | 1.98 |
| AA | 10.945 | 13.5 | 14.6 | 10996.517 [9079.199, 11594.561] | 0.978 [0.967, 0.987] | 1.02 |

### nb_walsh_hadamard/small (args 1024 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 8.719 | 11.2 | 12.4 | 4863.680 [4781.303, 4898.428] | 1.000 [1.000, 1.000] | 1.02 |
| d918 | 10.646 | 13.1 | 16.1 | 5839.053 [5667.379, 6030.162] | 1.216 [1.161, 1.228] | 1.14 |
| r8954 | 8.760 | 11.3 | 14.5 | 4848.550 [4809.468, 4908.948] | 1.002 [0.996, 1.012] | 1.02 |
| C1 | 3.649 | 4.9 | 6.0 | 2025.560 [2000.337, 2052.773] | 0.419 [0.415, 0.423] | 1.03 |
| C1-ltooff | 3.663 | 5.0 | 7.6 | 2040.405 [2005.179, 2068.517] | 0.420 [0.417, 0.427] | 1.03 |
| C2 | = C1 | | | | | |
| expert | 0.002 | 0.0 | 0.4 | 1.000 [1.000, 1.000] | 0.000 [0.000, 0.000] | 1.02 |
| AA | 3.649 | 5.0 | 6.1 | 2028.472 [2008.525, 2060.914] | 0.418 [0.414, 0.428] | 1.02 |

### nb_max_subarray/small (args 2000 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 12.546 | 15.3 | 16.3 | 7643.835 [7536.266, 7730.755] | 1.000 [1.000, 1.000] | 1.02 |
| d918 | 14.126 | 17.1 | 19.3 | 8548.138 [8489.041, 8670.395] | 1.119 [1.106, 1.132] | 1.01 |
| r8954 | 12.568 | 14.9 | 17.6 | 7595.297 [7530.276, 7714.468] | 0.996 [0.988, 1.007] | 1.02 |
| C1 | 7.293 | 8.8 | 9.9 | 4423.425 [4378.748, 4489.891] | 0.579 [0.573, 0.585] | 1.02 |
| C1-ltooff | 7.296 | 9.0 | 10.1 | 4408.075 [4393.670, 4470.890] | 0.579 [0.573, 0.583] | 1.01 |
| C2 | = C1 | | | | | |
| expert | 0.002 | 0.3 | 0.3 | 1.000 [1.000, 1.000] | 0.000 [0.000, 0.000] | 1.03 |
| AA | 7.287 | 9.0 | 10.0 | 4410.690 [4379.112, 4485.488] | 0.578 [0.572, 0.581] | 1.01 |

### nb_pipeline/small (args 100000 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 3.476 | 11.8 | 13.1 | 51.124 [50.245, 53.382] | 1.000 [1.000, 1.000] | 1.08 |
| d918 | 3.723 | 11.6 | 15.7 | 55.787 [53.676, 56.789] | 1.082 [1.021, 1.115] | 1.08 |
| r8954 | 3.181 | 11.9 | 14.9 | 46.576 [45.573, 47.989] | 0.904 [0.873, 0.931] | 1.11 |
| C1 | 3.073 | 10.2 | 11.8 | 45.740 [42.597, 46.900] | 0.886 [0.823, 0.917] | 1.12 |
| C1-ltooff | 3.115 | 10.6 | 11.8 | 45.929 [44.574, 47.121] | 0.892 [0.868, 0.911] | 1.07 |
| C2 | = C1 | | | | | |
| expert | 0.068 | 0.7 | 0.9 | 1.000 [1.000, 1.000] | 0.020 [0.019, 0.020] | 1.02 |
| AA | 3.079 | 10.5 | 11.7 | 45.034 [42.622, 47.161] | 0.886 [0.805, 0.922] | 1.14 |

### nb_pipeline/large (args 16777216 3; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 181.369 | 701.0 | 711.9 | 44.788 [42.713, 46.695] | 1.000 [1.000, 1.000] | 1.27 |
| d918 | 190.279 | 732.3 | 744.7 | 46.895 [44.605, 47.992] | 1.049 [1.006, 1.091] | 1.05 |
| r8954 | 166.296 | 671.9 | 688.5 | 41.281 [40.391, 42.857] | 0.920 [0.869, 0.957] | 1.16 |
| C1 | 162.270 | 654.6 | 666.4 | 40.912 [36.833, 50.358] | 0.917 [0.821, 1.078] | 1.29 |
| C1-ltooff | 162.232 | 647.1 | 657.6 | 40.575 [37.959, 41.793] | 0.899 [0.824, 0.933] | 1.09 |
| C2 | = C1 | | | | | |
| expert | 4.002 | 24.8 | 26.6 | 1.000 [1.000, 1.000] | 0.022 [0.021, 0.023] | 1.16 |
| AA | 160.482 | 653.1 | 661.1 | 40.097 [36.066, 42.292] | 0.895 [0.819, 0.963] | 1.57 |

### nb_chacha20/small (args 16384 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 1.186 | 3.2 | 4.3 | 49.471 [47.504, 50.061] | 1.000 [1.000, 1.000] | 1.07 |
| d918 | 2.022 | 4.4 | 6.9 | 84.348 [83.429, 88.952] | 1.702 [1.668, 1.855] | 1.07 |
| r8954 | 0.957 | 3.0 | 5.7 | 39.862 [39.366, 41.423] | 0.828 [0.791, 0.836] | 1.05 |
| C1 | 0.823 | 2.8 | 3.7 | 34.364 [33.992, 35.911] | 0.720 [0.680, 0.733] | 1.08 |
| C1-ltooff | 0.831 | 2.7 | 4.0 | 34.611 [34.323, 38.279] | 0.727 [0.690, 0.765] | 1.16 |
| C2 | = C1 | | | | | |
| expert | 0.024 | 0.4 | 0.5 | 1.000 [1.000, 1.000] | 0.020 [0.020, 0.021] | 1.02 |
| AA | 0.818 | 2.8 | 3.7 | 34.096 [33.612, 34.917] | 0.698 [0.679, 0.721] | 1.06 |

### nb_chacha20/large (args 67108864 3; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 1339.554 | 3879.1 | 3885.4 | 48.443 [46.907, 49.321] | 1.000 [1.000, 1.000] | 1.07 |
| d918 | 2340.426 | 5477.8 | 5489.9 | 83.986 [82.189, 85.151] | 1.748 [1.691, 1.791] | 1.01 |
| r8954 | 1104.840 | 3611.6 | 3618.6 | 39.429 [38.796, 40.694] | 0.826 [0.803, 0.845] | 1.07 |
| C1 | 944.531 | 3246.8 | 3255.8 | 33.799 [33.578, 34.338] | 0.708 [0.683, 0.732] | 1.04 |
| C1-ltooff | 947.203 | 3344.1 | 3347.5 | 34.270 [33.610, 34.888] | 0.720 [0.698, 0.727] | 1.04 |
| C2 | = C1 | | | | | |
| expert | 27.737 | 260.1 | 261.7 | 1.000 [1.000, 1.000] | 0.021 [0.020, 0.021] | 1.03 |
| AA | 952.730 | 3276.2 | 3284.9 | 33.900 [33.398, 34.961] | 0.712 [0.683, 0.721] | 1.07 |

### nb_matmul/small (args 96 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 13.821 | 17.6 | 19.1 | 111.915 [106.479, 112.963] | 1.000 [1.000, 1.000] | 1.05 |
| d918 | 33.541 | 41.0 | 44.6 | 269.661 [267.339, 273.707] | 2.436 [2.388, 2.526] | 1.03 |
| r8954 | 14.402 | 18.6 | 22.8 | 116.702 [114.870, 121.903] | 1.077 [1.025, 1.118] | 1.11 |
| C1 | 6.909 | 10.2 | 11.4 | 55.922 [55.575, 61.993] | 0.521 [0.497, 0.568] | 1.23 |
| C1-ltooff | 6.957 | 10.1 | 11.2 | 56.320 [53.195, 62.108] | 0.523 [0.499, 0.558] | 1.27 |
| C2 | = C1 | | | | | |
| expert | 0.124 | 0.6 | 0.7 | 1.000 [1.000, 1.000] | 0.009 [0.009, 0.009] | 1.05 |
| AA | 7.038 | 10.6 | 11.3 | 57.004 [55.709, 61.738] | 0.520 [0.501, 0.563] | 1.23 |

### nb_life/small (args 64 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 10.302 | 13.0 | 14.1 | 2316.057 [2296.303, 2335.498] | 1.000 [1.000, 1.000] | 1.01 |
| d918 | 11.432 | 14.3 | 18.3 | 2559.127 [2525.129, 2619.769] | 1.107 [1.096, 1.123] | 1.03 |
| r8954 | 9.445 | 11.8 | 15.8 | 2131.125 [2107.291, 2141.031] | 0.917 [0.914, 0.924] | 1.02 |
| C1 | 4.706 | 6.6 | 7.8 | 1057.124 [1048.427, 1085.083] | 0.457 [0.454, 0.468] | 1.03 |
| C1-ltooff | 5.300 | 7.4 | 8.4 | 1189.730 [1182.439, 1207.084] | 0.515 [0.511, 0.517] | 1.02 |
| C2 | = C1 | | | | | |
| expert | 0.004 | 0.4 | 0.4 | 1.000 [1.000, 1.000] | 0.000 [0.000, 0.000] | 1.02 |
| AA | 4.712 | 6.3 | 7.6 | 1060.806 [1053.195, 1080.230] | 0.457 [0.454, 0.468] | 1.04 |

### nb_histogram/small (args 16384 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 19.410 | 24.0 | 25.5 | 652.548 [635.197, 673.564] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 23.611 | 29.8 | 32.8 | 795.304 [773.429, 823.478] | 1.217 [1.197, 1.241] | 1.03 |
| r8954 | 19.559 | 24.5 | 28.2 | 660.288 [631.409, 673.794] | 1.000 [0.994, 1.009] | 1.03 |
| C1 | 1.430 | 3.5 | 4.5 | 47.934 [45.516, 49.656] | 0.073 [0.070, 0.075] | 1.05 |
| C1-ltooff | 1.445 | 3.8 | 4.7 | 48.399 [47.862, 49.327] | 0.074 [0.072, 0.076] | 1.05 |
| C2 | = C1 | | | | | |
| expert | 0.030 | 0.5 | 0.6 | 1.000 [1.000, 1.000] | 0.002 [0.001, 0.002] | 1.05 |
| AA | 1.441 | 3.3 | 4.7 | 48.467 [45.678, 50.589] | 0.074 [0.070, 0.075] | 1.10 |

### nb_compaction/small (args 100000 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 1.721 | 10.9 | 12.0 | 21.695 [21.435, 22.533] | 1.000 [1.000, 1.000] | 1.09 |
| d918 | 1.957 | 10.9 | 13.6 | 24.766 [24.336, 25.212] | 1.142 [1.086, 1.167] | 1.04 |
| r8954 | 1.778 | 11.1 | 13.3 | 22.442 [22.322, 22.657] | 1.031 [0.995, 1.055] | 1.02 |
| C1 | 1.714 | 9.4 | 10.3 | 21.657 [21.495, 22.403] | 1.000 [0.954, 1.037] | 1.05 |
| C1-ltooff | 1.771 | 9.2 | 10.5 | 22.403 [21.632, 22.901] | 1.003 [0.977, 1.064] | 1.08 |
| C2 | = C1 | | | | | |
| expert | 0.079 | 0.9 | 1.1 | 1.000 [1.000, 1.000] | 0.046 [0.044, 0.047] | 1.01 |
| AA | 1.712 | 10.1 | 10.3 | 21.716 [21.520, 22.423] | 1.004 [0.957, 1.041] | 1.05 |

### nb_compaction/large (args 16777216 3; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 87.699 | 597.9 | 609.7 | 17.185 [13.835, 18.006] | 1.000 [1.000, 1.000] | 1.31 |
| d918 | 97.701 | 613.2 | 624.0 | 19.530 [18.026, 20.266] | 1.111 [1.072, 1.311] | 1.28 |
| r8954 | 88.940 | 600.6 | 610.6 | 17.741 [15.653, 18.656] | 1.031 [0.985, 1.131] | 1.16 |
| C1 | 85.514 | 571.5 | 578.7 | 16.967 [13.602, 17.682] | 0.980 [0.888, 1.034] | 1.17 |
| C1-ltooff | 87.175 | 576.5 | 582.9 | 16.838 [13.640, 18.199] | 0.992 [0.890, 1.016] | 1.04 |
| C2 | = C1 | | | | | |
| expert | 5.103 | 39.2 | 41.8 | 1.000 [1.000, 1.000] | 0.058 [0.056, 0.072] | 1.50 |
| AA | 86.014 | 571.3 | 581.7 | 17.117 [13.662, 17.788] | 0.996 [0.892, 1.031] | 1.07 |

### nb_lower_bound/small (args 4096 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 13.493 | 16.0 | 17.3 | 588.501 [584.467, 594.250] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 14.774 | 18.3 | 21.1 | 645.130 [634.474, 649.189] | 1.095 [1.074, 1.124] | 1.05 |
| r8954 | 13.447 | 16.3 | 19.8 | 585.246 [579.598, 598.603] | 0.991 [0.975, 1.022] | 1.04 |
| C1 | 4.827 | 6.2 | 7.4 | 210.398 [208.473, 211.990] | 0.357 [0.353, 0.361] | 1.02 |
| C1-ltooff | 4.848 | 6.7 | 7.4 | 210.740 [208.431, 211.858] | 0.359 [0.354, 0.363] | 1.02 |
| C2 | = C1 | | | | | |
| expert | 0.023 | 0.5 | 0.5 | 1.000 [1.000, 1.000] | 0.002 [0.002, 0.002] | 1.01 |
| AA | 4.827 | 6.9 | 7.4 | 210.227 [209.104, 213.540] | 0.358 [0.354, 0.363] | 1.02 |

### nb_crc32c/small (args 16384 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 0.752 | 3.5 | 3.8 | 563.556 [556.481, 666.739] | 1.000 [1.000, 1.000] | 1.13 |
| d918 | 0.749 | 2.7 | 5.7 | 562.737 [555.634, 581.768] | 0.995 [0.892, 1.001] | 1.06 |
| r8954 | 0.768 | 2.9 | 5.8 | 576.771 [570.051, 692.597] | 1.026 [0.867, 1.061] | 1.18 |
| C1 | 0.741 | 2.4 | 3.5 | 558.462 [550.051, 573.090] | 0.985 [0.878, 0.990] | 1.05 |
| C1-ltooff | 0.741 | 2.6 | 3.6 | 555.726 [548.943, 665.224] | 0.987 [0.838, 1.026] | 1.18 |
| C2 | = C1 | | | | | |
| expert | 0.001 | 0.0 | 0.4 | 1.000 [1.000, 1.000] | 0.002 [0.001, 0.002] | 1.04 |
| AA | 0.739 | 2.3 | 3.5 | 555.256 [550.622, 564.175] | 0.984 [0.838, 0.991] | 1.01 |

### nb_crc32c/large (args 67108864 3; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 872.494 | 3053.8 | 3059.0 | 245.634 [190.543, 261.019] | 1.000 [1.000, 1.000] | 1.01 |
| d918 | 874.420 | 3054.4 | 3084.7 | 248.491 [193.001, 262.345] | 1.001 [0.998, 1.012] | 1.01 |
| r8954 | 890.516 | 3125.7 | 3136.3 | 256.398 [196.298, 266.153] | 1.022 [1.008, 1.044] | 1.03 |
| C1 | 863.203 | 2921.9 | 2933.6 | 244.938 [188.514, 259.319] | 0.989 [0.980, 0.997] | 1.01 |
| C1-ltooff | 862.045 | 2909.3 | 2914.9 | 240.020 [188.571, 259.484] | 0.989 [0.965, 0.994] | 1.03 |
| C2 | = C1 | | | | | |
| expert | 3.525 | 69.8 | 72.4 | 1.000 [1.000, 1.000] | 0.004 [0.004, 0.005] | 1.25 |
| AA | 857.019 | 2915.8 | 2924.4 | 242.150 [188.679, 256.406] | 0.984 [0.972, 0.990] | 1.02 |

### nb_nqueens/small (args 7 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 0.097 | 0.8 | 1.7 | 28.725 [26.650, 30.252] | 1.000 [1.000, 1.000] | 1.14 |
| d918 | 0.132 | 0.9 | 3.4 | 39.028 [36.650, 40.615] | 1.369 [1.239, 1.519] | 1.25 |
| r8954 | 0.101 | 0.0 | 3.5 | 29.510 [27.828, 30.685] | 1.029 [0.934, 1.167] | 2.54 |
| C1 | 0.095 | 1.4 | 1.6 | 27.845 [25.174, 28.680] | 0.984 [0.857, 1.012] | 1.21 |
| C1-ltooff | 0.098 | 0.9 | 1.8 | 28.757 [27.593, 30.667] | 1.019 [0.953, 1.086] | 1.08 |
| C2 | = C1 | | | | | |
| expert | 0.003 | 0.3 | 0.3 | 1.000 [1.000, 1.000] | 0.035 [0.033, 0.038] | 1.06 |
| AA | 0.091 | 0.0 | 1.7 | 26.789 [23.078, 28.638] | 0.901 [0.828, 1.034] | 1.32 |

### nb_expr_trees/small (args 10 8; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 0.190 | 1.0 | 2.0 | 25.692 [25.149, 26.119] | 1.000 [1.000, 1.000] | 1.03 |
| d918 | 0.240 | 1.0 | 4.1 | 32.489 [31.876, 36.453] | 1.260 [1.241, 1.429] | 2.07 |
| r8954 | 0.190 | 1.0 | 4.0 | 25.703 [24.828, 26.274] | 0.996 [0.963, 1.030] | 1.04 |
| C1 | 0.192 | 0.9 | 1.9 | 25.884 [25.145, 26.341] | 1.005 [0.993, 1.029] | 1.06 |
| C1-ltooff | 0.182 | 1.0 | 2.1 | 24.749 [23.961, 25.144] | 0.963 [0.939, 0.979] | 1.05 |
| C2 | = C1 | | | | | |
| expert | 0.007 | 0.5 | 0.5 | 1.000 [1.000, 1.000] | 0.039 [0.038, 0.040] | 1.04 |
| AA | 0.190 | 1.8 | 1.9 | 25.636 [25.080, 26.286] | 0.993 [0.976, 1.033] | 1.06 |

### nb_expr_trees/large (args 20 3; E = expert)

| variant | median ms | user ms | wall ms | time / E | time / stock | spread |
|---|---:|---:|---:|---|---|---:|
| stock | 88.908 | 206.4 | 209.6 | 18.086 [17.505, 18.469] | 1.000 [1.000, 1.000] | 1.05 |
| d918 | 103.301 | 226.3 | 232.8 | 21.160 [20.495, 21.552] | 1.171 [1.152, 1.191] | 1.05 |
| r8954 | 89.241 | 207.1 | 212.4 | 18.250 [17.946, 18.546] | 1.014 [0.987, 1.037] | 1.04 |
| C1 | 88.844 | 206.0 | 207.4 | 18.348 [17.410, 18.539] | 1.012 [0.991, 1.032] | 1.04 |
| C1-ltooff | 85.183 | 199.9 | 201.3 | 17.324 [16.692, 17.837] | 0.963 [0.947, 0.990] | 1.03 |
| C2 | = C1 | | | | | |
| expert | 4.903 | 99.8 | 102.8 | 1.000 [1.000, 1.000] | 0.055 [0.054, 0.057] | 1.09 |
| AA | 89.447 | 204.6 | 207.1 | 18.163 [17.484, 18.591] | 1.008 [0.993, 1.021] | 1.06 |

