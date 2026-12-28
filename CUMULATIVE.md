# Cumulative performance, both hardware families (28 December 2026)

One core, LLVM only (no special kernels), geometric means of time ratios; below 1 is faster. Brackets: interval over rounds.
**These are the compiler authors' scripts, programs and pass rule** (the rule was fixed after seeing data). native-benchmarks ran
the ARM64 part; it does not publish it as an independent result.

| | x86-64, shared cloud VM, commit `673e96b9` | ARM64, DGX Spark, Cortex-X925, commit `9d91d4a3` |
|:--|--:|--:|
| ordinary programs (24 / 22): against stock Lean | 0.94 [0.83, 0.96] | 0.935 [0.929, 0.946] |
| ... against `d918b012` | 0.73 [0.72, 0.82] | 0.723 [0.720, 0.731] |
| ... against `8954f5bd` | 0.88 [0.86, 1.00] | 0.872 [0.862, 0.876] |
| ... against expert C | 9.0 | 8.8 |
| ... the 8 held-out ones, stock / lean-native against expert C | 6.54 / 6.48 | 7.14 / 7.13 |
| native-benchmarks (18 cells): against stock Lean | 0.64 [0.61, 0.67] | 0.658 [0.644, 0.664] |
| ... against `d918b012` | 0.50 [0.49, 0.53] | 0.535 |
| ... against `8954f5bd` | 0.63 [0.62, 0.67] | 0.676 |
| ... against expert C | 182 | 127 |
| cells at 99 % of expert C | 0 of 42 | 0 of 40 |

## What it says

- **No visible gain over stock Lean on the 8 held-out programs, on either machine.** The gain of 6 % on ordinary programs comes
  from the programs that were open to us while we worked. The much larger gain over our own old versions is mostly the removal of
  our own slowness.
- The kernels of native-benchmarks take about two thirds of stock's time from general passes alone.
- Special kernels change nothing in main: only `divisor_sum` gets one, and its time stays the same.
- Most of the distance to expert C on native-benchmarks is another algorithm: naive C itself takes 112 times (ARM64) and 103 times
  (x86-64) expert C's time; lean-native takes 1.78 and 2.3 times naive C's.
- Slower than stock, proven by the rule, ARM64: rle 1.067, records 1.053, json_parse 1.038, order_report 1.023.
  x86-64: none with the default ThinLTO; with `--lto=off` edit_distance 1.15, rle 1.05, string_builder 1.05, order_report 1.04.
- No wrong output in any variant.

Limits: one machine per family, eight random function orders, programs small enough that code placement matters (single-order
effects under 10 % prove nothing). Full reports: `x86/REPORT.md`, `arm64/REPORT.md`.
