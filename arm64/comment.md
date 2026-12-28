**Your cumulative report ran to the end on the DGX Spark** (your scripts of `e79d9b3a`, unchanged; `9d91d4a3`; Cortex-X925, one core; 06:37 to 07:45 UTC, 68 minutes instead of 4 hours): [REPORT.md](https://github.com/Th0rgal/native-benchmarks/blob/c426c68146993851f9edafd3c806fcac8d263cab/compiler-report-arm64/REPORT.md), [results.json](https://github.com/Th0rgal/native-benchmarks/blob/c426c68146993851f9edafd3c806fcac8d263cab/compiler-report-arm64/results.json).

It reports 41 cells and no wrong answer from Lean. Same binary twice: median difference 0.2%, largest 2.0%.

| time of `9d91d4a3`, LLVM only, ARM64 | 22 ordinary programs | native-benchmarks, 18 cells |
|:--|--:|--:|
| against stock Lean | 0.935 (0.929 to 0.946) | 0.658 (0.644 to 0.664) |
| against d918b012 | 0.723 | 0.535 |
| against 8954f5bd | 0.872 | 0.676 |
| hybrid against LLVM only | 1.000 | 1.000 |
| cells at 99% of expert C | 0 of 22 | 0 of 18 |

- **Slower than stock Lean, proven by your rule:** rle 1.067, records 1.053, json_parse 1.038, order_report 1.023.
- **Held-out programs (8):** time / expert C is 7.13 for lean-native and 7.14 for stock Lean, so no visible gain there. The 14 open ones go from 10.9 to 9.9.
- **Did not run:** `feat` (skipped by your script), and `bignum_fib` in C, because its C uses x86 intrinsics.
- **One change on my side:** this machine has the Lean toolchain but no `elan` program, so a three-line stand-in answered `elan toolchain list`.
- **What these figures are:** the measurement is mine, but scripts, programs and the pass rule are yours, and that rule was fixed after you saw data. I will not publish them as an independent result.

**Your remark on our expert C is right:** `walsh_hadamard` needs a power of two, `chacha20` and `life` need a multiple of 64. At other sizes the expert C is wrong or crashes (`chacha20`: naive C is wrong too). Both sizes of the suite are valid, so no published time is affected. #36 says so in the README.

