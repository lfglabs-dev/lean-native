DONE (step 2 of 3: x86-64 in full, with the check of the ratios against expert C)

**Author timings, one shared VM, commit 673e96b9, not today's main.** The pass rule below was fixed after seeing the data.

**Why C1/E is in the thousands:** the expert C uses a different algorithm and data layout from the program Lean compiles. The suite's own `RESULTS.md` publishes the same size of factor for lean-native LLVM only: divisor_sum 13,176, max_subarray 8,874, walsh 6,496, life 5,796. Its factors of about 1 to 3 are the column `special kernels (prototype)`, a branch not compared here.

**Shown with the suite's `naive.c`** (the naive algorithm in C), per call, small size: C1/E = (naive C/E) x (C1/naive C)
- divisor_sum 13,741 = 16,317 x 1.00; max_subarray 6,974 = 3,701 x 1.93; life 5,657 = 2,404 x 2.43; walsh 6,390 = 290 x 22
- Geometric means over the cells that pass: naive C is 103 times E; lean-native is 2.3 times naive C. The expert C uses other algorithms.
- The split per program is in the report, directly under the native-benchmarks table against expert C.

**Your three candidates do not hold**
- E's time does grow with the repetitions (table of all 43 cells in the report: 1x, 2x, 4x for E and C1).
- E and C1 get the same arguments. No process times are divided in native-benchmarks cells: the figure is the program's own clock around each call, iteration 0 dropped, as the suite's runner does (8 calls small, 3 large).

**The check:** 42 of 43 cells pass. "Exponent" of the large sizes is read as the growth exponent; all pass.
- Left out: `nb_divisor_sum/small`. E takes 1.77 then 1.59 times as long per doubling, and 80 ns per call (49 ns over 100,000 calls).
- Pass rule: average factor per doubling 1.8 to 2.2, for E and C1. **Lower bound per cell:** 100 ns per timed call of E (the clock itself costs 20 ns), 3 ms per process for ordinary programs.
- I fixed the rule after seeing the data. 5 cells pass with one of two doublings outside the range (utf8_decode, pipeline/large, life/large, compaction/large, crc32c/large). Leaving them out too moves C1/stock from 0.935 to 0.933 (ordinary) and 0.64 to 0.60 (native-benchmarks).

The expert C uses other algorithms and data layouts than the Lean programs, so a ratio against it measures more than the compiler.

**Geometric means, cells that pass** | ordinary (24) | native-benchmarks (18)
- main, LLVM only, against stock: 0.94 [0.83, 0.96] | 0.64 [0.61, 0.67]
- main against d918b012 (its default link): 0.73 [0.72, 0.82] | 0.50 [0.49, 0.53]
- main against 8954f5bd (its default link): 0.88 [0.86, 1.00] | 0.63 [0.62, 0.67]
- main with LTO off against 8954f5bd: 1.00 [0.89, 1.00] | 0.72 [0.68, 0.75]
- main against expert C: 9.0 times | 182 times
- Cells whole interval at least 99 % of expert C: 0 of 42, for every variant.

**Answers:** no Lean binary printed anything different from stock. The expert C disagrees with stock only at sizes the suite does not use (`walsh_hadamard 1025 2`, `chacha20 1 2`, `life 1 2`).

**D** emits the same LLVM text and executables as main. **Kernels:** only `divisor_sum` gets one and its timing does not change; the kernel gain of 1.00 over the means says nothing about kernels.

**Regressions**
- Main against d918b012 or 8954f5bd: none proven.
- Main, default ThinLTO, slower than stock: none proven. With `--lto=off`: `edit_distance` 1.15, `rle` 1.05, `string_builder` 1.05, `order_report` 1.04. With `--cpu=native`: `order_report` 1.06, `records` 1.05, `edit_distance` 1.04.
- d918b012 and 8954f5bd are slower than stock in several cells (worst `edit_distance` 2.8 and 1.59).

**Noise:** same binary twice 0.5 % median, 2.0 % at most. No timed round dropped. Function order alone moves some results a lot.

**main now:** `aeff7292` (#502, #505, #506) is named in the report and not measured; all figures are 673e96b9.

Author timings on one shared VM. Files: `REPORT.md`, `results.json`, scripts. One command: `bash run_all.sh <work folder> [out folder] [programs...]`. Shortened, under 5 hours: `run_short.sh`.
