# From experimental kernels to one compiler

The experimental branches produce much faster code than `main` for some programs. This document says why, program by program, and in which order the ideas move into the production compiler. The goal is one compiler that picks the best justified algorithm and implementation, not a second mode. [ALGORITHM_SELECTION.md](ALGORITHM_SELECTION.md) has the design of the decision itself and the inventory of proposal families.

Read at `main` 71f70b7e, `exp/int-16` 6c4d90d8, `exp/mc-build-exe-gate` 29876c4e and `exp/mc-build-exe-arm` b5a59fc6. The audit reads code; it did not rebuild the branches. State of the rules: `main` 92b1a36e, 31 December 2026, with the first three of them.

## Where the thirteen programs stand

Small inputs, one Cortex-X925 core (DGX Spark), µs, medians of 11, 30 December 2026. `main` is 4a3980b1 with `--backend=hybrid`, before the three rules; what they changed is under [Measuring convergence](#measuring-convergence). "Experimental" is `exp/int-16` for all programs except `compaction`, where it is `exp/mc-build-exe-arm`.

| Program | main | Experimental | Expert C | Gain is | Why `main` does not do it | What brings it in |
|---|---:|---:|---:|---|---|---|
| `divisor_sum` | 1563 | 0.26 | 0.14 | algorithm: n to √n steps, then vectors | No rule knows that divisors come in pairs | Rule from `Rewrite/Divisors` |
| `max_subarray` | 1052 | 0.48 | 0.24 | algorithm: n² to n, then vectors | No rule joins summaries of segments | Rule from `Rewrite/Subarray`, with its bound on the values |
| `walsh_hadamard` | 522 | 0.65 | 0.26 | algorithm: n² to n log n, then vectors | No rule factors a sum over parities. The proof on the branch covers one kind of element | New rule over the sum, then lanes |
| `life` | 732 | 0.92 | 0.64 | 64 cells in a word, then vectors | Cells stay array elements. The proof on the branch covers one set of birth and survival rules | Bit packing as a change of representation, with a general neighbour count |
| `lower_bound` | 1043 | 6.95 | 3.31 | algorithm: linear to binary search, interleaved | The rule needs a proof that the keys are sorted; nothing looks for one | Rule from `Rewrite/Search` |
| `crc32c` | 105 | 1.94 | 0.19 | algorithm: bits to blocks | No rule reads a loop over bits as polynomial arithmetic | Rule from `Rewrite/Crc`, any constant polynomial. It is the largest proof |
| `histogram` | 206 | 4.49 | 4.23 | algorithm: 256 passes to one | No rule turns a pass per bucket into a table | Bucket rule, #535: on `main` |
| `pipeline` | 422 | 14.2 | 9.75 | code: one loop, 4-byte elements | `map` and `filter` build arrays of boxed values between loops | Fold fusion, #524 and #530: on `main`; then packed arrays |
| `expr_trees` | 27.0 | 1.83 | 1.05 | algorithm: repeated walks to one, in place | No rule composes maps over a type of the program | Walk rule, #538: on `main`; then nodes that are used again |
| `nqueens` | 13.2 | 0.58 | 0.49 | algorithm: bit masks, symmetry | Lists of placed queens stay lists | Sets of small numbers as words; no such rule exists yet |
| `matmul` | 874 | 46.1 | 17.7 | code: blocks, packing, vectors; still n³ | Each element access is a call with a bounds test, so clang does not vectorize | Rule from `Rewrite/Matmul` on packed arrays |
| `chacha20` | 116 | 4.57 | 3.43 | code: blocks side by side in vectors | Blocks are computed one after the other through array accesses | Lanes for loops over independent blocks |
| `compaction` | 256 | 19.9 | 11.3 | code: vector compress | `main` has checked machine code for such loops, but no command uses it | The machine-code route, #428 |

### The reasons in groups

- **Recognition.** The rules of `exp/int-16` are theorems with parameters, but most match one way to write the loop. Its kernels mostly match the whole definition of the benchmark. Neither may come to `main` in this form.
- **Proof coverage.** Some kernels have proofs only for the constants of the benchmark. `exp/int-16` can also install a kernel whose parameters no theorem covers. That path is not ported.
- **Lowering.** Loops over arrays go through calls with bounds tests, and elements are boxed. In the 13 programs clang vectorized 4 of 135 loops, measured without LTO.
- **Unmerged code.** The plans for filters, maps and sums in `verification/machine-code` are on `main`. The driver route to them is in #428, for one filter only.
- **Options that exclude each other.** Kernel offers, dataflow workers and `--simd` cannot be combined today, because each picks alone and assumes that it is the only one. The audit found no reason of correctness for most of these exclusions.

## One architecture, four parts

| Part | Question | Trusted? | Today |
|---|---|---|---|
| Recognition | What does this code compute? | No: a wrong answer gives no proof | `FoldFusion` (#524), `BucketTable` (#535), `TreeWalk` (#538), `KernelOffer`, `Rules/Gate` |
| Rewriting | Which other definition gives the same result? | The equation: no, the kernel checks it. Effects: `Silent` | `SourceRewrite` (#530) |
| Implementation | Which code runs for a definition? | See `TRUSTED.md` | LLVM, `KernelOffer`, `verification/machine-code` |
| Selection | Is it worth it? | No: a wrong choice costs time, not correctness | Limits in each rule, such as 128 buckets |

The common form is an equation `f = f'` between Lean definitions, checked by the kernel. A rewrite produces `f'`; an implementation takes any definition, rewritten or not. So rules compose with each other and with every later step, without a new mode. #530 is the first place on this route: it runs before code generation, by default, and `--no-rewrites` turns it off for comparisons.

A rule comes in when it has:
1. a theorem over parameters, or a proof made for each program, with the three standard axioms only;
2. at least two programs outside the benchmark that use it, and programs of nearly the same form that it must refuse;
3. measurements on ARM64 and x86-64, at least 11 interleaved rounds, with the size from which it pays;
4. a reason in the receipt for each refusal; the code then stays as it was;
5. no name, hash or input size of a benchmark anywhere.

## Order of work

| # | Step | Programs | State |
|---|---|---|---|
| 1 | Fold fusion for `map`, `filter`, `filterMap` | `pipeline` | On `main` |
| 2 | One pass with a table for a pass per bucket | `histogram` | On `main` |
| 3 | One walk for repeated maps over a tree | `expr_trees` | On `main` (#538). The in-place walk of the branch is not proved and stays out |
| 4 | Binary search for a first hit in sorted keys | `lower_bound` | Next. Theorem exists |
| 5 | Packed arrays of machine words inside a function | `pipeline`, `matmul`, `compaction` | Theorems exist; helps clang with every loop after it |
| 6 | Machine-code route for word filters, maps and sums | `compaction` | #428 needs more trusted files than `TRUSTED.md` allows: decision of the owner |
| 7 | Divisor pairs; joined segments | `divisor_sum`, `max_subarray` | Theorems exist, but the shapes are rare |
| 8 | Blocked products; lanes for independent blocks | `matmul`, `chacha20` | Needs 5 |
| 9 | Sets and grids as bits; sums over parities; checksums | `nqueens`, `life`, `walsh_hadamard`, `crc32c` | Partly research |

1 to 3 come first because their recognition is the most general and their equations need no condition on the data. 7 has larger factors, but fewer programs have such loops.

Fusion shows why the count of programs matters: among the 24 programs of `benchmarks/ordinary` it applies to one (`order_report`), and the bucket and walk rules to none.

## Measuring convergence

For each step, on one commit, one machine and in one run: `main` with its defaults, the same with `--no-rewrites`, each rule alone where they can be separated, the machine-code route, the experimental kernels, and expert C. Results of experimental branches stay in their own columns.

Of the 13 experimental gains, 3 are reached by a general rule on `main`. All three are on by default in a hybrid build and need no option.

All three on one commit (`main` c04d2ba5), each binary built with the defaults and with `--no-rewrites`, in turns on one core, small input:

| Program | Rule | Machine | Without (µs) | With (µs) | Gain | Experimental (µs) | Part of the experimental gain | Gain, large input |
|---|---|---|---:|---:|---:|---:|---:|---:|
| `pipeline` | fold fusion | ARM64 | 422 | 49.6 | 8.5 | 14.2 | 63 % | 8.5 |
| | | x86-64 | 427 | 53.5 | 8.0 | 4.05 | 45 % | 9.1 |
| `histogram` | table per bucket | ARM64 | 206 | 19.5 | 10.3 | 4.50 | 62 % | 11.5 |
| | | x86-64 | 256 | 21.8 | 11.7 | 2.39 | 53 % | 13.1 |
| `expr_trees` | one walk | ARM64 | 27.3 | 5.13 | 5.3 | 1.82 | 62 % | 7.6 |
| | | x86-64 | 30.4 | 5.64 | 5.4 | 0.78 | 46 % | 6.7 |

ARM64 is a Cortex-X925 core of a DGX Spark, x86-64 a core of a Ryzen 9 9950X in a virtual machine; medians of 15 interleaved rounds, equal answers ([ARM64](https://github.com/Th0rgal/native-benchmarks/blob/main/results/checks/spark-rewrites-on-off.json), [x86-64](https://github.com/Th0rgal/native-benchmarks/blob/main/results/checks/lean-ci-rewrites-on-off.json)). The other ten programs give the same file with and without the rules. Building takes 0.3 s longer. "Experimental" is `exp/int-16`, measured on the same machine with the same suite, but not in the same rounds.

Each binary has one placement of the code in memory. It matters for `histogram` on ARM64: over 8 random function orders the median is 25.4 µs, which is 8.1 times and 55 %.

"Part of the experimental gain" compares logarithms: with 63 %, a gain of 30 times becomes 30^0.63 = 8.5 times. An earlier version of this table had 24.0 µs and 84 % for `pipeline`. That was too good: the freeing of the array, 26 µs, came after the end of the timed part.

Over all 13 programs, `main` keeps 21 % of the experimental gain against stock Lean on ARM64 and 18 % on x86-64 (the same logarithms, summed; 2.8 of 143 times and 3.0 of 434 times). More than half of the rest is in `divisor_sum`, `walsh_hadamard`, `max_subarray` and `life`, which no rule reaches yet.

What is missing between the rules and the experimental code is the implementation: elements of 4 bytes and vectors for `pipeline`, several tables side by side for `histogram`, and nodes that are used again for `expr_trees`.

Not measured yet: each rule alone. The rules can not be turned off one by one; `--no-rewrites` turns off all. Each of the three programs uses only one of them, so for these programs the table is the same.

Whether the rules help programs that nobody wrote for them is a question for held-out programs. Compiler developers do not see those before the evaluation of a frozen compiler is over.
