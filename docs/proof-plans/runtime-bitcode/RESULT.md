# Lean's allocator and object runtime as bitcode: result

Base `c6db9bd0`, Lean 4.37.1, measured on 2027-01-01 and 02 on an ARM64 virtual machine (Apple processor, 32 CPUs, Linux 6.12.109, pages of 16 KiB, transparent huge pages `always`).
`DESIGN.md` has the design, `PREMISES.md` what is assumed, `TRUSTED-PROPOSAL.md` the text that `TRUSTED.md` would need.

## Recommendation

**Feasible, and worth it on ARM64: the 24 ordinary programs need 0.900 of the base's time.** Keep it as an option that is off by default. Do not merge it before the text of `TRUSTED.md` is decided: with
the option on, one sentence there is false. **Do not make it the default yet.** What is missing for that:

1. *Approval of the premises P1 to P5.* The largest is P3: the optimizer sees allocator, runtime and program together, and no theorem here speaks about that. The tests found no fault; they do not prove that there is none.
2. *A way for the texts to reach users, and the legal question.* They are 6.4 MB (0.5 MB as `xz`) and hold parts of headers under LGPL and GPL. They are not in this branch. Without them each build is linked as today and says so.
3. *x86-64.* The sources give the same symbols and nearly the same machine code there, but no program was linked or run. It has no pins, so the option does nothing there.
4. *CI with the texts.* Without them `RuntimeBitcodeTests` skips every case that needs them.
5. *ThreadSanitizer and AddressSanitizer* on the runtime built this way. Neither was run.

**Without any of this** about 1.7 % can be had on ARM64: the two target features at the link alone, with no bitcode, give 0.983 on the 16 open programs (`stock.o` is then inlined into native functions).
That is a change of every build on ARM64. It was measured as an experiment and is not in this branch.

## What was built

`lean-native build-exe --backend=hybrid --runtime-bitcode` compiles the two texts with the toolchain's clang at first use, keeps the objects in the local cache under their digest, and links them before `libleanrt.a`.
`LeanNative/Driver/RuntimeBitcode.lean` is the driver, `scripts/runtime_bitcode.py` makes and compares the texts, `LeanNative/Tests/RuntimeBitcodeTests.lean` has the tests. No change for a build without the option.

**The point that decided the result.** The first version linked the bitcode and gained nothing (1.008, control 1.001). LLVM inlines a function only into callers that have its target features. On ARM64 clang gives `v8a` and
`outline-atomics` to C and C++ code; the functions of `lnir.o` name none. So the allocator was inlined into no native function. `-mattr=+v8a,+outline-atomics` at the link repairs it. A test reads the linker's remarks, with the flags and
without them. The supplied experiment `rtbc` has the same gap on ARM64.

## Time

16 rounds over 8 orders of the functions; the ratio is the option against the base, with the interval of the measuring scripts. AA is the base against itself.

| Programs | option / base | AA | option / stock | base / stock |
|---|---|---|---|---|
| all 24 | **0.900** | 1.002 | 0.687 | 0.763 |
| 16 open | 0.903 | 1.005 | 0.609 | 0.674 |
| 8 held out | 0.894 | 0.996 | 0.875 | 0.979 |

| Program (* held out) | option / base | Program | option / base |
|---|---|---|---|
| bignum_fib | 0.995 [0.986, 1.003] | merge_sort | 0.899 [0.872, 0.907] |
| bit_count | 0.655 [0.646, 0.678] | order_report | 0.931 [0.920, 0.958] |
| bst_insert | 0.996 [0.965, 1.033] | poly_eval | 1.004 [0.998, 1.011] |
| calculator* | 0.887 [0.874, 0.897] | prefix_sums | 0.994 [0.985, 1.004] |
| edit_distance* | 0.836 [0.820, 0.852] | priority_queue* | 0.799 [0.777, 0.816] |
| exceptions | 0.890 [0.848, 0.929] | records* | 0.877 [0.864, 0.904] |
| graph_bfs | 1.008 [0.986, 1.045] | rle* | 0.807 [0.778, 0.817] |
| **hashmap_churn*** | **1.030 [1.018, 1.038]** | state_monad | 0.851 [0.826, 0.877] |
| json_parse | 0.913 [0.894, 0.925] | string_builder | 0.980 [0.943, 0.989] |
| kmeans | 0.992 [0.965, 1.004] | text_format* | 0.977 [0.960, 0.994] |
| knapsack | 0.759 [0.712, 0.775] | union_find* | 0.970 [0.945, 1.011] |
| utf8_decode | 0.726 [0.718, 0.746] | wordcount | 0.972 [0.949, 1.017] |

`bit_count` gains the most; the mean of the other 23 is 0.913. 14 programs are proven faster, one slower, and for nine no difference is proved.

**`native-benchmarks`** (13 programs, commit `07b3a06f`, its own clock): 0.942 over 18 program sizes, AA 1.004, none slower. Faster: `matmul` 0.593, `compaction` 0.886 and 0.890, `chacha20` 0.927 and 0.909, `life` 0.954 and 0.964.
In `divisor_sum` the compiler replaces the kernel and uses no ThinLTO; the option then says that it is not used, and the file has the same bytes as the base's.

**The experiments of `scripts.tar.xz`**, mean of the 16 open programs:

| Experiment | Ratio | |
|---|---|---|
| `rtnative` | 1.003 | control: the same two sources as machine code |
| `rtbc`, `rtbc@2` | 0.992, 0.993 | as supplied, without the target features |
| `rtbc_f`, `rtbc_f@2` (own) | 0.898, 0.898 | `rtbc` with the features |
| `option` (own) | 0.898 | the prototype, in the same series |
| `feat` (own) | 0.983 | the features without bitcode |

The author's 0.859 and 0.870 are for x86-64. The supplied `leanrt.sh` was not run: it leaves out `LEAN_USE_GMP` (then `mpz` has another layout than in the rest of the library) and `-fno-strict-aliasing`. The experiments
used the two pinned objects in its place.

**The one slower program, `hashmap_churn`.** 8 of 8 orders are slower. In a second series of 64 rounds: bitcode with features 1.026 [1.016, 1.037], features alone 1.010, bitcode without features 0.997, machine code 1.006,
AA 0.996. So it comes from inlining into native code. LLVM puts 21 allocation sites into the one main loop: it grows from 1,933 to 3,129 instructions, and its accesses to the stack from 161 to 340. In a profile the time leaves
`lean_alloc_small_object_core` and returns in the loop, a little more of it. That fits too few registers in a large loop. It is not proved: this kernel gives no hardware counters. Nothing was changed for this program, since it is held out.
`graph_bfs` was 0.981 [0.955, 1.011] in the second series, so it is not slower.

## Costs

| | base | option | |
|---|---|---|---|
| build, objects in the cache, median of 24 programs | 0.473 s | 0.830 s | +0.364 s (0.314 to 0.405), CPU time +0.670 s |
| first build | | | also compiles the texts, about 0.65 s and 1.0 s, side by side |
| peak memory of the build, summed over its processes, median | 449,840 KiB | 469,520 KiB | median difference +17,372 KiB (−33,376 to +140,852) |
| size of a program | 6,453,592 (`bst_insert`) | 6,315,880 | about 137 KB (2 %) smaller in all 24 |
| peak memory of a program | | | ratio 0.999 without huge pages; with them 1.003, and single runs jump by 30 MB in both |

## Tests

All on the ARM64 machine with Lean 4.37.1 and the real texts.

| Check | Result |
|---|---|
| `RuntimeBitcodeTests`: every row of point 5 of `DESIGN.md`, symbol comparison with mutants, memory freed on another thread in both directions, tasks, inlining | pass |
| the repository's test modules with the two objects and the features forced into **every** static link (136 links) | pass, except `RuntimeBitcodeTests`, which then has the objects twice |
| of these run singly: tail calls, runtime laws (they count calls of `mi_malloc`, `mi_free`, `mi_free_size` and `lean_alloc_small_object_core`), runtime bytes, runtime link, ThinLTO, many constructors, CPU level, loops | pass, 40 forced links |
| `lean-native self-test` with the objects forced | pass, 8 forced links |
| answers of the 24 programs at 9 orders and 7 argument lists | all right, all receipts say "used" |
| `--cpu=native` together with the option, `bst_insert` and `json_parse` | right answers, "used" |
| `scripts/runtime_bitcode.py` from fresh downloads | pins as in the driver; symbols 497 of 497 and 424 of 424 equal |
| build of `lean-native`, `LeanNative`, `LeanNativeProofs`, `LeanNativeTests` | pass, 2108 jobs |
| `lint`, `self-test`, `fast-check`, runtime ABI and the other synchronization checks of CI | pass, 0 findings of `lint` |
| continuity measurement (`levels.py --measure`, with `Measure.lean` and `MeasureRuntimeCalls.lean`, 24 programs) | every number as in the base; only commit, date, digest of the inputs and seconds differ |
| `proof_map.py --check`, `--check-premises`, `test_report.py`, `report.py --require-l3`, observatory, site | pass, after the pin and the snapshots were set anew |

The pin `TREE` in `verification/continuity/report.py` asks for a review of each change to compiler, trust or map. This branch sets it, as earlier commits "Update the continuity pin" do, but nobody besides the author
of the branch has reviewed the change. `validate_artifact.py` needs x86-64 and was not run.

The repository has no leak job with a sanitizer; the runtime-law tests, which count allocations and frees, are what stands for "leak tests" here.
The demos `ir01`, `ir06`, `ir11` and `first-kernel/check.py` exit with 1 on this machine, with and without this change: they expect x86-64 or a folder that this user cannot read.

## Not done

- The five points under "Recommendation".
- Instruction counts (`counters`) and `profile`: the kernel has no performance events.
- Other ARM64 processors, macOS, `--dataflow-workers` (refused together with the option).
- Why 25 functions of `object.cpp.o` differ from the release in registers, order or a few instructions.
- No proof. No theorem got stronger or weaker.

## What the user would have to approve

1. The text of `TRUSTED-PROPOSAL.md`, with the quorum of `docs/GOVERNANCE.md`. The number of entries stays five, the limit six.
2. P1 to P5 of `PREMISES.md`, for the option and separately for a default.
3. How the texts are shipped and with which notices. The branch has neither; the delivered folder has the texts and the licence texts beside it.
4. For a default: 0.36 s more for each build, and one of 24 programs slower by 3 %.
