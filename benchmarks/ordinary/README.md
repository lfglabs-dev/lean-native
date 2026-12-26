# Ordinary Lean programs against expert C

24 ordinary Lean programs that are not in `native-benchmarks`, each with a C
program that prints the same line, and a runner that compares compiler revisions.
These are author timings. Independent ones come from `native-benchmarks`.

## Held-out programs

Compiler work must not be tuned for these eight:

`calculator`, `edit_distance`, `hashmap_churn`, `priority_queue`, `records`,
`rle`, `text_format`, `union_find`

## Files

- `programs/<name>.lean`: takes `n r` (size, repetitions), prints one checksum line.
- `programs.c`: all C counterparts. `-DP_<name>` selects a program, `-DV2` the
  second variant. Measurement data only, never linked into a Lean program.
- `suite.json`: sizes and the held-out flag.
- `bench.py`: the runner.

`C` is the strongest expert C and the only one used for geomeans and claims. For `bit_count`,
`knapsack` and `state_monad` it computes the result another way (popcnt, two rows that vectorize,
five steps unrolled), so the extra column `C, same loop` runs the Lean program's loop.

## Use

Each `--rev` is a checkout with `lake build lean-native` done. Configurations
with kernels also need `lake build LeanNativeProofs`; machine code also needs
`lake build` in `verification/machine-code/x86-64/entry`.

    python3 benchmarks/ordinary/bench.py run --rev main=../main --rev new=../new --out result.json
    python3 benchmarks/ordinary/bench.py report result.json
    python3 benchmarks/ordinary/bench.py compare result.json result.json --before-rev main --after-rev new
    python3 benchmarks/ordinary/bench.py self-test

## Configurations

| name | meaning |
|---|---|
| `stock` | `lean -c` and `leanc -O3 -DNDEBUG`, the flags of a Lake release build |
| `c` | `clang -O3 -march=native -flto` (`kmeans` adds `-ffp-contract=off`), faster of two variants |
| `llvm` | lean-native through LLVM, no specialised replacement |
| `llvm+kernels` | specialised kernels through LLVM, where the revision has them |
| `hybrid-experimental` | the revision's default build: LLVM, its kernels, and proved machine code, only on revisions with `ImageRoute.lean` (`exp/mc-build-exe`) and a built `x86-entry` |

`llvm` passes `--no-kernel` and `--x86-entry off` where the revision has them, `llvm+kernels` only the second.
A build that leaves no emitted LLVM text counts as failed.

## Method

Rounds alternate the order of all binaries, the first round is discarded, and
the result is the median with an order-statistic 95% interval. `one` pins one
core. `all` leaves the process unpinned: the programs are sequential, so it is
not a parallel-scaling measurement.

`compare` lists general and specialised changes separately and ignores changes
under 2%. Put both revisions in one `run`: their rounds are then paired and the
interval is taken over per-round ratios, which removes most of the drift of a
shared machine. Across two result files the median intervals must be disjoint,
which only finds large changes on a noisy host. With 24 programs and 95%
intervals, expect about one false report per configuration pair.

## Which route a program took

The backend receipt lists compiled and fallback declarations but does not say
whether a declaration was replaced by a specialised kernel. The runner infers it
from the emitted `.lnir.ll` (originals renamed `e2_fallback_<symbol>`) and the
`[route]` lines of the build log, and records both. Machine code is read from the
receipt's `image` field.

The smallest honest fix is a compiler change: add
`specialised_decls: [{decl, route}]` to the receipt.
