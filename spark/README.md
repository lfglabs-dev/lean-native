# P2 step 7: how to time the ARM64 plans on the Spark, without a compiler driver

Nothing here has run on ARM64 hardware. I tried the scripts under QEMU only, so this file makes no claim about time.
Everything needed is in this folder. The machine code is included, so part 1 needs no Lean and no build of the branch.

| File | What it is |
|---|---|
| `code/now/*.bin`, `code/before/*.bin` | the bytes of 11 entries, from `mc-arm64-unroll` and from `mc-arm64-plans` (28067559), as `compile` gives them |
| `kernels.c` | the same programs in C: plain loops and loops by hand, on 8-byte slots and on the elements' own width |
| `time.c`, `run.sh`, `table.py` | the timing program, the script that builds and runs it, and the table it makes |
| `Dump.lean` | makes `code/*/*.bin` again from a branch |
| `Base.lean` | the same programs as ordinary Lean code, compiled by Lean as it is |

## 1. Time the entries (needs clang, ld.lld, python3, taskset, libc headers)
Use an idle machine, and one core at a time: 19 was a big core (Cortex-X925) and 4 a little one (Cortex-A725) in the last hardware log.
```sh
cd spark
CORE=19 sh run.sh /tmp/p2-big      # writes TABLE.md, times.csv, machine.txt
CORE=4  sh run.sh /tmp/p2-little
```
- Defaults: 25 samples of at least 2 ms, sizes 1,000, 4,096, 100,000, 1,000,000 and 10,000,000 elements. `SAMPLES`, `MICROS`, `SIZES` and `CC`
  can be set. Samples alone take at least 25 × 2 ms × 130 variants × 5 sizes = 33 s; the large sizes, warm-up and checks add to that.
  For a first try: `SAMPLES=5 SIZES="4096"`.
- Cycles and instructions come from the core's counters. They need `/proc/sys/kernel/perf_event_paranoid` at 2 or less
  (`sudo sysctl kernel.perf_event_paranoid=2`); without them the columns show `-` and the times are still measured.
- With counters, compare `instructions per 16` at 100,000 elements with the table in `RESULT.md`. The plans must match it closely.
  The C loops may differ: I counted clang 18.1.3, and the Spark had 23.1.3.

What the program does:
- It checks every result against a plain loop, before and after the samples. A wrong result or a refused call ends the run with exit code 1.
  I planted one error in a C kernel, and it was reported.
- All variants of a program run in turn, each round starting with another one, so slow changes of the clock hit all of them.
- Slots start 24 bytes after a multiple of 64, as after the header of a Lean array. Input is random: compaction keeps a third, `odd` a half.
- It calls the entries with their real interface. Filters and maps: x0 slots, x1 their bytes, x2 the new array from its size on, x3 bytes of that,
  x4 `AT_HWCAP`. Sums and folds: x0, x1, x2 `AT_HWCAP`.
- It does not include: allocation of the new array, reference counts, and the wrapper, which does not exist.

Variants in the table: `plan step 6`, `plan step 7`, and C as `on slots` or `on own width` (4 bytes, 1 for `bytes`), each with
`neon` (`-march=armv8-a`), `sve` (`-march=armv9-a`) and `native` (`-mcpu=native`).

## 2. What to look at
1. `plan step 7` against `plan step 6`: does the shorter loop also take less time?
2. `plan step 7` against `C on slots` and `by hand on slots`: what is left on the same data layout.
3. **`odd`: `plan step 7` against `plan step 7 without SVE`.** The loop with SVE `COMPACT` has more instructions (140 against 130 per 16), and only
   hardware can say which one is better. If SVE loses on both cores, simple filters should have no SVE version.
4. `compaction` has no vector loop, so its two versions are one. `C on own width` shows what the 8-byte slots cost.

## 3. The same programs in ordinary Lean (needs Lean 4.37.1)
```sh
cp Base.lean /tmp/p2-big && cd /tmp/p2-big
lean -c Base.c Base.lean && leanc -O3 -o base Base.c
taskset -c 19 ./base 25 1000 4096 100000 1000000 10000000 > lean.csv
```
These times include the new array and its release, and the entries' times do not. For sums and folds that makes no difference.

## 4. Optional: the tests of the branch on the real CPU (needs Lean 4.37.1 and about 8 GiB free memory)
In a clone of the repository, with `mc-arm64-unroll.bundle` (it needs 28067559, the head of `mc-arm64-plans`):
```sh
git fetch /path/to/mc-arm64-unroll.bundle mc-arm64-unroll && git checkout FETCH_HEAD
cd verification/machine-code/arm64/plans && lake build && lake build cases
mkdir -p /tmp/code && lake env lean --run /path/to/spark/Dump.lean /tmp/code      # must equal code/now
for f in /tmp/code/*.bin; do cmp $f /path/to/spark/code/now/$(basename $f); done
printf '#!/bin/sh\nshift 2\nexec taskset -c "$CORE" "$@"\n' > /tmp/native && chmod +x /tmp/native
CORE=19 QEMU=/tmp/native sh test/run.sh 1 100
```
`test/run.sh` calls `$QEMU -cpu NAME PROGRAM`, and the small script drops the CPU name. So the same cases run four times on the real CPU, with
the headings of the QEMU settings; the test without SVE is then not one without SVE. I tried this script only with QEMU behind it.
Expected: 1,884 cases (1,764 run, 120 refused by the guard) and 1,011 cases, 0 failures, then 3 planted failures and `passed`.

## Please send back
`TABLE.md`, `times.csv` and `machine.txt` of both cores, and `lean.csv`.
