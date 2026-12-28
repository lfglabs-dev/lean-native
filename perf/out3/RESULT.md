DONE (step 3 of 3: the runner for ARM64 Linux). **Not tested on ARM64**: I had only an x86-64 machine.

Run one of these from this folder:

    bash run_short.sh ~/perf-work ~/perf-report    # under 5 hours on 8 cores, leaves out some programs and variants
    bash run_all.sh   ~/perf-work ~/perf-report    # everything, no time bound

Read `NEEDS.md` first: packages, Python 3.11 or newer, elan, network access, disk, memory, nothing else running.
No credentials are needed. If interrupted, run the same command again.

**Checked here (x86-64) with these scripts:** `run_short.sh` with `merge_sort`, `feat` checked out and not built, ran to
the end (exit 0). It reused finished compiler builds and downloads from an earlier test.

**What may go wrong on ARM64**
- A revision of lean-native (d918b012 is the oldest) may not build there. The run continues and says so.
- The clang 23.1.5 ARM64 download has no published checksum in native-benchmarks, so it is not verified.
- The expert C is the suite's NEON `expert.c`; the only `--cpu` level there is `native`.
- Proved kernels may not apply on ARM64; the report lists the programs where the hybrid build differs.
- The bounds of the pass rule (100 ns per timed call, 3 ms per process) were set from x86-64 clock costs;
  compare them with the two overhead figures the report prints.

The x86-64 results are in out/2 (out2/ in the archive), not here.
