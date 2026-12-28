# What the ARM64 Linux machine needs

- Packages (Debian/Ubuntu names): `git curl xz-utils zstd python3 clang lld binutils util-linux build-essential zlib1g`. Python 3.11 or newer.
- elan (the Lean version manager). The scripts install `leanprover/lean4:v4.37.1` if it is missing.
- Network access to github.com and release.lean-lang.org. No credentials.
- About 60 GB of free disk (the built programs alone are 26 GB on x86-64) and 16 GB of memory. 8 cores or more shorten the build; timing uses one core.
- Nothing else running during the run. On a big.LITTLE machine the runner pins to the core with the highest maximum
  frequency; `CPU=<n>` overrides that. Set the `performance` frequency governor if you can.

Run everything (no time bound):

    bash run_all.sh ~/perf-work ~/perf-report

Or the shortened run, under 5 hours on 8 cores (`run_short.sh` lists what it leaves out; 50 GB of disk is enough):

    bash run_short.sh ~/perf-work ~/perf-report

What differs from x86-64: the C is built with `-mcpu=native`; native-benchmarks' expert is `expert.c` (NEON);
lean-native accepts only `--cpu=native` there; clang 23.1.5 is downloaded as `LLVM-23.1.5-Linux-ARM64.tar.xz`, for which
native-benchmarks pins no checksum, so it is not verified (its SHA-256 is printed during setup).

**These scripts have not been run on ARM64.** I had only an x86-64 machine, where `run_all.sh` was run from an empty
folder with two programs.

If something does not build there, the run goes on and the report lists it: a program, a variant, or one of the older or
feature revisions of lean-native. It stops if stock Lean or main's `lean-native` cannot be set up. On the x86-64
machine (16 logical CPUs) the full run took roughly 4 to 5 hours: about 2 for building and checking, 2 for timing.
The `scale` step (does each time grow with the work, on the same pinned core) adds about 20 minutes.
If it is interrupted, run the same command again; finished programs and timed cells are kept.

The column names `C18-*` mean the system `clang`, whatever its version on your machine (the report records it).
