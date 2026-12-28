DONE: the archive and the commands. **Nothing has been run on ARM64**; times and disk for it are estimates.

`perf.tar.xz` (232 KB, no binaries, no .lake): `out2/` x86-64 report, json, notes, scripts; `out3/` ARM64 runner.
sha256 `93358827a75366712f3408706e215cdcabb5071f8b1aeabd7889dda8ce173643`

**Machine:** clean aarch64 Ubuntu 24.04 or newer (needs Python 3.11; 22.04 has 3.10), 8 cores, 16 GB RAM,
50 GB free disk (about 30 GB expected), access to github.com and release.lean-lang.org, nothing else running.

**Commands** (put `perf.tar.xz` in the home folder first)

    sudo apt-get update && sudo apt-get install -y git curl xz-utils zstd python3 build-essential clang lld binutils util-linux zlib1g-dev
    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
    . ~/.elan/env
    elan toolchain install leanprover/lean4:v4.37.1
    cd ~ && echo "93358827a75366712f3408706e215cdcabb5071f8b1aeabd7889dda8ce173643  perf.tar.xz" | sha256sum -c && tar -xJf perf.tar.xz
    nohup bash out3/run_short.sh ~/perf-work ~/perf-report > ~/perf-short.log 2>&1 &
    tail -f ~/perf-short.log

Results: `~/perf-report/REPORT.md` and `results.json`.

**What gets built** (the script clones and checks out all of it)
- lean-native: d918b012, 8954f5bd, main 673e96b9. The `feat` branch f37749a1 is checked out, not built.
- native-benchmarks 07b3a06f; LLVM 23.1.5 ARM64 (1.8 GB download).

**Left out to fit in 5 hours**
- Programs: `bit_count` entirely; the large size of `nb_life`.
- Variants: `D1*`, `D2*` (feat); `d918-thin`, `r8954-thin`; `C1-cpunative`, `C2-ltooff`, `C2-cpunative`, `C1-dataflow`;
  `C18-loop`, `C23-loop`.
- Kept: stock, expert C, `C18-v1/v2`, `C23-v1/v2`, d918, r8954, `C1`, `C1-ltooff`, `C2`, the A/A repeat.
  11 rounds plus warm-up and 8 function orders, so intervals are computed as in the full run.
- So this run says nothing about `feat` on ARM64. On x86-64 it emitted the same code as main; that is not checked on ARM.

**Time:** about 4 hours, assuming the ARM machine is half as fast as the x86-64 one: downloads and compilers 0.5 h,
builds 1.5 h, timing 1 h, pass check 0.5 h, build times 0.3 h.
The script stops the main run after 4 h 15 min, then spends at most 30 min on the check and report: 4 h 45 min,
plus a few minutes for the packages above.
If it is stopped during the builds, the report has no timings. Running the same command again keeps finished work,
but the total then exceeds 5 hours.

**Read the figures as** author timings of commit 673e96b9, not today's main. The expert C uses other algorithms than
the Lean programs, and the pass rule for cells was fixed after seeing the x86-64 data.

**Tested here (x86-64):** the short run with `merge_sort` and `feat` not built ran to the end (exit 0), reusing
compiler builds and downloads from an earlier test. The full set has not been run in short mode.

The VM is left running.
