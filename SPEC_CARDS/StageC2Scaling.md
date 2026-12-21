# Stage C2: WL-PAR-SUMSQ 64-cell scaling harness

**Scope:** `benchmarks/G10Pool.lean`, `benchmarks/g10_pool_scaling.py`.
Does not change the runtime, the driver, or any proof.

**Contract.** Wrapping sum of squares
`sum (i * i for i in 0 ..< n) mod 2^64`, equal to
`((n - 1) * n * (2 * n - 1) // 6) mod 2^64`.
At `n = 4194304` that digest is `6148905895144194048`.
Every cell reports `work_units = n` and `error_count = 0`.

**Build.** One production
`lean-native build-exe --backend=hybrid --lto=off --enable-dataflow`
of `benchmarks/G10Pool.lean`. `compile_time_ms` is that invocation only.
Execution samples never include it. `sumSquares` is the checked sequential
square/add range fold. `par` calls `ln_pool_sumsq` with the same contiguous
cuts as `chunkBounds` (16 cut arguments, worker cap 16).

**64-cell protocol.** `n in {1024, 65536, 4194304, 100000000}` crossed with
`W in 1..16` (64 cells). `--sizes` and `--workers` narrow a smoke run.
Per cell: `warmup_runs = 1`, then `aa_runs >= 11` of seq vs seq, then
`ab_runs >= 11` alternating seq vs par-W, order flipped on odd rounds.
Each sample keeps `wall_time_ns`, `peak_rss_bytes` (`ru_maxrss` delta of
the child), `digest`, `work_units`, `error_count`, `fallback`.
The cell records median `aa_spread_permille` and `ab_gain_permille`
(`(seq_median - par_median) * 1000 / seq_median`) plus the raw samples.

**Fallback.** `ln_pool_sumsq` returns 0 on refusal and on a real zero sum,
so the fixture prints `fallback=1` instead of inferring failure from 0.
Forced fallback: mode `fallback`, `W = 0`, `W = 65` (`W > 16`), and
`n < 1024`. Those runs still print the exact sequential digest,
`error_count = 0`, and `fallback = 1`. `W = 1` is the sequential path
(`fallback = 0`), not a pool call.

**Self-test.** `python3 benchmarks/g10_pool_scaling.py --self-test` checks
the Python digest at `{0, 1, 1024, 65536, 4194304, 100000000}`, one
end-to-end build, seq / par W=2 / fallback at `n = 1024` and
`n = 4194304`, and refuses a mutated digest, a non-zero `error_count`,
a missing fallback marker, and `W = 0` / `W = 65` / small `n`.

**Unchecked.** Speedup is a measurement, not a bound. pthread join,
clang, and the loader stay in the runtime TCB. Nested pool entry is
serialized by `ln_pool_active` inside the runtime; this harness only
observes the resulting `fallback=1` when the entry returns 0.
