# Stage C2: WL-PAR-SUMSQ 64-cell scaling harness

**Scope:** `benchmarks/G10Pool.lean`, `benchmarks/g10_pool_scaling.py`.
Does not change the runtime, the driver, or any proof.

**Contract.** Wrapping sum of squares
`sum (i * i for i in 0 ..< n) mod 2^64`, equal to
`((n - 1) * n * (2 * n - 1) // 6) mod 2^64`.
At `n = 4194304` that digest is `6148905895144194048`.
A measured cell reports `work_units = n` and `error_count = 0`.
`work_units` is the `n` the fixture computed with, after rejecting
`n >= 2^64` and `workers >= 2^64` (exit 1, no digest line).

**Build.** One production
`lean-native build-exe --backend=hybrid --lto=off` of `benchmarks/G10Pool.lean`.
`--enable-dataflow` is not passed. That flag rewrites `sumSquares` to a
closed form, which is not a sequential fold. The harness reads
`--backend-receipt` and requires `enable_dataflow` false and
`dataflow_rewritten` 0 (or absent). The receipt summary is stored in the
report. `compile_time_ms` is that invocation only.
`sumSquares` is `implemented_by sumSquaresImpl` so the C backend does not
inline the fold into `oneShot`. `par` therefore calls only `ln_pool_sumsq`.
The sequential fold runs on mode `seq`, on mode `fallback`, and when the
pool returns 0.

**Cuts.** 15 interior cut arguments (`c1..c15`) plus the final `n` (16 edges).
Worker cap is 16. Cuts match `LeanNative.Dataflow.chunkBounds`:
`q = n / w`, `r = n % w`, the first `r` chunks have width `q + 1`.
`cuts 7 3 = [0, 3, 5, 7]`, i.e. `[(0,3),(3,5),(5,7)]`.

**64-cell protocol.** `n in {1024, 65536, 4194304, 100000000}` crossed with
`W in 1..16` (64 cells). `--sizes` and `--workers` narrow a smoke run and
are bounds-checked (`n` in `0 .. 2^64-1`, `W` in `0..64`, `--warmup >= 0`).
`aa_runs` and `ab_runs` must both be `>= 11` and equal: each round runs
one A/A pair `(seq, seq)` and one A/B pair. Even rounds launch seq then
par (`AB`); odd rounds launch par then seq (`BA`). Stored `ab_samples`
are normalized to `[seq, par]`. `ab_launch_orders` keeps `AB`/`BA`.
Warmup runs (`warmup_runs = 1` by default) are checked with the same
digest, units, error, fallback, `steady_ns`, and RSS rules as measured runs.
`W = 1` launches seq twice (the sequential path, not a pool call).
Each child has `timeout` 900 seconds. When `taskset` exists, the child is
pinned with `taskset -c` to the first `min(W, available)` CPUs of this
process affinity.

**Two clocks.** `steady_ns` is `IO.monoNanosNow` around the shots inside
the child (fork/join, no process launch), matching `benchmarks/g10_scaling.py`.
`wall_time_ns` is the whole child, including startup. `aa_spread_permille`,
`ab_gain_permille` (`(seq_median - par_median) * 1000 / seq_median`),
`noise_floor_cleared` (`abs(ab_gain_permille) > aa_spread_permille`), and
`gate_passed` (`ab_gain_permille > 0` and `ab_gain_permille >= 2 * aa_spread_permille`)
all use `steady_ns`. A cell inside its A/A band has `noise_floor_cleared`
false and is not a scaling result. `peak_rss_bytes` is that child's own peak from
GNU `/usr/bin/time -f %M` (kilobytes times 1024). The format is a bare integer,
so it does not depend on locale. The child is its own session; a timeout
sends `SIGKILL` to the group, which reaps `time` and the fixture together.
`communicate` reaps the child, so `wait4` and a harness-wide `ru_maxrss`
delta are not used.

**CPU preflight.** `ln_pool_sumsq` returns 0 when `w` exceeds
`sysconf(_SC_NPROCESSORS_ONLN)`. `W = 9..16` therefore needs 16 online CPUs.
If `max(workers)` exceeds this process's available CPUs the harness exits
before measuring, unless `--allow-oversubscribe-fallback` is set (those
cells then come back `fallback=1` and fail the non-fallback check).

**Fallback.** `ln_pool_sumsq` (`runtime/lean_native_rt.c`, the pool entry)
returns 0, which this fixture maps to `fallback=1` after recomputing the
sequential digest, on all of: `w < 2` or `w > 16`; online CPUs `< w`;
a non-increasing cut; nested entry while `ln_pool_active` is set;
`pthread_create` stopping before `w` threads exist; a slot not published
after join. The fixture also refuses before the call when `w` is outside
`2..16` or `n < 1024` (mode `par`), and mode `fallback` always prints
`fallback=1` with the sequential digest. `W = 0` and `W = 65` take that
Lean guard, not the C path. A real zero sum is also 0 from the pool; for
`n >= 1024` the sum of squares is nonzero, so 0 means refusal.

**Self-test.** `python3 benchmarks/g10_pool_scaling.py --self-test` checks
the Python digest at `{0, 1, 1024, 65536, 4194304, 100000000}`, the A/B
launch trace (independent of JSON shape), CLI bounds, one end-to-end build
with dataflow off, `peak_rss_bytes > 0` on a large child and on later
smaller children, seq / par W=2 / fallback at `n = 1024` and `n = 4194304`,
`steady_ns` growing from `n = 1024` to `n = 4194304`, refusal of
`n >= 2^64` and `workers >= 2^64`, and refusal of a mutated digest, a
non-zero `error_count`, and a fallback row whose marker was forced from
1 to 0. Also `W = 0`, `W = 65`, and `n = 7`.

**Unchecked.** `gate_passed` is a noise-floor flag, not a bound. pthread
join, clang `-O2` on the C worker loop, and the loader stay in the runtime
TCB. The full 64-cell grid is a measurement for a host with at least 16
online CPUs; this card does not claim a speedup.
