/-!
# Steady-state Hot-Cone Benchmark Fixture (v2 identity)

Same `hotStep` / `hotCone` / `runLoop` and the same 2,000,000-iteration
semantics as `benchmarks/HotPolyBenchmark.lean` (`work_units = 2000000`,
digest `10211761356198449153`). This fixture is a new benchmark identity:
it does not replace the legacy whole-process gate.

Stdout is five fields:

    <work_units> <error_count> <digest> <steady_ns> <startup_ns>

`steady_ns` is `IO.monoNanosNow` around `runLoop`. A closed
`runLoop 2000000 1` is lifted by `lean -c` into `_init_l_main___closed__*`,
so both clocks run after the loop and `steady_ns` collapses to a few dozen
nanoseconds. `bound - bound` is also erased, and `@[noinline]` still specializes
to `l_runLoop___redArg` and drops the clock. `Nat.ble bound bound` is not:
it is true for every `Nat`, adds `0`, and keeps `l_runLoop(t0, 2000000, 1)`
between the two `lean_io_mono_nanos_now` calls. The iteration count is still
exactly 2,000,000. The printed fifth field is `0`. The harness replaces
startup with `max(0, wall_ns - steady_ns)`.

`parseBenchStdout` (`LeanNative/Driver/Optimize.lean`) matches
`w :: e :: d :: _`, so the two trailing fields are ignored by the legacy
parser and must never be folded into one number here.
-/

def hotStep (x k : UInt64) : UInt64 :=
  let a := x * 8
  let b := a + 0
  let c := b ^^^ k
  c ^^^ k

@[noinline] def hotCone (x k : UInt64) : UInt64 :=
  let s := hotStep x k
  (s * 4) + (x - x)

/-- `bound` is the start clock. `Nat.ble bound bound` is true, so `bump` is
    `0` and each step matches the legacy `hotCone`. The `ble` test is what
    stops `lean -c` from dropping `bound` and hoisting the loop. -/
def runLoop (bound : Nat) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
    let bump := if bound.ble bound then 0 else 1
    let next := hotCone (acc + (n + bump).toUInt64) 0x9E3779B97F4A7C15
    runLoop bound n (acc ^^^ next)

def main : IO Unit := do
  let t0 ← IO.monoNanosNow
  let iters : Nat := 2000000
  let digest := runLoop t0 iters 1
  if digest == digest then
    let t1 ← IO.monoNanosNow
    let errCount : Nat := if digest == 0 then 1 else 0
    let steady := t1 - t0
    IO.println s!"{iters} {errCount} {digest} {steady} {0}"
  else
    IO.println s!"0 1 0 0 0"
