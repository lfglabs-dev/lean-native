/-!
# Steady-state Hot-Cone Benchmark Fixture (v2 identity)

Same `hotStep` / `hotCone` / `runLoop` and the same 2,000,000-iteration
semantics as `benchmarks/HotPolyBenchmark.lean` (`work_units = 2000000`,
digest `10211761356198449153`). This fixture is a new benchmark identity:
it does not replace the legacy whole-process gate.

Stdout is five fields:

    <work_units> <error_count> <digest> <steady_ns> <startup_ns>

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

def runLoop : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
    let next := hotCone (acc + n.toUInt64) 0x9E3779B97F4A7C15
    runLoop n (acc ^^^ next)

def main : IO Unit := do
  let boot ← IO.monoNanosNow
  let iters : Nat := 2000000
  let t0 ← IO.monoNanosNow
  let digest := runLoop iters 1
  let t1 ← IO.monoNanosNow
  let errCount : Nat := if digest == 0 then 1 else 0
  let steady := t1 - t0
  let startup := t0 - boot
  IO.println s!"{iters} {errCount} {digest} {steady} {startup}"
