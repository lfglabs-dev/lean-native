/-!
# HotPoly cone shapes with a measurable gain, for `lean-native optimize`

`hotStep` and `hotCone` are copied unchanged from `HotPolyBenchmark.lean`. clang `-O2` already reduces
them to one shift, so that program alone has no gain to measure and the gate refuses to certify it.
`ratioSelf` supplies the gain. It and `ratioChain` are copied unchanged from `EqualArgsBenchmark.lean`:
`ratioChain` is not inlined, so clang does not see that its arguments are equal and keeps the divisions.
The gate measures the whole program, so every run can certify all cones.
The gain says nothing about `hotCone` itself.
-/

def hotStep (x k : UInt64) : UInt64 :=
  let a := x * 8
  let b := a + 0
  let c := b ^^^ k
  c ^^^ k

@[noinline] def hotCone (x k : UInt64) : UInt64 :=
  let s := hotStep x k
  (s * 4) + (x - x)

/-- Twelve chained divisions; constant when `x = y`. -/
@[noinline] def ratioChain (x y : UInt64) : UInt64 :=
  let d := x - y
  let h := d
  let c := 0x91b7584a2265b1f5
  let h := (h + c) / (d + c)
  let c := 0xcd613e30d8f16adf
  let h := (h + c) / (d + c)
  let c := 0x1027c4d1c386bbc5
  let h := (h + c) / (d + c)
  let c := 0x1e2feb89414c343d
  let h := (h + c) / (d + c)
  let c := 0xc2ce6f447ed4d57b
  let h := (h + c) / (d + c)
  let c := 0x78e510617311d8a3
  let h := (h + c) / (d + c)
  let c := 0x612e7696a6cecc1b
  let h := (h + c) / (d + c)
  let c := 0x35bf992dc9e9c617
  let h := (h + c) / (d + c)
  let c := 0x7ce42c8218072e8d
  let h := (h + c) / (d + c)
  let c := 0xe4b06ce60741c7a9
  let h := (h + c) / (d + c)
  let c := 0x63ca828dd5f4b3b3
  let h := (h + c) / (d + c)
  let c := 0x9b810e766ec9d287
  let h := (h + c) / (d + c)
  h

@[noinline] def ratioSelf (x k : UInt64) : UInt64 :=
  ratioChain x x + (x ^^^ k)

def runLoop : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
    let next := hotCone (acc + n.toUInt64) 0x9E3779B97F4A7C15
    runLoop n (acc ^^^ ratioSelf next acc)

def main : IO Unit := do
  let iters : Nat := 2000000
  let digest := runLoop iters 1
  let errCount : Nat := if digest == 0 then 1 else 0
  IO.println s!"{iters} {errCount} {digest}"
