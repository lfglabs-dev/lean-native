import X86Lower.Instances
import X86Lower.FastInstances

/-! Every byte of every example code, with each of the 255 other values: how many does `check` accept?
`lake env lean -j 8 --run test/Tamper.lean`: 8 threads (`LEAN_NUM_THREADS` does not limit `lean`). With the
argument `bits` only the 8 changes of a single bit, and the programs with vectors for loops too. -/

open X86Lower Programs LeanNative.Loop

/-- `3 * x + y` for each word `x` of an array, into the buffer of the caller: a loop that stores, as in Text.lean. -/
def mapK : K where
  name := "map_u64"
  params := [.bytes, .word .i64]
  body := .for_ 2 (c64 0) (lshr (v64 0) 3) (c64 1)
    (.seq (.load .i64 3 (.inp 0) (.bin .shl (v64 2) (c64 3)))
      (.store .i64 0 (.bin .shl (v64 2) (c64 3)) (c64 3 * v64 3 + v64 1)))
  out := .into (.bin .shl (lshr (v64 0) 3) (c64 3))

def sweep (changes : List Nat) (k : K) (keep : Bool) (code : List (BitVec 8)) : IO Nat := do
  let f := search k keep
  unless check k f code do throw (.userError s!"{k.name}: the right code is refused")
  let row (i : Nat) : List (Nat × Nat) :=
    changes.filterMap fun d =>
      let b := code.getD i 0 ^^^ BitVec.ofNat 8 d
      if check k f (code.set i b) then some (i, b.toNat) else none
  let rows := (List.range code.length).map fun i => Task.spawn fun _ => row i
  let bad := rows.flatMap Task.get
  IO.println s!"{k.name}: {code.length} bytes, {changes.length * code.length} changes, {bad.length} accepted {bad.take 8}"
  (← IO.getStdout).flush
  return bad.length

def main (args : List String) : IO UInt32 := do
  let bits := args = ["bits"]
  let some map := compile (widenStore 2 15 mapK) (Mach.fills mapK) | throw (.userError "map_u64")
  let mut n := 0
  let plain := [(sumK, sumCode), (trialK, trialCode), (divisorK, divisorCode), (gcdK, gcdCode),
      (scaleK, scaleCode), (filterK, filterCode), (popK, popCode), (compact32K, compact32Code),
      (compact64K, compact64Code), (compactWideK, compactWideCode)]
  let fast := [(widen 2 15 sumK, false, sumFast), (widen 1 15 divisorK, false, divisorFast), (widenStore 2 15 mapK, true, map)]
  for (k, keep, c) in plain.map (fun (k, c) => (k, Mach.fills k, c)) ++ if bits then fast else [] do
    n := n + (← sweep (if bits then (List.range 8).map (2 ^ ·) else (List.range 255).map (· + 1)) k keep c)
  return if n = 0 then 0 else 1
