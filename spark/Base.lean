/-! The same programs, compiled by the Lean compiler as it is. Times include the new array and its release.
`lean -c Base.c Base.lean && leanc -O3 -o base Base.c && taskset -c CORE ./base 25 1000 4096 100000 1000000 10000000` -/

@[noinline] def compaction (a : Array UInt32) := a.filter (· % 3 = 0)
@[noinline] def pipeline (a : Array UInt32) : UInt64 :=
  a.foldl (fun s (x : UInt32) => let y := x * 3 + 1; if (y &&& 5) ≠ 0 then s + (y ^^^ (y >>> 7)).toUInt64 else s) 0
@[noinline] def pipelineStages (a : Array UInt32) : UInt64 :=
  ((a.map (· * 3 + 1)).filter (fun y => (y &&& 5) ≠ 0)).foldl (fun s (y : UInt32) => s + (y ^^^ (y >>> 7)).toUInt64) 0
@[noinline] def largest (a : Array UInt32) : UInt32 := a.foldl max 0
@[noinline] def total (a : Array UInt32) : UInt64 := a.foldl (fun s x => s + x.toUInt64) 0
@[noinline] def mixed (a : Array UInt32) : UInt32 := a.foldl (· ^^^ ·) 0
@[noinline] def next (a : Array UInt32) := a.map (· + 1)
@[noinline] def bytes (a : Array UInt8) : UInt32 := a.foldl (fun s x => s + x.toUInt32) 0
@[noinline] def squares (a : Array UInt32) : UInt64 := a.foldl (fun s x => s + x.toUInt64 * x.toUInt64) 0
@[noinline] def tenths (a : Array UInt32) : UInt64 := a.foldl (fun s x => s + (x / 10).toUInt64) 0
@[noinline] def thirds (a : Array UInt32) : UInt64 := a.foldl (fun s x => if x % 3 = 0 then s + x.toUInt64 else s) 0
@[noinline] def odd (a : Array UInt32) := a.filter (fun x => (x &&& 1) = 1)

def rnd (i : UInt64) : UInt64 :=
  let z := i * 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- Nanoseconds per element: the median and the lowest of the samples. The sum of the results is printed, so that no call can be left out. -/
def time (name : String) (n samples : Nat) (f : Unit → UInt64) : IO Unit := do
  let mut sink : UInt64 := 0
  let calls := 4000000 / n + 1
  let mut all : Array Nat := #[]
  for _ in [0:samples + 1] do
    let t ← IO.monoNanosNow
    for _ in [0:calls] do sink := sink + f ()
    all := all.push ((← IO.monoNanosNow) - t)
  let ts := (all.extract 1 all.size).qsort (· < ·)
  let per (t : Nat) : Float := t.toFloat / (n * calls).toFloat
  IO.println s!"{name},{n},{calls},{per ts[ts.size / 2]!},{per ts[0]!},{sink}"

def main (args : List String) : IO Unit := do
  let samples := args.head!.toNat!
  IO.println "program,elements,calls_per_sample,ns_median,ns_min,sink"
  for s in args.tail! do
    let n := s.toNat!
    let a := Array.ofFn (n := n) fun i => (rnd (i.val.toUInt64 + 1)).toUInt32
    let b := Array.ofFn (n := n) fun i => (rnd (i.val.toUInt64 + 1)).toUInt8
    time "compaction" n samples fun _ => (compaction a).size.toUInt64
    time "pipeline" n samples fun _ => pipeline a
    time "pipeline in stages" n samples fun _ => pipelineStages a
    time "max" n samples fun _ => (largest a).toUInt64
    time "sum" n samples fun _ => total a
    time "xor" n samples fun _ => (mixed a).toUInt64
    time "map" n samples fun _ => (next a).size.toUInt64
    time "bytes" n samples fun _ => (bytes b).toUInt64
    time "squares" n samples fun _ => squares a
    time "tenths" n samples fun _ => tenths a
    time "thirds" n samples fun _ => thirds a
    time "odd" n samples fun _ => (odd a).size.toUInt64
