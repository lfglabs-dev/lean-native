/-! `time N ROUNDS REPEAT` (`time.py`): for each round one line with two numbers, nanoseconds for one call of `thirds` on `N` random
words, and nanoseconds for making such an array and one call on it. `main` has no `toNat!`: with it int-16 does not use its kernel. -/

def thirds (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x % 3 == 0)

def mix (x : UInt64) : UInt32 :=
  let z := (x + 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9
  (((z ^^^ (z >>> 30)) * 0x94d049bb133111eb) >>> 32).toUInt32

def make (seed n : Nat) : Array UInt32 :=
  n.fold (fun i _ xs => xs.push (mix (seed + i).toUInt64)) (Array.emptyWithCapacity n)

def calls (xs : Array UInt32) (repeats total : Nat) : Nat :=
  repeats.fold (fun _ _ t => t + (thirds xs).size) total

def makes (n repeats total : Nat) : Nat :=
  repeats.fold (fun i _ t => t + (thirds (make i n)).size) total

def main (args : List String) : IO Unit := do
  let [n, rounds, repeats] := args.map (·.toNat?.getD 0) | throw (.userError "N ROUNDS REPEAT")
  let xs := make 0 n
  let mut total := 0
  for _ in [0:rounds] do
    let start ← IO.monoNanosNow
    total := calls xs repeats total
    let middle ← IO.monoNanosNow
    total := makes n repeats total
    let stop ← IO.monoNanosNow
    IO.println s!"{(middle - start).toFloat / repeats.toFloat} {(stop - middle).toFloat / repeats.toFloat}"
  IO.println s!"total {total}"
