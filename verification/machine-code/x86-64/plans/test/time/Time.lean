/- `time N ROUNDS CALLS`: for each round the nanoseconds for one call of `f` on `N` random words, on an array that is still needed; then the
sum of the results. `time.py` replaces the body of `f`. No module comment: the search refuses a module that has one. -/

def f (xs : Array UInt32) : Array UInt32 := BODY

def mix (x : UInt64) : UInt32 :=
  let z := (x + 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9
  (((z ^^^ (z >>> 30)) * 0x94d049bb133111eb) >>> 32).toUInt32

def make (n : Nat) : Array UInt32 := n.fold (fun i _ xs => xs.push (mix i.toUInt64)) (Array.emptyWithCapacity n)

@[noinline] def calls (xs : Array UInt32) (repeats : Nat) (total : UInt64) : UInt64 :=
  repeats.fold (fun _ _ t => t + (f xs).NUMBER) total

def main (args : List String) : IO Unit := do
  let [n, rounds, repeats] := args.map (·.toNat?.getD 0) | throw (.userError "N ROUNDS CALLS")
  let xs := make n
  let mut total := 0
  for _ in [0:rounds] do
    let start ← IO.monoNanosNow
    total := calls xs repeats total
    let stop ← IO.monoNanosNow
    IO.println s!"{(stop - start).toFloat / repeats.toFloat}"
  IO.println s!"total {total}"
