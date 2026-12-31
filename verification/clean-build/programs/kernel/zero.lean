@[noinline] def zero (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ s => if i.toUInt64 == 0 then s + 5 else s + n / i.toUInt64 + n % i.toUInt64) 0

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{zero a}"
