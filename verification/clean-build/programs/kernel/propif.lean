@[noinline] def sigma (x : UInt64) : UInt64 :=
  x.toNat.fold (init := 0) fun i _ acc => if x % (i.toUInt64 + 1) = 0 then acc + (i.toUInt64 + 1) else acc

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{sigma a}"
