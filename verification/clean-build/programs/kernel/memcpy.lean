@[noinline] def memcpy (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a * 5 + i.toUInt64) 2

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{memcpy a}"
