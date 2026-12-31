@[noinline] def Inner.main (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a * 7 + i.toUInt64) 3

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{Inner.main a}"
