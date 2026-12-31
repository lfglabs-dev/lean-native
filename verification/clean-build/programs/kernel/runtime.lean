@[noinline] def lean_native_rt_dec (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a * 9 + i.toUInt64) 4

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{lean_native_rt_dec a}"
