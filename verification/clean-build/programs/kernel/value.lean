@[noinline] def g (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc => acc * 3 + i.toUInt64) 1
@[noinline, nospecialize] def app (h : UInt64 → UInt64) (n : UInt64) : UInt64 := h n

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{app g a}"
