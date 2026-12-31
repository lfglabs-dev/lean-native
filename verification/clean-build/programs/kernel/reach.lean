@[noinline] def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a * 3 + i.toUInt64) 1
@[noinline] def five : UInt64 := f 5
@[export reach_alias] def alias (n : UInt64) : UInt64 := f n + 1
@[extern "reach_alias"] opaque viaC (n : UInt64) : UInt64
@[noinline, nospecialize] def app (h : UInt64 → UInt64) (n : UInt64) : UInt64 := h n

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{five + app f a + viaC a}"
