@[noinline] def c : UInt64 := Nat.fold 4 (fun i _ a => a + i.toUInt64) 1
@[noinline] def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a + (i.toUInt64 * 3)) 0
@[noinline] def g (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a + (i.toUInt64 ^^^ 3)) 0

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{f a + g a + c}"
