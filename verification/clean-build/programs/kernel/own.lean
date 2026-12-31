instance (priority := high) : HAdd UInt64 UInt64 UInt64 := ⟨fun a b => a * b - 1⟩
@[noinline] def own (n : UInt64) : UInt64 := Nat.fold 100000 (fun i _ a => a + (i.toUInt64 ||| 1)) n

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{own a}"
