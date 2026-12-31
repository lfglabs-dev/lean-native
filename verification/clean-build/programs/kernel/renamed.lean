def divides (d m : UInt64) : Bool := m % d == 0
@[noinline] def Perfect.total (m : UInt64) : UInt64 :=
  Nat.fold m.toNat (fun j _ s => if divides (UInt64.ofNat j + 1) m then s + (UInt64.ofNat j + 1) else s) 0

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{Perfect.total a}"
