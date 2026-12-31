@[noinline] def order (lo hi : UInt64) : UInt64 :=
  lo.toNat.fold (fun i _ s => if i.toUInt64 < hi then s + hi * i.toUInt64 - lo else s) hi

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    let b := a / 1000
    let a := a % 1000
    IO.println s!"{order a b}"
