@[noinline] def mix (n : UInt64) : UInt64 :=
  let r := n.toNat.fold (fun i _ h => (h ^^^ i.toUInt64) * 1099511628211) 14695981039346656037
  r ^^^ (r / 4294967296)

def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64
    IO.println s!"{mix a}"
