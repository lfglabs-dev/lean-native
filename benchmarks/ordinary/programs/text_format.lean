def padRight (s : String) (w : Nat) : String :=
  s ++ String.ofList (List.replicate (w - s.length) ' ')

def padLeft (s : String) (w : Nat) : String :=
  String.ofList (List.replicate (w - s.length) ' ') ++ s

def names : Array String := #["apple", "banana", "cherry", "date", "elderberry", "fig", "grape"]

def row (i : Nat) : String :=
  let name := names[i % names.size]!
  let qty := (i * 13) % 500
  let price := (i * 7919) % 100000
  "| " ++ padRight name 12 ++ " | " ++ padLeft (toString qty) 5 ++ " | "
    ++ padLeft s!"{price / 100}.{price % 100 / 10}{price % 10}" 8 ++ " |"

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut len := 0
  let mut h : UInt64 := 0
  for k in [0:r] do
    for i in [0:n] do
      let line := row (i + k)
      len := len + line.length
      for c in line.toList do
        h := h * 31 + c.toNat.toUInt64
  IO.println s!"format {len} {h}"
