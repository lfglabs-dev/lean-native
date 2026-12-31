def big : List Nat := (List.range 20).map (· * 3)
@[noinline] def apply (f : Nat → Nat → UInt8 → UInt64) (n : Nat) : UInt64 := f n (n + 1) 3
@[noinline] def small (_ b : Nat) (c : UInt8) : UInt64 := b.toUInt64 + c.toUInt64
@[never_extract, noinline] def fresh (n : Nat) : Nat := n * 100000000000000000000
def pair : Nat × String := (123456789012345678901234567890, "constant")
def table : Array (Nat × Float) := #[(1, 1.5), (2, 2.5), (3, 3.5)]
def main : IO Unit := do
  IO.println s!"{big.length} {apply small 4} {pair.2} {pair.1} {fresh 3} {table.size}"
  IO.println (String.intercalate ", " ["a", "b", "c"])
  let fs : List (Float → Float) := [Float.sqrt, (· + 1.0)]
  IO.println s!"{fs.map (· 4.0)}"
