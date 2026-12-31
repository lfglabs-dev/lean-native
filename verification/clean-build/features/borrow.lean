@[noinline] def look (xs : @& Array Nat) (i : @& Nat) : Nat := xs[i]!
@[noinline] def own (xs : Array Nat) : Array Nat := xs.push 1
def total (xs : @& Array Nat) : Nat → Nat | 0 => 0 | n + 1 => look xs n + total xs n
def main : IO Unit := do
  let xs := own #[1, 2]
  IO.println s!"{look xs 1} {total xs 3} {xs.size}"
