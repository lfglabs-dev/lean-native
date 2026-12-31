def fast (n : Nat) : Nat := n * (n + 1) / 2
@[implemented_by fast] def slow : Nat → Nat | 0 => 0 | n + 1 => slow n + n + 1
def main : IO Unit := IO.println s!"{slow 10}"
