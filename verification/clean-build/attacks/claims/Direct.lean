/-! For a definition that is changed to `partial` or `unsafe`. -/
@[noinline] def count (n : Nat) : Nat := n + 1
def main : IO Unit := IO.println s!"{count 2}"
