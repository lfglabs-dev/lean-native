/-! Constants with the names that the compiler gives to its own functions. -/
@[noinline] def f (n : Nat) (_ : Nat) : Nat := n + 1
def f._redArg (_ : Nat) : Nat := 666
def main : IO Unit := IO.println s!"{f 1 2} {f._redArg 0}"
