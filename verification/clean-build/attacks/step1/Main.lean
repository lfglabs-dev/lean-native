@[noinline] opaque f : Nat := 5
@[noinline] opaque g (n : Nat) : Nat := n
@[noinline] def h (n : Nat) : Nat := n + 1
@[noinline] def other (_ : Nat) : Nat := 777
@[noinline] def third (_ : Nat) : Nat := 888
def main : IO Unit := IO.println s!"{f} {g 5} {h 5} {other 5} {third 5}"
