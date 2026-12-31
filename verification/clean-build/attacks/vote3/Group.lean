@[noinline] def g (n : Nat) : Nat := n + 1
theorem g_one : g 1 = 2 := rfl
@[noinline] opaque w (n : Nat) : Nat := n
def main : IO Unit := IO.println s!"{g 1} {w 5}"
