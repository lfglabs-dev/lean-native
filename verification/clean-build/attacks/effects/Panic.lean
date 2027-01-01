/-! A panic in an argument of a recursive call that the term of a structural recursion does not have. -/
@[noinline] def keep (n _m : Nat) : Nat := n
@[noinline] def inKeep : Nat → Nat | 0 => 0 | n + 1 => inKeep (keep n (panic "late")) + 2
def main : IO Unit := IO.println s!"{inKeep 2}"
