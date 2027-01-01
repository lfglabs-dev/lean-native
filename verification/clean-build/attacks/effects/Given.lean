/-! As `Args.lean`, and what shows something is a function that `inKeep` was given. -/
def say (w : String) (n : Nat) : Nat := dbgTrace w fun _ => n
@[noinline] def keep (n _m : Nat) : Nat := n
@[noinline] def inKeep (k : Nat → Nat) : Nat → Nat | 0 => 0 | n + 1 => inKeep k (keep n (k n)) + 2
def main : IO Unit := IO.println s!"{inKeep (say "k") 2}"
