/-! As `Args.lean`, and nothing can be shown. -/
def say (w : String) (n : Nat) : Nat := dbgTrace w fun _ => n
@[noinline] def keep (n _m : Nat) : Nat := n
@[noinline] def inKeep : Nat → Nat | 0 => 0 | n + 1 => inKeep (keep n (n * 7)) + 2
def main : IO Unit := IO.println s!"{inKeep 2}"
