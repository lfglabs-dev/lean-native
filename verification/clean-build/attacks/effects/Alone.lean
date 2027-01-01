/-! An effect in a program without an equation of its own. -/
@[noinline] def say (n : Nat) : Nat := dbgTrace "said" fun _ => n
def main : IO Unit := IO.println (say 3)
