/-! A recursive call without all arguments: in the term it is a function of the missing one, and the effect in its argument is inside. -/
def say (w : String) (n : Nat) : Nat := dbgTrace w fun _ => n
@[noinline] def part (k : Nat → Nat) (n m : Nat) : Nat := if _h : n = 0 then k m else
  let g := part (dbgTrace "part" fun _ => k) (n - 1)
  g m + g (m + 1)
termination_by n
def main : IO Unit := IO.println s!"{part (· + 1) 1 3}"
