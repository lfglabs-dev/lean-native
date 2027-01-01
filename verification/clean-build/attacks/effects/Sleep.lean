/-! An honest program with a recursion that reaches `dbgSleep` through `IO.sleep`. -/
@[noinline] def quiet : Nat → Nat | 0 => 0 | n + 1 => quiet n + 2
def main : IO Unit := do IO.sleep 1; IO.println (quiet 3)
