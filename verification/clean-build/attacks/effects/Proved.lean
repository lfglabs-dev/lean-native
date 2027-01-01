/-! A recursion, and a theorem that speaks about an effect that the program does not have. -/
@[noinline] def quiet : Nat → Nat | 0 => 0 | n + 1 => quiet n + 2
theorem quiet_said : dbgTrace "said" (fun _ => quiet 0) = 0 := rfl
def main : IO Unit := IO.println (quiet 3)
