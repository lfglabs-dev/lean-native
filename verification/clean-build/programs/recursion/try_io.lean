def retry (n : Nat) (act : Nat → IO Nat) : IO Nat := do
  try act n catch e => match n with | 0 => throw e | n + 1 => retry n act
def main : IO Unit := (do IO.println (← retry 3 fun n => if n > 1 then throw (.userError "x") else return n))
