def count (n : Nat) : StateM Nat Unit := do
  if _h : n = 0 then return
  modify (· + 1)
  count (n / 2)
termination_by n
def main : IO Unit := IO.println (repr (((count 9).run 0).2))
