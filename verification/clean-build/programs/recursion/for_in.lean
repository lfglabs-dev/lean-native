def grid (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    if i % 2 = 0 then s := s + i
  if _h : n ≤ 1 then return s
  return s + grid (n / 2)
termination_by n
def main : IO Unit := IO.println (repr (grid 9))
