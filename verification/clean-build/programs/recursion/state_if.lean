def walk (a : Array Nat) (i : Nat) : StateM Nat Unit := do
  if _h : i < a.size then
    if a[i] % 2 = 0 then modify (· + a[i])
    if a[i]! = 3 then modify (· + 100)
    walk a (i + 1)
def main : IO Unit := IO.println (repr ((walk #[1, 2, 3, 4] 0).run 0).2)
