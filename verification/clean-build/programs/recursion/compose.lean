def iter (n : Nat) (f : Nat → Nat) (x : Nat) : Nat := if _h : n = 0 then x else iter (n / 2) (f ∘ f) (f x)
termination_by n
def main : IO Unit := IO.println (repr (iter 5 (· + 1) 0))
