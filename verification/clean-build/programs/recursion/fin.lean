def f (n : Nat) (i : Fin (n + 1)) : Nat := if h : i.val = 0 then 0 else 1 + f n ⟨i.val - 1, by omega⟩
termination_by i.val
def main : IO Unit := IO.println (repr (f 5 3))
