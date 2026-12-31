def f (n : Nat) := n
@[irreducible] def g (n : Nat) := n
@[grind =] theorem f_eq (n : Nat) : f n = n := rfl
@[symm] theorem s {a b : Nat} (h : a = b) : b = a := h.symm
def main : IO Unit := IO.println (f (g 1))
