structure P where a : Nat
instance : Coe P Nat := ⟨P.a⟩
def g (n : Nat) := n + 1
def main : IO Unit := IO.println (g (P.mk 1))
