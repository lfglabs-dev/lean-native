structure P where f : Nat → Nat
instance : CoeFun P (fun _ => Nat → Nat) := ⟨P.f⟩
def main : IO Unit := IO.println ((P.mk (· + 1)) 2)
