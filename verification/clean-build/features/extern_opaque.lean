@[extern "lean_nat_mul"] opaque times (a b : @& Nat) : Nat
def main : IO Unit := IO.println s!"{times 2 3}"
