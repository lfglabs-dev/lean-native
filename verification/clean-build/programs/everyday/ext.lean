@[ext] structure P where
  a : Nat
  b : Nat
def main : IO Unit := IO.println (P.mk 1 2).a
