structure P where
  a : Nat
  b : String
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited, Ord
def main : IO Unit := IO.println (repr (P.mk 1 "x"))
