def zipW (f : Nat → Nat → Nat) : List Nat → List Nat → List Nat | a :: as, b :: bs => f a b :: zipW f as bs | _, _ => []
def main : IO Unit := IO.println (repr (zipW (· + ·) [1, 2] [3, 4]))
