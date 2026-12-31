class A (a : Type) where x : a
class B (a : Type) extends A a where y : a
instance : B Nat := { x := 1, y := 2 }
def main : IO Unit := IO.println (A.x + B.y : Nat)
