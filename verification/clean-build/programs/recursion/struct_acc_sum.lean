def sumTo (n : Nat) (acc : Array Nat) : Array Nat := match n with | 0 => acc | n + 1 => sumTo n (acc.push (n * n))
def main : IO Unit := IO.println (repr (sumTo 4 #[]))
