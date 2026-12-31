unsafe def sameImpl (a b : Array Nat) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b || a == b
@[implemented_by sameImpl] def same (a b : Array Nat) : Bool := a == b
def main : IO Unit := IO.println s!"{same #[1] #[1]}"
