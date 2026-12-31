unsafe def castImpl (n : Nat) : UInt64 := unsafeCast (UInt64.ofNat n)
unsafe def addr (a : Array Nat) : USize := ptrAddrUnsafe a
unsafe def main : IO Unit := do
  IO.println s!"{castImpl 5} {addr #[1] != 0}"
