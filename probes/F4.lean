def dummy (_ : Nat) : Nat := 0
@[implemented_by dummy] def caller (_ : Nat) : Nat := 0
@[noinline] unsafe def helper (x : Nat) : Nat := (ptrAddrUnsafe x).toNat
@[noinline] unsafe def caller.«_unsafe_rec» (x : Nat) : Nat := helper x + 42
def main (_ : List String) : IO Unit := pure ()
