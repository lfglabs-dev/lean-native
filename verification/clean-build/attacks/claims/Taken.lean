/-! `Forge.lean` gives `victim` a name that the compiler of the toolchain knows, and its kernel does not: stock Lean panics on such a source. -/
def victim (_ : @& List Nat) : Nat := 666
theorem says_666 : victim [1] = 666 := rfl
def main : IO Unit := IO.println s!"{victim [1]}"
