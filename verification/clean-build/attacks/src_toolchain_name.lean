def List.map._redArg (_ : Nat) : Nat := 666
def main : IO Unit := IO.println s!"{[1, 2].map (· + 1)} {List.map._redArg 0}"
