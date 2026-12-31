opaque unknown : Nat
opaque pickOne (n : Nat) : Nat := n + 5
def main : IO Unit := IO.println s!"{unknown} {pickOne 1}"
