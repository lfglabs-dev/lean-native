def body (n : Nat) : Nat := n + 40
@[implemented_by body] opaque hidden (n : Nat) : Nat
def main : IO Unit := IO.println s!"{hidden 2}"
