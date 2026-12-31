@[export my_function] def mine (n : Nat) : Nat := n + 1
def main : IO Unit := IO.println s!"{mine 2}"
