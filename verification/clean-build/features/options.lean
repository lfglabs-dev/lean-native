set_option compiler.extract_closed false in
def big : Nat → List Nat := fun n => n :: (List.range 20).map (· * 3)
set_option compiler.small 0 in
def tiny (n : Nat) : Nat := n + 2
def main : IO Unit := IO.println s!"{(big 1).length} {tiny 3}"
