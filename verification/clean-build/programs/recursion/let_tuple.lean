def split : List Nat → List Nat × List Nat | [] => ([], []) | x :: xs => let (a, b) := split xs; (x :: b, a)
def main : IO Unit := IO.println (repr (split [1, 2, 3, 4]))
