def merge (xs ys : List Nat) : List Nat := match xs, ys with
  | [], ys => ys | xs, [] => xs
  | x :: xs, y :: ys => if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys
def main : IO Unit := IO.println (repr (merge [1, 3] [2, 4]))
