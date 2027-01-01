def all {α : Type} [BEq α] (x : α) : List α → Bool | [] => true | y :: ys => x == y && all x ys
def main : IO Unit := IO.println (repr (all 1 [1, 1]))
