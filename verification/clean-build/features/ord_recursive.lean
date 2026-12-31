/- An ordinary `deriving Ord` on a recursive type: Lean makes `instOrdTree.ord` with `partial`, so the kernel knows no body for it. -/
inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)
  deriving Ord

def main : IO Unit := do
  let t := Tree.node .leaf 3 .leaf
  IO.println (repr (compare t (.node .leaf 4 .leaf)))
  IO.println (repr (compare t t))
