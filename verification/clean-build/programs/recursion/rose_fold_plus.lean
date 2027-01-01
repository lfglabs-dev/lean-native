inductive Tree | node : Nat → List Tree → Tree
def Tree.size (t : Tree) : Nat := match t with | .node v ks => (ks.map (·.size)).foldl (· + ·) v
def main : IO Unit := IO.println (repr ((Tree.node 1 [.node 2 [], .node 3 []]).size))
