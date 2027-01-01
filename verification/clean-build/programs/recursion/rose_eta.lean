inductive Tree | node : Nat → List Tree → Tree
def Tree.size (t : Tree) : Nat := match t with | .node _ ks => 1 + (ks.map size).sum
termination_by t
def main : IO Unit := IO.println (repr ((Tree.node 1 [.node 2 [], .node 3 []]).size))
