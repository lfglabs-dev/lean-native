inductive Tree | node : Nat → List Tree → Tree
def Tree.size : Tree → Nat | .node _ ks => 1 + (ks.map fun k => k.size).sum
def main : IO Unit := IO.println (repr ((Tree.node 1 [.node 2 [], .node 3 []]).size))
