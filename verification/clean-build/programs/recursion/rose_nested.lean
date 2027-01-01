inductive Tree | node : Nat → List Tree → Tree
mutual
def Tree.size : Tree → Nat | .node _ ks => 1 + sizes ks
def sizes : List Tree → Nat | [] => 0 | t :: ts => t.size + sizes ts
end
def main : IO Unit := IO.println (repr ((Tree.node 1 [.node 2 [], .node 3 []]).size))
