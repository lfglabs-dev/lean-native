inductive Tree | node : Nat → List Tree → Tree
def Tree.show (t : Tree) : String := match t with | .node v ks => s!"{v}[" ++ ", ".intercalate (ks.map Tree.show) ++ "]"
def main : IO Unit := IO.println (repr ((Tree.node 1 [.node 2 [], .node 3 []]).show))
