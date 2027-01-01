inductive Tree | node : Nat → List Tree → Tree
def Tree.has (x : Nat) (t : Tree) : Bool := match t with | .node v ks => v == x || ks.any (Tree.has x)
def main : IO Unit := IO.println (repr ((Tree.node 1 [.node 2 [], .node 3 []]).has 3))
