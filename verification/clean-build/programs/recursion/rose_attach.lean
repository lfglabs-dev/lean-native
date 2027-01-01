inductive Tree | node : Nat → List Tree → Tree
def Tree.size (t : Tree) : Nat := match t with | .node _ ks => ks.attach.foldl (fun s ⟨k, _⟩ => s + k.size) 1
def main : IO Unit := IO.println (repr ((Tree.node 1 [.node 2 [], .node 3 []]).size))
