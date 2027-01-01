inductive T | leaf | node (l : T) (k : Nat) (r : T)
def T.insert (x : Nat) : T → T | .leaf => .node .leaf x .leaf | .node l k r => if x < k then .node (l.insert x) k r else .node l k (r.insert x)
def T.toList : T → List Nat | .leaf => [] | .node l k r => l.toList ++ [k] ++ r.toList
def main : IO Unit := IO.println (repr ((((T.leaf.insert 3).insert 1).insert 2).toList))
