inductive Tree where
  | leaf
  | node (left : Tree) (key : UInt64) (count : Nat) (right : Tree)

def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def Tree.insert (k : UInt64) : Tree → Tree
  | .leaf => .node .leaf k 1 .leaf
  | .node l k' c r =>
    if k < k' then .node (l.insert k) k' c r
    else if k' < k then .node l k' c (r.insert k)
    else .node l k' (c+1) r

def Tree.find (k : UInt64) (depth : Nat) : Tree → Nat
  | .leaf => depth
  | .node l k' c r =>
    if k < k' then l.find k (depth+1)
    else if k' < k then r.find k (depth+1)
    else depth + c * 100

def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ _ r => l.size + r.size + 1

def run (n : Nat) (seed : UInt64) : Nat := Id.run do
  let mut t := Tree.leaf
  let mut s := seed
  for _ in [0:n] do
    s := next s
    t := t.insert ((s >>> 33) % (UInt64.ofNat n + 1))
  let mut sum := t.size
  for i in [0:n] do
    sum := sum + t.find (UInt64.ofNat i) 0
  return sum

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut total := 0
  for i in [0:r] do
    total := total + run n (UInt64.ofNat i + 3)
  IO.println s!"bst {total}"
