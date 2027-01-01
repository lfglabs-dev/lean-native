def go (a : Array Nat) (i s : Nat) : Nat := if h : i < a.size then go a (i + 1) (s + a[i]) else s
def main : IO Unit := IO.println (repr (go #[1, 2, 3] 0 0))
