def bs (a : Array Nat) (x lo hi : Nat) : Option Nat :=
  if _h : lo < hi then
    let m := (lo + hi) / 2
    if a[m]! = x then some m else if a[m]! < x then bs a x (m + 1) hi else bs a x lo m
  else none
termination_by hi - lo
def main : IO Unit := IO.println (repr (bs #[1, 3, 5, 7] 5 0 4))
