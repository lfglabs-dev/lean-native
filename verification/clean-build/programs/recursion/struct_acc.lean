def rev (xs acc : List Nat) : List Nat := match xs with | [] => acc | x :: xs => rev xs (x :: acc)
def main : IO Unit := IO.println (repr (rev [1, 2, 3] []))
