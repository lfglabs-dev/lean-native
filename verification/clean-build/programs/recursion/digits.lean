def digits (n : Nat) : List Nat := if _h : n < 10 then [n] else digits (n / 10) ++ [n % 10]
def main : IO Unit := IO.println (repr (digits 12345))
