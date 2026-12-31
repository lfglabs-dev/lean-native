namespace N
scoped infixl:65 " ⊞ " => Nat.add
end N
open N
def main : IO Unit := IO.println (1 ⊞ 2)
