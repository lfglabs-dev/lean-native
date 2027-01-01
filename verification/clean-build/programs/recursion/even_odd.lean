mutual
def ev : Nat → Bool | 0 => true | n + 1 => od n
def od : Nat → Bool | 0 => false | n + 1 => ev n
end
def main : IO Unit := IO.println (repr (ev 10))
