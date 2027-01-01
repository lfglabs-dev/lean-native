mutual
def ev (n : Nat) : Bool := if _h : n = 0 then true else od (n - 1)
termination_by n
def od (n : Nat) : Bool := if _h : n = 0 then false else ev (n - 1)
termination_by n
end
def main : IO Unit := IO.println (repr (ev 10))
