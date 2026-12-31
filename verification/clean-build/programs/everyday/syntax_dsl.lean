syntax "lst(" term,* ")" : term
macro_rules | `(lst($xs,*)) => `([$xs,*])
def main : IO Unit := IO.println (lst(1,2) : List Nat).length
