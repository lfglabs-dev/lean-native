macro "five" : term => `(5)
def main : IO Unit := IO.println (five : Nat)
