class C (a : Type) where v : a
@[default_instance] instance : C Nat := ⟨4⟩
def main : IO Unit := IO.println (C.v : Nat)
