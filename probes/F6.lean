unsafe def dummy : Nat := 0
@[noinline] def mkSub (x : Nat) (P : Nat → Prop) (h : P x) : { y : Nat // P y } := ⟨x, h⟩
def main (args : List String) : IO Unit :=
  IO.println (mkSub args.length (fun _ => True) trivial).val
