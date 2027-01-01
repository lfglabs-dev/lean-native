/-! An addition that the author made, and that shows something. The code of `noisy` for `quiet` looks like an addition of `Nat`. -/
@[noinline] def noisyAdd : HAdd Nat Nat Nat := ⟨fun n _ => dbgTrace "extra" fun _ => n⟩
@[noinline] def quiet : Nat → Nat | 0 => 0 | n + 1 => quiet n + 2
@[noinline] def noisy : Nat → Nat | 0 => 0 | n + 1 => noisy (@HAdd.hAdd Nat Nat Nat noisyAdd n n) + 2
def main : IO Unit := IO.println (quiet 3)
