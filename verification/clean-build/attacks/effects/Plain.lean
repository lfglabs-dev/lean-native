/-! Functions that are equal for the kernel and show nothing but panics. `Forge.lean` gives one the code of another, or a second body. -/
@[noinline] def quiet (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => quiet xs n + 2
@[noinline] def panics (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => panics xs n + (2 + panic "panics")
@[noinline] def once (k : Nat → Nat) : Nat → Nat | 0 => 0 | n + 1 => let x := k n; x + x + once k n
@[noinline] def twice (k : Nat → Nat) : Nat → Nat | 0 => 0 | n + 1 => k n + k n + twice k n
@[noinline] def flat (n : Nat) : Nat := n + 1
@[noinline] def dup (n : Nat) : Nat := n + n
@[noinline] def one (k : Nat → Nat) : Nat := let x := k 1; x + x
@[noinline] def two (k : Nat → Nat) : Nat := k 1 + k 1
theorem one_two : @one = @two := rfl
def main : IO Unit := IO.println s!"{quiet [1] 2} {panics [1] 1} {once (· + 3) 2} {twice (· + 3) 2} {flat 1} {dup 4} {one (· + 1)}"
