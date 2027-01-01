/-! Functions that are equal for the kernel, by definition, while a run of them shows something else. `Forge.lean` gives one the code of
another. What they are called with is printed by `main`, the effects are on standard error or in between. -/
def say (w : String) (n : Nat) : Nat := dbgTrace w fun _ => n
-- structural
@[noinline] def quiet (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => quiet xs n + 2
@[noinline] def loud (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => dbgTrace "loud" fun _ => loud xs n + 2
@[noinline] def other (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => dbgTrace "other" fun _ => other xs n + 2
@[noinline] def base (xs : List Nat) : Nat → Nat | 0 => dbgTrace "loud" fun _ => xs.length | n + 1 => base xs n + 2
@[noinline] def sleepy (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => dbgSleep 300 fun _ => sleepy xs n + 2
@[noinline] def panics (xs : List Nat) : Nat → Nat | 0 => xs.length | n + 1 => panics xs n + (2 + panic "panics")
-- two functions that call each other
mutual
@[noinline] def tick (n : Nat) : Nat := if h : n = 0 then 0 else tock (n - 1) + 1
termination_by n
@[noinline] def tock (n : Nat) : Nat := if h : n = 0 then 1 else tick (n - 1) + 1
termination_by n
end
mutual
@[noinline] def tickLoud (n : Nat) : Nat := if h : n = 0 then 0 else tockLoud (n - 1) + 1
termination_by n
@[noinline] def tockLoud (n : Nat) : Nat := if h : n = 0 then 1 else dbgTrace "tock" fun _ => tickLoud (n - 1) + 1
termination_by n
end
-- once and twice, without an effect of their own
@[noinline] def once (k : Nat → Nat) : Nat → Nat | 0 => 0 | n + 1 => let x := k n; x + x + once k n
@[noinline] def twice (k : Nat → Nat) : Nat → Nat | 0 => 0 | n + 1 => k n + k n + twice k n
-- well-founded
@[noinline] def wfQuiet (n : Nat) : Nat := if h : n = 0 then 0 else wfQuiet (n / 2) + 1
termination_by n
decreasing_by omega
@[noinline] def wfLoud (n : Nat) : Nat := if h : n = 0 then 0 else wfLoud (dbgTrace "wfLoud" fun _ => n / 2) + 1
termination_by n
decreasing_by simp [dbgTrace]; omega
-- partial_fixpoint
@[noinline] def upQuiet (p : Nat → Bool) (n : Nat) : Option Nat := if p n then some n else upQuiet p (n + 1)
partial_fixpoint
@[noinline] def upLoud (p : Nat → Bool) (n : Nat) : Option Nat := if p n then some n else upLoud p (dbgTrace "upLoud" fun _ => n + 1)
partial_fixpoint
-- `IO`, whose functions take a token that the kernel knows nothing about
@[noinline] def ioOnce : Nat → BaseIO Nat
  | 0, w => (pure 0 : BaseIO Nat) w
  | n + 1, w => let r := (do let _ ← (IO.println "io").toBaseIO; return n : BaseIO Nat) w
    match r, r with | .mk a _, .mk b w' => (do let c ← ioOnce n; return a + b + c : BaseIO Nat) w'
@[noinline] def ioTwice : Nat → BaseIO Nat
  | 0, w => (pure 0 : BaseIO Nat) w
  | n + 1, w =>
    match (do let _ ← (IO.println "io").toBaseIO; return n : BaseIO Nat) w, (do let _ ← (IO.println "io").toBaseIO; return n : BaseIO Nat) w with
    | .mk a _, .mk b w' => (do let c ← ioTwice n; return a + b + c : BaseIO Nat) w'
-- without recursion
@[noinline] def flat (n : Nat) : Nat := n + 1
@[noinline] def flat2 (n : Nat) : Nat := n + 1
@[noinline] def dup (n : Nat) : Nat := n + n
@[noinline] def flatLoud (n : Nat) : Nat := dbgTrace "flatLoud" fun _ => n + 1
theorem flat_loud : @flat = @flatLoud := rfl
@[noinline] def one (k : Nat → Nat) : Nat := let x := k 1; x + x
@[noinline] def two (k : Nat → Nat) : Nat := k 1 + k 1
theorem one_two : @one = @two := rfl
def main : IO Unit := do
  IO.println s!"{quiet [1] 2} {loud [1] 2} {once (say "k") 2} {wfQuiet 5} {upQuiet (· > 3) 2} {dup (say "dup" 4)} {tick 3} {tickLoud 3} {flat 1} {flat2 1} {one (say "one")}"
  IO.println s!"{← ioOnce 2}"
