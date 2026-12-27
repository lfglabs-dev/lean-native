module
meta import Generate
@[expose] public section

-- No candidates is a no-op.
#trial_fold on

@[noinline] def first (xs : List Nat) := (xs.map Nat.succ).foldl Nat.add 0
@[noinline] def second (xs : Array Nat) := (xs.map Nat.succ).foldl Nat.add 0
@[noinline] def blocked (xs : List Nat) := (xs.map Nat.pred).foldl Nat.add 0
def blocked.trialFold := 37
@[noinline] def old (xs : List Nat) := (xs.map Nat.succ).foldl Nat.add 0
@[csimp] theorem old_eq : old = first := rfl

def alt (x : Nat) := x + 1
@[implemented_by alt] def hop (x : Nat) := x + 1
def indirect (x : Nat) := hop x
@[noinline] def denied (xs : List Nat) := (xs.map indirect).foldl Nat.add 0

#trial_fold on

example : first = first.trialFold := first.trialFold.equation
example : second = second.trialFold := second.trialFold.equation
example : blocked.trialFold = 37 := rfl

def main (args : List String) : IO Unit := do
  let xs := args.map String.length
  IO.println (first xs, second xs.toArray, blocked xs, old xs, denied xs)
