module
meta import Generate
public section

-- Trusted diagnostic inputs only. Never register the equations: the order of
-- observable calls can differ even with a kernel-checked fold equation.
@[noinline] def logElt (x : Nat) := dbgTrace "producer" fun _ => x + 1
@[noinline] def logSum (acc x : Nat) := dbgTrace "consumer" fun _ => acc + x
@[noinline] def traced (xs : List Nat) := (xs.map logElt).foldl logSum 0
@[noinline] def plain (xs : List Nat) := (xs.map Nat.succ).foldl Nat.add 0

-- Neither the type nor the direct callee list constrains the supplied callback.
@[noinline] def callback (f : Nat → Nat) (xs : List Nat) := (xs.map f).foldl Nat.add 0

-- A local inductive type is not a definition that addFresh can reconstruct.
structure Item where
  cost : Nat

@[noinline] def subtotal (xs : List Item) := (xs.map (·.cost)).foldl Nat.add 0

#trial_fold off
