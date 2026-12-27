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

structure Flagged where
  cost : Nat
  active : Bool

@[noinline] def flaggedSum (xs : List Flagged) :=
  (xs.map fun x => if x.active then x.cost else 0).foldl Nat.add 0

structure Label where
  text : String

@[noinline] def labelSum (xs : List Label) := (xs.map (·.text.length)).foldl Nat.add 0

-- Only the original body is compiled under this scoped override. The attribute
-- has expired by discovery, so a source attribute check alone cannot see it.
@[expose, noinline] def readCost (x : Item) := x.cost
@[expose, noinline] def alternateCost (x : Item) := (x.cost + 7) - 7
theorem readCost_eq_alt : readCost = alternateCost := by
  funext x
  exact (Nat.add_sub_cancel x.cost 7).symm
section
attribute [local csimp] readCost_eq_alt
@[noinline] def changed (xs : List Item) := (xs.map readCost).foldl Nat.add 0
end

structure Nested where
  item : Item

@[noinline] def nestedSum (xs : List Nested) := (xs.map (·.item.cost)).foldl Nat.add 0

-- Isolate the take lowering from the record replay question.
@[noinline] def prefixSum (xs : List Nat) := ((xs.take 10).map Nat.succ).foldl Nat.add 0

#trial_fold off rank_sites
