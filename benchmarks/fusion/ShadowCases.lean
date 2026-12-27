-- Both kinds of recursion generate helpers that must not be used as proof inputs.
def shadowReplay := 0

private def positive (xs : Array Nat) := (xs.map Nat.succ).foldl Nat.add shadowReplay

def negative (xs : Array Nat) := (xs.map Nat.succ).foldl Nat.add 0 1

inductive Tree where
  | leaf
  | node (xs : Array Tree)

def total : Nat → Tree → Nat
  | 0, _ => 0
  | _ + 1, .leaf => 1
  | d + 1, .node xs => (xs.map (total d)).foldl Nat.add 0

partial def unbounded (xs : Array Nat) : Nat :=
  (xs.map fun n => if n == 0 then 1 else unbounded #[n-1]).foldl Nat.add 0
