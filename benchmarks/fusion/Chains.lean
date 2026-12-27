module
meta import Generate
public section

-- Source order is the reverse of the fold's outermost-first proof path.
def pipeline (xs : Array Nat) :=
  (((xs.filter (· < 20)).map Nat.succ).map Nat.succ).foldl Nat.add 0

def compact (xs : List Nat) :=
  (((xs.map Nat.succ).filterMap fun x => if x < 20 then some x else none).map Nat.succ).foldl Nat.add 0

-- Only the map after the shared binding belongs to the modeled region.
def shared (xs : Array Nat) :=
  let ys := xs.filter (· < 20)
  ((ys.map Nat.succ).foldl Nat.add 0, ys)

#trial_fold off
