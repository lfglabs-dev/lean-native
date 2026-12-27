module
meta import Generate
public section

@[noinline] def total (xs : List Nat) := (xs.map Nat.succ).foldl Nat.add 0
#trial_fold off
example : total = total.trialFold := total.trialFold.equation
