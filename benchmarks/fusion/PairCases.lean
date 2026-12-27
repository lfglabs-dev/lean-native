module
meta import Generate
public section

@[noinline] def total (xs : List Nat) := (xs.map Nat.succ).foldl Nat.add 0
#trial_fold off no_choice
example : total = total.trialFold := total.trialFold.equation

@[noinline] def beforeTrial (xs : List Nat) := total xs
@[noinline, export fusion_before] def ownedBefore (xs : List Nat) := total xs
@[noinline] def keptBefore (xs : @& List Nat) := total xs
section
attribute [local csimp] total.trialFold.equation
@[noinline] def duringTrial (xs : List Nat) := total xs
@[noinline, export fusion_during] def ownedDuring (xs : List Nat) := total xs
@[noinline] def keptDuring (xs : @& List Nat) := total xs
end
@[noinline] def afterTrial (xs : List Nat) := total xs
