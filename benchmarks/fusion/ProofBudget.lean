module
meta import Generate
public section

-- A standard axiom outside the deliberately narrower trial budget, behind
-- a theorem and an erased argument. No custom axiom or proof placeholder.
theorem witness : True := Classical.choice (show Nonempty True from ⟨True.intro⟩)
def keep (_ : True) (x : Nat) := x
def beyond (xs : List Nat) := (xs.map (keep witness)).foldl Nat.add 0

/-- error: trial equation beyond.trialFold.equation depends on unexpected axiom Classical.choice -/
#guard_msgs in
#trial_fold on no_choice
