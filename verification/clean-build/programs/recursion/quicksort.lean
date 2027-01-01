theorem small (p : {x // x ∈ ys} → Bool) (x : Nat) : (ys.attach.filter p).unattach.length < (x :: ys).length := by
  have := List.length_filter_le p ys.attach
  simp at this ⊢; omega
def qs : List Nat → List Nat
  | [] => []
  | p :: ys => qs (ys.filter (fun x => decide (x < p))) ++ [p] ++ qs (ys.filter (fun x => decide (x ≥ p)))
termination_by xs => xs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (by simpa using List.length_filter_le _ ys.attach)
def main : IO Unit := IO.println (repr (qs [3, 1, 2, 5, 4]))
