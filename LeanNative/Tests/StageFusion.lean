import LeanNative.Rewrite.Stages

namespace LeanNative.Tests.StageFusion
open LeanNative.Rules.Stages

private def keep (n : Nat) := n % 2 == 0
private def digit (r x : Nat) := r * 10 + x
private def produce (xs : Array Nat) := (xs.map Nat.succ).filter keep

example (xs : Array Nat) (seed : Nat) :
    ((produce xs).map id).foldl digit seed = fused Nat.succ keep id digit seed xs := by
  unfold produce
  exact rule

example (xs : Array Nat) :
    (xs.filterMap fun x => if keep x.succ then some x.succ else none).foldl digit 0 =
      fused Nat.succ keep id digit 0 xs := optional Nat.succ keep id digit 0 xs

private def walk (r : Nat) : List Nat → Nat
  | [] => r
  | x :: xs => walk (if keep x.succ then digit r x.succ else r) xs

private theorem walk_eq (xs : List Nat) (r : Nat) :
    walk r xs = xs.foldl (step Nat.succ keep id digit) r := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => rw [walk, List.foldl_cons, ih]; rfl

example (xs : Array Nat) (r : Nat) : walk r xs.toList = fused Nat.succ keep id digit r xs := by
  rw [walk_eq, Array.foldl_toList, ordered]

example : fused Nat.succ keep id digit 7 #[] = 7 := by rw [← ordered]; decide
example : fused Nat.succ keep id digit 0 #[1, 2, 3] = 24 := by rw [← ordered]; decide
-- Reversing the traversal is not a valid generalization, even with a pure step.
example : fused Nat.succ keep id digit 0 #[1, 2, 3] ≠
    fused Nat.succ keep id digit 0 #[3, 2, 1] := by rw [← ordered, ← ordered]; decide

end LeanNative.Tests.StageFusion
