import Lean
import LeanNative.Roadmap.IR08CostSemantics

/- Offline source model for a single producer followed by an ordered fold.
One unit per visited element, not per callback, scalar instruction or byte. -/
open Lean IR08
namespace FoldWork

def visits (n m : Nat) : Nat :=
  Work n (.map 1 .input) + Work m (.orderedFold 1 .input)

def fusedVisits (n : Nat) : Nat := Work n (.orderedFold 1 .input)

theorem extra (n m : Nat) : visits n m = fusedVisits n + m := by
  simp [visits, fusedVisits, Work]

theorem bounds {n m : Nat} (h : m ≤ n) :
    fusedVisits n ≤ visits n m ∧ visits n m ≤ visits n n := by
  rw [extra, extra]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left h _⟩

-- Count updates independently of the fold's accumulator. This is a source
-- cardinality theorem, not an instrumented operational semantics.
theorem filterUpdates (xs : List α) (p : α → Bool) (start : Nat) :
    xs.foldl (fun count x => if p x then count + 1 else count) start =
      start + (xs.filter p).length := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, Nat.add_assoc, Nat.add_comm 1]

theorem arrayFilterUpdates (xs : Array α) (p : α → Bool) (start : Nat) :
    xs.foldl (fun count x => if p x then count + 1 else count) start =
      start + (xs.filter p).size := by
  rw [← Array.foldl_toList, filterUpdates, ← Array.toList_filter, Array.length_toList]

-- A map has m=n. Filter output cardinality is not inferred from the rule.
example (xs : Array α) (p : α → Bool) :
    fusedVisits xs.size ≤ visits xs.size (xs.filter p).size ∧
    visits xs.size (xs.filter p).size ≤ visits xs.size xs.size :=
  bounds Array.size_filter_le

example (xs : List α) (f : α → Option β) :
    fusedVisits xs.length ≤ visits xs.length (xs.filterMap f).length ∧
    visits xs.length (xs.filterMap f).length ≤ visits xs.length xs.length :=
  bounds (List.length_filterMap_le f xs)

structure Request where
  path : List String
  elements : Nat
  filterOutput : Option Nat
  deriving FromJson

def describe (r : Request) : Except String Json := do
  let [rule] := r.path | return .null
  let map := ["List.foldl_map", "Array.foldl_map"].contains rule
  unless map || ["List.foldl_filter", "Array.foldl_filter", "List.foldl_filterMap",
                 "Array.foldl_filterMap"].contains rule do return .null
  let n := r.elements
  if let some m := r.filterOutput then
    if m > n then throw "inconsistent cardinality"
  let m := if map then some n else r.filterOutput
  return Json.mkObj [("originalVisits", toJson [visits n (m.getD 0), visits n (m.getD n)]),
    ("fusedVisits", toJson (fusedVisits n)), ("intermediateElements", toJson m)]

end FoldWork

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let requests ← IO.ofExcept (Json.parse line >>= fromJson? (α := Array FoldWork.Request))
  IO.println (toJson (← IO.ofExcept (requests.mapM FoldWork.describe))).compress
