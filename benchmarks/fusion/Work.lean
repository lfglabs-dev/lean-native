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

/-- Output sizes in proof order, nearest the fold first. The site's input
size is charged once; each unfused producer adds one downstream traversal. -/
def remaining (n : Nat) (sizes : List Nat) (steps : Nat) : Nat :=
  fusedVisits n + (sizes.drop steps).sum

theorem prefixDelta (n : Nat) (sizes : List Nat) (steps : Nat) :
    remaining n sizes 0 = remaining n sizes steps + (sizes.take steps).sum := by
  have h := congrArg List.sum (List.take_append_drop steps sizes)
  rw [List.sum_append] at h
  simp only [remaining, List.drop_zero, Nat.add_assoc]
  rw [Nat.add_comm (sizes.drop steps).sum, h]

theorem single (n m : Nat) : remaining n [m] 0 = visits n m := by
  simp [remaining, extra]

structure Region where
  rules : List String
  outputs : Option (List Nat)
  deriving FromJson

structure Request where
  path : List String
  elements : Nat
  filterOutput : Option Nat
  region : Option Region := none
  deriving FromJson

-- A complete size vector is in source order. Without one, propagate the
-- two extremal scenarios: every selective stage drops all or keeps all.
def describeRegion (r : Request) (region : Region) : Except String Json := do
  if r.filterOutput.isSome then throw "use stage outputs for chains"
  if r.path.isEmpty || !r.path.isPrefixOf region.rules then return .null
  let family := if region.rules.head? |>.any (·.startsWith "Array.") then "Array" else "List"
  let mut lo := r.elements
  let mut hi := r.elements
  let mut lows := []
  let mut highs := []
  if let some sizes := region.outputs then
    if sizes.length != region.rules.length then throw "wrong number of stage outputs"
  for rule in region.rules.reverse, i in [:region.rules.length] do
    let map := rule == family ++ ".foldl_map"
    unless map || rule == family ++ ".foldl_filter" || rule == family ++ ".foldl_filterMap" do
      return .null
    if let some sizes := region.outputs then
      let some m := sizes[i]? | throw "missing stage output"
      if m > hi || (map && m != hi) then throw "inconsistent stage output"
      lo := m
      hi := m
    else if !map then lo := 0
    lows := lo :: lows
    highs := hi :: highs
  let k := r.path.length
  let interval := fun steps => [remaining r.elements lows steps, remaining r.elements highs steps]
  return Json.mkObj [("originalVisits", toJson (interval 0)), ("candidateVisits", toJson (interval k)),
    ("removedVisits", toJson [(lows.take k).sum, (highs.take k).sum]),
    ("stageOutputBounds", toJson (lows.reverse.zip highs.reverse))]

def describe (r : Request) : Except String Json := do
  if let some region := r.region then return ← describeRegion r region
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
