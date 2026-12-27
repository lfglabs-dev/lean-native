import LeanNative.Rewrite.OrderedOffers

/- Offline comparison only. No path from these inputs to registration.
The ceiling is per retained producer destination in slots, NOT peak memory. -/
namespace FusionAdmission
open Lean LeanNative.Rewrite.OrderedOffers

inductive Status where
  | pass | fail | unknown
  deriving DecidableEq, Repr, ToJson

/-- None outside the list means the stage layout itself is unknown. Inside,
none means an unmodeled destination. One known violation suffices. -/
def capacityCheck (limit : Nat) (layout : Option (List (Option Nat))) : Status :=
  match layout with
  | none => .unknown
  | some stages =>
    if stages.any (fun c => c.any (· > limit)) then .fail
    else if stages.any Option.isNone then .unknown else .pass

theorem overLimit (limit c : Nat) (stages : List (Option Nat))
    (mem : some c ∈ stages) (over : limit < c) :
    capacityCheck limit (some stages) = .fail := by
  have found : stages.any (fun cap => cap.any (· > limit)) = true :=
    List.any_eq_true.mpr ⟨some c, mem, by simp [over]⟩
  simp [capacityCheck, found]

structure Evidence where
  executable : Status
  capacities : Option (List (Option Nat))
  cost : Option Nat

structure Screen where
  executable : Status
  resource : Status
  rawCost : Option Nat
  deriving ToJson

def screen (limit : Nat) (e : Evidence) : Screen :=
  ⟨e.executable, capacityCheck limit e.capacities, e.cost⟩

def eligibleCost (s : Screen) : Option Nat :=
  if s.executable = .pass ∧ s.resource = .pass then s.rawCost else none

theorem pricedOnlyIf (s : Screen) (n : Nat) (h : eligibleCost s = some n) :
    s.executable = .pass ∧ s.resource = .pass ∧ s.rawCost = some n := by
  unfold eligibleCost at h
  split at h
  · rename_i ok
    exact ⟨ok.1, ok.2, h⟩
  · contradiction

/-- Return diagnostics only, never the winning term. Screen and alternatives
are aligned by enumeration index, not by declaration name. -/
def compareOffers (target : String) (baseline : Option Nat) (limit : Nat)
    (evidence : Offer → Evidence) (offers : Array Offer) : Array Screen × Decision :=
  let check := fun o => screen limit (evidence o)
  (offers.map check, (rank ⟨target, baseline, eligibleCost ∘ check⟩ offers).2)

end FusionAdmission
