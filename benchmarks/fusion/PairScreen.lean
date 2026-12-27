import Admission

/- Consume the whole-definition shadow decision, never the individual site ranks.
   These diagnostics can rule out admission but cannot certify execution. -/
namespace FusionAdmission
open Lean

structure Blocker where
  root : String
  reason : String
  deriving FromJson

structure PairInput where
  visibility : String
  original : String
  alternative : String
  equation : String
  observedBlockers : List Blocker
  impureSignatureDifferences : List String
  alternativeCost : Option Nat
  installed : Bool
  selected : String
  deriving FromJson

def diagnosticStatus (blockers : List Blocker) : Status :=
  if blockers.isEmpty then .unknown else .fail

theorem noDiagnosticPrice (blockers : List Blocker) (resource : Status) (price : Option Nat) :
    eligibleCost ⟨diagnosticStatus blockers, resource, price⟩ = none := by
  cases blockers <;> simp [diagnosticStatus, eligibleCost]

def pairScreen (p : PairInput) : Except String Json := do
  unless p.alternative == p.original ++ ".trialFold" && p.equation == p.alternative ++ ".equation" &&
      !p.installed && p.selected == p.original && p.alternativeCost.isNone do
    throw "expected retained unpriced pair"
  for b in p.observedBlockers do
    unless (b.root == p.original || b.root == p.alternative) && !b.reason.isEmpty do
      throw "invalid blocker endpoint or reason"
  let s : Screen := ⟨diagnosticStatus p.observedBlockers, .unknown, p.alternativeCost⟩
  return Json.mkObj [("visibility", toJson p.visibility), ("equation", toJson p.equation),
    ("scope", "whole-definition"),
    ("screen", toJson s), ("eligibleCost", toJson (eligibleCost s)),
    ("signatureChanged", toJson (!p.impureSignatureDifferences.isEmpty))]

end FusionAdmission

open Lean FusionAdmission

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let pairs ← IO.ofExcept (Json.parse line >>= fromJson? (α := List PairInput))
  IO.println (toJson (← IO.ofExcept (pairs.mapM pairScreen))).compress
