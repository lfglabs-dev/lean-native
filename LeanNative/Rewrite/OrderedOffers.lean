module
public import Lean
public import LeanNative.Rewrite.Stages
public section

/-! Source-only proposals, not installation permissions. Each proposal includes an equation
about the input expression, in the caller's local context. No global rewrite attributes. -/
namespace LeanNative.Rewrite.OrderedOffers
open Lean Meta

structure Offer where
  result : Expr
  proof : Expr
  rules : List Name

/-- Apply a whole-expression equation. Never assign caller metavariables or retain an
unsolved premise. The installer must still replay the proof in its own environment. -/
private def applyRule (src : Expr) (rule : Name) : MetaM (Option Offer) :=
    withoutModifyingState <| withNewMCtxDepth do
  let thm ← mkConstWithFreshMVarLevels rule
  let (args, _, eqn) ← forallMetaTelescopeReducing (← inferType thm)
  let some (_, lhs, rhs) := eqn.eq? | return none
  unless ← isDefEq lhs src do return none
  let proof ← instantiateMVars (mkAppN thm args)
  let result ← instantiateMVars rhs
  if proof.hasMVar || result.hasMVar then return none
  unless ← isDefEq (← inferType proof) (← mkEq src result) do return none
  return some { result, proof, rules := [rule] }

/-- Any normalized full fold can use the same loop, including a `filterMap` with
an arbitrary optional producer. No need to guess a decomposition into `f`, `p`, `g`. -/
theorem lowerFold {α δ : Type} (op : δ → α → δ) (seed : δ) (xs : Array α) :
    xs.foldl op seed = Rules.Stages.fused id (fun _ => true) id op seed xs := by
  rw [← Rules.Stages.ordered]; rfl

/-- Each successful step removes a producer before the ordered fold. Offer every
prefix so that stopping before an expensive-to-inline producer remains possible.
Fuel bounds producer steps; zero disables search, including loop lowering. -/
def enumerate (src : Expr) (fuel : Nat := 8) : MetaM (Array Offer) := do
  if src.hasMVar || src.hasLooseBVars then return #[]
  -- Pick a theorem family from the library operation, never from a user declaration.
  -- Do not convert a List to an Array merely to run the indexed implementation.
  let isList := src.isAppOfArity ``List.foldl 5
  let rules := if isList then [``List.foldl_map, ``List.foldl_filter, ``List.foldl_filterMap]
    else [``Array.foldl_map, ``Array.foldl_filter, ``Array.foldl_filterMap]
  let mut offers := #[]
  let mut cur := src
  let mut chain : Option Offer := none
  for _ in [:fuel] do
    let mut next := none
    for rule in rules do
      if let some hit ← applyRule cur rule then
        next := some hit
        break
    let some hit := next | break
    let hit ← match chain with
      | none => pure hit
      | some prev => pure { hit with proof := ← mkEqTrans prev.proof hit.proof,
                                     rules := prev.rules ++ hit.rules }
    offers := offers.push hit
    cur := hit.result
    chain := some hit
  if isList then return offers
  if let some prev := chain then
    if let some hit ← applyRule cur ``lowerFold then
      offers := offers.push { hit with proof := ← mkEqTrans prev.proof hit.proof,
                                       rules := prev.rules ++ hit.rules }
  return offers

/-- A missing measurement is not a cheap implementation. The caller supplies estimates for
one target and input regime in a common unit, including guards, conversions and setup. -/
structure Estimate where
  target : String
  baseline : Option Nat
  cost : Offer → Option Nat

structure Decision where
  target : String
  baseline : Option Nat
  alternatives : Array (List Name × Option Nat)
  selected : Option (List Name)
  deriving ToJson

/-- Stable minimum, keeping the original on ties and when the baseline is unknown.
Only ranks source offers. Neither the decision nor its JSON is a certificate. -/
def rank (model : Estimate) (offers : Array Offer) : Option Offer × Decision := Id.run do
  let mut best := model.baseline
  let mut winner := none
  let mut alternatives := #[]
  for o in offers do
    let cost := model.cost o
    alternatives := alternatives.push (o.rules, cost)
    if let (some n, some b) := (cost, best) then
      if n < b then
        best := cost
        winner := some o
  return (winner, ⟨model.target, model.baseline, alternatives, winner.map (·.rules)⟩)

end LeanNative.Rewrite.OrderedOffers
