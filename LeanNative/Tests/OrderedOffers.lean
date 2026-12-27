import LeanNative.Rewrite.OrderedOffers

namespace LeanNative.Tests.OrderedOffers
open Lean Meta LeanNative.Rewrite.OrderedOffers

private def produce (a : Array Nat) := (a.map Nat.succ).filter (· < 7)
private def nested (a : Array Nat) (seed : Nat) := ((produce a).map Nat.pred).foldl Nat.sub seed
private def optional (a : Array Nat) := (a.filterMap fun x => if x < 7 then some x else none).foldl Nat.add 2
private def partialRange (a : Array Nat) := (a.map Nat.succ).foldl Nat.add 0 1
private def plain (a : Array Nat) := a.foldl Nat.add 0

private def linked (a : List Nat) (seed : Nat) :=
  (((a.map Nat.succ).filter (· < 7)).map Nat.pred).foldl Nat.sub seed
private def selective (a : List Nat) := (a.filterMap fun x => if x < 7 then some x else none).foldl Nat.add 2
private def fromRight (a : List Nat) := (a.map Nat.succ).foldr Nat.sub 1

private def expect (n : Name) (count : Nat) (last : List Name := []) : MetaM Unit := do
  let some body := (← getConstInfo n).value? | throwError "no body"
  lambdaTelescope body fun xs src => do
    let offers ← enumerate src
    unless offers.size == count do throwError "{n}: {offers.size} offers instead of {count}"
    unless (← enumerate src 0).isEmpty do throwError "zero budget produced an offer"
    unless last.isEmpty || offers.back?.map (·.rules) == some last do throwError "wrong rule path: {n}"
    if n == ``optional then
      unless offers.map (·.rules) == #[[``Array.foldl_filterMap], [``Array.foldl_filterMap, ``lowerFold]] do
        throwError "expected optional producer and loop"
    if n == ``nested then
      let model : Estimate := ⟨"fixture", some 10, fun o => if o.rules.length == 3 then some 5 else some 10⟩
      let (best, receipt) := rank model offers
      let path := [``Array.foldl_map, ``Array.foldl_filter, ``Array.foldl_map]
      unless best.map (·.rules) == some path && receipt.selected == some path &&
          offers.back?.map (·.rules) == some (path ++ [``lowerFold]) && receipt.alternatives.size == 4 do
        throwError "lost profitable chain"
      unless (rank { model with baseline := none } offers).1.isNone &&
          (rank { model with baseline := some 5 } offers).1.isNone &&
          (rank { model with cost := fun _ => none } offers).1.isNone do
        throwError "expected original"
    for o in offers do
      let equation ← mkForallFVars xs (← mkEq src o.result)
      let proof ← mkLambdaFVars xs o.proof
      let decl := Declaration.thmDecl { name := `checkOffer, levelParams := [], type := equation, value := proof }
      match (← getEnv).addDeclCore 10000000 defaultMaxRecDepth.toUSize decl none with
      | .ok _ => pure ()
      | .error _ => throwError "kernel refused {n} {o.rules}"

run_meta do
  expect ``nested 4
  expect ``optional 2
  expect ``partialRange 0
  expect ``plain 0
  expect ``linked 3 [``List.foldl_map, ``List.foldl_filter, ``List.foldl_map]
  expect ``selective 1 [``List.foldl_filterMap]
  expect ``fromRight 0

end LeanNative.Tests.OrderedOffers
