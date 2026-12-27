import LeanNative.Rewrite.OrderedOffers

namespace LeanNative.Tests.OrderedOffers
open Lean Meta LeanNative.Rewrite.OrderedOffers

private def produce (a : Array Nat) := (a.map Nat.succ).filter (· < 7)
private def nested (a : Array Nat) (seed : Nat) := ((produce a).map Nat.pred).foldl Nat.sub seed
private def optional (a : Array Nat) := (a.filterMap fun x => if x < 7 then some x else none).foldl Nat.add 2
private def partialRange (a : Array Nat) := (a.map Nat.succ).foldl Nat.add 0 1
private def plain (a : Array Nat) := a.foldl Nat.add 0

private def expect (n : Name) (count : Nat) : MetaM Unit := do
  let some body := (← getConstInfo n).value? | throwError "no body"
  lambdaTelescope body fun xs src => do
    let offers ← enumerate src
    unless offers.size == count do throwError "{n}: {offers.size} offers instead of {count}"
    if count == 4 then
      let model : Estimate := ⟨"fixture", some 10, fun o => if o.rules.length == 3 then some 5 else some 10⟩
      let (best, receipt) := rank model offers
      unless best.map (·.rules.length) == some 3 && receipt.alternatives.size == 4 do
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
  expect ``optional 1
  expect ``partialRange 0
  expect ``plain 0

end LeanNative.Tests.OrderedOffers
