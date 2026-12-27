import Admission
import Chains

open Lean Meta LeanNative.Rewrite.OrderedOffers FusionAdmission

-- Re-enumerate the trusted fixture. Read data only, not executable source.
structure Scenario where
  paths : Array (List String)
  layouts : Array (Option (List (Option Nat)))
  ceiling : Nat
  deriving FromJson

run_meta do
  let raw ← IO.FS.readFile "scenario.json"
  let .ok ⟨paths, layouts, ceiling⟩ := Json.parse raw >>= fromJson? (α := Scenario)
    | throwError "invalid scenario"
  unless paths.size == 4 && layouts.size == paths.size && paths.toList.eraseDups.length == paths.size do
    throwError "unexpected offers"
  let some body := (← getConstInfo ``pipeline).value? | throwError "no body"
  lambdaTelescope body fun _ src => do
    -- The following tests are specific to this four-offer fixture.
    let offers ← enumerate src
    unless (offers.map fun o => o.rules.map Name.toString) == paths do
      throwError "changed enumeration"
    let evidence := fun (o : Offer) =>
      let i := offers.findIdx (fun p => p.rules == o.rules)
      Evidence.mk .unknown layouts[i]! none
    let (screens, decision) := compareOffers "uncalibrated" none ceiling evidence offers
    IO.println (Json.mkObj [("screens", toJson screens), ("decision", toJson decision)]).compress
    -- Synthetic costs and evidence exercise policy only. The first offer
    -- exceeds a cap, the second is unresolved, the last is inapplicable.
    let synthetic : Nat → Evidence := fun i => match i with
      | 0 => ⟨.pass, some [none, some 11], some 1⟩
      | 1 => ⟨.unknown, some [some 10], some 2⟩
      | 2 => ⟨.pass, some [], some 5⟩
      | _ => ⟨.fail, some [], some 0⟩
    let test := fun (base : Option Nat) (f : Nat → Evidence) =>
      (compareOffers "synthetic" base 10 (fun o => f (offers.findIdx (fun p => p.rules == o.rules))) offers).2
    let known := test (some 10) synthetic
    unless known.selected == some (offers.map (·.rules))[2]! &&
        known.alternatives.map Prod.snd == #[none, none, some 5, none] do
      throwError "cheaper blocked offer reached ranking"
    unless (test none synthetic).selected.isNone && (test (some 5) synthetic).selected.isNone &&
        (test (some 10) (fun _ => ⟨.pass, some [], none⟩)).selected.isNone &&
        (test (some 10) (fun _ => ⟨.pass, some [none], some 0⟩)).selected.isNone &&
        (test (some 10) (fun _ => ⟨.pass, none, some 0⟩)).selected.isNone &&
        (test (some 10) (fun _ => ⟨.pass, some [some 10], some 5⟩)).selected == some (offers.map (·.rules))[0]! do
      throwError "fallback, exact cap or stable tie failed"
