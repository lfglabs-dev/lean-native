import Rules.Gate

/-! `lake env lean test/Public.lean`: `acceptAll`, which makes the whole decision, is the only function that others can call and that gives an
`Accepted`. A function that only makes a part of the decision, or the constructor, would be a way to an acceptance without the rest. -/

open Lean Meta Entry

run_meta do
  let mut out := #[]
  let all := (← getEnv).constants.fold (init := #[]) fun all n (c : ConstantInfo) => all.push (n, c)
  for (n, c) in all do
    if isPrivateName n || c.isTheorem then continue
    unless c.type.getUsedConstants.contains ``Gate.Accepted do continue
    -- how large one is
    if n == ``Gate.Accepted._sizeOf_inst then continue
    if ← forallTelescope c.type fun _ result => return result.getUsedConstants.contains ``Gate.Accepted then out := out.push n
  unless out == #[``Gate.acceptAll] do throwError "these give an acceptance: {out}"
