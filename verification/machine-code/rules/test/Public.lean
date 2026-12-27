import Rules.Gate

/-! `lake env lean test/Public.lean`: `acceptAll`, which makes the whole decision, is the only thing here that others can name and whose type
speaks of an `Accepted`, apart from the type itself, its fields and what Lean makes for every structure. A function that only makes a part of
the decision, or the constructor, would be a way to an acceptance without the rest. A type that hides an `Accepted` behind another name or
in a field counts as well, and so does a function that hands one to its argument.

This guards against a mistake in the package. It cannot stop code that wants to forge one: the tactic `constructor` and `open private` reach a
private constructor, as they do for every type of Lean. Code that uses an `Accepted` has to be read for that. -/

open Lean Meta Entry

def ours (env : Environment) (n : Name) : Bool := match env.getModuleIdxFor? n with
  | some i => !([`Init, `Std, `Lean].contains (env.header.moduleNames[i]!).getRoot)
  | none => true

run_meta do
  let env ← getEnv
  let all := env.constants.fold (init := #[]) fun all n (c : ConstantInfo) => if ours env n then all.push (n, c) else all
  -- the types that are or contain an `Accepted`
  let mut hides : NameSet := NameSet.empty.insert ``Gate.Accepted
  let mut more := true
  while more do
    more := false
    for (n, c) in all do
      if hides.contains n then continue
      let parts ← match c with
        | .defnInfo d => if ← forallTelescopeReducing c.type fun _ r => return r.isSort then pure #[d.value] else pure #[]
        | .opaqueInfo d => if ← forallTelescopeReducing c.type fun _ r => return r.isSort then pure #[d.value] else pure #[]
        | .inductInfo i => i.ctors.toArray.mapM fun k => return (← getConstInfo k).type
        | _ => pure #[]
      if parts.any fun e => e.getUsedConstants.any hides.contains then
        hides := hides.insert n
        more := true
  let mut out := #[]
  for (n, c) in all do
    if isPrivateName n || c.isTheorem then continue
    if hides.contains n || c.type.getUsedConstants.any hides.contains then out := out.push n
  let lean := [`rec, `recOn, `casesOn, `noConfusion, `noConfusionType, `ctorIdx, `spec, `statement, `axioms, `_sizeOf_1, `_sizeOf_inst].map (``Gate.Accepted ++ ·)
  let left := out.filter fun n => !(``Gate.Accepted :: lean).contains n
  unless left == #[``Gate.acceptAll] do throwError "these speak of an acceptance: {left}"
