module
public meta import Proposal
public meta import LeanNative.Driver.DependencyClosure
public section

/-! Trusted fixture only. Reject known overrides in the local source dependency
closure of both bodies. Imports are trusted leaves, not checked dependencies.
No effect, stock compilation or provenance guarantee; not a compiler pass. -/
open Lean Meta Elab Command

private meta def refusedLocal (env : Environment) (d : DefinitionVal) : Option Name := Id.run do
  let find (n : Name) := if n == d.name then some (.defnInfo d : ConstantInfo) else env.find? n
  let (seen, missing) := LeanNative.Replace.Gate.closureUntil
    (fun n => !env.constants.map₂.contains n) find d.name
  if let some (n, _) := missing[0]? then return some n
  for n in seen.keys.toArray.qsort Name.lt do
    unless env.constants.map₂.contains n do continue
    if (Compiler.getImplementedBy? env n).isSome || isExtern env n || isNoncomputable env n ||
        ((Compiler.CSimp.ext.getState env).map.find? n).isSome then return some n
  return none

elab "#trial_fold " enable:ident strict:(" no_choice")? diagnostic:(" rank_sites")? : command => liftTermElabM do
  let enabled := enable.getId == `on
  unless enabled || enable.getId == `off do throwError "expected on or off"
  if enabled && diagnostic.isSome then throwError "rank_sites requires off"
  let model : Option LeanNative.Rewrite.OrderedOffers.Estimate :=
    if diagnostic.isSome then some { target := "uncalibrated", baseline := none, cost := fun _ => none }
    else none
  let env ← getEnv
  let mut matchesFound := #[]
  for (_, c) in env.constants.map₂.toList do
    let .defnInfo d := c | continue
    unless d.safety == .safe && !(privateToUserName d.name).isInternal &&
        (d.value.find? FusionTrial.isFold).isSome do continue
    if let some (result, rules, ranks) ← FusionTrial.proposeWithRanks d model then
      matchesFound := matchesFound.push (d, result, rules, ranks)
  -- Freeze the discovery set. Compile ALL trials before adding any csimp entries,
  -- so generated bodies in A and B see the same pre-existing compiler rules.
  let mut equations := #[]
  for (d, r, rules, ranks) in matchesFound.qsort (fun x y => x.1.name.lt y.1.name) do
    let fast := d.name ++ `trialFold
    let eqn := fast ++ `equation
    if let some bad := refusedLocal env d <|> refusedLocal env { d with value := r.expr } then
      logInfo m!"skip {d.name}: rejected dependency {bad}"
      continue
    if (← getEnv).contains fast || (← getEnv).contains eqn then
      logInfo m!"skip {d.name}: trial name collision"
      continue
    let levels := d.levelParams.map Level.param
    let proof ← r.getProof
    addAndCompile (.defnDecl { d with name := fast, value := r.expr, all := [fast] })
    let type ← mkEq (mkConst d.name levels) (mkConst fast levels)
    addDecl (.thmDecl { name := eqn, levelParams := d.levelParams, type, value := proof })
    -- Match Gate.allowedAxioms without importing the production driver into fixtures.
    let noChoice := strict.isSome
    let deps ← Lean.collectAxioms eqn
    for dep in deps do
      unless [``propext, ``Quot.sound].contains dep || (!noChoice && dep == ``Classical.choice) do
        throwError "trial equation {eqn} depends on unexpected axiom {dep}"
    if diagnostic.isSome then
      let row := Json.mkObj [("rankEquation", toJson eqn), ("proofPaths", toJson rules),
        ("siteRanks", toJson ranks)]
      IO.println row.compress
    equations := equations.push eqn
    logInfo m!"trial {d.name} = {fast}; rules {rules}; csimp {enabled}"
  if enabled then
    for eqn in equations do Compiler.CSimp.add eqn .global
