module
public meta import Proposal
public section

/-! Test instrumentation for a trusted pure fixture only. This command does NOT
check effects, overrides or provenance. Use only in the isolated benchmark, never
as a compiler pass. Root exclusions below do not inspect dependencies. -/
open Lean Meta Elab Command

elab "#trial_fold " enable:ident : command => liftTermElabM do
  let enabled := enable.getId == `on
  unless enabled || enable.getId == `off do throwError "expected on or off"
  let env ← getEnv
  let mut matchesFound := #[]
  for (_, c) in env.constants.map₂.toList do
    let .defnInfo d := c | continue
    unless d.safety == .safe && !(privateToUserName d.name).isInternal &&
        (d.value.find? FusionTrial.isFold).isSome do continue
    if let some (result, rules) ← FusionTrial.propose d then
      matchesFound := matchesFound.push (d, result, rules)
  -- Freeze the discovery set. Compile ALL trials before adding any csimp entries,
  -- so generated bodies in A and B see the same pre-existing compiler rules.
  let mut equations := #[]
  for (d, r, rules) in matchesFound.qsort (fun x y => x.1.name.lt y.1.name) do
    let fast := d.name ++ `trialFold
    let eqn := fast ++ `equation
    if (Compiler.getImplementedBy? env d.name).isSome || isExtern env d.name ||
        isNoncomputable env d.name || ((Compiler.CSimp.ext.getState env).map.find? d.name).isSome then
      logInfo m!"skip {d.name}: root override or noncomputable"
      continue
    if (← getEnv).contains fast || (← getEnv).contains eqn then
      logInfo m!"skip {d.name}: trial name collision"
      continue
    let levels := d.levelParams.map Level.param
    let proof ← r.getProof
    addAndCompile (.defnDecl { d with name := fast, value := r.expr, all := [fast] })
    let type ← mkEq (mkConst d.name levels) (mkConst fast levels)
    addDecl (.thmDecl { name := eqn, levelParams := d.levelParams, type, value := proof })
    equations := equations.push eqn
    logInfo m!"trial {d.name} = {fast}; rules {rules}; csimp {enabled}"
  if enabled then
    for eqn in equations do Compiler.CSimp.add eqn .global
