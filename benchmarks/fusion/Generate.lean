module
public meta import Proposal
public section

/-! Test instrumentation for a trusted pure fixture only. This command does NOT
check effects, overrides or provenance. Use only in the isolated benchmark, never
as a compiler pass. Require exactly one eligible logical definition in the fixture. -/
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
  let #[(d, r, rules)] := matchesFound | throwError "expected exactly one candidate"
  let fast := d.name ++ `trialFold
  let eqn := fast ++ `equation
  if env.contains fast || env.contains eqn then throwError "trial name collision"
  let levels := d.levelParams.map Level.param
  let proof ← r.getProof
  addAndCompile (.defnDecl { d with name := fast, value := r.expr, all := [fast] })
  let type ← mkEq (mkConst d.name levels) (mkConst fast levels)
  addDecl (.thmDecl { name := eqn, levelParams := d.levelParams, type, value := proof })
  if enabled then Compiler.CSimp.add eqn .global
  logInfo m!"trial {d.name} = {fast}; rules {rules}; csimp {enabled}"
