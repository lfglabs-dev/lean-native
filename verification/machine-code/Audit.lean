import Lean

/-! `MODULES="A B" lake env lean Audit.lean`: every constant that these modules declare rests on `propext`,
`Classical.choice` and `Quot.sound` only, through types and values, except `lcProof` in `unsafe` and `partial` code, which
may not state anything: none of it has a proposition as its type. That the kernel accepted the constants is not checked again here; `ci_build.py`, which runs
this for each package, refuses sources that switch the kernel off. -/

open Lean

run_cmd do
  let some text := (← IO.getEnv "MODULES") | throwError "MODULES is not set"
  let modules := (text.splitOn " ").filter (!·.isEmpty) |>.map String.toName
  if modules.isEmpty then throwError "MODULES is empty"
  let env ← importModules (modules.toArray.map ({ module := · })) {}
  -- each entry: a constant, and the constant of the audited modules that reached it first
  let mut todo : Array (Name × Name) := #[]
  for m in modules do
    let some i := env.getModuleIdx? m | throwError "{m} is not imported"
    for c in env.header.moduleData[i.toNat]!.constNames do
      todo := todo.push (c, c)
  let declared := todo
  let mut seen : NameSet := {}
  let mut bad : Array String := #[]
  while !todo.isEmpty do
    let (name, root) := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some c := env.find? name | throwError "{name}, reached from {root}, is not in the environment"
    let mut used := c.type.getUsedConstants
    match c with
    | .axiomInfo _ =>
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        bad := bad.push s!"{root} rests on the axiom {name}"
    | .inductInfo i => used := used ++ i.ctors
    | _ => if let some v := c.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    -- code that is `unsafe` or `partial` names `lcProof`; the kernel lets no safe declaration use that code
    let code := c.isUnsafe || c.isPartial
    for u in used do
      unless seen.contains u || (code && u == ``lcProof) do todo := todo.push (u, root)
  let claims ← Elab.Command.liftTermElabM <| withEnv env do
    declared.filterM fun (name, _) => do
      let some c := env.find? name | return false
      if c.isUnsafe || c.isPartial then Meta.isProp c.type else return false
  bad := bad ++ claims.map fun (name, _) => s!"{name} is `unsafe` or `partial` and its type is a proposition"
  unless bad.isEmpty do throwError (String.intercalate "\n" bad.toList)
  logInfo m!"audit: {modules.length} modules, {declared.size} constants declared, {seen.size} reached"
