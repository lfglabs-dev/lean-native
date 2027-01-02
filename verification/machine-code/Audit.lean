import Lean

/-! `MODULES="A B" lake env lean Audit.lean`: every constant that these modules declare rests on `propext`,
`Classical.choice` and `Quot.sound` only, through types and values, except `lcProof` in `unsafe` and `partial` code.
`ci_build.py` runs it for each package. -/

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
  let declared := todo.size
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
    -- code that is `unsafe` or `partial` names `lcProof`; the kernel lets no other declaration use that code
    let code := c.isUnsafe || c.isPartial
    for u in used do
      unless seen.contains u || (code && u == ``lcProof) do todo := todo.push (u, root)
  unless bad.isEmpty do throwError (String.intercalate "\n" bad.toList)
  logInfo m!"audit: {modules.length} modules, {declared} constants declared, {seen.size} reached"
