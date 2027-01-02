import Lean
import Lean.Replay

/-! `MODULES="A B" lake env lean Audit.lean`, which `ci_build.py` runs for each package.

1. The kernel checks again every safe constant that these modules declare, over what they import from elsewhere. So it does not matter
   how a constant came into an `.olean`: with `debug.skipKernelTC`, from a lakefile, or with `addDeclCore … (doCheck := false)`.
2. Every constant that they declare rests on `propext`, `Classical.choice` and `Quot.sound` only, through types and values.
   One exception: `unsafe` and `partial` code may name `lcProof`. Such code proves nothing. No safe constant can use it, for 1 does not know it.
   As a further caution none of it may have a proposition as its type. -/

open Lean

set_option linter.deprecated false in -- the bridge has an older Lean, where `replay` has no other name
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
  let inside := NameSet.ofList modules
  let mut imports : Array Import := #[]
  for m in modules do
    let some i := env.getModuleIdx? m | throwError "{m} is not imported"
    for imp in env.header.moduleData[i.toNat]!.imports do
      unless inside.contains imp.module || imports.any (·.module == imp.module) do
        imports := imports.push { module := imp.module }
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for (name, _) in declared do
    let some c := env.find? name | throwError "{name} is not in the environment"
    constants := constants.insert name c
  let _ ← (← importModules imports {}).replay constants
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
