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
  let audited := NameSet.ofList modules
  -- A module from elsewhere may import one of these: the bridge has its own version of two files of LeanMLIR. It is checked again too. `moduleNames`
  -- lists each module after its imports.
  let mut inside := audited
  let mut imports : Array Import := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if inside.contains m || data.imports.any (inside.contains ·.module) then
      inside := inside.insert m
      for imp in data.imports do
        unless inside.contains imp.module || imports.any (·.module == imp.module) do
          imports := imports.push { module := imp.module }
  -- Lean makes the lemmas that it needs about a definition, such as `f.eq_2`, where it needs them. So two modules may declare the same theorem,
  -- and `env` shows only one of the two. Each is taken from its own module here. The second one is checked under another name.
  let usedBy (c : ConstantInfo) : Array Name := c.type.getUsedConstants ++ match c with
    | .inductInfo i => i.ctors.toArray
    | _ => (c.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
  let base ← importModules imports {}
  let mut once : Std.HashMap Name ConstantInfo := {}
  let mut twice : Std.HashMap Name ConstantInfo := {}
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless inside.contains m do continue
    for c in data.constants do
      -- `unsafe` and `partial` constants are never declared twice (below), so the walk finds them in `env`
      if audited.contains m && !c.isUnsafe && !c.isPartial then todo := todo ++ (usedBy c).map (·, c.name)
      let some first := (base.find? c.name).or once[c.name]? | once := once.insert c.name c
      let (.thmInfo here, .thmInfo there) := (c, first) | throwError "{c.name} is declared twice, and not as a theorem"
      unless here.type == there.type && here.levelParams == there.levelParams do throwError "{c.name} is declared twice, with two statements"
      let other := Name.num (.str c.name "audited") twice.size
      if env.contains other then throwError "{other} is already declared"
      twice := twice.insert other (.thmInfo { here with name := other, all := [other] })
  let _ ← (← base.replay once).replay twice
  let mut seen : NameSet := {}
  let mut bad : Array String := #[]
  while !todo.isEmpty do
    let (name, root) := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some c := env.find? name | throwError "{name}, reached from {root}, is not in the environment"
    if c matches .axiomInfo _ then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        bad := bad.push s!"{root} rests on the axiom {name}"
    -- code that is `unsafe` or `partial` names `lcProof`; the kernel lets no safe declaration use that code
    let code := c.isUnsafe || c.isPartial
    for u in usedBy c do
      unless seen.contains u || (code && u == ``lcProof) do todo := todo.push (u, root)
  let claims ← Elab.Command.liftTermElabM <| withEnv env do
    declared.filterM fun (name, _) => do
      let some c := env.find? name | return false
      if c.isUnsafe || c.isPartial then Meta.isProp c.type else return false
  bad := bad ++ claims.map fun (name, _) => s!"{name} is `unsafe` or `partial` and its type is a proposition"
  unless bad.isEmpty do throwError (String.intercalate "\n" bad.toList)
  logInfo m!"audit: {modules.length} modules, {declared.size} constants declared, {seen.size} reached"
