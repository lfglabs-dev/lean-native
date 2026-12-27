import Lean

/-! `lean --run Plant.lean OLEAN IMPORT...` gives a compiled module other imports: an IMPORT with `/` is one component
of a name, as it is. `code:OTHER` instead of an IMPORT gives it the compiled code of the module in the file OTHER. -/

open Lean

unsafe def main (args : List String) : IO Unit := do
  let path :: imports := args | throw (.userError "Plant.lean OLEAN IMPORT... [code:OTHER]")
  let (module, _) ← readModuleData path
  let (others, imports) := imports.partition (·.startsWith "code:")
  let mut entries := module.entries
  for other in others do
    let (other, _) ← readModuleData (other.drop 5).copy
    let some code := other.entries.find? (·.1 == IR.declMapExt.name) | throw (.userError "no compiled code")
    entries := entries.map fun e => if e.1 == code.1 then code else e
  -- the file is mapped into memory, so the new one must not be written into it
  let new := path ++ ".new"
  saveModuleData new `Main { module with entries, imports := imports.toArray.map fun i => { module := if i.contains '/' then .str .anonymous i else i.toName } }
  IO.FS.rename new path
