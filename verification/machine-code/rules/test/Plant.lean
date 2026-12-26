import Lean

/-! `lean --run Plant.lean OLEAN IMPORT...` gives a compiled module other imports: an IMPORT with `/` is one component
of a name, as it is. -/

open Lean

unsafe def main (args : List String) : IO Unit := do
  let path :: imports := args | throw (.userError "Plant.lean OLEAN IMPORT...")
  let (module, _) ← readModuleData path
  -- the file is mapped into memory, so the new one must not be written into it
  let new := path ++ ".new"
  saveModuleData new `Main { module with imports := imports.toArray.map fun i => { module := if i.contains '/' then .str .anonymous i else i.toName } }
  IO.FS.rename new path
