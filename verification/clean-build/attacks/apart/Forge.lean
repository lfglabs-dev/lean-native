import Lean
/-! `Forge.lean <dir with the .olean files> <out>`: each source as it is, and one with an `Expr.proj`, which no source has to write. -/
open Lean
def proj (d : ModuleData) : ModuleData :=
  let term (e : Expr) := e.replace fun e => if e.isAppOfArity ``ST.Ref.ref 3 then some (.proj ``ST.Ref 0 e.appArg!) else none
  { d with constants := d.constants.map fun | .defnInfo v => .defnInfo { v with value := term v.value } | c => c }
unsafe def main (args : List String) : IO Unit := do
  let [src, out] := args | throw (.userError "Forge.lean <dir> <out>")
  initSearchPath (← findSysroot)
  for (file, name, f) in ([("Retag", "retag", id), ("Same", "same_state", id), ("Mk", "mk", id), ("Ref", "ref", id), ("Ref", "proj", proj), ("H", "h", id),
      ("CasesOn", "cases_on", id), ("Rec", "rec", id), ("NoConf", "no_confusion", id), ("Match", "match", id), ("Io", "io_ref", id),
      ("Pointed", "pointed", id), ("Promise", "promise", id), ("Honest", "honest_cells", id)] : List (String × String × (ModuleData → ModuleData))) do
    let d := f (← readModuleData ((src : System.FilePath) / s!"{file}.olean")).1
    let dir := (out : System.FilePath) / name
    IO.FS.createDirAll dir
    saveModuleData (dir / "Main.olean") `Main { d with constTrie? := some (.ofArrays d.constNames d.constants) }
