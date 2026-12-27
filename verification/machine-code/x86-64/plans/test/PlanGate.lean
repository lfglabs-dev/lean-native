import Plans.Name
import Rules.Gate

/-! `gate [--bytes FILE] SYSROOT OLEAN DECL...` is the search of `Rules/Gate.lean` on functions of a compiled module, in one call, and then the plans
for the terms that the kernel has checked: for each function a line with the plan's name and the axioms of the proof, or the reason why there is none.
FILE gets the bytes of the last plan. The exit code is 0 only if there was an answer. After `lake build gate`:
`python3 ../../rules/test/gate.py .lake/build/bin/gate "$(lake env which lean)" "$(lake env lean --print-prefix)"`. -/

open Lean Entry

/-- The compiled terms, which are the only modules outside the toolchain that the search imports. -/
def termFiles : IO System.FilePath := do
  let some all := (List.range 6).foldl (fun p _ => p >>= (·.parent)) (some (← IO.appPath)) | throw (.userError "no package around the program")
  return all / "rules" / ".lake" / "build" / "lib" / "lean" / "Rules"

unsafe def main (args : List String) : IO UInt32 := do
  let (file, args) := match args with | "--bytes" :: file :: rest => (some file, rest) | _ => (none, args)
  let sysroot :: olean :: decls := args | throw (.userError "gate [--bytes FILE] SYSROOT OLEAN DECL...")
  let answers ← Gate.acceptAll sysroot (← termFiles) olean (decls.map (·.toName))
  for a in answers do
    match a with
    | .ok a => match planOf a.spec with
      | some p =>
        if let some f := file then
          let some b := compile p | throw (.userError s!"{p.name} does not compile")
          IO.FS.writeBinFile f ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩
        IO.println s!"accepted {p.name} {a.axioms}"
      | none => IO.println (if a.spec.fits then s!"no plan: {a.spec.text}" else s!"refused: the plan is too large: {a.spec.text}")
    | .error why => IO.println s!"refused: {why}"
  return if answers.isEmpty then 1 else 0
