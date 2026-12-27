import Plans.Name
import Rules.Gate

/-! `gate SYSROOT OLEAN DECL...` is the search of `Rules/Gate.lean` on functions of a compiled module, and then for each the plan for the terms that
the kernel has checked: its name and the axioms of the proof, or the reason why there is none. After `lake build gate`:
`python3 ../../rules/test/gate.py .lake/build/bin/gate "$(lake env which lean)" "$(lake env lean --print-prefix)"`. -/

open Lean Entry

/-- The compiled terms, which are the only modules outside the toolchain that the search imports. -/
def termFiles : IO System.FilePath := do
  let some all := (List.range 6).foldl (fun p _ => p >>= (·.parent)) (some (← IO.appPath)) | throw (.userError "no package around the program")
  return all / "rules" / ".lake" / "build" / "lib" / "lean" / "Rules"

unsafe def main (args : List String) : IO UInt32 := do
  let sysroot :: olean :: decls := args | throw (.userError "gate SYSROOT OLEAN DECL...")
  for a in ← Gate.acceptAll sysroot (← termFiles) olean (decls.map (·.toName)) do
    match a with
    | .ok a => match planOf a.spec with
      | some p => IO.println s!"accepted {p.name} {a.axioms}"
      | none => IO.println (if a.spec.fits then s!"no plan: {a.spec.text}" else s!"refused: the plan is too large: {a.spec.text}")
    | .error why => IO.println s!"refused: {why}"
  return 0
