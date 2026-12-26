import Plans.Name
import Rules.Gate

/-! `gate SYSROOT OLEAN DECL` is the search of `Rules/Gate.lean` on one function of a compiled module: the plan and the axioms of the kernel's
proof, or the reason why there is none. `gate.py` calls it. -/

open Lean Entry

/-- The compiled terms, which are the only modules outside the toolchain that the search imports. -/
def termFiles : IO System.FilePath := do
  let some all := (List.range 6).foldl (fun p _ => p >>= (·.parent)) (some (← IO.appPath)) | throw (.userError "no package around the program")
  return all / "rules" / ".lake" / "build" / "lib" / "lean" / "Rules"

unsafe def main (args : List String) : IO UInt32 := do
  let [sysroot, olean, decl] := args | throw (.userError "gate SYSROOT OLEAN DECL")
  for a in ← Gate.acceptAll makers sysroot (← termFiles) olean [decl.toName] do
    match a with
    | .ok a => IO.println s!"plan {a.plan.name} {a.axioms}"
    | .error why => IO.println why
  return 0
