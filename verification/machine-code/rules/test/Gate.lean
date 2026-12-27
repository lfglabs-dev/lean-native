import Rules.Gate

/-! `gate SYSROOT OLEAN DECL...` is the search of `Rules/Gate.lean` on functions of a compiled module, in one call: for each a line with the name of
what it computes and the axioms of the kernel's proof, or the reason why it is not accepted. The exit code is 0 only if there was an answer. `gate.py` calls it. -/

open Lean Entry

unsafe def main (args : List String) : IO UInt32 := do
  let sysroot :: olean :: decls := args | throw (.userError "gate SYSROOT OLEAN DECL...")
  let some build := (← IO.appPath).parent >>= (·.parent) | throw (.userError "no build folder around the program")
  let answers ← Gate.acceptAll sysroot (build / "lib" / "lean" / "Rules") olean (decls.map (·.toName))
  for a in answers do
    match a with
    | .ok a => IO.println s!"accepted {a.spec.text} {a.axioms}"
    | .error why => IO.println s!"refused: {why}"
  return if answers.isEmpty then 1 else 0
