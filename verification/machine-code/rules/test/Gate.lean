import Rules.Gate

/-! `gate SYSROOT OLEAN DECL` is the search of `Rules/Gate.lean` on one function of a compiled module: the name of what it computes and the axioms
of the kernel's proof, or the reason why it is not accepted. `gate.py` calls it. -/

open Lean Entry

unsafe def main (args : List String) : IO UInt32 := do
  let [sysroot, olean, decl] := args | throw (.userError "gate SYSROOT OLEAN DECL")
  let some build := (← IO.appPath).parent >>= (·.parent) | throw (.userError "no build folder around the program")
  for a in ← Gate.acceptAll sysroot (build / "lib" / "lean" / "Rules") olean [decl.toName] do
    match a with
    | .ok a => IO.println s!"accepted {a.spec.text} {a.axioms}"
    | .error why => IO.println s!"refused: {why}"
  return 0
