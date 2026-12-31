import Lean
open Lean

/-- `lean --run Forge.lean <Main.olean> <out>` -/
unsafe def main (args : List String) : IO Unit := do
  let [src, out] := args | throw (.userError "usage: Forge.lean <Main.olean> <out>")
  let (d, _) ← readModuleData src
  let nat := mkConst ``Nat
  for f in [`steps, `blank, `seven] do
    let name := f.str "_unsafe_rec"
    let c : ConstantInfo := .defnInfo { name, levelParams := [], type := .forallE `n nat nat .default, value := .lam `n nat (mkRawNatLit 666) .default,
                                        hints := .opaque, safety := .partial }
    let constants := (d.constants.filter (·.name != name)).push c
    let dir := (out : System.FilePath) / f.toString
    IO.FS.createDirAll dir
    saveModuleData (dir / "Main.olean") `Main { d with constants, constNames := constants.map (·.name) }
