import Lean
import ImageGate

/-! `files`: which modules hold the constants that the meaning of `Entry.ComputesArray` and of `Image.check` consists of, with the number of constants. For the count of files that a
reader of the statement has to read. -/

open Lean LeanNative.Replace

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Plans.Computes }] {}
  let modOf (n : Name) := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i]!
  let inBase (n : Name) := (modOf n).any fun m => [`Init, `Std].contains m.getRoot || m == Gate.kernelMod
  for start in [ImageGate.statementName, ImageGate.checkName] do
    let (cs, _) := ImageGate.meaningOf env.find? inBase start
    let count := cs.foldl (init := (∅ : Std.TreeMap String Nat)) fun m c => m.alter (toString ((modOf c.name).getD .anonymous)) fun k => some (k.getD 0 + 1)
    for (m, k) in count do IO.println s!"{start}\t{m}\t{k}"
