import LeanNative.Driver.KernelBase

/-! `unchanged LIB TABLE FN THM`: `Gate.acceptEquation` as it is, on a table `MODULE PATH` of files. -/

open Lean LeanNative.Replace LeanNative.Driver

def main : List String → IO UInt32
  | [lib, table, fn, thm] => do
    let dir ← IO.FS.createTempDir
    try
      IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
      searchPathRef.set []
      let (toolchain, manifest) := KernelBase.recorded
      IO.FS.writeFile (dir / "manifest") manifest
      let rows := (← IO.FS.lines table).map (·.splitOn " ")
      let ds ← Gate.digests (rows.map fun r => ⟨r[1]!⟩)
      IO.FS.writeFile (dir / "table") (String.join (rows.zip ds |>.map fun (r, d) => s!"{r[0]!}\t{r[1]!}\t{d}\n").toList)
      match ← Gate.acceptEquation [`Proof] { toolchain, lib, manifest := dir / "manifest", table := (dir / "table").toString, fn, thm } dir with
      | .ok r => IO.println s!"ACCEPTED {r.k}"; return 0
      | .error e => IO.println s!"REFUSED {(e.take 400).copy}"; return 1
    finally IO.FS.removeDirAll dir
  | _ => return 2
