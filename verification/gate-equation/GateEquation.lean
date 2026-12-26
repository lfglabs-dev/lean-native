import LeanNative.Driver.KernelBase

/-! # Command line around `Gate.acceptEquation`, for `check.py` only

`gate-equation LIB TABLE FN THM HOME...`, paths absolute. Exit 0 with `ACCEPTED <s>`, 1 with `REFUSED <CODE> <detail>`. With `-` as the
only `HOME` there is none. No product links this file. -/

open Lean LeanNative.Replace LeanNative.Driver

def main : List String → IO UInt32
  | lib :: table :: fn :: thm :: homes => do
    let homes := if homes == ["-"] then [] else homes.map String.toName
    let dir ← IO.FS.createTempDir
    try
      IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
      searchPathRef.set []
      let (toolchain, manifest) := KernelBase.recorded
      IO.FS.writeFile (dir / "manifest") manifest
      match ← Gate.acceptEquation homes { toolchain, lib, manifest := dir / "manifest", table, fn, thm } dir with
      | .ok r => IO.println s!"ACCEPTED {r.k}"; return 0
      | .error e => IO.println s!"REFUSED {e}"; return 1
    finally IO.FS.removeDirAll dir
  | _ => do IO.eprintln "usage: gate-equation LIB TABLE FN THM HOME..."; return 2
