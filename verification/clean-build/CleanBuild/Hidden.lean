import Lean.Elab.Term

/-! `hidden% M n` is the declaration `n` that is private to the module `M` of Lean. -/

open Lean Elab Term in
elab "hidden% " m:ident n:ident : term => do
  let name := mkPrivateNameCore m.getId n.getId
  Lean.Meta.mkConstWithFreshMVarLevels name

open Lean in
/-- The toolchain that built this program, as text fixed at that time: the environment, the current directory and a `lean-toolchain` file have no say. -/
elab "sysroot%" : term => do
  return mkStrLit (← IO.FS.realPath (← findSysroot)).toString
