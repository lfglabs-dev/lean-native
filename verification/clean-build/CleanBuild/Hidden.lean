import Lean.Elab.Term

/-! `hidden% M n` is the declaration `n` that is private to the module `M` of Lean. -/

open Lean Elab Term in
elab "hidden% " m:ident n:ident : term => do
  let name := mkPrivateNameCore m.getId n.getId
  Lean.Meta.mkConstWithFreshMVarLevels name
