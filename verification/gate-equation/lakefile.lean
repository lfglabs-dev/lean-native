import Lake
open Lake DSL

/-! `Gate.acceptEquation` behind a command line, for `check.py`. A package of its own, so that no product and no build of the root knows it. -/

package «gate-equation»

require «lean-native» from "../.."

@[default_target]
lean_exe «gate-equation» where
  root := `GateEquation
