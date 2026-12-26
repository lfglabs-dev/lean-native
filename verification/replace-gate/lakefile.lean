import Lake
open Lake DSL

/-! The replacement gate behind a command line, for its attack suite (`run.sh`). It links the same compiled
`ReplaceGate` as `lean-native`. A package of its own, so that no product and no build of the root knows it. -/

package «replace-gate-suite»

require «lean-native» from "../.."

@[default_target]
lean_exe «replace-gate» where
  root := `GateMain
