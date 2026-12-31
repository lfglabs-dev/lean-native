import Lake
open Lake DSL

/-! A prototype for one question (see `README.md`). Nothing of `LeanNative/` imports it. -/

package «clean-build» where
  packagesDir := "../../.lake/packages"
  leanOptions := #[⟨`autoImplicit, false⟩]

require «lean-native» from "../.."

lean_lib CleanBuild where
  globs := #[.submodules `CleanBuild]

lean_exe «ordinary-dump» where
  root := `CleanBuild.Ordinary
  supportInterpreter := true

lean_exe «clean-build» where
  root := `CleanBuild.Main
  supportInterpreter := true

lean_exe «check-decode» where
  root := `CleanBuild.CheckDecode
  supportInterpreter := true

lean_exe forge where
  root := `CleanBuild.Forge
  supportInterpreter := true
