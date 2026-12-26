/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.Tests.ExportSymbolCollisionTests

/-! `@[export]` names that the toolchain defines are refused by `--backend=lake-llvm`. -/

run_cmd LeanNative.Tests.ExportSymbolCollision.check "lake-llvm"
