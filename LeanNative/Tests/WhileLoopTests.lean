import LeanNative.Tests.WhileLoopPrograms

/-! The first 20 of `cases`. See `WhileLoopPrograms`. -/
namespace LeanNative.Tests.WhileLoop
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

run_cmd withHarness fun h => do
  for (label, decls, takes, refuses) in cases.take 20 do check h label decls takes refuses

end LeanNative.Tests.WhileLoop
