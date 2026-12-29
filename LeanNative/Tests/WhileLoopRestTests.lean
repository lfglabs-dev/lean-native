import LeanNative.Tests.WhileLoopTests

/-! The other `cases`. See `WhileLoopPrograms`. -/
namespace LeanNative.Tests.WhileLoop
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

run_cmd withHarness fun h => do
  forEach (cases.drop 20) fun (label, decls, takes, refuses) => check h label decls takes refuses

end LeanNative.Tests.WhileLoop
