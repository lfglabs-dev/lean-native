import LeanNative.Tests.StockCodegenWorkerTests -- one after the other, for memory: see `forEach`
import LeanNative.Tests.WhileLoopPrograms

/-! The first 20 of `cases`. See `WhileLoopPrograms`. -/
namespace LeanNative.Tests.WhileLoop
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

run_cmd withHarness fun h => do
  forEach (cases.take 20) fun (label, decls, takes, refuses) => check h label decls takes refuses

end LeanNative.Tests.WhileLoop
