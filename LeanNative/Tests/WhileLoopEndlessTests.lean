import LeanNative.Tests.WhileLoopRunTests

/-! Loops that do not end, compared with stock Lean. See `WhileLoopPrograms`. -/
namespace LeanNative.Tests.WhileLoop
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

run_cmd withHarness fun h => do
  for (label, text, n) in endless, i in [0:9] do
    let out := s!"E{i}"
    let dir := h.path s!"{out}-src"
    IO.FS.createDirAll dir
    let src := s!"{dir}/Main.lean"
    IO.FS.writeFile src text
    stockBuild h dir src s!"{out}-stock"
    let (b, runsStock) ← start (h.path s!"{out}-stock") n
    unless runsStock && b.all (·.endsWith "\n") do h.fail s!"{label}: stock: {b} {runsStock}"
    for mode in modes do
      let r ← ours h src out mode
      unless r.exitCode == 0 do throw <| IO.userError s!"{label} {mode}: {r.stderr.take 2000}"
      native h label out "f"
      let ll ← IO.FS.readFile (h.path s!"{out}.lnir.ll")
      -- with these LLVM may delete a loop that does not end
      for w in ["mustprogress", "willreturn"] do if (ll.splitOn w).length != 1 then h.fail s!"{label} {mode}: {w}"
      let (a, runs) ← start (h.path out) n
      unless a == b && runs do h.fail s!"{label} {mode}: {a} {runs}, stock: {b}"

end LeanNative.Tests.WhileLoop
