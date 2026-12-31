import LeanNative.Tests.StockCodegenWorkerTests -- one after the other, for memory: see `forEach`
import LeanNative.Tests.WhileLoopPrograms

/-! `selfReporting` and `cases`. See `WhileLoopPrograms`. -/
namespace LeanNative.Tests.WhileLoop
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

run_cmd withHarness fun h => do
  for (label, decls, takes, refuses) in selfReporting do
    IO.FS.writeFile (h.path "Probe.lean") (probe decls)
    let r ← IO.Process.output { cmd := h.lean, env := h.env, args := #["-R", h.path "", h.path "Probe.lean"] }
    unless r.exitCode == 0 do h.fail s!"{label}: {r.stderr}"
    judge h label r.stdout takes refuses
  IO.FS.writeFile (h.path "Report.lean") reporter
  let numbered := cases.zipIdx.map fun (c, i) => (c, h.path s!"Case{i}.lean")
  for ((_, decls, _), file) in numbered do IO.FS.writeFile file (plain decls)
  let r ← IO.Process.output { cmd := h.lean, env := h.env, args := #["--run", h.path "Report.lean"] ++ numbered.map (·.2) }
  unless r.exitCode == 0 do h.fail s!"{r.stdout}{r.stderr}"
  for ((label, _, takes, refuses), file) in numbered do
    match r.stdout.splitOn s!"{file}\n" with
    | [_, rest] => judge h label ((rest.splitOn (h.path "Case")).headD "") takes refuses
    | _ => h.fail s!"{label}: no report"

end LeanNative.Tests.WhileLoop
