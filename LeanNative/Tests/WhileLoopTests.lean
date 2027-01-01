import LeanNative.Tests.StockCodegenWorkerTests -- one after the other, for memory: see `forEach`
import LeanNative.Tests.WhileLoopPrograms

/-! `selfReporting` and `cases`. See `WhileLoopPrograms`. One process elaborates all of `cases`, in their order and then in the
reverse order. Both reports on a case must be the same, so that no case can hide or change the result of another. -/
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
  let order := numbered ++ numbered.reverse
  let r ← IO.Process.output { cmd := h.lean, env := h.env, args := #["--run", h.path "Report.lean"] ++ order.map (·.2) }
  unless r.exitCode == 0 do h.fail s!"{r.stdout}{r.stderr}"
  for ((label, _, takes, refuses), file) in numbered do
    match r.stdout.splitOn s!"{file}\n" with
    | [_, first, again] =>
      let until' (s : String) := (s.splitOn (h.path "Case")).headD ""
      unless until' first == until' again do h.fail s!"{label}: depends on the cases before it\n{until' first}\n{until' again}"
      judge h label (until' first) takes refuses
    | _ => h.fail s!"{label}: not two reports"

end LeanNative.Tests.WhileLoop
