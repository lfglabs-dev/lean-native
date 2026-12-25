import LeanNative.Tests.StockCodegenPrograms

/-! Builds of the programs in `StockCodegenPrograms` with `--dataflow-workers`. The flag needs x86-64 Linux;
on arm64 the build must refuse it by name and write no executable. -/
namespace LeanNative.Tests.StockCodegen

private def workers := "--dataflow-workers=4"

run_cmd withHarness fun h => do
  if System.Platform.target.startsWith "aarch64" then
    let (name, src, _) := programs.head!
    IO.FS.writeFile (h.path s!"{name}.lean") src
    let w ← h.build [h.path s!"{name}.lean", workers] name
    unless w.exitCode != 0 && w.stderr.contains "--dataflow-workers needs an x86-64 Linux host with glibc" do
      h.fail s!"{name} with workers on arm64: want a refusal, got {w.exitCode}: {w.stderr.take 600}"
    if ← System.FilePath.pathExists (h.path name) then
      h.fail s!"{name} with workers on arm64: the refused build wrote an executable"
    return
  for (name, src, rewritten, expected, receipt) in programs do
    IO.FS.writeFile (h.path s!"{name}.lean") src
    let w ← h.build [h.path s!"{name}.lean", workers] name
    unless w.stdout.contains receipt do
      h.fail s!"{name} with workers: receipt lacks {receipt}: {w.stdout.take 600}"
    -- A refused build applies the sequential rewrite, as a build without the flag does.
    if receipt.contains "refused" then h.counted s!"{name} with workers" w rewritten
    if w.exitCode != 0 then h.fail s!"{name} with workers: build failed: {w.stderr.take 600}"
    else
      h.printsAs s!"{name} with workers" name expected
      -- Above the threshold of 65536 the threads run.
      if name == "Plain" then h.printsAs "Plain on threads" name "333328333350000\n" "100000"
  for (name, dep, rest, _) in imported do
    if name == "OverPass" then
      h.compile s!"{name}Dep" dep
      h.compile name (s!"import {name}Dep\n" ++ rest)
      let w ← h.build [h.path s!"{name}.lean", workers] name
      unless w.stderr.contains "built sequentially (recognition)" do
        h.fail s!"{name} with workers: {w.stderr.take 600}"
      h.counted s!"{name} with workers" w 0

end LeanNative.Tests.StockCodegen
