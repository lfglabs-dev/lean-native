import LeanNative.Tests.WhileLoopNameTests

/-! `toolchains` and `forged`. See `WhileLoopPrograms`. -/
namespace LeanNative.Tests.WhileLoop
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

run_cmd withHarness fun h => do
  let root ← resolveLeanSysroot
  let lib := h.path "lib/lean"
  IO.FS.createDirAll lib
  let run (cmd : String) (args : Array String) (env := h.env) := do
    let r ← IO.Process.output { cmd, args, env, cwd := some h.dir }
    unless r.exitCode == 0 do throw <| IO.userError s!"{cmd} {args}: {r.stdout}{r.stderr}"
    return r.stdout
  let roots := (← (root / "lib/lean").readDir).filter fun e => e.fileName.startsWith "Init"
  -- no links: whether a module is the toolchain's depends on where its file is
  discard <| run "cp" (#["-r"] ++ roots.map (·.path.toString) ++ #[lib])
  for f in ["olean", "olean.server", "olean.private", "ir", "ir.sig", "ilean"] do
    if ← (System.FilePath.mk s!"{lib}/Init/While.{f}").pathExists then IO.FS.removeFile s!"{lib}/Init/While.{f}"
  IO.FS.createDirAll (h.path "Init")
  let text ← IO.FS.readFile (root / "src/lean/Init/While.lean")
  IO.FS.writeFile (h.path "Probe.lean") (probe (halves "def f"))
  let path := s!"{lib}:{root}/lib/lean:{(← IO.getEnv "LEAN_PATH").getD ""}"
  let env (inside : Bool) := #[("LEAN_PATH", some path)] ++
    (if inside then #[("LEAN_SYSROOT", some h.dir.toString)] else #[])
  let install (label : String) (change : String → String) : IO Unit := do
    unless label.startsWith "the same" || change text != text do throw <| IO.userError s!"{label}: the source has changed"
    IO.FS.writeFile (h.path "Init/While.lean") (change text)
    discard <| run h.lean #["-R", h.path "", "-o", s!"{lib}/Init/While.olean", h.path "Init/While.lean"] #[]
  for (label, change, inside, says) in toolchains do
    install label change
    let out ← run h.lean #[h.path "Probe.lean"] (env inside)
    let copies := (out.splitOn "\n").filter (·.startsWith at')
    -- without the loop, or with another implementation, the compiler makes no copies of it
    unless (out.splitOn "\n").contains s!"loop {says}" && copies.isEmpty == ["loop: not imported", "loop: implemented_by"].contains says &&
      (says == "accepted" || (out.splitOn "; native").length == 1) &&
      (says != "accepted" || copies.contains s!"{copyOf "f"}: accepted; native") &&
      copies.all fun l => says == "accepted" || l.endsWith s!": {says}; {policy}" do h.fail s!"{label}: {out}"
  -- a module compiled with a loop that today's toolchain does not have: an older one, or one that somebody forged with unsafe code
  for (label, change) in forged do
    install label change
    IO.FS.writeFile (h.path "Stale.lean") (halves "def f")
    discard <| run h.lean #["-R", h.path "", "-o", s!"{lib}/Stale.olean", h.path "Stale.lean"] (env true)
    install "the same text" id
    IO.FS.writeFile (h.path "Hydrate.lean") hydrate
    let out ← run h.lean #["--run", h.path "Hydrate.lean"] (env true)
    let hydrated := "copy: from a compiled module"
    let want := [s!"import {at'}f.spec_0: {hydrated}", s!"import {copyOf "f"}: {hydrated}", "import build: source false, native loop false",
      s!"source {at'}f.spec_0: copy: of no safe definition", s!"source {copyOf "f"}: accepted", "source build: source true, native loop true"]
    unless ((out.splitOn "\n").filter (· != "")).mergeSort == want.mergeSort do h.fail s!"{label}: {out}"

end LeanNative.Tests.WhileLoop
