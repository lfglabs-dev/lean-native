import LeanNative.Driver.BuildExe
import LeanNative.Tests.StockCodegenPrograms

/-! What the tests of flat loops share: `FlatLoopsTests`, about the step, and `FlatLoopsStockTests`, which compares whole programs
with stock's; each module has its own time limit. -/
namespace LeanNative.Tests.FlatLoops
open Lean Elab LeanNative.Driver LeanNative.Driver.BuildExe LeanNative.Driver.FlatLoops LeanNative.Transform.FlatLoops
open LeanNative.Tests.StockCodegen

/-- A definition with a loop of two variables. -/
def loop (f : String) : String := s!"def {f} (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do (a, b) := (b, a + b)
  return a
"

/-- What the receipt says of the flat loops of a build. -/
def flatField (stdout : String) : String :=
  match stdout.splitOn "\"flat_loops\":" with
  | [_, rest] => rest
  | _ => ""

/-- Whether the receipt has `f` among the functions that are flat, not among those that kept their loops. -/
def isFlat (stdout f : String) : Bool :=
  let made := ((flatField stdout).splitOn "\"definitions\":[").getD 1 ""
  (((made.splitOn "]").headD "").splitOn s!"\"{f}\"").length == 2

/-- A compiler that was copied to `h.dir / name`, with `module` as its own module of the loops. `IO.appPath` is Lean's
    program there, which runs the driver from `Cli.lean`; `LEAN_PATH` still holds the module of this build. -/
def compiler (h : Harness) (name : String) (module : Option ByteArray) : IO Harness := do
  let root := h.dir / name
  let bin := (System.FilePath.mk h.lean).parent.getD "."
  let some sys := bin.parent | throw <| IO.userError "no toolchain"
  let own := root / "lib" / "lean" / "LeanNative" / "Transform"
  for d in [root / "bin", own] do IO.FS.createDirAll d
  IO.FS.writeBinFile (root / "bin" / "lean") (← IO.FS.readBinFile h.lean)
  IO.setAccessRights (root / "bin" / "lean") { user := { read := true, write := true, execution := true } }
  if let some m := module then IO.FS.writeBinFile (own / "FlatLoops.olean") m
  let path := (h.env.toList.lookup "LEAN_PATH").join.getD ""
  return { h with
    lean := (root / "bin" / "lean").toString
    env := (h.env.filter (·.1 != "LEAN_PATH")) ++ #[
      ("LEAN_PATH", some s!"{path}:{sys / "lib" / "lean"}"), ("LEAN_SYSROOT", some sys.toString),
      ("LD_LIBRARY_PATH", some s!"{sys / "lib" / "lean"}:{sys / "lib"}"),
      ("PATH", some s!"{bin}:{(← IO.getEnv "PATH").getD ""}")] }

/-- `src` as stock Lean compiles, links and runs it: `h.path out`, or the failed step. -/
def stockBuild (h : Harness) (src out : String) : IO IO.Process.Output := do
  let c := h.path s!"{out}.c"
  let r ← IO.Process.output { cmd := h.lean, env := h.env, args := #["-R", h.path "", src, "-c", c] }
  if r.exitCode != 0 then return r
  let some sys := (h.env.toList.lookup "LEAN_SYSROOT").join | throw <| IO.userError "no toolchain"
  let l ← IO.Process.output { cmd := s!"{sys}/bin/leanc", env := h.env, args := #["-o", h.path out, c] }
  return { l with stdout := r.stdout ++ l.stdout }

/-- Both programs give the same output, errors and exit code. -/
def sameRun (h : Harness) (label ours stock : String) : IO Unit := do
  let a ← IO.Process.output { cmd := h.path ours }
  let b ← IO.Process.output { cmd := h.path stock }
  unless a.exitCode == b.exitCode && a.stdout == b.stdout && a.stderr == b.stderr do
    h.fail s!"{label}: {a.exitCode} {a.stdout}{a.stderr}\nstock: {b.exitCode} {b.stdout}{b.stderr}"

/-- What the step says about `src`, with `digest` in the names, and whether the module is stock's. -/
def report (src : String) (load : Option (IO (Except String ModuleData)) := none) (digest := "x") : IO (Report × Bool) :=
  IO.FS.withTempFile fun _ path => do
    IO.FS.writeFile path src
    let file ← findOLean pinned.moduleName
    let act : CoreM (Report × Bool) := do
      let told ← IO.mkRef ({} : Report)
      let (m, reasons) ← ingestValidatedForMode path.toString .hybrid
      let classify (m : IR.LNIR0.Module) (_ : List (String × String)) := return (m, default)
      let (r, _) ← withFlat digest told.set (load.getD (pinned.loadFrom file)) classify m reasons (← Compiler.LCNF.emitC `Main)
      return (← told.get, r == m)
    withElaboratedFile path.toString `Main act

/-- `report src` from a process of its own. What a program imports is never freed, and `import Lean` takes gigabytes. -/
def reportApart (h : Harness) (src : String) : IO (Report × Bool) := do
  let (main, input, out) := (h.path "Apart.lean", h.path "ApartInput.lean", h.path "Apart.json")
  IO.FS.writeFile input src
  IO.FS.writeFile out ""
  IO.FS.writeFile main s!"import LeanNative.Tests.FlatLoopsPrograms
#eval show IO Unit from do
  let (r, same) ← LeanNative.Tests.FlatLoops.report (← IO.FS.readFile {repr input})
  IO.FS.writeFile {repr out} (Lean.toJson
    (r.flat.map toString, r.kept.map fun (n, why) => (toString n, why), same)).compress
"
  let r ← IO.Process.output { cmd := h.lean, env := h.env, args := #[main] }
  match Json.parse (← IO.FS.readFile out) >>= fromJson? (α := Array String × Array (String × String) × Bool) with
  | .ok (flat, kept, same) =>
    if r.exitCode != 0 then throw <| IO.userError s!"{r.stdout}{r.stderr}"
    return ({ flat := flat.map (·.toName), kept := kept.map fun (n, why) => (n.toName, why) }, same)
  | .error e => throw <| IO.userError s!"{e}: {r.exitCode} {r.stdout}{r.stderr}"

end LeanNative.Tests.FlatLoops
