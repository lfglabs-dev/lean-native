import LeanNative.Driver.BuildExe
import LeanNative.Tests.PassComparison
/-!
One program with stock Lean, without the passes and with them: the same output, error text and exit code?

    lake env lean --run scripts/ComparePasses.lean PROGRAM.lean WORKDIR [--faults] [--args "10 2"]...
    lake env lean --run scripts/ComparePasses.lean --self-test WORKDIR

Prints one line of JSON and exits with 1 on a difference. `--faults` also builds one wrong compiler for each stage that
changes code that the program runs (`LeanNative/Tests/PassComparison.lean`) and says which of them the comparison finds. This is a test, no
proof: it covers what the proofs of the passes leave out, that is the runtime shims, the printer and LLVM. A program that
does not repeat its own output (addresses, times) is refused. Kernels and `--enable-dataflow` are not compared.
-/

open Lean (Json toJson)
open LeanNative LeanNative.Driver.BuildExe LeanNative.Driver
open LeanNative.IR.LNIR0 (Module)
open LeanNative.Tests.PassComparison

/-- What a run shows: exit code, output and error text. -/
abbrev Seen := UInt32 × String × String

/-- Without a backtrace, whose addresses change from run to run. -/
def observe (exe : String) (args : List String) (seconds : Nat := 60) : IO Seen := do
  let r ← IO.Process.output { cmd := "sh", stdin := .null, env := #[("LEAN_BACKTRACE", "0")]
                              args := #["-c", s!"ulimit -v 16000000; ulimit -c 0; exec timeout {seconds} \"$@\"", "sh", exe] ++ args }
  return (r.exitCode, r.stdout, r.stderr)

/-- The parts in which two runs differ. -/
def differs (a b : Seen) : List String :=
  (if a.1 != b.1 then ["exit code"] else []) ++ (if a.2.1 != b.2.1 then ["output"] else []) ++
  (if a.2.2 != b.2.2 then ["error text"] else [])

#guard differs (0, "a", "") (0, "a", "") == []
#guard differs (0, "a", "") (1, "a", "") == ["exit code"]
#guard differs (0, "a", "") (0, "b", "") == ["output"]
#guard differs (0, "a", "") (0, "a", "panic") == ["error text"]

structure Request where
  program : String
  work : String
  faults : Bool := false
  runs : List (List String) := []

def parse : List String → Option Request
  | program :: work :: rest => go { program, work } rest
  | _ => none
where
  go (r : Request) : List String → Option Request
    | [] => some (if r.runs.isEmpty then { r with runs := [[]] } else r)
    | "--faults" :: rest => go { r with faults := true } rest
    | "--args" :: a :: rest => go { r with runs := r.runs ++ [(a.splitOn " ").filter (· != "")] } rest
    | _ => none

def compare (r : Request) : IO (Bool × Json) := do
  IO.FS.createDirAll r.work
  let (raw, fallbacks, stockC) ← withElaboratedFile r.program `Main do
    let stockC ← Lean.Compiler.LCNF.emitC `Main
    let (raw, fallbacks) ← ingestValidatedForMode r.program .hybrid
    return (raw, fallbacks, stockC)
  -- `passes` replaces what the pipeline made of `raw`; the rest of the build is that of `build-exe`.
  let make (name : String) (mode : BackendMode) (passes : Module → Module) : IO (String × Module) := do
    let exe := s!"{r.work}/{name}"
    let (native, receipt) ← classifyFromIngested r.program raw fallbacks mode (unmark := passes)
    let _ ← buildExecutableFromClassified native receipt stockC exe
    return (exe, native)
  let build (name : String) (mode : BackendMode) (passes : Module → Module) : IO (List Seen × Module) := do
    let (exe, native) ← make name mode passes
    return (← r.runs.mapM (observe exe ·), native)
  let against (want got : List Seen) : List String := ((want.zip got).flatMap fun (a, b) => differs a b).eraseDups
  let (want, _) ← build "stock" .lakeLlvm id
  if want != (← r.runs.mapM (observe s!"{r.work}/stock" ·)) then
    return (false, Json.mkObj [("program", r.program), ("refused", "the program does not repeat its own output")])
  let (without, plain) ← build "off" .hybrid fun _ => raw
  let (passed, native) ← build "on" .hybrid id
  let mut found := #[]
  if r.faults then
    -- A place is executed if the program does not end when it holds an endless loop; exit code 124 is that of `timeout`.
    let executed (x : Place) (change : LeanNative.IR.LNIR0.Code → LeanNative.IR.LNIR0.Code) : IO Bool := do
      let (exe, _) ← make "probe" .hybrid fun _ => x.run change raw
      r.runs.anyM fun args => return (← observe exe args 5).1 == 124
    for (x, site) in ← firstRun executed (places (fun n => native.decls.any (·.name == n)) raw) do
      let row := [("stage", toJson (x.stage + 1)), ("pass", toJson x.pass), ("declaration", toJson x.decl), ("constant", toJson site)]
      let result ← try
          let (got, _) ← build s!"fault{x.stage + 1}" .hybrid fun _ => x.run (atSite site wrong) raw
          pure [("differs", toJson (against want got)), ("exit_codes", toJson (got.map (·.1.toNat)))]
        catch e => pure [("not_built", toJson ((toString e).take 300).toString)]
      found := found.push (Json.mkObj (row ++ result))
  let (offDiff, onDiff) := (against want without, against want passed)
  return (offDiff.isEmpty && onDiff.isEmpty, Json.mkObj [("program", r.program),
    ("native_declarations", Json.mkObj [("off", plain.decls.length), ("on", native.decls.length)]),
    ("exit_codes", toJson (want.map (·.1.toNat))), ("off_differs", toJson offDiff), ("on_differs", toJson onDiff),
    ("faults", toJson found)])

/-- Small programs with what the comparison must say about each: exit code and error text of stock, and the refusal. -/
def samples : List (String × String × UInt32 × String) :=
  [ ("panic", "def main (args : List String) : IO Unit := do\n  let xs := (List.range (args.length + 3)).toArray\n  \
      IO.println s!\"{xs[xs.size + 5]!}\"\n", 0, "index out of bounds"),
    ("throw", "def main (args : List String) : IO Unit := do\n  IO.println args.length\n  throw (IO.userError \"no\")\n", 1, "no"),
    ("exit", "def main (args : List String) : IO UInt32 := return args.length.toUInt32 * 8 + 3\n", 3, "") ]

def selfTest (work : String) : IO UInt32 := do
  let mut failed := []
  let source (name text : String) : IO Request := do
    IO.FS.createDirAll work
    IO.FS.writeFile s!"{work}/{name}.lean" text
    return { program := s!"{work}/{name}.lean", work := s!"{work}/{name}", runs := [[]] }
  for (name, text, code, says) in samples do
    let (same, _) ← compare (← source name text)
    let (exit, _, err) ← observe s!"{work}/{name}/stock" []
    unless same && exit == code && (err.splitOn says).length > (if says == "" then 0 else 1) do failed := name :: failed
  let (same, row) ← compare (← source "clock" "def main : IO Unit := do IO.println (← IO.monoNanosNow)\n")
  if same || (row.getObjVal? "refused").toOption.isNone then failed := "clock" :: failed
  let scaled := "@[noinline] def f (x : UInt64) : UInt64 := x * 8 + 5\ndef main (args : List String) : IO Unit := \
    IO.println (f args.length.toUInt64)\n"
  let (same, row) ← compare { ← source "fault" scaled with faults := true, runs := [["a"], ["a", "b"]] }
  let found := ((row.getObjVal? "faults").bind (·.getArr?)).toOption.getD #[]
  unless same && !found.isEmpty && found.all (fun x => (x.getObjVal? "differs").toOption == some (toJson ["output"])) do
    failed := "fault" :: failed
  if failed.isEmpty then IO.println "self-test: 5 programs as expected" else IO.eprintln s!"self-test failed: {failed}"
  return if failed.isEmpty then 0 else 1

def main (args : List String) : IO UInt32 := do
  if let ["--self-test", work] := args then return ← selfTest work
  let some r := parse args | IO.eprintln "usage: ComparePasses.lean PROGRAM.lean WORKDIR [--faults] [--args \"10 2\"]..."; return 2
  let (same, row) ← compare r
  IO.println row.compress
  return if same then 0 else 1
