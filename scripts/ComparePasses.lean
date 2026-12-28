import LeanNative.Driver.BuildExe
import LeanNative.Tests.PassComparison
/-!
One program with stock Lean, without the passes and with them: the same output, error text and exit code?

    lake env lean --run scripts/ComparePasses.lean PROGRAM.lean WORKDIR [--faults] [--args "10 2"]...
    lake env lean --run scripts/ComparePasses.lean --self-test WORKDIR

Prints one line of JSON and exits with 1 on a difference and with 2 if there is nothing to compare: a program that could not be
started or that stock Lean does not end in time. `--faults` also builds one wrong compiler for each stage that
changes code that the program runs (`LeanNative/Tests/PassComparison.lean`) and says which of them the comparison finds. This is a test, no
proof: it covers what the proofs of the passes leave out, that is the runtime shims, the printer and LLVM. A program that
does not repeat its own output (addresses, times) is refused. Kernels and `--enable-dataflow` are not compared.
`ComparePasses.md` has the result for the ordinary programs.
-/

open Lean (Json toJson)
open LeanNative LeanNative.Driver.BuildExe LeanNative.Driver
open LeanNative.IR.LNIR0 (Module)
open LeanNative.Tests.PassComparison

/-- What a run shows: exit code (none if it was stopped at the time limit), output and error text. -/
abbrev Seen := Option UInt32 × String × String

/-- Without a backtrace, whose addresses change from run to run. The shell inside `timeout` writes down how the program ended:
without that file it was stopped, or never ran, whatever the exit code says. The shell's own words about a signal are dropped. -/
def observe (exe : String) (args : List String) (seconds : Nat := 60) (timeout : String := "timeout") : IO Seen := do
  let ended : System.FilePath := exe ++ ".ended"
  if ← ended.pathExists then IO.FS.removeFile ended
  let r ← IO.Process.output { cmd := "sh", stdin := .null, env := #[("LEAN_BACKTRACE", "0")]
                              args := #["-c", s!"ulimit -v 16000000; ulimit -c 0; exec {timeout} {seconds} sh -c \
                                'exec 3>&2 2>/dev/null; f=$1; shift; \"$@\" 2>&3 3>&-; echo $? > \"$f\"' sh \"$@\"",
                                "sh", ended.toString, exe] ++ args }
  let fail {α : Type} (why : String) : IO α := throw <| IO.userError s!"{exe} {args}: {why}"
  if ← ended.pathExists then
    let some code := (← IO.FS.readFile ended).trimAscii.toNat? | fail "no exit code"
    -- 126 and 127 are the shell's and the loader's; a program with such an exit code of its own is not compared
    if code == 126 || code == 127 then fail s!"not started, exit code {code}: {r.stderr.trimAscii}"
    return (some code.toUInt32, r.stdout, r.stderr)
  if r.exitCode == 124 then return (none, r.stdout, r.stderr)
  fail s!"the run failed, exit code {r.exitCode}: {r.stderr.trimAscii}"

/-- The parts in which two runs differ. -/
def differs (a b : Seen) : List String :=
  (if a.1 == b.1 then [] else if a.1.isNone || b.1.isNone then ["time limit"] else ["exit code"]) ++
  (if a.2.1 != b.2.1 then ["output"] else []) ++ (if a.2.2 != b.2.2 then ["error text"] else [])

#guard differs (some 0, "a", "") (some 0, "a", "") == []
#guard differs (some 0, "a", "") (some 1, "a", "") == ["exit code"]
#guard differs (some 124, "a", "") (none, "a", "") == ["time limit"]
#guard differs (some 0, "a", "") (some 0, "b", "") == ["output"]
#guard differs (some 0, "a", "") (some 0, "a", "panic") == ["error text"]

structure Request where
  program : String
  work : String
  faults : Bool := false
  runs : List (List String) := []
  seconds : Nat := 60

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
    let (raw, fallbacks) ← ingestValidatedForMode r.program .hybrid (loops := ← acceptedCopies)
    return (raw, fallbacks, stockC)
  -- `passes` replaces what the pipeline made of `raw`; the rest of the build is that of `build-exe`.
  let make (name : String) (mode : BackendMode) (passes : Module → Module) : IO (String × Module) := do
    let exe := s!"{r.work}/{name}"
    let (native, receipt) ← classifyFromIngested r.program raw fallbacks mode (unmark := passes)
    let _ ← buildExecutableFromClassified native receipt stockC exe
    return (exe, native)
  let build (name : String) (mode : BackendMode) (passes : Module → Module) : IO (List Seen × Module) := do
    let (exe, native) ← make name mode passes
    return (← r.runs.mapM (observe exe · r.seconds), native)
  let against (want got : List Seen) : List String := ((want.zip got).flatMap fun (a, b) => differs a b).eraseDups
  let codes (seen : List Seen) : Json := toJson (seen.map (·.1.map (·.toNat)))
  let (want, _) ← build "stock" .lakeLlvm id
  if want.any (·.1.isNone) then throw <| IO.userError s!"{r.program}: stock Lean's program does not end within {r.seconds} s"
  if want != (← r.runs.mapM (observe s!"{r.work}/stock" · r.seconds)) then
    return (false, Json.mkObj [("program", r.program), ("refused", "the program does not repeat its own output")])
  let (without, plain) ← build "off" .hybrid fun _ => raw
  let (passed, native) ← build "on" .hybrid id
  let mut found := #[]
  if r.faults then
    -- A place is executed if the program does not end when it holds an endless loop.
    let executed (x : Place) (change : LeanNative.IR.LNIR0.Code → LeanNative.IR.LNIR0.Code) : IO Bool := do
      let (exe, _) ← make "probe" .hybrid fun _ => x.run change raw
      r.runs.anyM fun args => return (← observe exe args 5).1.isNone
    for (x, site) in ← firstRun executed (places (fun n => native.decls.any (·.name == n)) raw) do
      let row := [("stage", toJson (x.stage + 1)), ("pass", toJson x.pass), ("declaration", toJson x.decl), ("constant", toJson site)]
      -- only the build of a fault may fail; a run that fails is an error like any other
      let result ← match ← (make s!"fault{x.stage + 1}" .hybrid fun _ => x.run (atSite site wrong) raw).toBaseIO with
        | .error e => pure [("not_built", toJson ((toString e).take 300).toString)]
        | .ok (exe, _) => do
          let got ← r.runs.mapM (observe exe · r.seconds)
          pure [("differs", toJson (against want got)), ("exit_codes", codes got)]
      found := found.push (Json.mkObj (row ++ result))
  let (offDiff, onDiff) := (against want without, against want passed)
  return (offDiff.isEmpty && onDiff.isEmpty, Json.mkObj [("program", r.program),
    ("native_declarations", Json.mkObj [("off", plain.decls.length), ("on", native.decls.length)]),
    ("exit_codes", codes want), ("off_differs", toJson offDiff), ("on_differs", toJson onDiff),
    ("faults", toJson found)])

/-- Small programs with what the comparison must say about each: exit code and error text of stock, and the refusal. -/
def samples : List (String × String × UInt32 × String) :=
  [ ("panic", "def main (args : List String) : IO Unit := do\n  let xs := (List.range (args.length + 3)).toArray\n  \
      IO.println s!\"{xs[xs.size + 5]!}\"\n", 0, "index out of bounds"),
    ("throw", "def main (args : List String) : IO Unit := do\n  IO.println args.length\n  throw (IO.userError \"no\")\n", 1, "no"),
    ("exit", "def main (args : List String) : IO UInt32 := return args.length.toUInt32 * 8 + 3\n", 3, ""),
    ("ends-with-124", "def main : IO UInt32 := return 124\n", 124, "") ]

/-- What `act` fails with. -/
def failure {α : Type} (act : IO α) : IO String := do
  match ← act.toBaseIO with
  | .ok _ => return ""
  | .error e => return toString e

def selfTest (work : String) : IO UInt32 := do
  let mut failed := []
  let source (name text : String) : IO Request := do
    IO.FS.createDirAll work
    IO.FS.writeFile s!"{work}/{name}.lean" text
    return { program := s!"{work}/{name}.lean", work := s!"{work}/{name}", runs := [[]] }
  for (name, text, code, says) in samples do
    let (same, _) ← compare (← source name text)
    let (exit, _, err) ← observe s!"{work}/{name}/stock" []
    unless same && exit == some code && (err.splitOn says).length > (if says == "" then 0 else 1) do failed := name :: failed
  let (same, row) ← compare (← source "clock" "def main : IO Unit := do IO.println (← IO.monoNanosNow)\n")
  if same || (row.getObjVal? "refused").toOption.isNone then failed := "clock" :: failed
  let scaled := "@[noinline] def f (x : UInt64) : UInt64 := x * 8 + 5\ndef main (args : List String) : IO Unit := \
    IO.println (f args.length.toUInt64)\n"
  let (same, row) ← compare { ← source "fault" scaled with faults := true, runs := [["a"], ["a", "b"]] }
  let found := ((row.getObjVal? "faults").bind (·.getArr?)).toOption.getD #[]
  unless same && !found.isEmpty && found.all (fun x => (x.getObjVal? "differs").toOption == some (toJson ["output"])) do
    failed := "fault" :: failed
  -- a run that says nothing about the program is an error, also if all three builds fail in the same way
  let says (name why : String) (act : IO String) : IO (List String) := do
    let said ← act
    if (said.splitOn why).length > 1 then return [] else IO.eprintln s!"{name}: {said}"; return [name]
  let exe := s!"{work}/exit/stock"
  failed := (← says "no timeout program" "the run failed, exit code 127" (failure (observe exe [] (timeout := "no-such-timeout")))) ++ failed
  failed := (← says "no program" "not started, exit code 127" (failure (observe s!"{work}/exit/none" []))) ++ failed
  failed := (← says "not a program" "not started, exit code 126" (failure (observe s!"{work}/exit.lean" []))) ++ failed
  let endless := "partial def spin (n : Nat) : IO Unit := do if n == 1 then return else spin (n + 2)\ndef main : IO Unit := spin 0\n"
  failed := (← says "three time limits" "does not end within 1 s" (failure (do compare { ← source "endless" endless with seconds := 1 }))) ++ failed
  unless (← observe s!"{work}/endless/stock" [] 1).1.isNone do failed := "time limit" :: failed
  -- the exit code 124 of the program itself does not pass for an endless loop: nothing that a pass changes is executed here
  let unused := "@[noinline] def f (x : UInt64) : UInt64 := x * 8 + 5\ndef main (args : List String) : IO UInt32 := do\n  \
    if args.length == 7 then IO.println (f args.length.toUInt64)\n  return 124\n"
  let (same, row) ← compare { ← source "unused" unused with faults := true }
  unless same && (row.getObjVal? "faults").toOption == some (toJson (#[] : Array Json)) do failed := "unused" :: failed
  if failed.isEmpty then IO.println "self-test: 8 programs and 4 failed runs as expected" else IO.eprintln s!"self-test failed: {failed}"
  return if failed.isEmpty then 0 else 1

def main (args : List String) : IO UInt32 := do
  if let ["--self-test", work] := args then return ← selfTest work
  let some r := parse args | IO.eprintln "usage: ComparePasses.lean PROGRAM.lean WORKDIR [--faults] [--args \"10 2\"]..."; return 2
  try
    let (same, row) ← compare r
    IO.println row.compress
    return if same then 0 else 1
  catch e => IO.eprintln s!"ComparePasses: {e}"; return 2
