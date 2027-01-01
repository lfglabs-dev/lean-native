import LeanNative
import LeanNative.Driver.Telemetry
import LeanNative.Driver.Par
import LeanNative.Driver.RuntimeBitcode
import LeanNative.Driver.KernelRoute

namespace LeanNative.Driver

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.FastCheck
open LeanNative.Lint.Runner
open LeanNative.Driver.BuildExe
open LeanNative.Driver.Optimize

def findFlagVal (args : List String) (flag defaultVal : String) : String :=
  let eqPfx := flag ++ "="
  match args with
  | [] => defaultVal
  | tok :: rest =>
    if tok.startsWith eqPfx then (tok.drop eqPfx.length).toString
    else if tok == flag then rest.headD defaultVal
    else findFlagVal rest flag defaultVal


def positionalInput? (args : List String) : Option String :=
  let rec go : List String → Option String
    | [] => none
    | "-o" :: _ :: rest | "--backend" :: _ :: rest | "--backend-receipt" :: _ :: rest
    | "--arch" :: _ :: rest | "--lto" :: _ :: rest | "--opt" :: _ :: rest | "--program" :: _ :: rest
    | "--module" :: _ :: rest | "--out-dir" :: _ :: rest | "--runs" :: _ :: rest
    | "--from-olean" :: _ :: rest | "--receipt-out" :: _ :: rest | "--cpu" :: _ :: rest
    | "--opt-facts" :: _ :: rest | "--clang-remarks" :: _ :: rest =>
      go rest
    | "--enable-dataflow" :: rest | "--simd" :: rest | "--runtime-bitcode" :: rest => go rest
    | tok :: rest =>
      if tok.startsWith "-" then go rest else some tok
  go args

def parseFromOleanArg? (args : List String) : Option Lean.Name :=
  let raw := findFlagVal args "--from-olean" ""
  if raw.trimAscii.isEmpty then none
  else
    let m := parseDottedModuleName raw
    if m == .anonymous then none else some m

/-- The digest of the source, else of the `.olean`, else of the names. A lookup of the source that fails for another reason
    than a missing file is an error: the receipt would name something else than what was compiled. -/
def computeTargetDigest (srcPath : String) (fromOlean? : Option Lean.Name) : IO String := do
  if !srcPath.isEmpty && (← KernelRoute.present srcPath) then
    return ArtifactCache.blake3Hex (← IO.FS.readBinFile (System.FilePath.mk srcPath))
  if let some modName := fromOlean? then
    if let some oleanPath ← findFreshOlean? modName none then
      return ArtifactCache.blake3Hex (← IO.FS.readBinFile oleanPath)
  return ArtifactCache.blake3Str (srcPath ++ "|" ++ toString (fromOlean?.getD .anonymous))

def sampleScalarDecl : LNIR0.Decl := {
  name := "lnir0_abs_diff_u64"
  params := [{ id := 0, name := "a", ty := .scalar .i64 }, { id := 1, name := "b", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letOp 2 (.scalar .i1) (.ult .i64) [0, 1]
      (.letOp 3 (.scalar .i64) (.sub .i64) [1, 0]
        (.letOp 4 (.scalar .i64) (.sub .i64) [0, 1]
          (.letOp 5 (.scalar .i64) (.select .i64) [2, 3, 4]
            (.ret 5))))
}

/-- Build each Wave 1 row program with `--backend=hybrid` in `workDir`, run it, and check its output,
    fallbacks and emitted runtime calls against `Wave1Rows`. -/
def runWave1Rows (workDir : System.FilePath) : IO Bool := do
  let mut ok := true
  for row in Wave1Rows.all do
    let src := (workDir / s!"{row.name}.lean").toString
    let bin := (workDir / s!"{row.name}.bin").toString
    IO.FS.writeFile src row.source
    let (mod, recp, stockC) ← classifyAndEmitSource src .hybrid TargetArch.hostDefault (pure "off")
    let (_, llPath, _) ← buildExecutableFromClassified mod recp stockC bin TargetArch.hostDefault "-O2" "off"
    let ll ← IO.FS.readFile llPath
    let out ← IO.Process.output { cmd := bin, args := #[] }
    let badFallbacks := recp.fallbackDecls.filter fun n =>
      n != "_lean_main" && !row.allowedFallbacks.contains n
    let missingCalls := row.requiredCalls.filter fun c => (ll.splitOn s!"@{c}(").length < 2
    if out.exitCode != 0 || out.stdout != row.expected || !badFallbacks.isEmpty || !missingCalls.isEmpty then
      IO.eprintln s!"[self-test] FAIL {row.name} ({row.description}): stdout={out.stdout.quote} fallbacks={badFallbacks} missing calls={missingCalls}"
      ok := false
  return ok

/-- Exit code and output of a program that ends within 20 seconds; `none` if it does not, as when the backend leaves a
literal loop of `2^63` rounds. The output must fit in a pipe. -/
private def runBounded (cmd : String) (args : Array String) : IO (Option (UInt32 × String)) := do
  let child ← IO.Process.spawn { cmd, args, stdout := .piped }
  for _ in [:200] do
    if let some code ← child.tryWait then
      return some (code, ← child.stdout.readToEnd)
    IO.sleep 100
  child.kill
  discard child.wait
  return none

/-- Sum predecessors modulo 2^64. The large input takes two boxed steps before
re-entering the scalar loop, which LLVM can reduce to a closed form. `last` does the same and allocates after
its last round, which must not keep it from re-entering. The literal in `eight` makes `count` a loop in two
functions, so the large input also runs a cut loop. -/
private def runNatCountdown (workDir : System.FilePath) : IO Bool := do
  let src := (workDir / "Countdown.lean").toString
  let bin := (workDir / "countdown").toString
  IO.FS.writeFile src
    ("@[noinline] def count : Nat → UInt64 → UInt64\n" ++
     "  | 0, acc => acc\n" ++
     "  | n + 1, acc => count n (acc + n.toUInt64)\n" ++
     "@[noinline] def last : Nat → UInt64 → Option UInt64\n" ++
     "  | 0, acc => some acc\n" ++
     "  | n + 1, acc => last n (acc + n.toUInt64)\n" ++
     "@[noinline] def eight (acc : UInt64) : UInt64 := count 8 acc\n" ++
     "def main (args : List String) : IO Unit := do\n" ++
     "  IO.println (eight args.length.toUInt64)\n" ++
     "  for arg in args do\n" ++
     "    IO.println (count arg.toNat! 9)\n" ++
     "    IO.println (last arg.toNat! 9)\n")
  let (mod, recp, stockC) ← classifyAndEmitSource src .hybrid TargetArch.hostDefault (pure "off")
  let guarded (f : String) := recp.compiledDecls.contains f && mod.decls.any fun d =>
    d.name == f && d.body.callees.contains "lean_native_rt_is_scalar"
  unless guarded "l_count" && guarded "l_last" do
    IO.eprintln "[self-test] FAIL: Nat countdown was not specialized natively"
    return false
  unless mod.decls.any (·.name == "l_count._slow") do
    IO.eprintln "[self-test] FAIL: the Nat countdown loop was not cut in two functions"
    return false
  let _ ← buildExecutableFromClassified mod recp stockC bin TargetArch.hostDefault "-O2" "off"
  let inputs : Array Nat := #[17, 2^63 + 1]
  -- `eight 2` is 2 + 0 + 1 + ... + 7.
  let expected := "30\n" ++ String.join (inputs.toList.map fun n =>
    let sum := (9 + n * (n - 1) / 2).toUInt64
    s!"{sum}\n(some {sum})\n")
  let some (code, out) ← runBounded bin (inputs.map toString)
    | IO.eprintln "[self-test] FAIL: Nat countdown timed out"; return false
  unless code == 0 && out == expected do
    IO.eprintln s!"[self-test] FAIL: Nat countdown exit={code} stdout={out.quote} expected={expected.quote}"
    return false
  IO.println s!"[self-test] Nat countdown PASSED: {inputs} -> {out.quote}"
  return true

/-- Loops that start above `2^63` and get small by counting down, or at once by what a conversion, `Int.natAbs`, another
parameter, a size or a loaded element says. In `replaced` the counter is small and another value is big in the first round only;
then it is a loaded byte. `bytes` and `replaced` load an element in each round, `final` in the last one. All but `bytes` and `final`
also allocate, or call a loop (`load` and `replaced`), on a path back that is not taken. `2^61` or more rounds are left, so a loop ends in time only if it
goes back to the entry tests and LLVM reduces the fast loop to a closed form. LLVM does that for all of them with the default
options of `build-exe` where these optimize `stock.o` too (`canFatLto`), and only for the first three cases without LTO. -/
private def runWayBack (workDir : System.FilePath) : IO Bool := do
  let src := (workDir / "WayBack.lean").toString
  let bin := (workDir / "wayback").toString
  let loop (name ps next : String) :=
    s!"@[noinline] def {name} (save : Bool) {ps} : Nat → UInt64 → List UInt64 → List UInt64\n" ++
    "  | 0, acc, log => acc :: log\n" ++
    s!"  | n + 1, acc, log => {name} save {next} (acc + n.toUInt64) (if save then acc :: log else log)\n"
  let once (name p x next : String) :=
    loop name s!"({x} : {p}) (start : Bool)" s!"{x} false (if start then {next} else n)" ++
    "termination_by n => (start.toNat, n)\ndecreasing_by cases start <;> simp [Prod.lex_def]\n"
  IO.FS.writeFile src <|
    loop "count" "" "n" ++
    loop "wrap" "" "n.toUInt64.toNat" ++
    "termination_by n => n\ndecreasing_by\n  have : n.toUInt64.toNat = n % 2 ^ 64 := by simp [Nat.toUInt64]\n  omega\n" ++
    once "absolute" "Int" "z" "z.natAbs" ++
    once "other" "Nat" "m" "m" ++
    once "size" "Array Nat" "xs" "(xs.size.toUInt64 <<< 60).toNat" ++
    once "element" "Array Nat" "xs" "xs[0]!" ++
    "@[noinline] def bytes (xs : ByteArray) : Nat → UInt64 → UInt64\n  | 0, acc => acc\n" ++
    "  | n + 1, acc => bytes xs n (acc + (xs.get! 1).toUInt64)\n" ++
    "@[noinline] def mix : Nat → UInt64 → UInt64\n  | 0, acc => acc\n" ++
    "  | k + 1, acc => mix k ((acc ^^^ k.toUInt64) * 1099511628211 + acc / 7)\n" ++
    "@[noinline] def load (save : Bool) (xs : ByteArray) : Nat → UInt64 → UInt64\n  | 0, acc => acc\n" ++
    "  | n + 1, acc => load save xs n (if save then mix (xs.get! n).toNat acc else acc + n.toUInt64)\n" ++
    "@[noinline] def replaced (save : Bool) (xs : ByteArray) : Nat → Nat → UInt64 → UInt64\n  | 0, _, acc => acc\n" ++
    "  | n + 1, prev, acc =>\n" ++
    "    replaced save xs n (xs.get! 1).toNat (if save then mix prev acc else acc + n.toUInt64 + prev.toUInt64)\n" ++
    "@[noinline] def mixByte (w : UInt64) (b : UInt8) : UInt64 := w ^^^ b.toUInt64\n" ++
    "@[noinline] def final (a : ByteArray) (ha : 0 < a.size) (m : Nat) (start : Bool) (n : Nat) (w : UInt64) : UInt64 :=\n" ++
    "  if n = 0 then w else if start then final a ha m false m w\n" ++
    "  else if n = 1 then final a ha m false (n - 1) (mixByte w a[0]) else final a ha m false (n - 1) w\n" ++
    "termination_by (start.toNat, n)\ndecreasing_by all_goals (simp_all [Prod.lex_def]) <;> omega\n" ++
    "def main : List String → IO Unit\n" ++
    "  | [f, a, b] => do\n" ++
    "    let n := a.toNat!\n" ++
    "    let m := b.toNat!\n" ++
    "    IO.println <| match f with\n" ++
    "      | \"count\" => s!\"{count false n 0 []}\"\n" ++
    "      | \"wrap\" => s!\"{wrap false n 0 []}\"\n" ++
    "      | \"absolute\" => s!\"{absolute false (-m) true n 0 []}\"\n" ++
    "      | \"other\" => s!\"{other false m true n 0 []}\"\n" ++
    "      | \"element\" => s!\"{element false #[m] true n 0 []}\"\n" ++
    "      | \"bytes\" => s!\"[{bytes ⟨#[3, 5]⟩ n 0}]\"\n" ++
    "      | \"load\" => s!\"[{load false ⟨#[3, 5]⟩ n 0}]\"\n" ++
    "      | \"replaced\" => s!\"[{replaced false ⟨#[3, 5]⟩ m n 0}]\"\n" ++
    "      | \"final\" => s!\"[{final ⟨#[5]⟩ (by decide) m true n 9}]\"\n" ++
    "      | _ => s!\"{size false #[1, 2] true n 0 []}\"\n" ++
    "  | _ => pure ()\n"
  let (mod, recp, stockC) ← classifyAndEmitSource src .hybrid TargetArch.hostDefault (pure "off")
  let ltoMode ← defaultLtoMode .hybrid TargetArch.hostDefault false
  let _ ← buildExecutableFromClassified mod recp stockC bin TargetArch.hostDefault "-O3" ltoMode
  let sum (n : Nat) := n * (n - 1) / 2
  let m := 2 ^ 61
  let cases := [("count", 2 ^ 63 + 1, sum (2 ^ 63 + 1)), ("bytes", 2 ^ 63 + 1, 5 * (2 ^ 63 + 1)), ("load", 2 ^ 63 + 1, sum (2 ^ 63 + 1)),
    ("wrap", 2 ^ 64 + m, sum m), ("absolute", 2 ^ 65, 2 ^ 65 - 1 + sum m), ("other", 2 ^ 65, 2 ^ 65 - 1 + sum m),
    ("size", 2 ^ 65, 2 ^ 65 - 1 + sum m), ("element", 2 ^ 65, 2 ^ 65 - 1 + sum m),
    ("replaced", 2 ^ 65, sum m + 2 ^ 65 + 5 * (m - 1)), ("final", 2 ^ 65, 9 ^^^ 5)]
  let cases := if ltoMode == "thin" then cases else cases.take 3
  let mut ok := true
  for (f, n, result) in cases do
    match ← runBounded bin #[f, toString n, toString m] with
    | none =>
      IO.eprintln s!"[self-test] FAIL: way back to the fast loop: {f} {n} timed out"
      ok := false
    | some (code, out) =>
      unless code == 0 && out == s!"[{result.toUInt64}]\n" do
        IO.eprintln s!"[self-test] FAIL: way back to the fast loop: {f} {n} exit={code} stdout={out.quote} expected=[{result.toUInt64}]"
        ok := false
  if ok then IO.println s!"[self-test] way back to the fast loop PASSED (--lto={ltoMode}): {cases.map (·.1)}"
  return ok

def runSelfTest : IO UInt32 := do
  -- 1. LNIR0 -> LLVMAst lowering & roundtrip check
  let some llMod := lowerDeclChecked sampleScalarDecl .x86_64
    | IO.eprintln "[self-test] FAIL: sampleScalarDecl lowerDeclChecked returned none"; return 1
  let llStr := LeanNative.Backend.LLVMAst.PP.ppModule llMod
  if LeanNative.Backend.LLVMAst.parseModule llStr != some llMod then
    IO.eprintln "[self-test] FAIL: LLVMAst ppModule/parseModule roundtrip mismatch"
    return 1
  -- 2. FastCheck positive & negative refutation check
  let pos := checkBinary64 (fun a b => a + b) (fun a b => b + a) 128
  let neg := checkBinary64 (fun a b => a / (if b == 0 then 1 else b)) (fun a _ => a) 128
  if !pos.passed || neg.passed then
    IO.eprintln "[self-test] FAIL: FastCheck positive/negative self-check failed"
    return 1
  -- 3. End-to-end BackendMode CLI executable test (`lnir` fail-closed on IO, `lake-llvm`, `hybrid`)
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let nonce ← IO.monoNanosNow
  let workDir := System.FilePath.mk s!"{tmpBase}/lean-native-v2-selftest-{nonce}"
  IO.FS.createDirAll workDir
  let ok ← try
    let srcFile := (workDir / "HelloV2.lean").toString
    IO.FS.writeFile srcFile
      ("def leafPure (x : UInt64) : UInt64 := x * 8 + 0\n" ++
       "@[noinline] def callerPure (x : UInt64) : UInt64 := leafPure x + 2\n" ++
       "def leafNat (a b : Nat) : Nat := Nat.add a b\n" ++
       "@[noinline] def callerNat (a b : Nat) : Nat := Nat.add (leafNat a b) 1\n" ++
       "def main : IO Unit := IO.println s!\"{callerPure 5} {callerNat 20 21}\"\n")
    let lnirFailed ← try
      let _ ← classifyAndEmitSource srcFile .lnir .x86_64
      pure false
    catch _ => pure true
    if !lnirFailed then
      IO.eprintln "[self-test] FAIL: --backend=lnir must fail closed when fallback decls exist"
      pure false
    else
      let hybBin := (workDir / "hello_hyb").toString
      let (hybMod, hybRec, stockC) ← classifyAndEmitSource srcFile .hybrid TargetArch.hostDefault (pure "off")
      let _ ← buildExecutableFromClassified hybMod hybRec stockC hybBin TargetArch.hostDefault "-O2" "off"
      let runOut ← IO.Process.output { cmd := hybBin, args := #[] }
      -- Adversarial sentinel link test: override `l_callerPure` in `lnir.o` to return `777` and verify
      -- `_lean_main` in `stock.o` genuinely dispatches into `lnir.o` rather than inlined stock C!
      let sentinelMod : LNIR0.Module := {
        hybMod with decls := hybMod.decls.map fun d =>
          if d.name == "l_callerPure" then
            { d with body := .letLit 99 (.scalar .i64) (.word .i64 777#64) (.ret 99) }
          else d
      }
      let sentinelBin := (workDir / "hello_sentinel").toString
      let _ ← buildExecutableFromClassified sentinelMod hybRec stockC sentinelBin TargetArch.hostDefault "-O2" "off"
      let sentinelOut ← IO.Process.output { cmd := sentinelBin, args := #[] }
      let passed := runOut.exitCode == 0 && runOut.stdout == "42 42\n" &&
        sentinelOut.exitCode == 0 && sentinelOut.stdout == "777 42\n" &&
        hybRec.provedDecls.contains "l_callerPure" &&
        hybRec.provedDecls.contains "l_callerNat" &&
        hybRec.compiledDecls.contains "l_callerPure" &&
        hybRec.compiledDecls.contains "l_callerNat" &&
        !hybRec.fullyProvedClosure
      if !passed then
        IO.eprintln s!"[self-test] FAIL: hyb={runOut.stdout.quote} sentinel={sentinelOut.stdout.quote} rec={hybRec.toJson}"
      -- Fail-closed ingest validation on the duplicate-binder mutant of `l_callerNat`.
      let (_, mutRec, _) ← classifyAndEmitSource srcFile .hybrid TargetArch.hostDefault (pure "off")
        (mutate := dupBinderMutant "l_callerNat")
      let strictRejected ← try
        let _ ← classifyAndEmitSource srcFile .hybrid TargetArch.hostDefault (pure "off")
          (strict := true) (mutate := dupBinderMutant "l_callerNat")
        pure false
      catch e => pure ((toString e).startsWith "[lean-native] fail-closed: ingest validation rejected")
      let mutantOk := strictRejected && mutRec.fallbackDecls.contains "l_callerNat" &&
        !mutRec.provedDecls.contains "l_callerNat" && !mutRec.compiledDecls.contains "l_callerNat"
      if !mutantOk then
        IO.eprintln s!"[self-test] FAIL: duplicate-binder mutant strictRejected={strictRejected} rec={mutRec.toJson}"
      let rowsOk ← runWave1Rows workDir
      let countdownOk ← runNatCountdown workDir
      let wayBackOk ← runWayBack workDir
      pure (passed && mutantOk && rowsOk && countdownOk && wayBackOk)
  finally
    try IO.FS.removeDirAll workDir catch _ => pure ()
  if !ok then return 1
  IO.println "[lean-native v2] self-test PASSED (LNIR0 -> LLVMAst roundtrip, FastCheck, BackendMode hybrid ELF link, ingest validation mutant, Wave 1 rows R1-R4)"
  return 0

/-- Choose the input once and run census / plan / optimize on the exact module `IngestValidate`
    admitted, in one environment. The input is a fresh `--from-olean <M>` import when `fromOlean?`
    names one, otherwise `srcPath` elaborated as `modName` (never the `build-exe`-only automatic
    prebuilt lookup). Inside that environment `prep pkgPfx` runs first (e.g. `emitC`), then
    `IngestValidate.ingestValidatedModule ingestName pkgPfx mutate`; any rejection is returned as
    `.error rejected` and is final, otherwise `act label pkgPfx prepResult validatedModule fallbacks`
    runs on the validated module. The input choice is `BuildExe.withIngestInput`: the source route is
    taken after a fresh `.olean` only when its import failed before validation started, so no input is
    ever validated twice and an exception after validation starts always propagates. -/
def withValidatedIngest {α β : Type} (srcPath : String) (fromOlean? : Option Lean.Name)
    (modName : Lean.Name) (ingestName? : Option String) (mutate : LNIR0.Module → LNIR0.Module)
    (prep : String → Lean.CoreM β)
    (act : String → String → β → LNIR0.Module → List (String × String) → Lean.CoreM α) (refuse := true) :
    IO (Except (List String) α) := do
  let run (validationStarted : IO.Ref Bool) (label pkgPfx : String) (loops : List Lean.Name) : Lean.CoreM (Except (List String) α) := do
    let pre ← prep pkgPfx
    validationStarted.set true
    let (m, fbs, rejected) ← IngestValidate.ingestValidatedModule (ingestName?.getD label) pkgPfx mutate refuse loops
    unless rejected.isEmpty do return .error rejected
    return .ok (← act label pkgPfx pre m fbs)
  withIngestInput srcPath (some (fromOlean?.getD .anonymous))
    (fun validationStarted label targetMod =>
      withImportedOlean targetMod fun pkgPfx _ _ => run validationStarted label pkgPfx [])
    fun effSrc => do withElaboratedFile effSrc modName (do run (← IO.mkRef false) effSrc "" (← acceptedCopies))

/-- Report an ingest rejection of command `cmd` on stderr and map the result to the CLI exit path. -/
def reportRejected {α : Type} (cmd : String) : Except (List String) α → IO (Option α)
  | .ok a => pure (some a)
  | .error rejected => do
    IO.eprintln s!"[lean-native] {cmd}: fail-closed: ingest validation rejected {rejected}"
    pure none

/-- `Census.censusCore` on the validated module `rawMod` (with its ingest fallbacks `initFbs`)
    instead of a fresh `ingestLocalImpureModule`. -/
def censusOfValidated (moduleName : String) (roundtrip : Bool) (rawMod : LNIR0.Module)
    (initFbs : List (String × String)) : Census.Result :=
  let optMod := LeanNative.Transform.optimizeAll rawMod
  let moduleOk (m : LNIR0.Module) : Bool :=
    if roundtrip then (lowerModuleChecked m .x86_64).isSome
    else (assembleModule m .x86_64).isSome
  let (native, fbs) :=
    closeNativeCone .x86_64 optMod.externSigs moduleOk (optMod.decls.length + 1) optMod.decls initFbs
  let nativeNames := native.map (·.name)
  let resolves (c : String) : Bool :=
    (c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) ||
    nativeNames.contains c || optMod.externSigs.any (·.1 == c)
  let fallbacks := fbs.map fun (n, r) =>
    let unresolved := match optMod.findDecl? n with
      | some d => (d.body.callees.filter (!resolves ·)).eraseDups
      | none => []
    { name := n, reason := r, unresolved : Census.Fallback }
  let missing := (optMod.decls.flatMap (·.body.callees)).filter fun c =>
    c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isNone
  { module := moduleName, roundtrip, proved := nativeNames, fallbacks, missingShims := missing.eraseDups }

/-- `census`: validate and census `srcPath` / `--from-olean <M>` (as `modName`) in one pass. -/
def censusValidated (srcPath : String) (fromOlean? : Option Lean.Name) (modName : Lean.Name)
    (roundtrip : Bool) (mutate : LNIR0.Module → LNIR0.Module := id) :
    IO (Except (List String) Lean.Json) :=
  withValidatedIngest srcPath fromOlean? modName (some modName.toString) mutate (fun _ => pure ())
    fun _ _ _ m fbs => pure (censusOfValidated modName.toString roundtrip m fbs).toJson

/-- `backend-plan`: validate and plan `srcPath` / `--from-olean <M>` (as `modName`) in one pass,
    classified exactly as `Census.planSourceFile` does. -/
def planValidated (srcPath : String) (fromOlean? : Option Lean.Name) (modName : Lean.Name)
    (mode : BackendMode) (ltoMode : String := "off") (mutate : LNIR0.Module → LNIR0.Module := id) :
    IO (Except (List String) BackendReceipt) :=
  withValidatedIngest srcPath fromOlean? modName (some modName.toString) mutate
    (fun pkgPfx => do
      let _ ← Lean.Compiler.LCNF.emitC modName
      Census.unsafePolicySyms pkgPfx)
    (refuse := mode != .lakeLlvm) (act := fun label _ unsafeSyms m fbs => do
      let (_, recp) ← classifyFromIngested label m fbs mode TargetArch.hostDefault ltoMode
      return { (recp.withPolicy unsafeSyms) with moduleName := modName.toString })

/-- `backend-plan --program <R>`: the built-in Wave 1 row program, written once to a private
    directory and validated + planned in one pass as module `Wave1.<R>`. -/
def planRowValidated (rowName : String) (mode : BackendMode) (ltoMode : String := "off")
    (mutate : LNIR0.Module → LNIR0.Module := id) : IO (Except (List String) BackendReceipt) := do
  let some row := Wave1Rows.all.find? (·.name == rowName)
    | throw <| IO.userError
        s!"[lean-native] unknown --program '{rowName}' (expected one of {Wave1Rows.all.map (·.name)})"
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let dir := System.FilePath.mk s!"{tmpBase}/lean-native-plan-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  let src := (dir / s!"{row.name}.lean").toString
  try
    IO.FS.writeFile src row.source
    planValidated src none (Census.parseModuleName s!"Wave1.{row.name}") mode ltoMode mutate
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-- Run `bench` in a fresh private directory under `$TMPDIR` that is created here and removed
    afterwards, so the benchmark's `.bench_bins` never shares a directory with user files. -/
def withPrivateBenchDir
    (bench : System.FilePath → Module → List (String × String) → String → Nat → IO BenchOutcome)
    (m : Module) (fbs : List (String × String)) (cOut : String) (n : Nat) : IO BenchOutcome := do
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let benchDir := System.FilePath.mk s!"{tmpBase}/lean-native-optimize-bench-{← IO.monoNanosNow}"
  IO.FS.createDirAll tmpBase
  -- `createDir` fails if the path exists, so `benchDir` is ours alone before anything is removed.
  IO.FS.createDir benchDir
  try bench benchDir m fbs cOut n
  finally try IO.FS.removeDirAll benchDir catch _ => pure ()

/-- `optimize`: `Optimize.runOptimizeWith` (stale artifact cleanup first, then `runs ≥ 11`) whose
    ingestion elaborates `srcPath` once and hands the validated module to `bench`. A rejection throws
    after cleanup, so no receipt or certificate from a previous run survives.

    Cleanup is scoped to `optimizeArtifactPaths outDir stem` for the current source stem only: the
    stem's `<stem>Optimized.lean` and `certs/Certs/<stem>Cert.lean`, plus the four fixed
    `certs/receipts.json`, `certs/Certs.lean`, `certs/lakefile.lean` and `certs/lean-toolchain` paths.
    Any other file in `outDir` (other stems' artifacts included) is never removed. `bench` gets a
    fresh private directory instead of `outDir`, so `realOptimizeBench` creates and removes its
    `.bench_bins` there and never touches an existing `outDir/.bench_bins` (`withPrivateBenchDir`). -/
def optimizeValidated (srcPath : String) (outDir : System.FilePath) (runs : Nat)
    (mutate : LNIR0.Module → LNIR0.Module := id)
    (bench : System.FilePath → Module → List (String × String) → String → Nat → IO BenchOutcome :=
      realOptimizeBench srcPath) :
    IO OptimizeRunReceipt :=
  runOptimizeWith srcPath outDir runs
    (do
      match ← withValidatedIngest srcPath none `Main (some srcPath) mutate
          (fun _ => Lean.Compiler.LCNF.emitC `Main) (fun _ _ cOut m fbs => pure (m, fbs, cOut)) with
      | .ok r => pure r
      | .error rejected =>
        throw <| IO.userError s!"[lean-native] optimize: fail-closed: ingest validation rejected {rejected}")
    (withPrivateBenchDir bench)

/-- The value of `--lto` in a `build-exe` command line, also an empty one, which the build refuses. -/
def givenLto? (rest : List String) : Option String :=
  let value := findFlagVal rest "--lto" "off"
  if value == findFlagVal rest "--lto" "" then some value else none

/-- The `--lto` of a `build-exe` command line, or its default, which is looked for only if it is needed. -/
def buildLtoMode (rest : List String) (mode : BackendMode) : IO String := do
  if let some given := givenLto? rest then return given
  defaultLtoMode mode TargetArch.hostDefault (parseFromOleanArg? rest).isSome

/-- Whether a `build-exe` command line surely needs `canFatLto`. Not with `--dataflow-workers`: only a refused parallel
    build uses LTO, and then `canFatLto` does the test when it is asked. -/
def needsFatLto (rest : List String) (mode : BackendMode) : Bool :=
  !rest.any (·.startsWith Par.flagName) && match givenLto? rest with
    | some given => given == "thin"
    | none => mode == .hybrid && (parseFromOleanArg? rest).isNone

/-- Links a classified module and reports it: the stage-4 receipt, the backend receipt and telemetry. Only a build with a
    kernel has its LLVM text already, `text?`, and a `stage`: it links there and takes the digest of the executable, and
    then `begin` says that the kernel stays. Before that no output is touched. -/
def finishBuild (rest : List String) (start : Nat) (nativeMod : LNIR0.Module) (recp : BackendReceipt) (stockC : String)
    (text? : Option String) (kernel : Option KernelRoute.Outcome)
    (parRefused : Option String := none) (stage : Option (System.FilePath × IO Unit) := none)
    (facts remarks : Option OptFacts.Sink := none) : IO Unit := do
  let fromOlean? := parseFromOleanArg? rest
  let srcPath := (positionalInput? rest).getD ""
  let mode ← IO.ofExcept (parseBackendModeArgs rest .lnir)
  let outBin := findFlagVal rest "-o" "a.out"
  let optFlag := findFlagVal rest "--opt" "-O3"
  let ltoMode ← buildLtoMode rest mode
  let recPath := findFlagVal rest "--backend-receipt" ""
  let arch := TargetArch.hostDefault
  let exe := match stage with | some (dir, _) => (dir / "exe").toString | none => outBin
  let cpu? ← (← IO.ofExcept (CpuLevel.ofArgs rest mode arch)).mapM fun level => do
    let clang ← resolveClangBin (← resolveLeanSysroot)
    CpuLevel.resolve (fun args input => runCheckedCmd clang args input) level arch
  let runtime ← IO.mkRef none
  let linkWith ← if rest.contains RuntimeBitcode.flagName then some <$> RuntimeBitcode.forBuild runtime recp.staticRuntime arch ltoMode
    else pure none
  let _ ← buildExecutableFromClassified nativeMod recp stockC exe arch optFlag ltoMode text? (cpu? := cpu?)
    (remarksOut := remarks) (linkWith := linkWith.getD fun _ link args => do let _ ← link args; return args)
    -- the remarks cannot refuse the kernel any more: an error there is an error of the build
    (linked := match stage with | some (_, begin) => begin | none => pure ())
  let targetDigest ← computeTargetDigest srcPath fromOlean?
  let policy := ArtifactCache.computePolicyBlake3 mode arch (← policyLtoMode mode ltoMode arch) optFlag
    (rest.contains "--enable-dataflow") (cpu?.elim "" (·.key))
  let policy := if rest.contains "--simd" then ArtifactCache.blake3Str (policy ++ "|simd") else policy
  let runtime ← runtime.get
  let policy := runtime.elim policy (·.policy policy)
  let installed : List (String × Lean.Json) ← match kernel with
    | some (.ok fields) => pure (fields ++ [("executable_sha256", .str (← Par.sha256Of exe))])
    | _ => pure []
  if let some (_, begin) := stage then
    begin
    IO.FS.rename (exe ++ ".lnir.ll") (outBin ++ ".lnir.ll")
    IO.FS.rename exe outBin
  let _ ← ArtifactCache.emitStage4Receipt targetDigest (KernelRoute.policyDigest policy kernel) recp
    {} (findFlagVal rest "--receipt-out" "") (kernel := installed) (cpu? := cpu?.map (·.json)) (runtime? := runtime.map (·.json))
  let json ← Par.sequentialJson recp.toJson outBin parRefused
  let json := cpu?.elim json fun c => s!"{json.dropEnd 1},\"cpu\":{c.json.compress}}"
  let json := runtime.elim json fun r => s!"{json.dropEnd 1},\"runtime_bitcode\":{r.json.compress}}"
  let json := match kernel with
    | some (.ok _) => KernelRoute.receiptField json installed
    | some (.error why) => KernelRoute.receiptField json (KernelRoute.ordinary why)
    | none => json
  if !recPath.isEmpty then
    ArtifactCache.writeFileAtomic recPath (json ++ "\n")
  OptFacts.publish facts
  OptFacts.publish remarks
  IO.println json
  Telemetry.emit recp ((← IO.monoMsNow) - start)

/-- `kernel-install <dir> <stage> <arguments of build-exe>`: started by `build-exe`, and before anything enables
    initializers. -/
def runKernelInstall (dir stage : System.FilePath) (rest : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  -- a replaced function keeps `off` unless told: ThinLTO copies it into its callers, where it cannot be inspected
  let rest := if (findFlagVal rest "--lto" "").isEmpty then rest ++ ["--lto=off"] else rest
  try
    let ltoMode := findFlagVal rest "--lto" "off"
    let (facts, remarks) ← ClangRemarks.sinks rest (early := false)
    match ← (KernelRoute.install dir ((positionalInput? rest).getD "") TargetArch.hostDefault ltoMode facts).run with
    | .ok i =>
      finishBuild rest start i.module i.receipt i.stockC (some i.text) (some (.ok i.fields))
        (stage := (stage, IO.FS.writeFile (dir / KernelRoute.doneFile) "")) (facts := facts) (remarks := remarks)
      return 0
    | .error why => IO.FS.writeFile (dir / KernelRoute.refusalFile) why
  catch e =>
    -- a refusal only if there is surely no mark; the caller looks for the mark itself
    match ← (KernelRoute.present (dir / KernelRoute.doneFile)).toBaseIO with
    | .ok false => IO.FS.writeFile (dir / KernelRoute.refusalFile) s!"internal: {e}"
    | _ => IO.eprintln s!"{e}"
  return 1

def printUsage : IO Unit := do
  IO.println s!"lean-native v{LeanNative.version} — Formally Verified Lean 4 Compiler (LNIR0 / OmniEval / LLVMAst)"
  IO.println "Usage: lean-native <command> [options]"
  IO.println "Commands:"
  IO.println "  build-exe [<file.lean>] [--from-olean <M>] -o <bin> [--backend=lnir|lake-llvm|hybrid] [--backend-receipt <json>] [--receipt-out <json>] [--lto=off|thin (default: thin for a hybrid build from a source file without a replaced kernel, where the toolchain can)] [--enable-dataflow] [--simd] [--dataflow-workers=W] [--no-kernel] [--no-rewrites] [--cpu=x86-64|x86-64-v2|x86-64-v3|x86-64-v4|native] [--opt-facts <json>] [--clang-remarks <json>] [--runtime-bitcode]"
  IO.println "    --dataflow-workers=W (1 to 16, 1 builds sequentially): one loop on W threads; needs --backend=hybrid --enable-dataflow. --lto=thin is accepted, but a build with threads compiles lnir.o as machine code and does no ThinLTO link."
  IO.println "    --cpu (default: x86-64; on ARM64 only native, or no --cpu; needs --backend=hybrid; with --dataflow-workers only x86-64): machine code for this processor level and newer ones; native is the processor of this machine. Float results stay the same. The program does not choose at run time: on an older processor glibc 2.37 or newer refuses to start it (CPU ISA level is lower than required). glibc 2.33 to 2.36 does too, but may overlook missing BMI1 and BMI2. There, with older versions, on ARM64, on macOS, and for what native has beyond the greatest x86-64 level it includes, the program can end with an illegal instruction instead."
  IO.println "    --runtime-bitcode (experimental; only Lean 4.37.1 on ARM64 Linux): links Lean's allocator and object runtime, compiled from their sources, as bitcode, so that the linker can inline them. Needs the texts of scripts/runtime_bitcode.py in bitcode/<target>/ of a runtime folder. Where something does not fit, the program is linked as without the option, and a line on stderr and the receipt say why."
  IO.println "  optimize <file.lean> [--out-dir <dir>] [--runs <N>] [--json]"
  IO.println "  backend-plan [<file.lean>] [--from-olean <M>] [--backend=<mode>] [--lto=off|thin] [--module <M>] [--program <R>]"
  IO.println "  emit-llvm [<file.lean>] [--from-olean <M>] [-o <out.ll>] [--arch <target>] [--enable-dataflow] [--simd] [--opt-facts <json>]"
  IO.println "  ingest-check [<file.lean>] [--from-olean <M>] [--module <M>]   (exit 1 if IngestValidate.validateDecl rejects a declaration)"
  IO.println "  census [<file.lean>] [--from-olean <M>] --module <Mod.Name> [--roundtrip]"
  IO.println "  lint [--fix] [--json]"
  IO.println "  fast-check [--json]"
  IO.println "  self-test"

def runMain (args : List String) : IO UInt32 := do
  try
    if args.any CpuLevel.isFlag && args.head? != some "build-exe" then
      throw <| IO.userError s!"[lean-native] {CpuLevel.flagName} is an option of build-exe only"
    if args.contains "--simd" && args.head? != some "build-exe" && args.head? != some "emit-llvm" then
      throw <| IO.userError "[lean-native] --simd is an option of build-exe and emit-llvm only"
    if args.any (·.startsWith RuntimeBitcode.flagName) && (args.head? != some "build-exe" || !args.contains RuntimeBitcode.flagName) then
      throw <| IO.userError s!"[lean-native] {RuntimeBitcode.flagName} is an option of build-exe only and takes no value"
    match args with
    | "lint" :: rest =>
      LeanNative.Lint.Runner.runCLI rest
    | "self-test" :: _ =>
      runSelfTest
    | "fast-check" :: rest =>
      let pos := checkBinary64 (fun a b => a ^^^ b) (fun a b => (a ||| b) - (a &&& b)) 256
      if rest.contains "--json" then
        IO.println s!"\{\"passed\":{pos.passed},\"samples\":{pos.samplesTested}}"
      else
        IO.println s!"[fast-check] passed={pos.passed} samples={pos.samplesTested}"
      return if pos.passed then 0 else 1
    | "backend-plan" :: rest =>
      let mode ← IO.ofExcept (parseBackendModeArgs rest .lnir)
      let lto ← buildLtoMode rest mode
      let modStr := findFlagVal rest "--module" "Main"
      let fromOlean? := parseFromOleanArg? rest
      let mutate ← ingestMutantFromEnv
      let planned ← match positionalInput? rest, findFlagVal rest "--program" "", fromOlean? with
        | some srcPath, "", _ =>
          planValidated srcPath fromOlean? (fromOlean?.getD (Census.parseModuleName modStr)) mode lto mutate
        | none, "", some oleanMod => planValidated "" (some oleanMod) oleanMod mode lto mutate
        | none, "", none =>
          let summary : BackendDeclSummary := { name := sampleScalarDecl.name, proved := true, compiledNative := true }
          pure (.ok (← IO.ofExcept (planBackendDispatch mode "LNIR0.Sample" [summary] lto)))
        | none, rowName, _ => planRowValidated rowName mode lto mutate
        | some _, _, _ => throw <| IO.userError "[lean-native] --program excludes a positional source file"
      let some recp ← reportRejected "backend-plan" planned | return 1
      IO.println recp.toJson
      return 0
    | "ingest-check" :: rest =>
      let fromOlean? := parseFromOleanArg? rest
      let srcPath := (positionalInput? rest).getD ""
      if srcPath.isEmpty && fromOlean?.isNone then
        IO.eprintln "[lean-native] ingest-check requires a <file.lean> input or --from-olean <Mod>"
        return 1
      let modName := fromOlean?.getD (Census.parseModuleName (findFlagVal rest "--module" "Main"))
      let (validated, rejected) ← ingestValidateInput srcPath fromOlean? modName (← ingestMutantFromEnv)
      let arr (xs : List String) := "[" ++ ",".intercalate (xs.map (·.quote)) ++ "]"
      IO.println s!"\{\"validated\":{arr validated},\"rejected\":{arr rejected}}"
      return if rejected.isEmpty then 0 else 1
    | "census" :: rest =>
      let fromOlean? := parseFromOleanArg? rest
      let srcPath := (positionalInput? rest).getD ""
      if srcPath.isEmpty && fromOlean?.isNone then
        IO.eprintln "[lean-native] census requires a <file.lean> input or --from-olean <Mod>"
        return 1
      let modStr := findFlagVal rest "--module" "Main"
      let modName := fromOlean?.getD (Census.parseModuleName modStr)
      let roundtrip := rest.contains "--roundtrip"
      let some json ← reportRejected "census"
          (← censusValidated srcPath fromOlean? modName roundtrip (← ingestMutantFromEnv)) | return 1
      IO.println json.compress
      return 0
    | "emit-llvm" :: rest =>
      let archStr := findFlagVal rest "--arch" ""
      let arch := (TargetArch.parse? archStr).getD TargetArch.hostDefault
      let outPath := findFlagVal rest "-o" ""
      let fromOlean? := parseFromOleanArg? rest
      let enableDataflow := rest.contains "--enable-dataflow"
      let useSimd := rest.contains "--simd"
      let emitMod (mod : LNIR0.Module) : Option String :=
        if useSimd then
          (LeanNative.Backend.SimdFnLower.emitModuleLLVMSimdExtAttr? mod arch).orElse
            (fun _ => LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? mod arch)
        else
          LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? mod arch
      let facts ← OptFacts.Sink.ofArgs rest
      if let some facts := facts then OptFacts.refuseShared [("-o", outPath), (OptFacts.flag, facts.file)]
      let llText ← match positionalInput? rest, fromOlean? with
        | some srcPath, _ =>
          let (mod, _, _) ← classifyAndEmitSource srcPath .hybrid arch (pure "off") fromOlean? (strict := true)
            (mutate := ← ingestMutantFromEnv) (enableDataflow := enableDataflow) (facts := facts)
          let some txt := emitMod mod
            | throw <| IO.userError "[lean-native] emit-llvm failed: no declarations lowered"
          pure txt
        | none, some oleanMod =>
          let (mod, _, _) ← classifyAndEmitSource "" .hybrid arch (pure "off") (some oleanMod) (strict := true)
            (mutate := ← ingestMutantFromEnv) (enableDataflow := enableDataflow) (facts := facts)
          let some txt := emitMod mod
            | throw <| IO.userError "[lean-native] emit-llvm failed: no declarations lowered"
          pure txt
        | none, none =>
          if facts.isSome then
            throw <| IO.userError "[lean-native] --opt-facts needs a program: give a <file.lean> or --from-olean <Mod>"
          if useSimd then
            throw <| IO.userError "[lean-native] --simd needs a program: give a <file.lean> or --from-olean <Mod>"
          let some txt := emitDeclLLVM? sampleScalarDecl arch
            | throw <| IO.userError "[lean-native] sample emitDeclLLVM? failed"
          pure txt
      if outPath.isEmpty then IO.println llText else IO.FS.writeFile outPath llText
      OptFacts.publish facts
      return 0
    | "build-exe" :: rest =>
      let fromOlean? := parseFromOleanArg? rest
      let srcPath := (positionalInput? rest).getD ""
      if srcPath.isEmpty && fromOlean?.isNone then
        IO.eprintln "[lean-native] build-exe requires a <file.lean> input or --from-olean <Mod>"
        return 1
      let mode ← IO.ofExcept (parseBackendModeArgs rest .lnir)
      let useSimd := rest.contains "--simd"
      if useSimd && mode != .hybrid then
        throw <| IO.userError "[lean-native] --simd requires --backend=hybrid"
      if rest.contains RuntimeBitcode.flagName && rest.any (·.startsWith Par.flagName) then
        throw <| IO.userError s!"[lean-native] {RuntimeBitcode.flagName} and {Par.flagName} do not go together"
      if useSimd && rest.any (·.startsWith Par.flagName) then
        throw <| IO.userError s!"[lean-native] --simd and {Par.flagName} do not go together"
      let outBin := findFlagVal rest "-o" "a.out"
      let recPath := findFlagVal rest "--backend-receipt" ""
      let stage4Out := findFlagVal rest "--receipt-out" ""
      let (facts, remarks) ← ClangRemarks.sinks rest
      -- only with a report: this can run `readlink` and `test`. The two receipts may share a file, which ends as the
      -- backend receipt
      if facts.isSome || remarks.isSome then
        for receipt in [("--backend-receipt", recPath), ("--receipt-out", stage4Out)] do
          OptFacts.refuseShared [("-o", outBin), ("the LLVM text of -o", outBin ++ ".lnir.ll"), receipt,
            (OptFacts.flag, (facts.map (·.file)).getD ""), (ClangRemarks.flag, (remarks.map (·.file)).getD "")]
      if remarks.isSome && rest.any (·.startsWith Par.flagName) then
        throw <| IO.userError s!"[lean-native] {ClangRemarks.flag} and {Par.flagName} do not go together"
      if needsFatLto rest mode && !TargetArch.hostDefault.isDarwin then
        -- runs beside the elaboration of the source file
        unless ← onOneCore do
          let _ ← startFatLto
          if rest.contains RuntimeBitcode.flagName then RuntimeBitcode.start
      let optFlag := findFlagVal rest "--opt" "-O3"
      let ltoMode := buildLtoMode rest mode
      let arch := TargetArch.hostDefault
      let _ ← IO.ofExcept (CpuLevel.ofArgs rest mode arch)
      let enableDataflow := rest.contains "--enable-dataflow"
      let start ← IO.monoMsNow
      let (built, parRefused) ← Par.tryBuild rest srcPath mode arch ltoMode optFlag outBin recPath enableDataflow
        fromOlean?.isSome start (computeTargetDigest srcPath fromOlean?) stage4Out facts
      if built then return 0
      let mutate ← ingestMutantFromEnv
      -- on success the replacement has written everything, and this process is done
      let tryKernel := mode == .hybrid && fromOlean?.isNone && parRefused.isNone && !enableDataflow &&
        !useSimd && !rest.contains KernelRoute.offFlag && ((← IO.getEnv "LEAN_NATIVE_INGEST_MUTANT").getD "").isEmpty
      let why ← IO.mkRef (none : Option String)
      let rewrites ← IO.mkRef []
      let rewrite := mode == .hybrid && fromOlean?.isNone && !rest.contains "--no-rewrites"
      let (nativeMod, recp, stockC) ← match parRefused with
        | some (_, sequential) => sequential
        | none =>
          classifyAndEmitSource srcPath mode arch ltoMode fromOlean? (strict := true) (mutate := mutate)
            (enableDataflow := enableDataflow) (facts := facts) (rewrites := if rewrite then some rewrites else none) (inspect := fun module fallbacks stockC => do
              if tryKernel then
                let state ← get
                let staticRuntime ← IR.onlyInitAndStd (← Lean.getEnv).header.moduleNames
                match ← KernelRoute.attempt rest outBin { module, fallbacks, stockC, staticRuntime, rewrites := ← rewrites.get } with
                | .ok code => waitFatLto; RuntimeBitcode.wait; IO.Process.exit code.toUInt8
                | .error reason => set state; why.set (some reason))
      let simdText? :=
        if useSimd && !nativeMod.decls.isEmpty then
          LeanNative.Backend.SimdFnLower.emitModuleLLVMSimdExtAttr? nativeMod arch
        else none
      finishBuild rest start nativeMod recp stockC simdText? ((← why.get).map .error)
        (parRefused.map (·.1)) (facts := facts) (remarks := remarks)
      return 0
    | "optimize" :: rest =>
      let some srcPath := positionalInput? rest
        | IO.eprintln "[lean-native] optimize requires a <file.lean> input"; return 1
      let outDirStr := findFlagVal rest "--out-dir" ".lean-native-opt"
      let runsStr := findFlagVal rest "--runs" "11"
      let runs := max 1 (runsStr.toNat?.getD 11)
      let recp ← optimizeValidated srcPath (System.FilePath.mk outDirStr) runs (← ingestMutantFromEnv)
      IO.println (receiptToJson recp)
      return if recp.errorCount == 0 && recp.workUnitsMatched && recp.digestsMatched && recp.certifiedConeCount > 0 then 0 else 1
    | "--version" :: _ | "-v" :: _ =>
      IO.println s!"lean-native v{LeanNative.version}"
      return 0
    | "--help" :: _ | "-h" :: _ | [] =>
      printUsage
      return 0
    | cmd :: _ =>
      IO.eprintln s!"[lean-native] unknown command '{cmd}'"
      printUsage
      return 1
  catch e =>
    IO.eprintln s!"{e}"
    return 1

end LeanNative.Driver

def main (args : List String) : IO UInt32 :=
  match args with
  | "kernel-install" :: dir :: stage :: rest => LeanNative.Driver.runKernelInstall dir stage rest
  | _ => LeanNative.Driver.runMain args
