import LeanNative.Driver.BuildExe
import LeanNative.IR.LCNFIngest

/- Manual regression on trusted fixtures. Optional linked smoke test on x86-64 Linux. -/
open Lean LeanNative.Driver.BuildExe LeanNative.IR.LCNFIngest
open LeanNative.IR.LNIR0

private def checkCaller (m : LeanNative.IR.LNIR0.Module) (sym : String)
    (borrow : List Bool) (expected : LeanNative.IR.LNIR0.Code) : CoreM Unit := do
  let [d] := m.decls.filter (·.name == sym) | throwError "missing or duplicate caller: {sym}"
  unless d.params.map (·.borrow) == borrow && d.params.map (·.id) == List.range borrow.length &&
      d.params.all (·.ty == .obj) && d.retTy == .obj && d.body == expected do
    throwError "unexpected caller: {repr d}"
  IO.println s!"checked {sym}: {repr d.body}"

private def emitChecked (m : LeanNative.IR.LNIR0.Module) (path : String) : CoreM Unit := do
  let optimized := LeanNative.Transform.optimizeModuleCore m
  let some text := LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? optimized .x86_64
    | throwError "checked lowering refused caller module"
  IO.FS.writeFile path text

private def scan (output : Option String) : CoreM Unit := do
  let (m, failures) ← ingestLocalImpureModule
  unless failures.isEmpty && m.decls.length == 12 do
    throwError "unexpected ingestion: {m.decls.length} accepted, fallbacks {repr failures}"
  -- Multiplication borrows both inputs, including the repeated argument.
  checkCaller m "l_product" [true, true] <| .call 2 .obj "lean_native_rt_nat_mul" [0, 1] (.ret 2)
  checkCaller m "l_squared" [true] <| .call 1 .obj "lean_native_rt_nat_mul" [0, 0] (.ret 1)
  -- The zero literal is the placeholder for the erased type, not a call argument.
  checkCaller m "l_reserve" [true] <| .letLit 1 .obj (.imm 0) <|
    .call 2 .obj "lean_native_rt_mk_empty_array_with_capacity" [0] (.ret 2)
  let push : LeanNative.IR.LNIR0.Code := .letLit 2 .obj (.imm 0) <|
    .call 3 .obj "lean_native_rt_array_push" [0, 1] (.ret 3)
  let convert : LeanNative.IR.LNIR0.Code := .letLit 1 .obj (.imm 0) <|
    .call 2 .obj "lean_native_rt_array_to_list" [0] (.ret 2)
  checkCaller m "l_appendOne" [false, false] push
  checkCaller m "l_extendView" [true, true] (.rcInc 1 1 (.rcInc 0 1 push))
  checkCaller m "l_asList" [false] convert
  checkCaller m "l_viewList" [true] (.rcInc 0 1 convert)
  -- Boxed entry points own their parameters and release them after the borrowed call.
  for sym in ["l_product", "l_extendView"] do
    checkCaller m (sym ++ "___boxed") [false, false] <|
      .call 2 .obj sym [0, 1] (.rcDec 1 1 (.rcDec 0 1 (.ret 2)))
  for sym in ["l_squared", "l_viewList", "l_reserve"] do
    checkCaller m (sym ++ "___boxed") [false] <| .call 1 .obj sym [0] (.rcDec 0 1 (.ret 1))

  if let some path := output then
    emitChecked m path

private def scanPair (path : String) : CoreM Unit := do
  let (m, failures) ← ingestValidatedForMode "benchmarks/fusion/PairCases.lean" .lnir (strict := true)
  unless failures.isEmpty && m.constReads.isEmpty do
    throwError "unexpected pair fallback or constant: {repr failures}, {repr m.constReads}"
  let some (.thmInfo thm) := (← getEnv).find? `total.trialFold.equation
    | throwError "missing generated equation"
  let some (_, lhs, rhs) := thm.type.eq? | throwError "expected equation"
  unless lhs == mkConst `total && rhs == mkConst `total.trialFold do
    throwError "unexpected generated equation endpoints"
  -- Fixture-only checks: the original materializes map, the trial has one fold.
  for (sym, borrow, calls) in [
      ("l_total", false, ["l_List_mapTR_loop___at___00total_spec__0", "l_List_foldl___at___00total_spec__1"]),
      ("l_total_trialFold", true, ["l_List_foldl___at___00total_trialFold_spec__0"]),
      ("l_total_trialFold___boxed", false, ["l_total_trialFold"])] do
    let [d] := m.decls.filter (·.name == sym) | throwError "missing or duplicate: {sym}"
    unless d.params.map (·.borrow) == [borrow] && d.params.all (·.ty == .obj) && d.retTy == .obj do
      throwError "revisit C harness ownership: {sym}"
    unless d.body.callees == calls && calls.all (m.findDecl? · |>.isSome) do
      throwError "unexpected pair calls: {sym} {d.body.callees}"
    IO.println s!"{sym} borrow={borrow} calls={d.body.callees}"
  let original : LeanNative.IR.LNIR0.Code := .call 1 .obj "l_total" [0] (.ret 1)
  let trial : LeanNative.IR.LNIR0.Code := .call 1 .obj "l_total_trialFold" [0] (.ret 1)
  for sym in ["l_beforeTrial", "l_afterTrial"] do
    checkCaller m sym [false] original
  -- Lean pins owned inputs for exported definitions. The same source call now
  -- needs a decrement after the borrowing trial, not a new caller convention.
  checkCaller m "l_ownedBefore" [false] original
  checkCaller m "l_ownedDuring" [false] <|
    .call 1 .obj "l_total_trialFold" [0] (.rcDec 0 1 (.ret 1))
  -- Corrupt only the release in a fresh ingest; never lower the mutant.
  let dropRelease := fun (raw : LeanNative.IR.LNIR0.Module) =>
    { raw with decls := raw.decls.map fun d =>
        if d.name == "l_ownedDuring" then { d with body := trial } else d }
  let (_, _, rejected) ← LeanNative.IR.IngestValidate.ingestValidatedModule
    "benchmarks/fusion/PairCases.lean" (mutate := dropRelease)
  unless rejected == ["l_ownedDuring"] do
    throwError "expected exact rejection of missing release, got {repr rejected}"
  IO.println "ingest validation rejected missing release in l_ownedDuring"
  checkCaller m "l_duringTrial" [true] trial
  checkCaller m "l_keptBefore" [true] (.rcInc 0 1 original)
  checkCaller m "l_keptDuring" [true] trial
  for sym in ["l_duringTrial", "l_keptBefore", "l_keptDuring"] do
    checkCaller m (sym ++ "___boxed") [false] <|
      .call 1 .obj sym [0] (.rcDec 0 1 (.ret 1))
  emitChecked m path

private def linked (tools : Option String) (dir : System.FilePath) : IO Unit := do
  unless (← IO.Process.run { cmd := "uname", args := #["-sm"] }).trimAscii == "Linux x86_64".toSlice do
    throw (IO.userError "linked fixtures require x86-64 Linux")
  let sysroot ← resolveLeanSysroot
  let clang ← resolveClangBin sysroot
  let mut flags := #["-DNDEBUG", "-I", (sysroot / "include").toString]
  let builtin := sysroot / "include" / "clang"
  if clang == (sysroot / "bin" / "clang").toString && (← builtin.pathExists) then
    flags := flags ++ #["-isystem", builtin.toString]
  let ll := (dir / "caller.ll").toString
  let obj := (dir / "caller.o").toString
  let exe := (dir / "probe").toString
  let harness ← match tools with
    | none => do
      withElaboratedFile "benchmarks/fusion/CallerCases.lean" `Main (scan (some ll))
      pure "benchmarks/fusion/LinkedCaller.c"
    | some toolDir => do
      withElaboratedFile "benchmarks/fusion/PairCases.lean" `Main (scanPair ll) [toolDir]
      pure "benchmarks/fusion/LinkedPair.c"
  for (opt, lto) in [("-O0", #[]), ("-O3", #["-flto=thin"])] do
    compileGenerated clang opt "runtime/lean_native_rt.c" lto flags #[] dir ll obj
    discard <| runCheckedCmd (sysroot / "bin" / "leanc").toString <|
      #[opt, "-Wall", "-Wextra"] ++ lto ++ #[harness, obj, "-o", exe]
    let out ← IO.Process.run { cmd := exe }
    IO.println s!"{opt} {lto}: {out}"

def main (args : List String) : IO Unit := do
  match args with
  | [] => withElaboratedFile "benchmarks/fusion/CallerCases.lean" `Main (scan none)
  | ["--linked"] => IO.FS.withTempDir (linked none)
  | ["--pair", tools] => IO.FS.withTempDir (linked (some tools))
  | _ => throw (IO.userError "expected optional --linked or --pair TOOL_DIR")
