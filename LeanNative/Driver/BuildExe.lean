import Lean
import Lean.Compiler.LCNF.EmitC
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.LCNF.Main
import Lean.Compiler.LCNF.Passes
import Lean.Compiler.LCNF.SplitSCC
import Lean.Compiler.LCNF.ToImpure
import Lean.Compiler.IR
import Lean.Compiler.NameMangling
import Lean.Compiler.ModPkgExt
import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.IR.LCNFIngest
import LeanNative.IR.IngestValidate
import LeanNative.Transform.Pipeline
import LeanNative.Backend.LLVMLower
import LeanNative.Driver.BackendMode
import LeanNative.Driver.SourceRewrite
import LeanNative.Driver.ArtifactCache
import LeanNative.Driver.CpuLevel
import LeanNative.Driver.OptFacts
import LeanNative.Driver.ClangRemarks
import LeanNative.Dataflow.Extract
import LeanNative.Dataflow.Lower

/-!
# Native & Hybrid Object-Linking Executable Builder (`LeanNative.Driver.BuildExe`)

Implements `--backend=lnir|lake-llvm|hybrid` end-to-end compilation:
1. Elaborates `.lean` sources with Lean's own frontend (`elaborateFile`).
2. Ingests local impure LCNF declarations 1-to-1 into `LNIR0`, applies `Transform.optimizeModule`,
   runs `IngestValidate.validateDecl` on every ingested declaration (a rejected declaration is an
   `ingest_validate_rejected` fallback and fails `--backend=lnir` closed), computes the transitively closed native call-cone fixed point (any native declaration calling a
   `fallback` declaration that is not an extern runtime shim cascades cleanly to `fallback`),
   and lowers supported cones via `LLVMLower.lowerModuleChecked` (verified `LLVMAst` emission only).
3. In `--backend=hybrid`, strips overridden `LEAN_EXPORT` function definitions in `stock.c` down to
   `extern` forward declarations (`stripOverriddenCDefs`) before compiling `stock.o` (eliminating
   both intra-TU C inlining on ELF/Mach-O and duplicate strong definitions on macOS, with `0`
   `-Wl,--allow-multiple-definition`), compiles `LNIR0` `.ll` + `runtime/lean_native_rt.c` (with
   validated `--lto=off|thin`), verifies exact symbol sets on the machine code of `stock.o` and `lnir.o`
   via `nm`, and links against Lean's runtime. `thin` is the default where `canFatLto`: `stock.o` then
   takes part in the link-time optimization (`defaultLtoMode`).
4. In `--backend=lnir` (zero-`EmitC`), a module with start-up actions (`refuseStartup`) or with an import
   besides `Init` (`refuseImports`) is refused, and
   classification fails closed unless every declaration —
   including the stock entry `_lean_main` — lowers natively with no `initFallbacks`,
   `isInitOrClosedSym` decls, or `constReads`; no `stock.c`/`stock.o` is emitted or compiled at all,
   `driver_main.c` initializes the Lean runtime directly (`initialize_Init(1)`, no
   `initialize_Main`) and dispatches the native `_lean_main` in `lnir.o` through `lean_run_main`,
   returning the exact `UInt32` exit code, and only `driver_main.o` + `lnir.o` are linked.
-/

namespace LeanNative.Driver.BuildExe

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Transform
open LeanNative.Backend.LLVMLower
open LeanNative.Dataflow

export LeanNative.IR (resolveLeanSysroot present)

/-- Ordered runtime search directories (`WIRE_CONTRACT.md` §1.1):
    `LEAN_NATIVE_RUNTIME_DIR` override (if set), `/opt/leanci-nix/share/lean-native/runtime`,
    `/opt/leanci-nix/runtime`, `<binDir>/../share/lean-native/runtime`, CWD `runtime/`, and
    `<binDir>`-relative development `runtime/` directories. -/
def defaultRuntimeSearchDirs (binDir? : Option System.FilePath) (envDir? : Option String := none) :
    List System.FilePath := Id.run do
  let mut dirs : List System.FilePath := []
  if let some raw := envDir? then
    let t := raw.trimAscii.toString
    if !t.isEmpty then
      dirs := dirs ++ [System.FilePath.mk t]
  dirs := dirs ++ [
    System.FilePath.mk "/opt/leanci-nix/share/lean-native/runtime",
    System.FilePath.mk "/opt/leanci-nix/runtime"
  ]
  if let some binDir := binDir? then
    dirs := dirs ++ [binDir / ".." / "share" / "lean-native" / "runtime"]
  dirs := dirs ++ [System.FilePath.mk "runtime"]
  if let some binDir := binDir? then
    dirs := dirs ++ [
      binDir / ".." / ".." / ".." / "runtime",
      binDir / ".." / "runtime",
      binDir / "runtime"
    ]
  return dirs

private def nonEmptyRegularFile (p : System.FilePath) : IO Bool := do
  try
    let md ← p.metadata
    return md.type == .file && md.byteSize > 0
  catch _ =>
    return false

/-- The first `lean_native_rt.c` in `dirs`. A compiled runtime beside it is not used: nothing says which text it comes from. -/
def findRuntimeC (dirs : List System.FilePath) : IO System.FilePath := do
  for dir in dirs do
    let cand := dir / "lean_native_rt.c"
    if ← nonEmptyRegularFile cand then
      return cand
  throw <| IO.userError "[lean-native] runtime/lean_native_rt.c not found relative to CWD or binary path"

def activeRuntimeSearchDirs : IO (List System.FilePath) := do
  let envDir? ← IO.getEnv "LEAN_NATIVE_RUNTIME_DIR"
  let binDir? ← try
    let app ← IO.appPath
    pure app.parent
  catch _ => pure none
  return defaultRuntimeSearchDirs binDir? envDir?

/-- Locate `runtime/lean_native_rt.c` relative to runtime search directories, CWD, or binary path. -/
def resolveRuntimeCPath : IO System.FilePath := do
  findRuntimeC (← activeRuntimeSearchDirs)

def parseDottedModuleName (modStr : String) : Lean.Name :=
  (modStr.trimAscii.toString.splitOn ".").foldl
    (fun acc seg => if seg.isEmpty then acc else Lean.Name.mkStr acc seg)
    Lean.Name.anonymous

/-- Infer a Lean module name from a `.lean` source path (e.g. `"Foo/Bar.lean"` → `` `Foo.Bar ``,
    `"/tmp/work/Hello.lean"` → `` `Hello ``). -/
def moduleNameFromSourcePath? (filePath : String) : Option Lean.Name :=
  let t := filePath.trimAscii.toString
  let t := if t.startsWith "./" then (t.drop 2).toString else t
  if !t.endsWith ".lean" then none
  else if t.startsWith "/" then
    match (System.FilePath.mk t).fileStem with
    | some stem => if stem.isEmpty then none else some (Lean.Name.mkStr .anonymous stem)
    | none => none
  else
    let withoutExt := (t.take (t.length - 5)).toString
    let parts := (withoutExt.splitOn "/").filter (!·.isEmpty)
    if parts.isEmpty || parts.any (fun p => p == "." || p == "..") then none
    else some (parts.foldl Lean.Name.mkStr Lean.Name.anonymous)

def sourcePathOfModule (modName : Lean.Name) : String :=
  let comps := modName.components.map (·.toString (escape := false))
  if comps.isEmpty then "" else String.intercalate "/" comps ++ ".lean"

def oleanRelPathOfModule (modName : Lean.Name) : Option System.FilePath :=
  let comps := modName.components.map (·.toString (escape := false))
  if comps.isEmpty then none
  else some (System.FilePath.mk (String.intercalate "/" comps ++ ".olean"))

def oleanSearchDirs : IO Lean.SearchPath := do
  let mut dirs : Lean.SearchPath := []
  if let some lp ← IO.getEnv "LEAN_PATH" then
    for p in System.SearchPath.parse lp do
      if (← p.pathExists) && !dirs.contains p then
        dirs := dirs ++ [p]
  for d in [".lake/build/lib/lean", "build/olean"] do
    let p := System.FilePath.mk d
    if (← p.pathExists) && !dirs.contains p then
      dirs := dirs ++ [p]
  return dirs

private def isSystemTimeAtLeast (a b : IO.FS.SystemTime) : Bool :=
  a.sec > b.sec || (a.sec == b.sec && a.nsec ≥ b.nsec)

private def hasOleanMagic (p : System.FilePath) : IO Bool := do
  try
    let h ← IO.FS.Handle.mk p .read
    let hdr ← h.read 5
    return hdr.size == 5 && String.fromUTF8? hdr == some "olean"
  catch _ =>
    return false

/-- The `<Mod>.olean` path that Lean reads under `withImportedOlean`'s search path
    (`Lean.initSearchPath sysroot (← oleanSearchDirs)`). Lean takes the first entry that holds the
    module's root package (a `<Pkg>` directory or `<Pkg>.olean`) and looks no further, whether or
    not the module file exists there (`Lean.SearchPath.findWithExt`, as `Lean.findOLean` does). -/
private def resolvedOleanPath? (modName : Lean.Name) : IO (Option System.FilePath) := do
  if modName.isAnonymous || modName.components.any (!·.isStr) then return none
  try
    let builtin ← Lean.getBuiltinSearchPath (← resolveLeanSysroot)
    let sp := (← oleanSearchDirs) ++ (← Lean.addSearchPathFromEnv builtin)
    Lean.SearchPath.findWithExt sp "olean" modName
  catch _ => return none

/-- The `<Mod>.olean` that `withImportedOlean` would import (`resolvedOleanPath?`), if it carries
    the `"olean"` magic header and is at least as fresh as `srcPath?` (when `srcPath?` exists on
    disk); returns `none` if that file is absent, truncated/non-olean, or stale. Only the resolved
    path is examined: a fresh copy in a later search path entry is never reported, since the import
    would not read it. -/
def findFreshOlean? (modName : Lean.Name) (srcPath? : Option String := none) :
    IO (Option System.FilePath) := do
  let some cand ← resolvedOleanPath? modName | return none
  let srcTime? : Option IO.FS.SystemTime ←
    match srcPath? with
    | none => pure none
    | some sp =>
      if sp.isEmpty then pure none
      else
        let fp := System.FilePath.mk sp
        try
          if ← fp.pathExists then some <$> (·.modified) <$> fp.metadata else pure none
        catch _ => pure none
  try
    let md ← cand.metadata
    if md.type == .file && md.byteSize ≥ 5 then
      let fresh := match srcTime? with
        | none => true
        | some st => isSystemTimeAtLeast md.modified st
      if fresh && (← hasOleanMagic cand) then
        return some cand
  catch _ => pure ()
  return none

/-- Rewrite `EmitC`'s self-initializer call when `env` was constructed via `LCNFIngest.importCompiled modName`
    so `initialize_<Mod>` invokes each direct dependency's `initialize_<Dep>` instead of itself. -/
def rewriteSelfInitInEmitC (env : Lean.Environment) (modName : Lean.Name)
    (pkg? : Option Lean.PkgId) (directImports : Array Lean.Import) (cOut : String) : String := Id.run do
  let selfFn := Lean.mkModuleInitializationFunctionName modName pkg?
  let mut depFns : List String := []
  for imp in directImports do
    let impPkg? := (env.getModuleIdx? imp.module).bind (env.getModulePackageByIdx? ·)
    let fn := Lean.mkModuleInitializationFunctionName imp.module impPkg?
    if fn != selfFn && !depFns.contains fn then
      depFns := depFns ++ [fn]
  let selfDecl := s!"lean_object* {selfFn}(uint8_t builtin);"
  let depDecls := String.intercalate "\n" (depFns.map fun fn => s!"lean_object* {fn}(uint8_t builtin);")
  let selfCall :=
    s!"res = {selfFn}(builtin);\nif (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);"
  let depCalls := String.intercalate "\n" (depFns.map fun fn =>
    s!"res = {fn}(builtin);\nif (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);")
  let c1 := String.intercalate depDecls (cOut.splitOn selfDecl)
  return String.intercalate depCalls (c1.splitOn selfCall)

private def hydrateImpureFromMono (monoEntries : Array (Lean.Compiler.LCNF.Decl .pure)) :
    Lean.CoreM Unit := do
  Lean.Compiler.LCNF.CompilerM.run do
    let manager ← Lean.Compiler.LCNF.getPassManager
    let sccs ← Lean.Compiler.LCNF.splitScc monoEntries
    for scc in sccs do
      -- Stored declarations all number their variables from 1: renumber, or two of them get mixed up.
      let scc ← Lean.Compiler.LCNF.withPhase .mono (Lean.Compiler.LCNF.cleanup scc)
      let imp0 : Array (Lean.Compiler.LCNF.Decl .impure) ← Lean.Compiler.LCNF.withPhase .mono do
        Lean.Compiler.LCNF.toImpure.phase.toPurity.withAssertPurity .pure fun hIn =>
          Lean.Compiler.LCNF.toImpure.phaseOut.toPurity.withAssertPurity .impure fun hOut => do
            let r ← Lean.Compiler.LCNF.toImpure.run (hIn.symm ▸ scc)
            pure (hOut ▸ r)
      Lean.Compiler.LCNF.withPhase .impure do
        let cur ← manager.impurePasses.foldlM (init := imp0) fun acc pass =>
          pass.phase.toPurity.withAssertPurity .impure fun hIn =>
            pass.phaseOut.toPurity.withAssertPurity .impure fun hOut => do
              let r ← pass.run (hIn.symm ▸ acc)
              pure (hOut ▸ r)
        let irDecls ← Lean.IR.toIR cur
        discard <| Lean.IR.compile irDecls

/-- Runs `act`, which runs code of the source, and goes back to the folder of before: the source may call `setCurrentDir`, and
    the relative paths of the command line are meant from where the build began. -/
def keepingFolder {α : Type} (act : IO α) : IO α := do
  let here ← (IO.currentDir : IO _).toBaseIO
  try act finally if let .ok dir := here then IO.Process.setCurrentDir dir

/-- `IngestValidate.refuseTakenName` in the current environment, and what was read for it. A stop is a result of validation, so that
    `withIngestInput` tries no other input. To run before `emitC` and `hydrateImpureFromMono`, which panic on some of these names. -/
def readUserCode (validationStarted : IO.Ref Bool) : Lean.CoreM LCNFIngest.UserCode := do
  let user ← LCNFIngest.UserCode.read (← Lean.getEnv)
  if user.taken.isSome then validationStarted.set true
  IngestValidate.refuseTakenName user
  return user

/-- Load pre-elaborated `<modName>.olean` via `LCNFIngest.importCompiled`, run `before`, hydrate impure LCNF directly
    from persisted `monoExt` / `postponedCompileDeclsExt` without re-running `Lean.Elab.runFrontend`,
    and run `act` with `(pkgSymbolPrefix, modulePackage?, directImports)`. -/
def withImportedOlean {α : Type} (modName : Lean.Name)
    (act : String → Option Lean.PkgId → Array Lean.Import → Lean.CoreM α) (before : Lean.CoreM Unit := pure ()) : IO α := do
  if modName == .anonymous then
    throw <| IO.userError "[lean-native] --from-olean requires a non-empty module name"
  let sysroot ← resolveLeanSysroot
  let extra ← oleanSearchDirs
  Lean.initSearchPath sysroot extra
  unsafe Lean.enableInitializersExecution
  let opts : Lean.Options := {}
  let env ← keepingFolder <| LCNFIngest.importCompiled modName
  let some modIdx := env.getModuleIdx? modName
    | throw <| IO.userError s!"[lean-native] imported module '{modName}' missing from environment index"
  let some modData := env.header.moduleData[modIdx.toNat]?
    | throw <| IO.userError s!"[lean-native] imported moduleData missing for '{modName}'"
  let pkg? := env.getModulePackageByIdx? modIdx
  let pkgPfx := if pkg?.isNone then "" else Lean.mkPackageSymbolPrefix pkg?
  let monoEntries : Array (Lean.Compiler.LCNF.Decl .pure) :=
    Lean.Compiler.LCNF.monoExt.getModuleEntries env modIdx
  let postponed : Array Lean.Compiler.LCNF.PostponedCompileDecls :=
    Lean.Compiler.LCNF.postponedCompileDeclsExt.getModuleEntries env modIdx
  let env := (env.setMainModule modName).setModulePackage pkg?
  let ctx : Lean.Core.Context := {
    fileName := sourcePathOfModule modName
    fileMap := "".toFileMap
    options := opts
  }
  Prod.fst <$> (do
    before
    if !postponed.isEmpty then
      Lean.modifyEnv (Lean.Compiler.LCNF.postponedCompileDeclsExt.setState ·
        (postponed.foldl (fun s (e : Lean.Compiler.LCNF.PostponedCompileDecls) =>
          e.declNames.foldl (·.insert · e) s) {}))
      for (p : Lean.Compiler.LCNF.PostponedCompileDecls) in postponed do
        for d in p.declNames do
          Lean.Compiler.LCNF.resumeCompilation d opts
    else
      hydrateImpureFromMono monoEntries
    act pkgPfx pkg? modData.imports
  ).toIO ctx { env := env }

/-- The environment that `withElaboratedFile` had right after the imports of the file, before its first command. It is put here after
    the last command. Without `ofKernelEnv` it would share with the file the store of `realizeConst`, into which a command of the file can
    put a constant of its own. So it has no such store: where the second compile needs one it fails, and the definition is refused.
    There is none when an imported file does not lie in the toolchain's library. This goes by the path that each file was loaded from: what
    the name of a module leads to can be another file after the last command. And there is none when `SourceRewrite.elaborate` did the work. -/
initialize importedOnlyExt : Lean.EnvExtension (Option Lean.Environment) ← Lean.registerEnvExtension (pure none)

/-- What `Lean.Elab.runFrontend` does for a file without a setup and without output files. It keeps the environment after the imports,
    too, which `runFrontend` does not give. The log of the code quality linter, which nothing here reads, stays out. -/
private def elaborateFile (sysroot : System.FilePath) (src : String) (opts : Lean.Options) (filePath : String) (modName : Lean.Name) :
    IO (Option Lean.Environment) := do
  let opts := Lean.Elab.async.setIfNotSet (Lean.internal.cmdlineSnapshots.setIfNotSet opts true) true
  let setup (stx : Lean.Elab.HeaderSyntax) : Lean.Language.ProcessingT IO _ :=
    return .ok { imports := stx.imports, isModule := stx.isModule, mainModuleName := modName, opts, trustLevel := 0, plugins := #[] }
  let snap ← Lean.Language.Lean.process setup none { Lean.Parser.mkInputContext src filePath with }
  let hasErrors ← (Lean.Language.toSnapshotTree snap).runAndReport opts false {}
  let some final := Lean.Language.Lean.waitForFinalCmdState? snap | return none
  if hasErrors then return none
  let ofToolchain (file : System.FilePath) :=
    file.toString.startsWith s!"{sysroot / "lib" / "lean"}{System.FilePath.pathSeparator}" && !file.components.contains ".."
  let imported := snap.result?.bind (·.processedSnap.get.result?) |>.map (.ofKernelEnv ·.cmdState.env.toKernelEnv)
    |>.filter (·.header.regions.all (ofToolchain ·.filePath))
  return some (importedOnlyExt.setState final.env imported)

/-- Elaborate `filePath`, which may also import modules from `dirs`, and execute `act` inside `CoreM`. With `rewrites`
    the proved rewrites of `SourceRewrite` are installed, and the receipt entries are left there. Only a test sets `wanted`. -/
def withElaboratedFile {α : Type} (filePath : String) (modName : Lean.Name := `Main)
    (act : Lean.CoreM α) (dirs : Lean.SearchPath := []) (rewrites : Option (IO.Ref (List String)) := none)
    (wanted : String → IO Bool := SourceRewrite.wanted) : IO α := do
  let sysroot ← resolveLeanSysroot
  let extra ← oleanSearchDirs
  Lean.initSearchPath sysroot (dirs ++ extra)
  let src ← IO.FS.readFile filePath
  let opts : Lean.Options := {}
  let frontend (rewrites : Option (IO.Ref (List String))) : IO (Option (Option Lean.Environment)) := do
    -- Re-enable initializers in case a preceding `importModules` attempt cleared the runtime flag.
    unsafe Lean.enableInitializersExecution
    let some out := rewrites | return some (← elaborateFile sysroot src opts filePath modName)
    let some (env?, entries) ← SourceRewrite.elaborate src filePath modName opts | return none
    out.set (entries.toList.map (·.json.compress))
    return some env?
  let env? ← keepingFolder do
    if rewrites.isSome && (← wanted src) then
      if let some env? ← frontend rewrites then return env?
    return (← frontend none).join
  let some env := env? | throw <| IO.userError s!"[lean-native] elaboration failed for {filePath}"
  -- a command of the file can have changed it
  Lean.initSearchPath sysroot (dirs ++ extra)
  let ctx : Lean.Core.Context := { fileName := filePath, fileMap := src.toFileMap, options := opts }
  Prod.fst <$> act.toIO ctx { env := env }

/-- Net `{` (`+1`) minus `}` (`-1`) count on one C source line, ignoring braces inside `"..."` or `'...'`. -/
def braceDeltaOfCLine (line : String) : Int :=
  let rec go : List Char → Bool → Bool → Int → Int
    | [], _, _, acc => acc
    | '\\' :: _ :: rest, inStr, inChr, acc =>
      if inStr || inChr then go rest inStr inChr acc else go rest inStr inChr acc
    | '"' :: rest, inStr, false, acc => go rest (!inStr) false acc
    | '\'' :: rest, false, inChr, acc => go rest false (!inChr) acc
    | '{' :: rest, false, false, acc => go rest false false (acc + 1)
    | '}' :: rest, false, false, acc => go rest false false (acc - 1)
    | _ :: rest, inStr, inChr, acc => go rest inStr inChr acc
  go line.toList false false 0

/-- Extract `<sym>` from a top-level `EmitC` function definition header `LEAN_EXPORT <retType> <sym>(...){`. -/
def extractExportedDefSym? (line : String) : Option String :=
  let trimmed := line.trimAscii.toString
  if !trimmed.startsWith "LEAN_EXPORT " || !trimmed.endsWith "{" then none
  else
    match trimmed.splitOn "(" with
    | [] | [_] => none
    | beforeParen :: _ =>
      let toks := (beforeParen.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
      match toks.reverse with
      | rawSym :: _ =>
        let sym := String.ofList (rawSym.toList.dropWhile (· == '*'))
        if sym.isEmpty then none else some sym
      | [] => none

/-- Strip function bodies of `overridden` declarations from `EmitC`-generated `stock.c`, replacing
    each `LEAN_EXPORT <ret> <sym>(<params>){ ... }` definition with `LEAN_EXPORT <ret> <sym>(<params>);`.
    This guarantees `clang -O2` or `-O3` cannot intra-TU inline stock C bodies into `_lean_main` or callers
    and works identically on Linux ELF and macOS Mach-O with zero duplicate strong definitions. -/
def stripOverriddenCDefs (stockC : String) (overridden : List String) : String :=
  if overridden.isEmpty then stockC
  else
    let rec loop : List String → Int → List String → List String
      | [], _, acc => acc.reverse
      | line :: rest, depth, acc =>
        if depth > 0 then
          let nextDepth := depth + braceDeltaOfCLine line
          loop rest (if nextDepth ≤ 0 then 0 else nextDepth) acc
        else
          match extractExportedDefSym? line with
          | some sym =>
            if overridden.contains sym then
              let trimmed := line.trimAscii.toString
              let proto := String.ofList trimmed.toList.dropLast ++ ";"
              let initDepth := braceDeltaOfCLine line
              loop rest (if initDepth ≤ 0 then 0 else initDepth) (proto :: acc)
            else
              loop rest 0 (line :: acc)
          | none =>
            loop rest 0 (line :: acc)
    String.intercalate "\n" (loop (stockC.splitOn "\n") 0 [])

/-- `stock.c` wrappers for the nullary constants the native declarations read:
    `LEAN_EXPORT <cType> __lnir_const_<sym>(void) { return <EmitC reference>; }`. Appended after the
    `EmitC` output, so `static` ground values and once-cells are in scope. -/
def constReadWrappers (m : LNIR0.Module) : String :=
  let used := m.decls.flatMap (·.body.callees)
  let lines := m.constReads.filterMap fun (wrapper, cTy, cExpr) =>
    if used.contains wrapper then some s!"LEAN_EXPORT {cTy} {wrapper}(void) \{ return {cExpr}; }"
    else none
  if lines.isEmpty then "" else "\n" ++ String.intercalate "\n" lines ++ "\n"

/-- Parse `nm` output lines into exact `(typeChar, normalizedSymbolName)` pairs (stripping Darwin leading `_`). -/
def parseNmSymbols (nmOut : String) (isDarwin : Bool := false) : List (String × String) :=
  (nmOut.splitOn "\n").filterMap fun line =>
    let toks := (line.trimAscii.toString.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
    let norm (s : String) : String :=
      if isDarwin && s.startsWith "_" then (s.drop 1).toString else s
    match toks with
    | [_, ty, sym] => some (ty, norm sym)
    | [ty, sym] => some (ty, norm sym)
    | _ => none

/-- Compute the closed native call-cone fixed point: any declaration that fails `LLVMLower.lowerModuleChecked`
    or calls an unresolved symbol cascades cleanly to `fallback` so zero `@llvm.trap` stubs are emitted.
    A callee resolves when it is a registered runtime shim, a native declaration, or an `externSigs` symbol
    (a sibling left in `stock.o` or an imported Lean function, both `LEAN_EXPORT` in `EmitC` output).
    `moduleOk` is the whole-module acceptance check, `lowerModuleChecked` unless a caller (the census)
    trades the parser-backed roundtrip for `assembleModule`. -/
def closeNativeCone (arch : TargetArch) (externSigs : List (String × List LNIRType × LNIRType) := [])
    (moduleOk : LNIR0.Module → Bool := fun m => (lowerModuleChecked m arch).isSome) :
    Nat → List LNIR0.Decl → List (String × String) → (List LNIR0.Decl × List (String × String))
  | 0, decls, fbs => (decls, fbs)
  | fuel + 1, decls, fbs =>
    let nativeNames := decls.map (·.name)
    let resolves (c : String) : Bool :=
      (c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) ||
      nativeNames.contains c || externSigs.any (·.1 == c)
    let validHere (d : LNIR0.Decl) : Bool :=
      !isInitOrClosedSym d.name &&
      d.name != "_lean_main" &&
      d.body.callees.all resolves
    let (kept, dropped) := decls.partition validHere
    if dropped.isEmpty then
      -- Drop declarations `lowerDeclToFn` rejects before the whole-module check, so the
      -- parser-backed `lowerModuleChecked` runs once on the fixed point, not once per round.
      let keptSigs := kept.map fun d => (d.name, d.params.map (·.ty), d.retTy)
      let (declOk, declBad) := kept.partition fun d =>
        (lowerDeclToFn keptSigs d (externSigs := externSigs)).isSome
      if !declBad.isEmpty then
        closeNativeCone arch externSigs moduleOk fuel declOk
          (fbs ++ declBad.map (fun d => (d.name, "llvm_decl_lower_rejected")))
      else
      if moduleOk { moduleName := "cone", decls := kept, externSigs := externSigs } then (kept, fbs)
      else
        let allSigs := kept.map fun d => (d.name, d.params.map (·.ty), d.retTy)
        let (indivOk, indivBad) := kept.partition fun d =>
          (lowerDeclToFn allSigs d (externSigs := externSigs)).isSome
        if indivBad.isEmpty then ([], fbs ++ kept.map (fun d => (d.name, "llvm_module_lower_rejected")))
        else closeNativeCone arch externSigs moduleOk fuel indivOk
          (fbs ++ indivBad.map (fun d => (d.name, "llvm_decl_lower_rejected")))
    else
      let newFbs := fbs ++ dropped.map (fun d => (d.name, "calls_fallback_or_entry"))
      closeNativeCone arch externSigs moduleOk fuel kept newFbs

/-- Honest IR-01 counters. `rewritten` is a body `lowerCheckedSeq?` replaced.
`fallback` is a candidate the signature, recognizer, or lowering refused.
Neither count is a backend `proved` or `compiled` classification. -/
structure DataflowWireStats where
  rewritten : Nat
  fallback : Nat
  deriving Repr, DecidableEq, Inhabited

/-- One `UInt64 → UInt64` declaration: exactly one scalar `i64` parameter and an `i64` result. -/
def dataflowSig? (d : LNIR0.Decl) : Option VarId :=
  match d.params, d.retTy with
  | [p], .scalar .i64 => if p.ty == .scalar .i64 then some p.id else none
  | _, _ => none

/-- One checked attempt. Zeta runs once inside `extractNormalized`. The loop bound is
`p.id`, the declaration's own parameter. Any refusal returns `d` unchanged and never
emits the handwritten C `fold`. -/
def tryCheckedDataflow (d : LNIR0.Decl) (src : Lean.Expr) : LNIR0.Decl :=
  match dataflowSig? d with
  | none => d
  | some bound =>
    match LeanNative.Dataflow.extractNormalized src 0 with
    | none => d
    | some plan =>
      match lowerCheckedSeq? d.body plan bound {} with
      | none => d
      | some body => if body == d.body then d else { d with body := body }

/-- Local impure declarations paired with the elaborated definition `Expr`. -/
def dataflowCandidates (env : Lean.Environment) (pkgPfx : String) : List (String × Lean.Expr) :=
  let impure := (Lean.Compiler.LCNF.impureExt.getState env).toList.map (·.2.name)
  impure.filterMap fun n =>
    match env.find? n with
    | some (.defnInfo ci) => some (LCNFIngest.mangleDeclName pkgPfx n, ci.value)
    | _ => none

/-- `code` without binder names, every called constant passed through `f`. The compiler orders the parameters of a join point by
    a hash table of internal names, which differ between two compiles: here they stand in the order of their first use. `orders`
    has that order for the join points around `code`. -/
partial def mapCallees {m : Type → Type} [Monad m] (f : Lean.Name → m Lean.Name)
    (code : Lean.Compiler.LCNF.Code .impure) (orders : List (Lean.FVarId × Array Nat) := []) : m (Lean.Compiler.LCNF.Code .impure) := do
  let go := (mapCallees f · orders)
  match code with
  | .let d k =>
    let value ← match d.value with
      | .fap g args _ => pure (.fap (← f g) args)
      | .pap g args _ => pure (.pap (← f g) args)
      | v => pure v
    return .let { d with binderName := .anonymous, value } (← go k)
  | .jp (.mk x _ ps ty body) k =>
    let body ← go body
    let used := ((Lean.Compiler.LCNF.forFVarM (m := StateM (Array Lean.FVarId)) (fun x => modify (·.push x)) body).run #[]).2
    let order := (Array.range ps.size).toList.mergeSort (fun i j => used.idxOf ps[i]!.fvarId ≤ used.idxOf ps[j]!.fvarId) |>.toArray
    return .jp (.mk x .anonymous (order.map ({ ps[·]! with binderName := .anonymous })) ty body) (← mapCallees f k ((x, order) :: orders))
  | .cases (.mk ty res x alts) =>
    return .cases (.mk ty res x (← alts.mapM fun
      | .ctorAlt info k _ => return .ctorAlt info (← go k)
      | .default k => return .default (← go k)))
  | .oset x i y k _ => return .oset x i y (← go k)
  | .uset x i y k _ => return .uset x i y (← go k)
  | .sset x i o y ty k _ => return .sset x i o y ty (← go k)
  | .setTag x i k _ => return .setTag x i (← go k)
  | .inc x n c p k _ => return .inc x n c p (← go k)
  | .dec x n c p objs k _ => return .dec x n c p objs (← go k)
  | .del x k _ => return .del x (← go k)
  | .jmp x args => match orders.lookup x with
    | some order => return .jmp x (if order.size == args.size then order.map (args[·]!) else args)
    | none => return .jmp x args
  | .return x => return .return x
  | .unreach ty => return .unreach ty

deriving instance BEq for Lean.Compiler.LCNF.SimpleGroundArg, Lean.Compiler.LCNF.SimpleGroundExpr
/-- What `EmitC` reads from the environment besides the code when it prints a definition or a call. -/
private structure Printed where
  extern? : Option Lean.ExternAttrData
  exported? : Option Lean.Name
  /-- The C symbol of a toolchain function; a helper is known by its number. -/
  symbol? : Option String
  signature? : Option (Lean.Expr × Array (Lean.Expr × Bool))
  inits : List (Option Lean.Name)
  marks : List Bool
  /-- The value of a simple ground constant, which `EmitC` prints in place of its code. -/
  ground? : Option Lean.Compiler.LCNF.SimpleGroundExpr
  deriving BEq

private def printedOf (root name : Lean.Name) (isLocal : Bool) : Lean.CoreM Printed := do
  let env ← Lean.getEnv
  return {
    extern? := Lean.getExternAttrData? env name
    -- The candidate may be exported: that names its symbol and leaves its code alone.
    exported? := if name == root then none else Lean.getExportNameFor? env name
    symbol? := if isLocal then none else some (Lean.getSymbolStem env name)
    signature? := (← Lean.Compiler.LCNF.getImpureSignature? name).map fun s => (s.type, s.params.map fun p => (p.type, p.borrow))
    inits := [Lean.getInitFnNameFor? env name, Lean.getBuiltinInitFnNameFor? env name]
    marks := [Lean.hasInitAttr env name, Lean.isIOUnitInitFn env name, Lean.isIOUnitBuiltinInitFn env name,
      Lean.isClosedTermName env name, Lean.isMarkedMeta env name], ground? := Lean.Compiler.LCNF.getSimpleGroundExpr env name }

/-- What `EmitC` prints `root` and every declaration compiled with it that `root` reaches from: their
    code, the attributes of each of them and of each toolchain function they call, and the names of the latter.
    Those declarations are numbered in the order of their first use, so two environments that compile
    the same code give equal answers. Last, their names in that order, which can differ. -/
private partial def reachedCode (root : Lean.Name) :
    Lean.CoreM ((Array (Lean.Compiler.LCNF.Decl .impure) × Array Printed × Array Lean.Name) × Array Lean.Name) :=
  go 0 #[root] #[] #[] #[]
where
  go (i : Nat) (names : Array Lean.Name) (out : Array (Lean.Compiler.LCNF.Decl .impure))
      (printed : Array Printed) (calls : Array Lean.Name) :
      Lean.CoreM ((Array (Lean.Compiler.LCNF.Decl .impure) × Array Printed × Array Lean.Name) × Array Lean.Name) := do
    let some name := names[i]? | return ((out, printed, calls), names)
    let some decl ← Lean.Compiler.LCNF.getLocalImpureDecl? name | throwError "no code for {name}"
    let env ← Lean.getEnv
    let number (g : Lean.Name) : StateM (Array Lean.Name × Array Lean.Name) Lean.Name := do
      if (Lean.Compiler.LCNF.impureExt.getState env).contains g then
        if !(← get).1.contains g then modify fun s => (s.1.push g, s.2)
        return .num .anonymous ((← get).1.idxOf g)
      modify fun s => (s.1, s.2.push g)
      return g
    let (value, names, called) := (decl.value.mapCodeM (mapCallees number)).run (names, #[])
    let printed := printed.push (← printedOf root name true) ++ (← called.mapM (printedOf root · false))
    let decl ← Lean.Compiler.LCNF.normalizeFVarIds { decl with
      name := .anonymous, levelParams := [], inlineAttr? := none, value
      params := decl.params.map ({ · with binderName := .anonymous }) }
    go (i + 1) names (out.push decl) printed (calls ++ called)

/-- Every function without code of its own here (of the toolchain or an import) that the code of `root` calls or
    makes a closure of, directly or through the declarations compiled with it. -/
def reachedCalls (root : Lean.Name) : Lean.CoreM (Array Lean.Name) := return (← reachedCode root).1.2.2

/-- An environment with the given modules of the toolchain, which `env` imports, and nothing else: the one that `importedOnlyExt`
    holds, if its modules are exactly these, in order, and the file is no `module`, which sees less. Else they are imported again. -/
def toolchainOnly (env : Lean.Environment) (modules : Array Lean.Name) : IO Lean.Environment := do
  if let some imported := importedOnlyExt.getState env then
    if !imported.header.isModule && imported.header.moduleNames == modules then return imported
  unsafe Lean.enableInitializersExecution
  Lean.importModules (modules.map ({ module := · })) {} (loadExts := true) (level := .private)

/-- The candidates for which stock's code follows the definition: compiled again in a fresh environment
    that imports the toolchain modules only, the definition gives the code stock C holds. A compiler pass,
    a constant folder or a `@[csimp]` theorem of the user's that changed that code is seen here, also when
    it is no longer registered, and so is an attribute that changes how `EmitC` prints it. A definition the recognizer refuses is not compiled again: it is kept as
    it is by `tryCheckedDataflow`, unless `also` holds for it. `add` puts it into the fresh environment.
    With a misplaced entry in the compiler's table (`ConstFold.misplaced?`) no recognized candidate is kept.
    The recognizers know the functions and instances of `Init` by name. Lean lets a program that does not import all of
    `Init` declare such a name itself, so no recognized candidate of such a program is kept. -/
def stockCandidates (pkgPfx : String) (also : String → Lean.Expr → Bool := fun _ _ => false)
    (add : Lean.DefinitionVal → Lean.CoreM Unit := (Lean.addDecl <| .defnDecl ·)) : Lean.CoreM (List (String × Lean.Expr)) := do
  let env ← Lean.getEnv
  let recognized (c : String × Lean.Expr) :=
    (LeanNative.Dataflow.extractNormalized c.2 0).isSome || also c.1 c.2
  let cands := dataflowCandidates env pkgPfx
  if !cands.any recognized then return cands
  let toolchain ← env.header.moduleNames.filterM (IR.isToolchainModule ·)
  if !toolchain.contains `Init || (IR.ConstFold.misplaced? env).isSome then return cands.filter (!recognized ·)
  let fresh ← toolchainOnly env toolchain
  let mut follows := []
  for (name, _) in (Lean.Compiler.LCNF.impureExt.getState env).toList do
    let some (.defnInfo ci) := env.find? name | continue
    let symbol := LCNFIngest.mangleDeclName pkgPfx name
    if recognized (symbol, ci.value) then
      let compiled : Lean.CoreM _ := do
        add ci
        Lean.Compiler.LCNF.main #[name] {}
        return (← reachedCode name).1
      let same ← try
          let (want, _) ← compiled.toIO { fileName := "", fileMap := "".toFileMap } { env := fresh }
          pure (want == (← reachedCode name).1)
        catch _ => pure false
      if same then follows := symbol :: follows
  return cands.filter fun c => !recognized c || follows.contains c.1

/-- The constant `name` as the kernel has it, if the compiler sees the same. Lean keeps a second table of constants, for work done in
    parallel, and looks there first. A program can put a definition into it with another value than the kernel checked. -/
private def agreed? (env : Lean.Environment) (name : Lean.Name) : Option Lean.ConstantInfo :=
  (env.constants.find? name).filter (env.find? name == some ·)

/-- `name` and the definitions of this file that it uses, each one after those that it uses; or a name that is no safe
    definition, theorem or type. `isStock` says which imported constants are the toolchain's own. A definition of the file under a name that
    `base`, the toolchain alone, has, too, is refused: a `module` file does not see the private names of `Init` and can declare
    them itself. Where Lean keeps the module of a name does not tell, because it lists names there that the file does not see.
    When `SourceRewrite` installed a theorem `thm` for `f`, later definitions were compiled with `thm` active, so `thm` and the
    definitions it depends on follow `f`. -/
private partial def localDefinitions (env base : Lean.Environment) (isStock : Lean.Name → Bool)
    (installed : Array (Lean.Name × Lean.Name × Bool) := #[]) (root : Lean.Name := .anonymous) (name : Lean.Name) :
    ExceptT Lean.Name (StateM (Lean.NameSet × Array Lean.ConstantInfo)) Unit := do
  if (← get).1.contains name then return
  let some ci := agreed? env name | throw name
  if !env.constants.map₂.contains name then if isStock name then return else throw name
  if base.contains name then throw name
  modify fun s => (s.1.insert name, s.2)
  match ci with
  | .defnInfo { safety := .safe, .. } | .thmInfo _ =>
    -- `casesOn` comes with its type, as a recursor does
    if let .str t "casesOn" := name then if agreed? env t matches some (.inductInfo _) then return ← localDefinitions env base isStock installed root t
    for n in ci.getUsedConstantsAsSet do localDefinitions env base isStock installed root n
  | .ctorInfo c => return ← localDefinitions env base isStock installed root c.induct
  | .recInfo { all := t :: _, .. } => return ← localDefinitions env base isStock installed root t
  | .inductInfo { isUnsafe := false, all, .. } =>
    modify fun s => (all.foldl (·.insert ·) s.1, s.2)
    for t in all do
      let some (.inductInfo t) := agreed? env t | throw name
      let some ctors := t.ctors.mapM (agreed? env) | throw name
      for n in t.type.getUsedConstants ++ ctors.toArray.flatMap (·.type.getUsedConstants) do localDefinitions env base isStock installed root n
  | _ => throw name
  modify fun s => (s.1, s.2.push ci)
  if name != root then
    if let some (_, thm, _) := installed.find? (·.1 == name) then
      localDefinitions env base isStock installed root thm

/-- Which toolchain `LoopTemplate` `name` is a specialized `_at_` copy (or lifted part) of, when `name` is not itself a
    declared constant in `env`. -/
def loopTemplateOfCopy? (env : Lean.Environment) (name : Lean.Name) : Option LCNFIngest.LoopTemplate :=
  if env.contains name then none
  else match LCNFIngest.loopTemplates.find? fun t => name == t.name ++ `_at_ with
    | some t => some t
    | none => match name with
      | .str p _ | .num p _ => loopTemplateOfCopy? env p
      | .anonymous => none

/-- Whether `name` is a copy of a registered toolchain loop template, or a part of one: a name that the compiler makes
    from the loop's, and not from that of another definition. -/
def isWhileCopy (env : Lean.Environment) (name : Lean.Name) : Bool :=
  (loopTemplateOfCopy? env name).isSome

/-- The copies of toolchain loops, and their parts, that the code of `name` reaches without another definition of the file. -/
private partial def reachedCopies (env : Lean.Environment) (name : Lean.Name) : StateM Lean.NameSet Unit := do
  let some { value := .code code, .. } := (Lean.Compiler.LCNF.impureExt.getState env).find? name | return
  for n in LCNFIngest.collectCalleeNames 16384 code do
    if !(← get).contains n && !env.contains n then
      modify (·.insert n)
      reachedCopies env n

/-- Every copy of a registered toolchain loop template in the file, with its parts, and why it stays refused as `unsafe`;
    `none` when it is code of a safe definition. Then the toolchain, in a fresh environment with its own modules, that definition and
    those of the file that it uses, with their marks for inlining and specialization, gives the code that stock C holds, as
    for `stockCandidates`, and where the code reaches a copy or a part of one, the fresh compile made a copy of the exact same
    template there, too. So nothing that the file does to the compiler is in it, such as a `@[csimp]` theorem or `implemented_by`,
    and no code of an `unsafe` function. What a fresh compile cannot take is refused: a use of a `partial`, recursive or `@[extern]`
    function of the file, for example. `match` functions have no code of their own and are unfolded. A match with a case for all
    other constructors calls a function that Lean makes for it and marks: the compiler takes the cases from its type and does not
    look at its value. So the mark is set again only if Lean, asked there for the same constructors, makes the same type and value;
    the list of constructors is read from the file's own table, and a wrong one gives another function. A marked function that is not
    in this table, such as `T.b.elim` for a constructor `T.b`, gets no mark and is compiled from its value, like any other.
    Nothing is assumed about whether the loop ends. -/
def whileCopies : Lean.CoreM (List (Lean.Name × Option String)) := do
  let env ← Lean.getEnv
  let table := (Lean.Compiler.LCNF.impureExt.getState env).toList
  let impure := table.map (·.1)
  let templatePrefixOf? (n : Lean.Name) : Option LCNFIngest.LoopTemplate :=
    LCNFIngest.loopTemplates.find? fun t => (t.name ++ `_at_).isPrefixOf n
  -- both names of an entry: ingest reads the second one
  let copies := (table.flatMap fun (n, d) => if n == d.name then [n] else [n, d.name]).eraseDups.filter fun n =>
    (templatePrefixOf? n).isSome && !(n matches .str _ "_boxed")
  if copies.isEmpty then return []
  let all (reason : String) := copies.map (·, some reason)
  if let some problem := IR.ConstFold.misplaced? env then return all s!"copy: {problem}"
  if LCNFIngest.isHydrated env then return all "copy: from a compiled module"
  let mut templateRefusals : List (Lean.Name × Option String) := []
  for t in LCNFIngest.loopTemplates do
    if copies.any fun n => (t.name ++ `_at_).isPrefixOf n then
      templateRefusals := (t.name, ← LCNFIngest.loopRefusal? t) :: templateRefusals
  let refusalForCopy? (n : Lean.Name) : Option String :=
    (templatePrefixOf? n).bind fun t => (templateRefusals.lookup t.name).join
  if copies.all fun n => (refusalForCopy? n).isSome then
    return copies.map fun n => (n, refusalForCopy? n)
  let toolchain ← env.header.moduleNames.filterM (IR.isToolchainModule ·)
  if !toolchain.contains `Init then return all "copy: without `Init`"
  let base ← toolchainOnly env toolchain
  -- what another module declares is not the toolchain's, whatever its name
  let foreign := (env.header.moduleNames.zip env.header.moduleData).foldl (init := ({} : Lean.NameSet)) fun s (m, d) =>
    if toolchain.contains m then s else d.constNames.foldl (·.insert ·) s
  let isStock (n : Lean.Name) := base.contains n && !foreign.contains n
  let shape? (n : Lean.Name) := if Lean.isSparseCasesOn env n then Lean.Meta.getSparseCasesOnInfoCore env n else none
  let installed := SourceRewrite.installedExt.getState env
  let isTakes (n : Lean.Name) := installed.any fun (f, _, ut) => ut && n == SourceRewrite.takesName f
  let isRewriteThm (n : Lean.Name) := installed.any fun (f, thm, _) =>
    thm == n && ((Lean.Compiler.CSimp.ext.getState env).map.find? f).any fun e => e.thmName == n && e.toDeclName == SourceRewrite.fusedName f
  let mut fresh := base
  let mut found : Lean.NameMap (Option String) := {}
  for n in copies do
    if let some r := refusalForCopy? n then
      found := found.insert n (some r)
  for name in impure do
    unless (agreed? env name matches some (.defnInfo { safety := .safe, .. })) do continue
    let reached := ((reachedCopies env name).run {}).2.toList.filter fun n =>
      copies.contains n && isWhileCopy env n && (refusalForCopy? n).isNone
    if reached.all fun n => (found.find? n).any (·.isNone) then continue
    let mut reason := none
    match (localDefinitions env base isStock installed name name).run ({}, #[]) with
    | (.error n, _) => reason := some s!"copy: {name} uses {n}, which is neither the toolchain's nor a safe definition of the file"
    | (.ok _, _, needed) =>
      let compiled : Lean.CoreM _ := do
        for ci in needed do
          -- `base` has none of these names, so an earlier round added the same constant
          if (← Lean.getEnv).contains ci.name then continue
          match ci with
          | .defnInfo d =>
            if let some shape := shape? d.name then
              let own ← Lean.withoutModifyingEnv do
                Lean.getConstInfoDefn (← (Lean.Meta.mkSparseCasesOn shape.indName shape.insterestingCtors).run')
              unless own.levelParams == d.levelParams && own.type == d.type && own.value == d.value do throwError "not what Lean makes"
              Lean.addDecl (.defnDecl d)
              Lean.modifyEnv (Lean.markSparseCasesOn · d.name)
              continue
            let value ← Lean.Core.transform d.value (pre := fun e => do
              let .const n us := e.getAppFn | return .continue
              let some (.defnInfo m) := needed.find? (·.name == n) | return .continue
              if impure.contains n || (shape? n).isSome then return .continue
              return .visit ((m.value.instantiateLevelParams m.levelParams us).beta e.getAppArgs))
            Lean.addDecl (.defnDecl { d with value })
            if let some mark := Lean.Compiler.getInlineAttribute? env d.name then
              Lean.setEnv (← Lean.ofExcept <| Lean.Compiler.setInlineAttribute (← Lean.getEnv) d.name mark)
            if Lean.Compiler.nospecializeAttr.hasTag env d.name then
              Lean.Compiler.nospecializeAttr.setTag d.name
            if let some args := Lean.Compiler.specializeAttr.getParam? env d.name then
              Lean.setEnv (← Lean.ofExcept <| Lean.Compiler.specializeAttr.setParam (← Lean.getEnv) d.name args)
            if isTakes d.name then
              let exported := Lean.exportAttr.ext.getState (← Lean.getEnv)
              for n in [d.name, d.name ++ `_redArg] do
                Lean.setEnv (← Lean.ofExcept (Lean.exportAttr.setParam (← Lean.getEnv) n `taken))
              Lean.Compiler.LCNF.main #[d.name] {}
              Lean.modifyEnv (Lean.exportAttr.ext.setState · exported)
            else if impure.contains d.name then Lean.Compiler.LCNF.main #[d.name] {}
          | .thmInfo t =>
            Lean.addDecl (.thmDecl t)
            if isRewriteThm t.name then Lean.Compiler.CSimp.add t.name .global
          | .inductInfo t =>
            let types ← t.all.mapM fun n => do
              let t ← Lean.ofExcept <| (agreed? env n).elim (.error "no type") .ok
              return { name := n, type := t.type, ctors := (t.inductiveVal!.ctors.filterMap (agreed? env)).map fun c => { name := c.name, type := c.type } : Lean.InductiveType }
            Lean.addDecl (.inductDecl t.levelParams t.numParams types false)
            for n in t.all do
              (Lean.mkCasesOn n).run'
              -- the compiler reads `casesOn` as a `match` whatever it is defined to be
              let mine := (agreed? env (.str n "casesOn")).map fun c => (c.levelParams, c.type, c.value?)
              unless mine == ((← Lean.getEnv).find? (.str n "casesOn")).map fun c => (c.levelParams, c.type, c.value?) do
                throwError "another `casesOn`"
            Lean.compileDecls t.all.toArray
          | _ => throwError "not a definition"
        return (← reachedCode name, ← Lean.getEnv)
      try
        let (((want, made), env'), _) ← compiled.toIO { fileName := "", fileMap := "".toFileMap } { env := fresh }
        fresh := env'
        let (code, names) ← reachedCode name
        if want != code then reason := some s!"copy: {name} compiles to other code"
        else if (names.zip made).any fun (n, m) =>
            let tn := loopTemplateOfCopy? env n
            tn.isSome && tn != loopTemplateOfCopy? env' m then
          reason := some s!"copy: {name} reaches other code under a name of the loop"
      catch _ => reason := some s!"copy: {name} does not compile alone"
    for n in reached do
      if reason.isNone || !found.contains n then found := found.insert n reason
  return copies.map fun n => (n, (found.find? n).getD (some "copy: of no safe definition"))

/-- The names that `whileCopies` accepts. -/
def acceptedCopies : Lean.CoreM (List Lean.Name) :=
  return (← whileCopies).filterMap fun (n, reason) => if reason.isNone then some n else none

/-- Apply the checked square/add lowering to every candidate. A miss keeps the ingested body. -/
def wireCheckedDataflowModule (m : LNIR0.Module) (candidates : List (String × Lean.Expr)) :
    LNIR0.Module × DataflowWireStats :=
  let rec go : List LNIR0.Decl → List LNIR0.Decl × DataflowWireStats
    | [] => ([], { rewritten := 0, fallback := 0 })
    | d :: ds =>
      let (tail, st) := go ds
      match candidates.find? (fun c => c.1 == d.name) with
      | none => (d :: tail, st)
      | some (_, src) =>
        let d' := tryCheckedDataflow d src
        if d'.body != d.body then
          (d' :: tail, { st with rewritten := st.rewritten + 1 })
        else
          (d :: tail, { st with fallback := st.fallback + 1 })
  let (decls, st) := go m.decls
  ({ m with decls := decls }, st)

/-- Classify an already-ingested `LNIR0.Module` under `mode`, returning `(closedModule, receipt)`.
`enableDataflow` is off by default, so the stock path is untouched. Counters are printed
before backend classification and are not `proved` / `compiled`. `facts` takes the decision records of the
passes (`OptFacts`); a later classification of the same build replaces them. -/
def classifyFromIngested (filePath : String) (rawMod : LNIR0.Module)
    (initFallbacks : List (String × String)) (mode : BackendMode)
    (arch : TargetArch := .x86_64) (ltoMode : String := "off")
    (enableDataflow : Bool := false) (dataflowCands : List (String × Lean.Expr) := [])
    (unmark : LNIR0.Module → LNIR0.Module := id) (facts : Option OptFacts.Sink := none) : IO (LNIR0.Module × BackendReceipt) := do
  let optimize := fun m => Transform.Decision.optimizeWith facts.isSome (Transform.unpackLoops m)
  let report (final : LNIR0.Module) (stages : List Transform.Decision.Stage) (unreached : List (String × String))
      (backend : List BackendDeclSummary) : IO Unit :=
    facts.forM fun sink => sink.text.set (OptFacts.text (OptFacts.render filePath final stages unreached backend))
  let (rawMod, dfStats) :=
    if enableDataflow && mode != .lakeLlvm then wireCheckedDataflowModule rawMod dataflowCands
    else (rawMod, { rewritten := 0, fallback := 0 : DataflowWireStats })
  if enableDataflow && mode != .lakeLlvm then
    IO.eprintln s!"[lean-native] dataflow dataflow_rewritten={dfStats.rewritten} dataflow_fallback={dfStats.fallback}"
  match mode with
  | .lakeLlvm =>
    let allNames := rawMod.decls.map (·.name) ++ initFallbacks.map (·.1)
    let summaries := allNames.map fun n =>
      { name := n, proved := false, compiledNative := false, fallbackReason? := some "stock_lake_llvm" : BackendDeclSummary }
    report { rawMod with decls := [] } [] (allNames.map (·, "stock_lake_llvm")) summaries
    let recp0 ← IO.ofExcept (planBackendDispatch .lakeLlvm filePath summaries ltoMode)
    let recp := { recp0 with enableDataflow := enableDataflow, dataflowRewritten := 0, dataflowFallback := 0 }
    return ({ moduleName := filePath, decls := [] }, recp)
  | .lnir =>
    let (optMod, stages) := optimize rawMod
    let pureMod : LNIR0.Module := { optMod with externSigs := [], constReads := [] }
    let allSigs := pureMod.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)
    let localNames := pureMod.decls.map (·.name)
    let resolvesPure (c : String) : Bool :=
      (c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) ||
      localNames.contains c
    let hasValidMain : Bool :=
      match pureMod.decls.find? (·.name == "_lean_main") with
      | some md => md.params.length ≤ 1
      | none => false
    let modOk := hasValidMain && rawMod.constReads.isEmpty && (lowerModuleChecked pureMod arch).isSome
    let mut summaries : List BackendDeclSummary := []
    for (fbName, fbWhy) in initFallbacks do
      summaries := summaries ++ [{ name := fbName, proved := false, compiledNative := false, fallbackReason? := some fbWhy }]
    if !hasValidMain then
      summaries := summaries ++ [{
        name := "_lean_main", proved := false, compiledNative := false,
        fallbackReason? := some "lnir_missing_or_unsupported_main_entry"
      }]
    for d in pureMod.decls do
      let ok := !isInitOrClosedSym d.name && modOk &&
        d.body.callees.all resolvesPure &&
        (lowerDeclToFn allSigs d (externSigs := [])).isSome
      summaries := summaries ++ [{
        name := d.name
        proved := ok
        compiledNative := ok
        fallbackReason? := if ok then none else some "lnir_unsupported_entry_or_construct"
      }]
    report optMod stages initFallbacks summaries
    let recp0 ← IO.ofExcept (planBackendDispatch .lnir filePath summaries ltoMode)
    let recp := { recp0 with enableDataflow := enableDataflow, dataflowRewritten := dfStats.rewritten, dataflowFallback := dfStats.fallback }
    return (pureMod, recp)
  | .hybrid =>
    let (optimized, stages) := optimize rawMod
    let optMod := unmark optimized
    let (closedDecls, allFallbacks) :=
      closeNativeCone arch optMod.externSigs (fun m => (lowerModuleChecked m arch).isSome)
        (optMod.decls.length + 1) optMod.decls initFallbacks
    let closedMod : LNIR0.Module :=
      { moduleName := filePath, decls := closedDecls, externSigs := optMod.externSigs,
        constReads := rawMod.constReads }
    let nativeSummaries := closedDecls.map fun d =>
      { name := d.name, proved := true, compiledNative := true, fallbackReason? := none : BackendDeclSummary }
    let fbSummaries := allFallbacks.map fun (n, r) =>
      { name := n, proved := false, compiledNative := false, fallbackReason? := some r : BackendDeclSummary }
    report optimized stages initFallbacks (nativeSummaries ++ fbSummaries)
    let recp0 ← IO.ofExcept (planBackendDispatch .hybrid filePath (nativeSummaries ++ fbSummaries) ltoMode)
    let recp := { recp0 with enableDataflow := enableDataflow, dataflowRewritten := dfStats.rewritten, dataflowFallback := dfStats.fallback }
    return (closedMod, recp)

/-- `--backend=lnir` refuses a module that imports more than the toolchain's `Init`: `lnirDriverMainC` runs the initializer of
    `Init` and no other. Each module that was loaded must be the toolchain's, not only `Init` itself. -/
def refuseImports (mode : BackendMode) : CoreM Unit := do
  if mode != .lnir then return
  let env ← Lean.getEnv
  let own := compiledModule? env
  let imports := own.elim env.header.imports (env.header.moduleData[·]!.imports)
  let loaded := env.header.moduleNames.filter fun m => !(own.isSome && m == env.mainModule)
  unless imports.all (·.module == `Init) && (← loaded.allM (isToolchainModule ·)) do
    throwError "[lean-native] --backend=lnir standalone driver supports only Init imports"

/-- `--backend=lnir` refuses a module with start-up actions: `lnirDriverMainC` does not run them. -/
def refuseStartup (mode : BackendMode) : CoreM Unit := do
  if mode != .lnir then return
  if let (n, what) :: _ := startupActions (← Lean.getEnv) then
    throwError "[lean-native] --backend=lnir fail-closed: '{n}' has the attribute [{what}], and a program built by this backend runs \
      no start-up actions of its module; `--backend=hybrid` and `--backend=lake-llvm` start a program as stock Lean does"

/-- Ingest the module in the current environment and run `IngestValidate.validateDecl` on every
    declaration. A rejected declaration leaves the module as an `ingest_validate_rejected` fallback,
    so it is never proved or compiled; under `--backend=lnir` (or `strict`) it throws, and so does `refuseStartup` before. `mutate`
    corrupts the ingest output before validation (negative tests only). `loops` are the copies of the `while` loop to let
    through: `acceptedCopies` on the source route, none on the route from a compiled module. -/
def ingestValidatedForMode (filePath : String) (mode : BackendMode) (strict : Bool := false)
    (mutate : LNIR0.Module → LNIR0.Module := id) (pkgPfx : String := "") (loops : List Lean.Name := [])
    (read? : Option LCNFIngest.UserCode := none) : CoreM (LNIR0.Module × List (String × String)) := do
  refuseStartup mode
  let (rawMod, fallbacks, rejected) ←
    IngestValidate.ingestValidatedModule filePath pkgPfx mutate (mode != .lakeLlvm) loops read?
  if (strict || mode == .lnir) && !rejected.isEmpty then
    throwError s!"[lean-native] fail-closed: ingest validation rejected {rejected}"
  return (rawMod, fallbacks)

private def autoPrebuiltOleanEnabled : IO Bool := do
  let v := ((← IO.getEnv "LEAN_NATIVE_USE_PREBUILT_OLEAN").getD "").trimAscii.toString.toLower
  return v == "1" || v == "true"

/-- Try pre-elaborated `.olean` ingestion (prior to `classifyFromIngested` so `.lnir` mode rejections
    still propagate fail-closed), returning `(rawMod, initFallbacks, cOut)`. The
    ingest output passes `ingestValidatedForMode` exactly as on the source route. -/
private def ingestFromOleanRaw (label : String) (modName : Lean.Name) (mode : BackendMode)
    (strict : Bool) (mutate : LNIR0.Module → LNIR0.Module) (validationStarted : IO.Ref Bool)
    (enableDataflow : Bool := false) :
    IO (LNIR0.Module × List (String × String) × String × List (String × Lean.Expr) × Bool) := do
  let emitStockC := mode != .lnir
  let user ← IO.mkRef none
  withImportedOlean modName (before := do user.set (← readUserCode validationStarted)) fun pkgPfx pkg? directImports => do
    let env ← Lean.getEnv
    let rawC ← if emitStockC then Lean.Compiler.LCNF.emitC modName else pure ""
    let fixedC := if emitStockC then rewriteSelfInitInEmitC env modName pkg? directImports rawC else ""
    validationStarted.set true
    refuseImports mode
    let (rawMod, initFallbacks) ← ingestValidatedForMode label mode strict mutate pkgPfx (read? := ← user.get)
    let cands ← if enableDataflow then stockCandidates pkgPfx else pure []
    return (rawMod, initFallbacks, fixedC, cands,
      ← onlyInitAndStd env.header.moduleNames)

/-- Resolve the `.olean` candidate and effective source path for `filePath` / `--from-olean <Mod>`:
    `(candidate module, effective source path, source exists)`. -/
def resolveIngestInput (filePath : String) (fromOlean? : Option Lean.Name) :
    IO (Option Lean.Name × String × Bool) := do
  let autoOlean ← autoPrebuiltOleanEnabled
  let candMod? : Option Lean.Name :=
    match fromOlean? with
    | some m => if m == .anonymous then none else some m
    | none => if autoOlean then moduleNameFromSourcePath? filePath else none
  let effectiveSrcPath : String :=
    if !filePath.isEmpty then filePath
    else match candMod? with
      | some m => sourcePathOfModule m
      | none => ""
  let srcExists ←
    if effectiveSrcPath.isEmpty then pure false
    else (System.FilePath.mk effectiveSrcPath).pathExists
  return (candMod?, effectiveSrcPath, srcExists)

/-- The one `.olean`-or-source input choice shared by `classifyAndEmitSource`, `ingestValidateInput`
    and `Main.withValidatedIngest`. A fresh `.olean` candidate runs
    `onOlean validationStarted label module`, which sets `validationStarted` immediately before
    ingest validation. The source route (`onSource effectiveSrcPath`) is taken after a fresh `.olean`
    only when `onOlean` failed before validation started and the source exists; any exception once
    validation has started propagates, so a validated input is never silently replaced by another. -/
def withIngestInput {α : Type} (filePath : String) (fromOlean? : Option Lean.Name)
    (onOlean : IO.Ref Bool → String → Lean.Name → IO α) (onSource : String → IO α) : IO α := do
  let (candMod?, effectiveSrcPath, srcExists) ← resolveIngestInput filePath fromOlean?
  if let some targetMod := candMod? then
    if (← findFreshOlean? targetMod (if srcExists then some effectiveSrcPath else none)).isSome then
      let label := if !effectiveSrcPath.isEmpty then effectiveSrcPath else targetMod.toString
      let validationStarted ← IO.mkRef false
      try
        return ← onOlean validationStarted label targetMod
      catch e =>
        if !srcExists || (← validationStarted.get) then throw e
    else if !srcExists then
      throw <| IO.userError s!"[lean-native] prebuilt .olean for '{targetMod}' not found (and source '{effectiveSrcPath}' is absent)"
  onSource effectiveSrcPath

/-- Inspect and classify a `.lean` source file or pre-elaborated `--from-olean <Mod>` module under `mode`,
    falling back to `withElaboratedFile` when a candidate `.olean` is absent, stale, or fails before
    validation starts (`withIngestInput`). Both routes run `ingestValidatedForMode`; `strict` makes
    every rejection throw (the CLI default). `inspect` sees what the source route ingested. `ltoMode` is asked for only
    after that: finding the default can take longer than `inspect` needs it. -/
def classifyAndEmitSource (filePath : String) (mode : BackendMode) (arch : TargetArch := .x86_64)
    (ltoMode : IO String := pure "off") (fromOlean? : Option Lean.Name := none) (strict : Bool := false)
    (mutate : LNIR0.Module → LNIR0.Module := id) (enableDataflow : Bool := false)
    (inspect : LNIR0.Module → List (String × String) → String → Lean.CoreM Unit := fun _ _ _ => pure ())
    (facts : Option OptFacts.Sink := none) (rewrites : Option (IO.Ref (List String)) := none) :
    IO (LNIR0.Module × BackendReceipt × String) :=
  withIngestInput filePath fromOlean?
    (fun validationStarted label targetMod => do
      let (rawMod, initFallbacks, cOut, cands, staticRuntime) ←
        ingestFromOleanRaw label targetMod mode strict mutate validationStarted enableDataflow
      let (closedMod, recp) ← classifyFromIngested label rawMod initFallbacks mode arch (← ltoMode)
        enableDataflow cands (facts := facts)
      return (closedMod, { recp with staticRuntime }, cOut))
    fun effectiveSrcPath =>
      withElaboratedFile effectiveSrcPath `Main (rewrites := rewrites) do
        let user ← readUserCode (← IO.mkRef false) -- before every other refusal
        refuseImports mode
        -- Zero-EmitC `--backend=lnir`: no `EmitC` stock C is generated at all (`stockC = ""`).
        let cOut ← if mode == .lnir then pure "" else Lean.Compiler.LCNF.emitC `Main
        let (rawMod, initFallbacks) ←
          ingestValidatedForMode effectiveSrcPath mode strict mutate "" (← acceptedCopies) (some user)
        inspect rawMod initFallbacks cOut
        let cands ← if enableDataflow then stockCandidates "" else pure []
        let (closedMod, recp) ← classifyFromIngested effectiveSrcPath rawMod initFallbacks mode arch (← ltoMode)
          enableDataflow cands (facts := facts)
        let staticRuntime ← onlyInitAndStd (← Lean.getEnv).header.moduleNames
        return (closedMod, { recp with staticRuntime, rewrites := ← rewrites.elim (pure []) (·.get) }, cOut)

/-- The `ingest-check` CLI gate: ingest `filePath` (or `--from-olean <modName>`, choosing the input
    through `withIngestInput` exactly as `classifyAndEmitSource` does) and run
    `IngestValidate.validateDecl` on every declaration, returning
    `(validated decl names, rejected decl names)`. -/
def ingestValidateInput (filePath : String) (fromOlean? : Option Lean.Name := none)
    (modName : Lean.Name := `Main) (mutate : LNIR0.Module → LNIR0.Module := id) :
    IO (List String × List String) := do
  let summarize (r : LNIR0.Module × List (String × String) × List String) : List String × List String :=
    (r.1.decls.map (·.name), r.2.2)
  withIngestInput filePath fromOlean?
    (fun validationStarted label targetMod => do
      let user ← IO.mkRef none
      summarize <$> withImportedOlean targetMod (before := do user.set (← readUserCode validationStarted)) fun pkgPfx _ _ => do
        validationStarted.set true
        IngestValidate.ingestValidatedModule label pkgPfx mutate (read? := ← user.get))
    fun effectiveSrcPath => summarize <$> withElaboratedFile effectiveSrcPath modName
      (do IngestValidate.ingestValidatedModule effectiveSrcPath "" mutate (loops := ← acceptedCopies))

/-- Built-in rejected mutant: declaration `sym` with its last binder renamed to its first binder's name. -/
def dupBinderMutant (sym : String) (m : LNIR0.Module) : LNIR0.Module :=
  { m with decls := m.decls.map fun d =>
      match d.params with
      | p :: _ :: _ => if d.name == sym then { d with params := d.params.dropLast ++ [{ d.params.getLast! with name := p.name }] } else d
      | _ => d }

/-- Built-in rejected mutant fixture for CLI fail-closed checks: `LEAN_NATIVE_INGEST_MUTANT=<sym>`
    applies `dupBinderMutant sym` to the ingest output before validation. Validation still runs on
    the mutated module, so the variable can only add rejections, never admit a declaration. -/
def ingestMutantFromEnv : IO (LNIR0.Module → LNIR0.Module) := do
  match (← IO.getEnv "LEAN_NATIVE_INGEST_MUTANT").getD "" with
  | "" => return id
  | sym => return dupBinderMutant sym

/-- Pick an available C/LLVM compiler (`clang` preferred for `.ll` and ThinLTO; bundled toolchain `clang` checked first). -/
def resolveClangBin (sysroot : System.FilePath) : IO String := do
  let bundled := sysroot / "bin" / "clang"
  if ← bundled.pathExists then return bundled.toString
  for cand in ["clang", "clang-18", "clang-19"] do
    let probe ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {cand}"] }
    if probe.exitCode == 0 && !probe.stdout.trimAscii.isEmpty then
      return probe.stdout.trimAscii.toString
  throw <| IO.userError "[lean-native] clang not found in Lean sysroot or PATH"

def runCheckedCmd (cmd : String) (args : Array String) (input? : Option String := none) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args } input?
  if out.exitCode != 0 then
    throw <| IO.userError s!"[lean-native] command failed ({cmd} {args.toList}): {out.stderr}"
  return out.stdout

/-- Runs `a` and `b` at the same time and waits for both, also when one fails. So no command still writes a file when this
    returns. An error of `a` is thrown. One of `b` is only returned: the caller first does what came between `a` and `b`
    when they ran one after the other, so that the same error is reported and the same files are written as then. -/
def together {α β : Type} (a : IO α) (b : IO β) : IO (α × Except IO.Error β) := do
  let first ← IO.asTask a .dedicated
  let second ← b.toBaseIO
  let first ← IO.wait first
  return (← ofExcept first, second)

/-- The flags of an object that holds machine code, which is checked, and bitcode, which the linker uses. -/
def fatLtoFlags : Array String := #["-flto=thin", "-ffat-lto-objects"]

/-- The folder this process began in. The source file can leave it while it is elaborated (`IO.Process.setCurrentDir`),
    but a relative `TMPDIR` or toolchain path of the command line means this one. -/
initialize startDir : System.FilePath ← try IO.currentDir catch _ => pure "."

/-- Whether `clang` writes such objects and links them with an LLD that reads the bitcode. Found by doing it: `main` calls
    `lean_native_probe`, which another file defines. In machine code that call keeps the function in the program, whatever
    the linker drops; only a link of the bitcode can inline it and then drop the function. So this also sees what the
    environment changes (`CCC_OVERRIDE_OPTIONS`), and GNU `ld` refuses the option. All paths and both commands start from
    `startDir`, so another thread may change the process's folder meanwhile. If it removes or renames `startDir` itself, the
    answer can be `false`. -/
def fatLtoLinks (clang : String) (extra : Array String := #[]) : IO Bool := do
  try
    -- not `IO.FS.createTempDir`, which takes a relative `TMPDIR` from the folder the process is in now
    let tmp := ((← IO.getEnv "TMPDIR").filter (!·.isEmpty)).getD "/tmp"
    let dir := startDir / tmp / s!"lean-native-probe-{← IO.Process.getPID}-{← IO.monoNanosNow}"
    IO.FS.createDir dir
    try
      IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
      let callee := (dir / "callee.c").toString
      let caller := (dir / "caller.c").toString
      IO.FS.writeFile callee "int lean_native_probe(void) { return 0; }\n"
      IO.FS.writeFile caller "int lean_native_probe(void);\nint main(void) { return lean_native_probe(); }\n"
      let exe := (dir / "probe").toString
      let out ← IO.Process.output { cwd := startDir, cmd := clang, args :=
        fatLtoFlags ++ #["-O3", "-ffunction-sections", "-Wl,--fat-lto-objects", "-Wl,--gc-sections"] ++ extra ++
          #[callee, caller, "-o", exe] }
      if out.exitCode != 0 then return false
      let nm ← IO.Process.output { cwd := startDir, cmd := "nm", args := #[exe] }
      if nm.exitCode != 0 then return false
      let syms := parseNmSymbols nm.stdout false
      return syms.any (·.2 == "main") && !syms.any (·.2 == "lean_native_probe")
    finally IO.FS.removeDirAll dir
  catch _ => return false

initialize bundledFatLto : IO.Ref (Option (Task (Except IO.Error Bool))) ← IO.mkRef none

/-- The test of the toolchain's bundled `clang` for `canFatLto`, once in a process and in its own thread.
    Two threads that call this at the same moment may both test; the answer is the same, and `build-exe` never does that. -/
def startFatLto : IO (Task (Except IO.Error Bool)) := do
  if let some started ← bundledFatLto.get then return started
  let test ← IO.asTask (prio := .dedicated) do
    let bundled := startDir / (← resolveLeanSysroot startDir) / "bin" / "clang"
    if ← bundled.pathExists then fatLtoLinks bundled.toString else pure false
  bundledFatLto.set (some test)
  return test

/-- Whether this process may run on one core only, on Linux. Work beside other work then only costs time.
    A limit by quota (cgroup `cpu.max`) is not seen: with a quota of one core the early start gains nothing. -/
def onOneCore : IO Bool := do
  try return (← IO.FS.lines "/proc/self/status").any fun line =>
    line.startsWith "Cpus_allowed_list:" && !line.any fun c => c == '-' || c == ','
  catch _ => return false

/-- Waits for the test if it was started. The end of `main` does that too, but `IO.Process.exit` does not, and then the
    test would leave its temporary folder behind. -/
def waitFatLto : IO Unit := do
  if let some started ← bundledFatLto.get then let _ ← IO.wait started

/-- Whether this build can optimize `stock.o` together with `lnir.o`: with the toolchain's bundled `clang`, which
    `resolveClangBin` takes when it is there, outside macOS, if `fatLtoLinks`. Other compilers are not tested. -/
def canFatLto (arch : TargetArch) : IO Bool := do
  if arch.isDarwin then return false
  ofExcept (← IO.wait (← startFatLto))

/-- `build-exe --lto` when none is given: `thin` for a hybrid build from source where `canFatLto`. `off` for
    `--backend=lnir` (`validate_artifact.py` compares its bytes), `--from-olean` and a replaced kernel
    (`runKernelInstall`). `--dataflow-workers` never uses LTO; a refused one is the build without that option. -/
def defaultLtoMode (mode : BackendMode) (arch : TargetArch) (fromOlean : Bool) : IO String := do
  if mode != .hybrid || fromOlean then return "off"
  return if ← canFatLto arch then "thin" else "off"

/-- What the stage-4 policy digest records as the LTO mode: it also says whether `stock.o` took part. -/
def policyLtoMode (mode : BackendMode) (ltoMode : String) (arch : TargetArch) : IO String := do
  if ltoMode != "thin" || mode == .lnir then return ltoMode
  return if ← canFatLto arch then "thin+stock" else ltoMode

/-- The symbols that `nm args` reports for the machine code of `obj`. From a fat LTO object a relocatable link
    without `--fat-lto-objects` first drops the bitcode: GNU `nm` with LLVM's linker plugin installed reads the bitcode
    instead, and if the plugin is older than `clang` it reports no symbols and exits with 0. Every object checked here
    defines a symbol, so an empty list of defined symbols is an error. -/
def machineSymbols (clang obj : String) (fatLto : Bool) (isDarwin : Bool) : IO (List (String × String)) := do
  let obj' := if fatLto then obj ++ ".nolto.o" else obj
  if fatLto then
    let _ ← runCheckedCmd clang #["-r", "-nostdlib", obj, "-o", obj']
  let syms := parseNmSymbols (← runCheckedCmd "nm" (if isDarwin then #["-g", obj'] else #[obj'])) isDarwin
  if !syms.any (fun (ty, _) => ty != "U" && ty != "u" && ty != "w" && ty != "v") then
    throw <| IO.userError s!"[lean-native] nm verification failed: no defined symbol in {obj}"
  return syms

/-- Link `args` (options, objects and `-o`) with the Lean runtime. `leanc` links it from the static
    libraries, as Lake does for stock programs. `static` is false for a program whose import closure has
    a toolchain module outside `Init` and `Std`, or one of unknown origin: it keeps the shared library, where compiled code of
    `Lean` is found by symbol name (the static link drops it). So do macOS and a toolchain without the
    bundled `clang` or static libraries. -/
def linkWithLeanRuntime (sysroot : System.FilePath) (clangBin : String) (arch : TargetArch) (static : Bool)
    (args : Array String) : IO Unit := do
  let libDir := sysroot / "lib" / "lean"
  let bundled := clangBin == (sysroot / "bin" / "clang").toString
  let leanc? ← if static && !arch.isDarwin && bundled then staticLeanc? sysroot else pure none
  -- `libleanshared` does not hold `Lake`.
  let lake := if !arch.isDarwin && (← present (libDir / "libLake_shared.so")) then
    #["-Wl,--as-needed", "-lLake_shared", "-Wl,--no-as-needed"] else #[]
  let sharedArgs := args ++ #[s!"-L{libDir}", s!"-Wl,-rpath,{libDir}"] ++ lake ++
    #["-lleanshared", "-lm", "-lpthread", "-ldl"]
  let spawn ← match leanc? with
    | some leanc => cleanLinkArgs leanc.toString args
    | none =>
      if bundled && !arch.isDarwin then cleanLinkArgs clangBin sharedArgs
      -- A `clang` from outside the toolchain may need the caller's environment.
      else pure { cmd := clangBin, args := sharedArgs }
  let out ← IO.Process.output spawn
  if out.exitCode != 0 then
    throw <| IO.userError s!"[lean-native] command failed ({spawn.cmd} {spawn.args.toList}): {out.stderr}"

/-- Zero-EmitC `--backend=lnir` process entry (`driver_main.c`). Initializes the Lean runtime
    directly (`lean_initialize_runtime_module` + `initialize_Init(1)` — no `initialize_Main` from a
    stock `EmitC` `main.c`), then hands control to `lean_run_main(&run_main, argc, argv)` where the
    `run_main` shim invokes the natively-lowered `_lean_main` in `lnir.o` (building its `List String`
    argument as `lean_alloc_ctor(1,2,0)` nodes of `lean_mk_string(argv[i])` when the ingested `main`
    takes 1 parameter). `main` returns `(int)lean_unbox_uint32(lean_io_result_get_value(res))`: the
    exact `UInt32` exit code for `IO UInt32`, and `0` for `IO Unit` (`Unit.unit` is `lean_box(0)`). -/
def lnirDriverMainC (arityOne : Bool) : String :=
  let mainDecl : String :=
    if arityOne then "extern lean_object * _lean_main(lean_object * args);\n"
    else "extern lean_object * _lean_main(void);\n"
  let runMain : String :=
    if arityOne then
      "static lean_object * run_main(int argc, char ** argv) {\n" ++
      "  lean_object * lst = lean_box(0);\n" ++
      "  int i = argc;\n" ++
      "  while (i > 1) {\n" ++
      "    lean_object * node;\n" ++
      "    i--;\n" ++
      "    node = lean_alloc_ctor(1, 2, 0);\n" ++
      "    lean_ctor_set(node, 0, lean_mk_string(argv[i]));\n" ++
      "    lean_ctor_set(node, 1, lst);\n" ++
      "    lst = node;\n" ++
      "  }\n" ++
      "  return _lean_main(lst);\n" ++
      "}\n"
    else
      "static lean_object * run_main(int argc, char ** argv) {\n" ++
      "  (void)argc;\n" ++
      "  (void)argv;\n" ++
      "  return _lean_main();\n" ++
      "}\n"
  let runRes : String :=
    "  lean_object * mres = lean_run_main(&run_main, argc, argv);\n" ++
    "  lean_finalize_task_manager();\n" ++
    "  if (lean_io_result_is_ok(mres)) {\n" ++
    "    int code = (int)lean_unbox_uint32(lean_io_result_get_value(mres));\n" ++
    "    lean_dec_ref(mres);\n" ++
    "    return code;\n" ++
    "  }\n" ++
    "  lean_io_result_show_error(mres);\n" ++
    "  lean_dec_ref(mres);\n" ++
    "  return 1;\n"
  "#include <lean/lean.h>\n" ++
  "extern void lean_initialize_runtime_module(void);\n" ++
  "extern void lean_io_mark_end_initialization(void);\n" ++
  "extern void lean_init_task_manager(void);\n" ++
  "extern void lean_finalize_task_manager(void);\n" ++
  "extern lean_object * initialize_Init(uint8_t builtin);\n" ++
  mainDecl ++
  "char ** lean_setup_args(int argc, char ** argv);\n" ++
  runMain ++
  "int main(int argc, char ** argv) {\n" ++
  "  argv = lean_setup_args(argc, argv);\n" ++
  "  lean_initialize_runtime_module();\n" ++
  "  lean_object * res = initialize_Init(1);\n" ++
  "  lean_io_mark_end_initialization();\n" ++
  "  if (!lean_io_result_is_ok(res)) {\n" ++
  "    lean_io_result_show_error(res);\n" ++
  "    lean_dec_ref(res);\n" ++
  "    lean_finalize_task_manager();\n" ++
  "    return 1;\n" ++
  "  }\n" ++
  "  lean_dec_ref(res);\n" ++
  "  lean_init_task_manager();\n" ++
  runRes ++
  "}\n"

/-- Extract the emitted module initializer `LEAN_EXPORT lean_object* initialize_<Mod>(uint8_t ...)`
    from `stock.c`, defaulting to `"initialize_Main"`. -/
def extractModuleInitSym (stockC : String) : String :=
  let hits := (stockC.splitOn "\n").filterMap fun line =>
    match extractExportedDefSym? line with
    | some sym => if sym.startsWith "initialize_" then some sym else none
    | none => none
  hits.getLastD "initialize_Main"

/-- Compile the runtime shims to bitcode without optimising them on their own (`optFlag` only records the level):
a shim is optimised once, in its caller, like a `static inline` function of `lean.h` in stock's C. In the memory model of the
LLVM text (`ByteMem`) a load sees every store to its bytes, so clang may not assume that accesses of different C types do
not overlap. -/
def runtimeBitcodeArgs (optFlag : String) : Array String :=
  #["-c", "-emit-llvm", optFlag, "-fno-strict-aliasing", "-Xclang", "-disable-llvm-passes"]

/-- Compile the generated module `ll` together with the runtime's bitcode `rtBc` to the object `out`. Both are linked into
an empty C file. With the module itself as the input clang marks every function of the runtime `convergent`, as for a GPU
that runs threads in step: it knows no language options for LLVM text. That is not true of the Lean runtime, and LLVM then
does not thread a known test past a call. Of the runtime only what the module uses is linked, with internal linkage.
The result is the arguments of the last command, the one that made `out`. -/
def compileWithRuntime (clangBin optFlag : String) (ltoFlags : Array String) (workDir : System.FilePath)
    (ll rtBc out : String) (cpuFlags : Array String := #[]) : IO (Array String) := do
  let bc := (workDir / "lnir.bc").toString
  -- bitcode records the name of its source, so with LTO it must not be in the temporary directory
  let empty := if ltoFlags.isEmpty then (workDir / "empty.c").toString else "/dev/null"
  if ltoFlags.isEmpty then IO.FS.writeFile empty ""
  let _ ← runCheckedCmd clangBin (#["-c", "-emit-llvm", optFlag] ++ cpuFlags ++
    #["-Xclang", "-disable-llvm-passes", "-x", "ir", ll, "-o", bc])
  let args := #["-c", optFlag] ++ cpuFlags ++ #["-Xclang", "-mlink-bitcode-file", "-Xclang", bc,
    "-Xclang", "-mlink-builtin-bitcode", "-Xclang", rtBc, "-x", "c", empty, "-o", out] ++ ltoFlags
  let _ ← runCheckedCmd clangBin args
  return args

/-- Compile the generated module `ll` to `obj`. The runtime `rtSrc` is linked as bitcode into `obj`: shims are inlined, and `obj`
defines the others, so no separate `lean_native_rt.o` is linked. The result is the last command. -/
def compileGenerated (clangBin optFlag : String) (rtSrc : System.FilePath) (ltoFlags cFlags cpuFlags : Array String)
    (workDir : System.FilePath) (ll obj : String) : IO (Array String) := do
  let rtBc := (workDir / "lean_native_rt.bc").toString
  let _ ← runCheckedCmd clangBin (runtimeBitcodeArgs optFlag ++ cFlags ++ #[rtSrc.toString, "-o", rtBc])
  compileWithRuntime clangBin optFlag ltoFlags workDir ll rtBc obj cpuFlags

/-- Compile and link an already-classified `(nativeMod, receipt, stockC)` bundle to a native binary at `outBin`. With `cpu?`
    all of it, the runtime included, is compiled for that processor. `linked` runs once, when the program is linked. With
    `remarksOut` clang runs again for its remarks after that. -/
def buildExecutableFromClassified (nativeMod : LNIR0.Module) (receipt : BackendReceipt)
    (stockC outBin : String) (arch : TargetArch := TargetArch.hostDefault)
    (optFlag : String := "-O3") (ltoMode : String := "off")
    (preEmittedLLVM? : Option String := none)
    (seeLinkInputs : Array String → IO Unit := fun _ => pure ()) (cpu? : Option CpuLevel.Cpu := none)
    (remarksOut : Option OptFacts.Sink := none) (linked : IO Unit := pure ()) :
    IO (LNIR0.Module × String × BackendReceipt) := do
  if ltoMode != "off" && ltoMode != "thin" then
    throw <| IO.userError s!"[lean-native] invalid --lto value '{ltoMode}' (expected 'off' or 'thin')"
  -- `--opt` also reaches the link: any other option could change what is linked.
  unless ["-O0", "-O1", "-O2", "-O3", "-Os", "-Oz"].contains optFlag do
    throw <| IO.userError s!"[lean-native] invalid --opt value '{optFlag}' (expected -O0, -O1, -O2, -O3, -Os or -Oz)"
  let sysroot ← resolveLeanSysroot
  let clangBin ← resolveClangBin sysroot
  let includeDir := (sysroot / "include").toString
  let clangBuiltinInc := sysroot / "include" / "clang"
  -- `-DNDEBUG` as in Lake's default `release` build: without it `<lean/lean.h>` compiles its internal
  -- assertions into every shim and generated function, and drops `LEAN_ALWAYS_INLINE`.
  let cpuFlags := cpu?.elim #[] (·.compileFlags)
  let cFlags : Array String := cpuFlags ++ #["-DNDEBUG", "-I", includeDir] ++
    if clangBin == (sysroot / "bin" / "clang").toString && (← clangBuiltinInc.pathExists) then
      #["-isystem", clangBuiltinInc.toString]
    else #[]
  -- With `--lto=thin` and `fatLto`, `stock.o` is optimized together with `lnir.o`, so small functions are inlined
  -- between stock C and native code. Otherwise only `lnir.o` is bitcode.
  let fatLto ← if ltoMode == "thin" then canFatLto arch else pure false
  let nonce ← IO.monoNanosNow
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let workDir := System.FilePath.mk s!"{tmpBase}/lean-native-build-{nonce}"
  IO.FS.createDirAll workDir
  try
    let overriddenNames := nativeMod.decls.map (·.name)
    let stockCPath := (workDir / "stock.c").toString
    let mainWrapperPath := (workDir / "driver_main.c").toString
    let stockObj := (workDir / "stock.o").toString
    let mainObj := (workDir / "driver_main.o").toString
    let llOutPath := s!"{outBin}.lnir.ll"
    let mut linkInputs : Array String := #[]
    let mut stockHasMain := false
    -- compiles `linkInputs`
    let mut compileStock : IO Unit := pure ()
    -- `--clang-remarks`: the commands that made the machine code of the program
    let mut compiles : List (Array String) := []
    if receipt.mode == .lnir then
      -- Zero-EmitC `--backend=lnir`: neither `stock.c` nor `stock.o` is emitted or compiled. The
      -- stock entry `_lean_main` lowered natively (see `classifyFromIngested`), so `driver_main.c`
      -- initializes the Lean runtime directly (`initialize_Init(1)`, no `initialize_Main`) and
      -- dispatches `_lean_main` in `lnir.o` through `lean_run_main`.
      let arityOne ←
        match nativeMod.decls.find? (fun d => d.name == "_lean_main") with
        | some md =>
          if md.params.length == 1 then pure true
          else if md.params.length == 0 then pure false
          else throw <| IO.userError "[lean-native] --backend=lnir requires _lean_main with arity 0 or 1"
        | none => throw <| IO.userError "[lean-native] --backend=lnir requires compiled native _lean_main"
      IO.FS.writeFile mainWrapperPath (lnirDriverMainC arityOne)
      compileStock := discard <| runCheckedCmd clangBin (#["-c", optFlag] ++ cFlags ++ #[mainWrapperPath, "-o", mainObj])
      linkInputs := #[mainObj]
    else
      let effectiveStockC := stripOverriddenCDefs stockC overriddenNames ++
        constReadWrappers nativeMod
      let initSym := extractModuleInitSym effectiveStockC
      IO.FS.writeFile stockCPath effectiveStockC
      IO.FS.writeFile mainWrapperPath (
        "#include <lean/lean.h>\n" ++
        "extern void lean_initialize_runtime_module(void);\n" ++
        "extern void lean_initialize(void);\n" ++
        "extern void lean_io_mark_end_initialization(void);\n" ++
        "extern void lean_init_task_manager(void);\n" ++
        "extern void lean_finalize_task_manager(void);\n" ++
        s!"extern lean_object * {initSym}(uint8_t builtin);\n" ++
        "extern lean_object * _lean_main(void);\n" ++
        "char ** lean_setup_args(int argc, char ** argv);\n" ++
        "int main(int argc, char ** argv) {\n" ++
        "  argv = lean_setup_args(argc, argv);\n" ++
        "  lean_initialize_runtime_module();\n" ++
        "  lean_set_panic_messages(false);\n" ++
        s!"  lean_object * res = {initSym}(1);\n" ++
        "  lean_io_mark_end_initialization();\n" ++
        "  if (lean_io_result_is_ok(res)) {\n" ++
        "    lean_dec_ref(res);\n" ++
        "    lean_init_task_manager();\n" ++
        "    res = _lean_main();\n" ++
        "  }\n" ++
        "  lean_finalize_task_manager();\n" ++
        "  if (lean_io_result_is_ok(res)) {\n" ++
        "    lean_dec_ref(res);\n" ++
        "    return 0;\n" ++
        "  } else {\n" ++
        "    lean_io_result_show_error(res);\n" ++
        "    lean_dec_ref(res);\n" ++
        "    return 1;\n" ++
        "  }\n" ++
        "}\n"
      )
      let hasMain := (effectiveStockC.splitOn "\nint main(").length > 1 || effectiveStockC.startsWith "int main("
      stockHasMain := hasMain
      -- bitcode records the name of its source: from stdin it is the same in every build
      let (stockSrc, stdin?) ← if fatLto then pure (#["-x", "c", "-"], some (← IO.FS.readFile stockCPath))
        else pure (#[stockCPath], none)
      let stockArgs := #["-c", optFlag] ++ (if fatLto then fatLtoFlags else #[]) ++ cFlags ++ stockSrc ++ #["-o", stockObj]
      compileStock := do
        let _ ← runCheckedCmd clangBin stockArgs stdin?
        if !hasMain then
          let _ ← runCheckedCmd clangBin (#["-c", optFlag] ++ cFlags ++ #[mainWrapperPath, "-o", mainObj])
      unless fatLto do compiles := [stockArgs]
      linkInputs := if stockHasMain then #[stockObj] else #[mainObj, stockObj]

    let ltoFlags : Array String := if fatLto then fatLtoFlags else if ltoMode == "thin" then #["-flto=thin"] else #[]

    if nativeMod.decls.isEmpty then compileStock
    else
      let emitText : IO String := match preEmittedLLVM? with
        | some txt => pure txt
        | none => do
          let some txt := LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? nativeMod arch
            | throw <| IO.userError "[lean-native] verified LLVMLower failed on closed native cone"
          pure txt
      let lnirObj := (workDir / "lnir.o").toString
      -- clang reads the text here, not beside the program, where it is written only once `stock.o` is compiled. The program's
      -- symbol table can hold the file's name, so that stays the same.
      let llDir := workDir / "text"
      let ll := llDir / ((System.FilePath.mk llOutPath).fileName.getD "lnir.ll")
      let (_, native) ← together compileStock do
        let llText ← emitText
        let compiled ← (do
          let rtSrc ← resolveRuntimeCPath
          IO.FS.createDirAll llDir
          IO.FS.writeFile ll llText
          return (rtSrc, ← compileGenerated clangBin optFlag rtSrc ltoFlags cFlags cpuFlags workDir ll.toString lnirObj) : IO _).toBaseIO
        return (llText, compiled)
      -- Written only here: when `stock.o` fails, the text of an earlier build stays beside its program.
      let (llText, compiled) ← ofExcept native
      IO.FS.writeFile llOutPath llText
      let (rtSrc, lnirArgs) ← ofExcept compiled
      if ltoMode == "off" then compiles := compiles ++ [lnirArgs]
      -- Symbols are read from machine code. An object that is only bitcode is checked through a second compile.
      let checkObj := if ltoMode == "thin" && !fatLto then (workDir / "lnir.check.o").toString else lnirObj
      if checkObj != lnirObj then
        discard <| compileGenerated clangBin optFlag rtSrc #[] cFlags cpuFlags workDir ll.toString checkObj
      -- Verify exact token-level `nm` symbols: `stock.o` keeps 0 overridden definitions and neither
      -- defines nor calls a runtime shim (hybrid only), and `lnir.o` defines every native decl as `T` with 0
      -- init/closed symbols leaked.
      let (stockSyms, lnirSyms) ← together
        (if receipt.mode == .lnir then pure [] else machineSymbols clangBin stockObj fatLto arch.isDarwin)
        (machineSymbols clangBin checkObj fatLto arch.isDarwin)
      if receipt.mode != .lnir then
        -- Only the program itself can bring such a name into `stock.o`. `shimSymbolCollision?` finds most of
        -- them earlier; this check sees every one that the linker would bind to a shim.
        if let some (_, sym) := stockSyms.find? (·.2.startsWith "lean_native_rt_") then
          throw <| IO.userError s!"[lean-native] fail-closed: export symbol collision on '{sym}': the program's \
            C code names it and names with the prefix lean_native_rt_ belong to the lean-native runtime; rename the symbol"
        for d in nativeMod.decls do
          if stockSyms.any (fun (ty, s) => ty != "U" && ty != "u" && s == d.name) then
            throw <| IO.userError s!"[lean-native] stock.o still defines overridden symbol {d.name}"
      let lnirSyms ← ofExcept lnirSyms
      for d in nativeMod.decls do
        if !lnirSyms.any (fun (ty, s) => ty == "T" && s == d.name) then
          throw <| IO.userError s!"[lean-native] nm verification failed: expected exact T symbol {d.name} in lnir.o"
      for (ty, s) in lnirSyms do
        if ty != "U" && ty != "u" && isInitOrClosedSym s then
          throw <| IO.userError s!"[lean-native] forbidden init/closed symbol {s} leaked into lnir.o"
      if receipt.mode == .lnir then
        for (ty, s) in lnirSyms do
          if ["U", "u", "w", "v"].contains ty && s.startsWith "l_" then
            throw <| IO.userError s!"[lean-native] --backend=lnir lnir.o references external stock-EmitC Lean symbol {s}"
      linkInputs :=
        if receipt.mode == .lnir then #[mainObj, lnirObj]
        else (if stockHasMain then #[] else #[mainObj]) ++ #[lnirObj, stockObj]

    seeLinkInputs linkInputs
    if let some note := cpu?.bind (·.note?) then
      let (noteText, noteObj) := ((workDir / "cpu.ll").toString, (workDir / "cpu.o").toString)
      IO.FS.writeFile noteText note
      let _ ← runCheckedCmd clangBin #["-c", "-x", "ir", noteText, "-o", noteObj]
      linkInputs := linkInputs.push noteObj
    let cpuLinkFlags := cpu?.elim #[] (·.linkFlags (ltoMode == "thin"))
    let fatFlags := if fatLto then #["-Wl,--fat-lto-objects"] else #[]
    let link := linkWithLeanRuntime sysroot clangBin arch receipt.staticRuntime
    let linkArgs := #[optFlag] ++ cpuLinkFlags ++ ltoFlags ++ fatFlags ++ linkInputs ++ #["-o", outBin]
    link linkArgs
    linked
    remarksOut.forM fun sink => do
      let mut remarks ← compiles.flatMapM (ClangRemarks.collect (fun args => discard <| runCheckedCmd clangBin args) · false)
      -- with ThinLTO the loops are vectorized in the link. Without `fatLto` only `lnir.o` is bitcode, and with no native
      -- function there is none: then the link has nothing to say, and `compiles` has all
      if ltoMode == "thin" && (fatLto || !nativeMod.decls.isEmpty) then remarks := remarks ++ (← ClangRemarks.collect link linkArgs true)
      let lean := overriddenNames ++ (stockC.splitOn "\n").filterMap extractExportedDefSym?
      sink.text.set (ClangRemarks.text receipt.moduleName ltoMode lean remarks)
    return (nativeMod, llOutPath, receipt)
  finally
    match ← IO.getEnv "LEAN_NATIVE_KEEP_WORK_DIR" with | some d => try IO.FS.rename workDir d catch _ => pure () | none => try IO.FS.removeDirAll workDir catch _ => pure ()

/-- Compile and link a `.lean` source file (or `--from-olean <Mod>`) to a native binary at `outBin` under `mode`. -/
def buildExecutable (filePath outBin : String) (mode : BackendMode)
    (arch : TargetArch := TargetArch.hostDefault) (optFlag : String := "-O3")
    (ltoMode : String := "off") (fromOlean? : Option Lean.Name := none) (strict : Bool := false)
    (enableDataflow : Bool := false) :
    IO (LNIR0.Module × String × BackendReceipt) := do
  let (nativeMod, receipt, stockC) ← classifyAndEmitSource filePath mode arch (pure ltoMode) fromOlean? strict
    (enableDataflow := enableDataflow)
  buildExecutableFromClassified nativeMod receipt stockC outBin arch optFlag ltoMode

end LeanNative.Driver.BuildExe
