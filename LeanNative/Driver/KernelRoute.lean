import LeanNative.Driver.KernelBase
import LeanNative.Driver.KernelOffer

/-! # One function of the program replaced by a proved kernel

Two processes, because the one that decides runs no code of the program:
1. `build-exe` elaborates the source once and looks for an offer (`KernelOffer`). It writes the program and the theorem
   as two `.olean` files, and a table with their digests, the module it has ingested and stock's C text, and starts
2. `kernel-install`, which enables no initializer. It has the gate accept the theorem on private copies of these files,
   installs `lower f k` for the `k` the gate decoded, links, and writes the receipt.

The module comes from 1 and is not ingested again from the `.olean`: that file holds the code from before closed terms
are extracted, and going on from there gives another program around the kernel than the ordinary build.
So 2 does not authenticate the program: the proof is about the function in the hashed `.olean`, and it authorizes a
replacement in another artifact, the module and C text of 1. Nothing compares the two; the receipt says so.
2 links in a directory of its own and marks its work as done before it moves or writes any output that was asked for. A
refusal, an error or a signal before the mark leaves no output, and 1 goes on with the ordinary build. After the mark the
build is that of 2: an error in writing the outputs is the error of `build-exe`, as in the ordinary build. -/

namespace LeanNative.Driver.KernelRoute
open Lean LeanNative.IR LeanNative.Replace

abbrev offFlag := "--no-kernel"

instance : ToJson (BitVec 64) := ⟨fun b => toJson b.toNat⟩
instance : FromJson (BitVec 64) := ⟨fun j => do
  let n : Nat ← fromJson? j
  if n < 2 ^ 64 then return .ofNat 64 n else throw "no word"⟩
deriving instance ToJson, FromJson for ScalarTy, LNIRType, LNIR0.Lit, LNIR0.PrimOp, LNIR0.GuardCond, LNIR0.Param
deriving instance ToJson, FromJson for LNIR0.Alt
deriving instance ToJson, FromJson for LNIR0.Code
deriving instance ToJson, FromJson for LNIR0.Decl, LNIR0.Module

/-- The program as the ordinary build has it. -/
structure Program where
  module : LNIR0.Module
  fallbacks : List (String × String)
  stockC : String
  staticRuntime : Bool := false
  deriving ToJson, FromJson

/-- What `build-exe` hands to `kernel-install`: names, the digests of the two files, and the program. -/
structure Table where
  fn : String
  thm : String
  main : String
  proof : String
  program : Program
  deriving ToJson, FromJson

def tableFile := "table.json"
def refusalFile := "refusal"
/-- The mark: everything that can refuse the kernel is behind, and publishing begins. -/
def doneFile := "installed"
/-- Where 2 leaves the working directory if `LEAN_NATIVE_KEEP_WORK_DIR` asks for it. -/
def keepVar := "LEAN_NATIVE_KEEP_WORK_DIR"
def proofModule : Name := `KernelProof
def theoremName : Name := `KernelProof.equation

/-- The library this compiler was built with. -/
def libDir : IO System.FilePath := do
  let some build := (← IO.appPath).parent >>= (·.parent) | throw (.userError "no library beside the compiler")
  return build / "lib" / "lean"

/-! ## 1. In the process that elaborated the source -/

/-- Writes the module as elaborated, and a module that proves the equation. -/
def writeTable (dir : System.FilePath) (o : KernelOffer.Offer) (program : Program) : CoreM Unit := do
  let (main, proof) := (dir / "Main.olean", dir / "KernelProof.olean")
  writeModule (← getEnv) main
  let arts : NameMap ImportArtifacts := NameMap.insert {} `Main (.ofArrays #[#[main]])
  let arts := arts.insert Gate.kernelMod (.ofArrays #[#[(← libDir) / (Gate.kernelRel ++ ".olean")]])
  let env ← importModules (arts := arts) (loadExts := false) #[{ module := `Main }, { module := Gate.kernelMod }] {}
  -- checked here to stop early, and with a small part of the usual limit: a true equation needs no step of the loop, a
  -- false one can run it; the gate asks the kernel again
  let env ← match env.addDeclCore (Core.getMaxHeartbeats {} / 20).toUSize defaultMaxRecDepth.toUSize (.thmDecl
      { name := theoremName, levelParams := [], type := o.statement, value := o.proof }) none with
    | .ok env => pure env
    | .error _ => throwError "no proof"
  writeModule (env.setMainModule proofModule) proof
  let ds ← Gate.digests #[main, proof]
  let table : Table := { fn := toString o.fn, thm := toString theoremName, main := ds[0]!, proof := ds[1]!, program }
  IO.FS.writeFile (dir / tableFile) (toJson table).compress

/-- Whether there is a file. `System.FilePath.pathExists` answers `false` for every error; here an error that leaves the
    question open stays an error. -/
def present (p : System.FilePath) : IO Bool := do
  match ← p.metadata.toBaseIO with
  | .ok _ => return true
  | .error (.noFileOrDirectory ..) => return false
  | .error e => throw e

/-- After `kernel-install`. `.ok`: the mark is there, so the kernel stays, whether or not the output of `kernel-install`
    could be read. An outcome that is not known counts as this, with the error: the outputs may be written already. -/
def outcome (dir : System.FilePath) (ended : Except IO.Error IO.Process.Output) :
    IO (Except String (Except IO.Error IO.Process.Output)) := do
  match ← (present (dir / doneFile)).toBaseIO with
  | .error e => return .ok (.error e)
  | .ok true => return .ok ended
  | .ok false =>
    let _ ← EIO.ofExcept ended
    return .error (← try IO.FS.readFile (dir / refusalFile) catch _ => pure "kernel-install failed")

/-- Runs `act` with a new directory `stage`. One that was there before is an error and is not touched. -/
def withStage {α} (stage : System.FilePath) (act : CoreM α) : CoreM α := do
  IO.FS.createDir stage
  try act finally try IO.FS.removeDirAll stage catch _ => pure ()

/-- Tries the replacement in the program just ingested, for the executable `outBin`. An exit code: the build with the kernel
    is over, and `build-exe` ends with it. Otherwise the reason why the caller goes on as if nothing had been tried: no error
    leaves here before the kernel stays, no output was touched, and the steps of the search are not counted. Once it stays,
    an error is an error of the build. -/
def attempt (args : List String) (outBin : String) (program : Program) : CoreM (Except String UInt32) := do
  let steps ← IO.getNumHeartbeats
  try withCurrHeartbeats do
    let o ← match ← tryCatchRuntimeEx (KernelOffer.find program.module program.stockC)
        fun e => return .error s!"search: {← e.toMessageData.toString}" with
      | .ok o => pure o
      | .error why => return .error why
    let ended ← match ← tryCatchRuntimeEx (handOver o) fun e => return .error s!"offer: {← e.toMessageData.toString}" with
      | .ok ended => pure ended
      | .error why => return .error why
    -- the kernel stays: from here on nothing may lead to the ordinary build
    let out ← (EIO.ofExcept ended : IO _)
    IO.print out.stdout
    IO.eprint out.stderr
    return .ok out.exitCode
  finally IO.setNumHeartbeats steps
where
  handOver (o : KernelOffer.Offer) : CoreM (Except String (Except IO.Error IO.Process.Output)) := do
    let dir ← IO.FS.createTempDir
    try
      writeTable dir o program
      -- beside the executable, so that a rename puts it in place
      let stage := System.FilePath.mk s!"{outBin}.stage-{← IO.monoNanosNow}"
      withStage stage do
        let keep ← IO.getEnv keepVar
        let ended ← EIO.toBaseIO <| IO.Process.output {
          cmd := (← IO.appPath).toString
          args := #["kernel-install", dir.toString, stage.toString] ++ args
          env := #[("LEAN_ABORT_ON_PANIC", "1"), (keepVar, keep.map fun _ => (dir / "work").toString)] }
        let r ← outcome dir ended
        if r matches .ok _ then
          if let some d := keep then try IO.FS.rename (dir / "work") d catch _ => pure ()
        return r
    finally try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 2. In the process that decides -/

/-- An error is the reason for the receipt. -/
abbrev Install := ExceptT String IO

/-- In every receipt of a replacement: what the proof does not cover. -/
def handover : List (String × Json) := [("program_authenticated", false),
  ("not_checked", "kernel-install does not authenticate the program that build-exe handed over: " ++
    "a valid proof about one artifact (Main in table) authorizes the replacement in another (the module and C text handed over)")]

/-- What goes to the linker, with the fields of the receipt known before that. -/
structure Installed where
  module : LNIR0.Module
  receipt : BackendReceipt
  stockC : String
  stats : ArtifactCache.DeclCacheStats
  text : String
  fields : List (String × Json)

def install (dir : System.FilePath) (srcPath : String) (arch : IR.TargetArch) (ltoMode : String) : Install Installed := do
  searchPathRef.set []
  let table : Table ← ExceptT.mk (return Json.parse (← IO.FS.readFile (dir / tableFile)) >>= fromJson?)
  let own ← IO.FS.createTempDir
  try
    -- 0700 whatever the umask says (A3.1 of the gate's contract)
    IO.setAccessRights own { user := { read := true, write := true, execution := true } }
    -- the gate, on private copies
    let (toolchain, manifest) := KernelBase.recorded
    IO.FS.writeFile (own / "manifest") manifest
    IO.FS.writeFile (own / "table") s!"Main\t{dir / "Main.olean"}\t{table.main}\n{proofModule}\t{dir / "KernelProof.olean"}\t{table.proof}\n"
    let a ← ExceptT.mk <| Gate.accept
      { toolchain, lib := ← libDir, manifest := own / "manifest", table := own / "table", fn := table.fn, thm := table.thm } own
    let fn := table.fn.toName
    let f := LCNFIngest.mangleDeclName "" fn
    let p := table.program
    if let some why := Gate.programRefusal a fn f p.module (p.fallbacks.map (·.1)) p.stockC then throw why
    -- the mark keeps the optimizer from copying the body into callers; `lower f k` goes in after it
    let marked := { p.module with decls := p.module.decls.map fun d => if d.name == f then { d with «recursive» := true } else d }
    let (closed, receipt) ← BuildExe.classifyFromIngested srcPath marked p.fallbacks .hybrid arch ltoMode
      (unmark := fun m => (Replace.install m f a.k).getD m)
    if let some why := Gate.closedRefusal f a.k closed then throw why
    let calls := KernelOffer.callers f closed p.stockC
    if calls.isEmpty then throw "install: no call is left"
    let some (text, stats) ← ArtifactCache.emitCachedModuleLLVMExtAttr? closed arch ltoMode | throw "llvm: not lowered"
    if let some why := Gate.textRefusal f closed arch text then throw why
    return {
      module := closed, receipt := { receipt with staticRuntime := p.staticRuntime }, stockC := p.stockC, stats, text
      fields := handover.append [("path", "kernel"), ("decl", f), ("source", toString fn), ("theorem", table.thm),
        ("statement", toString a.statement), ("k", (repr a.k).pretty 1000000), ("calls", toJson calls),
        ("table", Json.mkObj [("Main", table.main), (toString proofModule, table.proof)]),
        ("source_sha256", ← Par.sha256Of srcPath),
        ("lnir0_blake3", ArtifactCache.blake3Str (reprStr (lower f a.k))), ("llvm_blake3", ArtifactCache.blake3Str text)] }
  finally try IO.FS.removeDirAll own catch _ => pure ()

/-! ## The receipts -/

/-- What `build-exe` reports about the replacement: the fields of an installed kernel, or why there is none. -/
abbrev Outcome := Except String (List (String × Json))

/-- Changes whenever the conditions of a replacement do. -/
def policyVersion := "1"

/-- The policy digest of the stage-4 receipt. With a kernel it also stands for the rules of the replacement and for the
    fields of the kernel. Without one the build is that of `--no-kernel`, and so is the digest. -/
def policyDigest (policy : String) : Option Outcome → String
  | some (.ok fields) => ArtifactCache.blake3Str s!"{policy}\nkernel={policyVersion}\n{(Json.mkObj fields).compress}"
  | _ => policy

/-- The field `kernel` of a receipt: the installed kernel, or why there is none. -/
def receiptField (json : String) (fields : List (String × Json)) : String :=
  (json.dropEnd 1).toString ++ s!",\"kernel\":{(Json.mkObj fields).compress}}"

def ordinary (why : String) : List (String × Json) := [("path", "ordinary"), ("reason", why)]

end LeanNative.Driver.KernelRoute
