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
A refusal in 2, or its end by a signal, leaves 1 where it was: it goes on with the ordinary build. -/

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
def doneFile := "installed"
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

/-- Tries the replacement in the program just ingested. `none`: it was built, linked and reported. Otherwise the reason
    why the caller goes on as if nothing had been tried. -/
def attempt (args : List String) (program : Program) : CoreM (Option String) := do
  let o ← match ← try KernelOffer.find program.module program.stockC catch _ => pure (.error "recognition") with
    | .ok o => pure o
    | .error why => return some why
  let dir ← IO.FS.createTempDir
  try
    writeTable dir o program
    let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["kernel-install", dir.toString] ++ args
                                  env := #[("LEAN_ABORT_ON_PANIC", "1")] }
    if out.exitCode == 0 && (← (dir / doneFile).pathExists) then
      IO.print out.stdout
      IO.eprint out.stderr
      return none
    return some (← try IO.FS.readFile (dir / refusalFile) catch _ => pure "kernel-install failed")
  catch e => return some s!"offer: {← e.toMessageData.toString}"
  finally try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 2. In the process that decides -/

/-- An error is the reason for the receipt. -/
abbrev Install := ExceptT String IO

/-- The C names that stand for `fn` and for nothing else. `callsOnly` and `install` look at the module itself. Symbols of
    declarations start with `l_`; no function of the runtime or of the thread pool does (`Tests/KernelRouteTests`). -/
def nameRefusal (a : Gate.Accepted) (fn : Name) (f : String) (m : LNIR0.Module) : Option String :=
  if !f.startsWith "l_" || fn == `main || fn.components.any (·.toString.startsWith "_") then some "name: reserved"
  else if a.names.any fun n => n != fn && LCNFIngest.mangleDeclName "" n == f then some "name: two constants with this symbol"
  else if !a.patterns.isEmpty then some "name: an extern with a C pattern"
  else if a.cNames.any fun (c, n) => n == fn || c == f || m.decls.any (·.name == c) then
    some "name: an export or extern has the symbol of a declaration"
  else none

/-- Every use of the symbol in LLVM text is as the name of a definition or the callee of a call. -/
def onlyCalled (f text : String) : Bool :=
  (text.splitOn s!"@{f}").drop 1 |>.all fun rest =>
    match rest.toList.head? with
    | some c => c == '(' || c.isAlphanum || c == '_' || c == '.' || c == '$'
    | none => false

/-! Every call of `f` passes one `i64` for each parameter and binds an `i64`, by the types the module declares. `assembleModule`
    compares LLVM types, where `usize` is an `i64` too. `ts` has the variables in scope, the last bound first. -/
mutual

def wordCalls (f : String) (arity : Nat) (ts : List (VarId × LNIRType)) : LNIR0.Code → Bool
  | .letLit x ty _ c | .letOp x ty _ _ c => wordCalls f arity ((x, ty) :: ts) c
  | .alloc x _ _ _ c | .reuse x _ _ _ _ c => wordCalls f arity ((x, .obj) :: ts) c
  | .rcInc _ _ c | .rcDec _ _ c => wordCalls f arity ts c
  | .call x ty g xs c =>
    (g != f || (ty == i64 && xs.map (List.lookup · ts) == List.replicate arity (some i64))) && wordCalls f arity ((x, ty) :: ts) c
  | .cases _ alts none => wordCallsAlts f arity ts alts
  | .cases _ alts (some c) => wordCallsAlts f arity ts alts && wordCalls f arity ts c
  | .jp _ ps b c => wordCalls f arity (ps.map (fun p => (p.id, p.ty)) ++ ts) b && wordCalls f arity ts c
  | .guard _ a b => wordCalls f arity ts a && wordCalls f arity ts b
  | .jmp .. | .ret _ | .unreachable => true

def wordCallsAlts (f : String) (arity : Nat) (ts : List (VarId × LNIRType)) : List (LNIR0.Alt LNIR0.Code) → Bool
  | [] => true
  | .ctorAlt _ os ss c :: rest =>
    wordCalls f arity (os.map (·, .obj) ++ ss.map (fun (x, t) => (x, .scalar t)) ++ ts) c && wordCallsAlts f arity ts rest
  | .litAlt _ c :: rest => wordCalls f arity ts c && wordCallsAlts f arity ts rest

end

/-- `wordCalls` for every declaration. -/
def callsWithWords (f : String) (k : K) (m : LNIR0.Module) : Bool :=
  m.decls.all fun d => wordCalls f k.params.length (d.params.map fun p => (p.id, p.ty)) d.body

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
    -- stock's code of a constant is a variable that the initializer fills, no function
    if a.k.params.isEmpty then throw "install: no parameter"
    if let some why := nameRefusal a fn f p.module then throw why
    unless (p.module.decls.filter (·.name == f)).length == 1 && !p.fallbacks.any (·.1 == f) do throw "install: not one declaration"
    unless ((p.stockC.splitOn "\n").filterMap BuildExe.extractExportedDefSym?).count f == 1 do throw "install: not one definition in C"
    unless callsOnly f p.module do throw "install: the address is taken"
    -- the mark keeps the optimizer from copying the body into callers; `lower f k` goes in after it
    let marked := { p.module with decls := p.module.decls.map fun d => if d.name == f then { d with «recursive» := true } else d }
    let (closed, receipt) ← BuildExe.classifyFromIngested srcPath marked p.fallbacks .hybrid arch ltoMode
      (unmark := fun m => (Replace.install m f a.k).getD m)
    let [d] := closed.decls.filter (·.name == f) | throw "install: not in the native module"
    let want := lower f a.k
    unless d.params == want.params && d.retTy == want.retTy && d.body.exactEq want.body && d.recursive == want.recursive do
      throw "install: not the kernel"
    unless callsOnly f closed do throw "install: the address is taken"
    unless callsWithWords f a.k closed do throw "install: a call without one word for each parameter"
    let calls := KernelOffer.callers f closed p.stockC
    if calls.isEmpty then throw "install: no call is left"
    -- cached and fresh assembly must be the same module
    let some (text, stats) ← ArtifactCache.emitCachedModuleLLVMExtAttr? closed arch ltoMode | throw "llvm: not lowered"
    let fresh := (Backend.LLVMLower.assembleModule closed arch).bind (Backend.ExtAttrs.verifyAnnotatedExtAttrs? arch)
    unless fresh.map Backend.LLVMAst.PP.ppModule == some text do throw "llvm: the cache holds something else"
    unless onlyCalled f text do throw "llvm: the address is taken"
    return {
      module := closed, receipt, stockC := p.stockC, stats, text
      fields := handover.append [("path", "kernel"), ("decl", f), ("source", toString fn), ("theorem", table.thm),
        ("statement", toString a.statement), ("k", (repr a.k).pretty 1000000), ("calls", toJson calls),
        ("table", Json.mkObj [("Main", table.main), (toString proofModule, table.proof)]),
        ("source_sha256", ← Par.sha256Of srcPath),
        ("lnir0_blake3", ArtifactCache.blake3Str (reprStr d)), ("llvm_blake3", ArtifactCache.blake3Str text)] }
  finally try IO.FS.removeDirAll own catch _ => pure ()

/-! ## The receipt -/

/-- The field `kernel` of a receipt: the installed kernel, or why there is none. -/
def receiptField (json : String) (fields : List (String × Json)) : String :=
  (json.dropEnd 1).toString ++ s!",\"kernel\":{(Json.mkObj fields).compress}}"

def ordinary (why : String) : List (String × Json) := [("path", "ordinary"), ("reason", why)]

end LeanNative.Driver.KernelRoute
