import LeanNative.Driver.Par
import LeanNative.Driver.KernelRoute
import LeanNative.Transform.Replace.ArrayWrapper

/-! # Functions of the program that run proved x86-64 machine code

The machine code, its proof and the checker are in `verification/machine-code/x86-64/entry`, which depends on this package. So they
are reached through its program `x86-entry`: `offer` looks for equations and writes a module that proves them, `accept` runs the
replacement gate on it and gives the object with the code, `check` looks at the linked program. Without that program the build is the
ordinary one. This module picks the functions it asks about, and refuses those whose compiled code may do more than the definition says.

The function `f` keeps its symbol, which the declaration `arrayWrapper` takes (`Transform/Replace/ArrayWrapper`); its ordinary code
gets a new name and runs when the image cannot. -/

namespace LeanNative.Driver.ImageRoute
open Lean LeanNative.IR LeanNative.Replace

-- also in `positionalInput?`
abbrev helperFlag := "--x86-entry"

/-- A function that may get an image; `x86-entry` reads this. -/
structure Request where
  decl : String
  symbol : String
  ordinary : String
  owned : Bool
  deriving ToJson

/-- What `x86-entry accept` says about the object that it wrote. -/
structure Offer where
  /-- the symbols of the machine code that the object defines -/
  plans : List String
  /-- the symbol of the code in the object that makes the word for the CPU -/
  cpuWord : String
  /-- the functions that the gate accepted, with the theorem about each: `decl` and `entry` are read here -/
  functions : List Json
  /-- the others, with the reason -/
  refused : List Json
  deriving FromJson

/-- The state of a build: the fields for the receipt, and what goes to the linker. -/
structure Outcome where
  fields : List (String × Json)
  image? : Option BuildExe.Image := none

def ordinary (why : String) : Outcome := { fields := [("path", "ordinary"), ("reason", why)] }

/-- The last lines of what a program wrote, for a reason. -/
def tail (s : String) : String := s.trimAscii.toString.takeEnd 400 |>.toString

/-- The program `x86-entry`: the one of the flag, else the one beside this compiler (an installed one, `scripts/install_compiler.py`),
else the one built in the repository of this compiler. -/
def helper (asked : String) : IO (Except String System.FilePath) := do
  if asked == "off" then return .error s!"{helperFlag} off"
  if !asked.isEmpty then
    let path : System.FilePath := ⟨asked⟩
    return if ← path.pathExists then .ok path else .error s!"no program {path}"
  let some bin := (← IO.appPath).parent | return .error "no x86-entry"
  let mut places := [bin / "x86-entry"]
  if let some repo := bin.parent >>= (·.parent) >>= (·.parent) then
    places := places ++ [repo / "verification" / "machine-code" / "x86-64" / "entry" / ".lake" / "build" / "bin" / "x86-entry"]
  for path in places do
    if ← path.pathExists then return .ok path
  return .error s!"no program {" or ".intercalate (places.map (·.toString))}"

def occurs (what text : String) : Bool := (text.splitOn what).length > 1

/-- Stock's C text with the body of `symbol` under the name `ordinary`, and a prototype for `symbol`. -/
def renameInC (stockC : String) (symbol ordinary : String) : Except String String := do
  let lines := stockC.splitOn "\n"
  unless (lines.filterMap BuildExe.extractExportedDefSym?).count symbol == 1 do throw s!"{symbol}: not one definition in C"
  return "\n".intercalate <| lines.flatMap fun line =>
    if BuildExe.extractExportedDefSym? line != some symbol then [line] else
      match line.splitOn s!"{symbol}(" with
      | [before, after] => [s!"{before}{symbol}({(after.trimAsciiEnd.dropEnd 1).toString};", s!"{before}{ordinary}({after}"]
      | _ => [line]

/-- The wrappers of the functions that `x86-entry` accepted. -/
def wrappers (rs : List Request) (o : Offer) : List ArrayWrapper :=
  rs.filterMap fun r => do
    let j ← o.functions.find? fun j => (j.getObjValAs? String "decl").toOption == some r.decl
    let entry ← (j.getObjValAs? String "entry").toOption
    guard (o.plans.contains entry)
    return { name := r.symbol, entry, cpuWord := o.cpuWord, ordinary := r.ordinary, owned := r.owned }

/-- The wrappers as a module of their own. -/
def wrapperModule (ws : List ArrayWrapper) : LNIR0.Module :=
  { moduleName := "wrappers", decls := ws.map arrayWrapper, externSigs := (ws.flatMap (·.sigs)).eraseDups }

/-- The LLVM text of the wrappers. With `--lto=thin` too it becomes an ELF object, which `check` can read. -/
def callersText (ws : List ArrayWrapper) : IO (Option String) := do
  let some (m, _) ← ArtifactCache.assembleCachedModule? (wrapperModule ws) .x86_64 "off" | return none
  return ArtifactCache.moduleText? m .x86_64

/-- Gives each `w.name` to the wrapper. Calls inside the module become calls of an extern function, so nothing is inlined. -/
def install (ws : List ArrayWrapper) (o : Offer) (m : LNIR0.Module) (fallbacks : List (String × String)) (stockC : String) :
    Except String (LNIR0.Module × List (String × String) × String) := do
  -- anywhere in the module, not only as a declaration: `check` does not get the object made of it
  let all := (toJson m).compress
  for s in o.cpuWord :: o.plans ++ ws.map (·.ordinary) do
    if occurs s stockC || occurs s all then throw s!"the program has the name {s}"
  let mut c := stockC
  for w in ws do c ← renameInC c w.name w.ordinary
  let new (n : String) : String := ((ws.find? (·.name == n)).map (·.ordinary)).getD n
  let sigs := ws.filter (fun w => !m.externSigs.any (·.1 == w.name)) |>.map fun w => (w.name, [LNIRType.obj], LNIRType.obj)
  return ({ m with decls := m.decls.map fun d => { d with name := new d.name }, externSigs := m.externSigs ++ sigs },
    fallbacks.map fun (n, why) => (new n, why), c)

/-! ## The functions to ask about -/

/-- A function without a body in the program that has no effect besides its result. The equation does not see an effect such as
    that of `dbgTrace`. The gate's list, the operations that are one LNIR operation on words, and what a loop over an array and a
    test through `Nat` need besides: each is a total function whose compiled code only reads, allocates and frees. -/
def quiet (n : Name) : Bool :=
  Gate.quiet n || (LCNFIngest.matchScalarPrimOp? n).isSome ||
    [``Array.size, ``Array.usize, ``Array.uget, ``Array.ugetBorrowed, ``Array.push, ``Array.emptyWithCapacity, ``Array.mkEmpty,
     ``USize.ofNat, ``Nat.decLe, ``Nat.mod, ``Nat.div, ``Nat.mul, ``Nat.land, ``Nat.beq, ``Nat.ble, ``UInt32.toNat, ``UInt32.ofNat].contains n

/-- Whether stock's C text, which holds every function of the program, calls `f` or makes a closure of it. The boxed form of `f`
    is there for every function. -/
def calledInC (stockC f : String) : Bool := Id.run do
  let mut current := ""
  for line in stockC.splitOn "\n" do
    if let some g := BuildExe.extractExportedDefSym? line then current := g
    else if line.startsWith "LEAN_EXPORT " then continue
    else if current != f ++ "___boxed" && mentions line s!"{f}(" then return true
    else if occurs s!"(void*){f}___boxed," line || occurs s!"(void*)({f}___boxed)" line then return true
  return false
where
  mentions (line what : String) : Bool :=
    let parts := line.splitOn what
    parts.dropLast.any fun before => !(before.toList.getLast?.any fun c => c.isAlphanum || c == '_')

def isWords (e : Expr) : MetaM Bool :=
  Meta.withReducible (Meta.isDefEq e (mkApp (mkConst ``Array [0]) (mkConst ``UInt32)))

/-- Whether `type` is `Array UInt32 → Array UInt32`. A `b` that depends on the argument is never given to `isDefEq`: a `←` behind
`&&` would run in any case. -/
def onWords (type : Expr) : MetaM Bool :=
  Meta.withReducible do
    let .forallE _ a b _ ← Meta.whnf type | return false
    if b.hasLooseBVars then return false
    isWords a <&&> isWords b

/-- The request for `n`, or why its ordinary code stays. -/
def request (env : Environment) (n : Name) (stockC : String) : CoreM (Except String Request) := do
  let symbol := LCNFIngest.mangleDeclName "" n
  let user := (privateToUserName? n).getD n
  if (toString n).toName != n || (getExportNameFor? env n).isSome || (Compiler.getImplementedBy? env n).isSome ||
      user.components.any (·.toString.startsWith "_") then return .error "name"
  let some sig ← Compiler.LCNF.getImpureSignature? n | return .error "no compiled code"
  let isObj (e : Expr) := (LCNFIngest.classifyImpureType? e).toOption == some .obj
  let #[p] := sig.params | return .error "arguments"
  unless isObj p.type && isObj sig.type do return .error "arguments"
  if let some c := (← BuildExe.reachedCalls n).find? (!quiet ·) then return .error s!"reaches {c}"
  unless calledInC stockC symbol do return .error "no call"
  -- `p.borrow` is the mark from which stock's C code and our lowering take who frees the argument, on both sides of every call
  return .ok { decl := toString n, symbol, ordinary := symbol ++ "__ordinary", owned := !p.borrow }

/-- The functions on `Array UInt32`, in source order: requests, and the others with the reason. -/
def choose (stockC : String) : CoreM (Except String (List Request × List Json)) := do
  let env ← getEnv
  let mut names := #[]
  for (n, _) in (Compiler.LCNF.impureExt.getState env).toList do
    if let some (.defnInfo ci) := env.find? n then
      if n != `main && ci.levelParams.isEmpty && ci.safety == .safe then
        if ← (onWords ci.type).run' then names := names.push n
  if names.isEmpty then return .error "no function from Array UInt32 to Array UInt32"
  if env.header.isModule then return .error "module"
  unless ← env.header.moduleNames.allM (isToolchainModule ·) do return .error "imports"
  let mut rs := #[]
  let mut refused := #[]
  let because (n : String) (why : String) := Json.mkObj [("decl", n), ("reason", why)]
  for n in names.qsort fun a b => Prod.lexLt (Par.sourcePos env a) (Par.sourcePos env b) do
    match ← try request env n stockC catch _ => pure (.error "compiled code") with
    | .ok r => rs := rs.push r
    | .error why => refused := refused.push (because (toString n) why)
  -- the code in stock's C text is what the compiler makes of the definition, without anything the program added to it
  let follows ← if rs.isEmpty then pure [] else
    BuildExe.stockCandidates "" (fun f _ => rs.any (·.symbol == f)) (ThreadRules.addFresh env)
  let (good, bad) := rs.toList.partition fun r => follows.any (·.1 == r.symbol)
  return .ok (good, refused.toList ++ bad.map fun r => because r.decl "compiled code")

/-- What binds the theorem to this build, and what the proof does not cover. `source` is the digest of the text that was elaborated. -/
def handover (source : String) : List (String × Json) := [("program_authenticated", true), ("source_sha256", source),
  ("not_checked", "the compiler of the code around the image; and that code of the program that runs while it is elaborated leaves " ++
    "build-exe itself alone")]

/-- Whether `file`, with the digest that the gate accepted (`Main` in each table), holds the declarations of this build: the same
constants with the same types and values. `choose` compares the compiled code with these definitions. -/
def sameProgram (file : System.FilePath) (o : Offer) : CoreM Bool := do
  let digest := (← Gate.digests #[file])[0]!
  let accepted (j : Json) : Bool := (j.getObjVal? "table" >>= (·.getObjValAs? String "Main")).toOption == some digest
  let (read, _) ← readModuleData file
  let mine := (← getEnv).toKernelEnv.constants.foldStage2 (fun (m : NameMap ConstantInfo) n c => m.insert n c) {}
  return o.functions.all accepted && read.constants.size == mine.size && read.constants.all fun c => mine.find? c.name == some c

/-- The outcome, and the program to go on with. `result` is only for `check`, which runs later, on the linked program. -/
def attempt (helperPath : String) (result : IO.Ref Outcome) (m : LNIR0.Module) (fallbacks : List (String × String)) (stockC : String) :
    CoreM (Outcome × LNIR0.Module × List (String × String) × String) := do
  let refuse (why : String) (refused : List Json := []) := do
    let o := ordinary why
    let o := { o with fields := o.fields ++ if refused.isEmpty then [] else [("refused", toJson refused)] }
    return (o, m, fallbacks, stockC)
  let (rs, refused) ← match ← choose stockC with
    | .ok answer => pure answer
    | .error why => return ← refuse why
  if rs.isEmpty then return ← refuse "every function refused" refused
  let exe ← match ← helper helperPath with
    | .ok exe => pure exe
    | .error why => return ← refuse why
  let dir ← IO.FS.createTempDir
  let run (command : String) (args : Array String) := IO.Process.output
    { cmd := exe.toString, args := #[command] ++ args, env := #[("LEAN_ABORT_ON_PANIC", "1")] }
  try
    writeModule (← getEnv) (dir / "Main.olean")
    IO.FS.writeFile (dir / "source") (← getFileMap).source
    let source := (← Gate.digests #[dir / "source"])[0]!
    IO.FS.writeFile (dir / "request.json") (Json.mkObj [("sysroot", (← BuildExe.resolveLeanSysroot).toString),
      ("lib", (← KernelRoute.libDir).toString), ("main", (dir / "Main.olean").toString), ("functions", toJson rs),
      ("declared", toJson (m.decls.map (·.name)))]).compress
    -- `offer` runs tactics to find the proofs; `accept` is a process of its own, runs nothing of the program, and decides
    for step in ["offer", "accept"] do
      let out ← run step #[dir.toString]
      if out.exitCode != 0 then
        return ← refuse s!"x86-entry {step} (exit code {out.exitCode}): {tail (out.stdout ++ out.stderr)}" refused
    let o : Offer ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "accepted.json")) >>= fromJson?)
    let refused := refused ++ o.refused
    unless ← sameProgram (dir / "Main.olean") o do return ← refuse "the gate read another program" refused
    let ws := wrappers rs o
    if ws.isEmpty then return ← refuse "every function refused" refused
    let some callers ← callersText ws
      | return ← refuse "the wrapper is not lowered" refused
    let changed ← match install ws o m fallbacks stockC with
      | .ok changed => pure changed
      | .error why => return ← refuse why refused
    let check (file callers stock : String) : IO Unit := do
      let out ← run "check" #[file, ",".intercalate (ws.map fun w => s!"{w.entry}:{w.name}"), callers, stock]
      match out.exitCode, Json.parse out.stdout >>= Json.getObj? with
      | 0, .ok fields => result.modify fun r => { r with fields := r.fields ++ fields.toList }
      | code, _ => throw <| .userError s!"[lean-native] the linked program was refused (exit code {code}): {tail (out.stdout ++ out.stderr)}"
    return ({ fields := ("path", "image") :: ("functions", toJson o.functions) :: ("refused", toJson refused) :: handover source
              image? := some { object := ← IO.FS.readBinFile (dir / "image.o"), callers, check } }, changed)
  catch e => refuse s!"offer: {← e.toMessageData.toString}" refused
  finally IO.FS.removeDirAll dir

/-- Any error of `attempt` ends in the ordinary code, also too deep a recursion and too many steps, which plain `try` lets through.
Its steps are not counted. After it, with an image, an error is an error of the build. -/
def tryPrepare (helperPath : String) (result : IO.Ref Outcome) : BuildExe.Prepare := fun m fallbacks stockC => do
  let steps ← IO.getNumHeartbeats
  let before ← get
  let (o, program) ←
    try
      tryCatchRuntimeEx (withCurrHeartbeats (attempt helperPath result m fallbacks stockC)) fun e => do
        set before
        return (ordinary s!"search: {← e.toMessageData.toString}", m, fallbacks, stockC)
    finally IO.setNumHeartbeats steps
  -- the decision: from here on nothing leads back to the ordinary code
  result.set o
  return program

/-- Why no function of this build can get an image, whatever the program is. -/
def buildRefusal (arch : TargetArch) (fromOlean : Bool) : Option String :=
  if arch != .x86_64 || !System.Platform.target.startsWith "x86_64-" || !System.Platform.target.endsWith "-linux-gnu" then
    some "not x86-64 Linux"
  else if fromOlean then some "--from-olean"
  else none

/-- The field `image` of a receipt. -/
def withField (json : String) (o : Outcome) : String :=
  (json.dropEnd 1).toString ++ s!",\"image\":{(Json.mkObj o.fields).compress}}"

end LeanNative.Driver.ImageRoute
