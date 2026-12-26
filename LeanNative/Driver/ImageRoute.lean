import LeanNative.Driver.Par
import LeanNative.Transform.Replace.ArrayWrapper

/-! # Functions of the program that run proved machine code

The machine code, its proof and the checker are in `verification/machine-code/x86-64/entry` and `verification/machine-code/arm64/entry`,
which depend on this package. So they are reached through a program of each, `x86-entry` and `arm64-entry`: `offer` gives the object
with the code, `check` looks at the linked program. Without that program the build is the ordinary one.

The helper decides which functions get an image: only those for which the kernel accepts an equation. This module picks the
functions it asks about, and refuses those whose compiled code may do more than the definition says.

The function `f` keeps its symbol, which the declaration `arrayWrapper` or `wordWrapper` takes (`Transform/Replace/ArrayWrapper`); its
ordinary code gets a new name and runs when the image cannot. -/

namespace LeanNative.Driver.ImageRoute
open Lean LeanNative.IR LeanNative.Replace

/-- What differs between the CPUs. -/
structure Machine where
  arch : TargetArch
  /-- how the platform's name begins; it ends with `-linux-gnu` -/
  platform : String
  /-- the program with `offer` and `check`; its flag, in `positionalInput?` too, is this name after two dashes -/
  program : String
  /-- its package, a directory of `verification/machine-code` -/
  package : String
  /-- in C, for the name of the word for the CPU: a declaration, and the expression that makes the word -/
  wordInC : String → String × String

def Machine.flag (m : Machine) : String := "--" ++ m.program

/-- On x86-64 the word comes from code of the image; on AArch64 it is `AT_HWCAP` (16), which the kernel of the system reports. -/
def machines : List Machine :=
  [{ arch := .x86_64, platform := "x86_64-", program := "x86-entry", package := "x86-64"
     wordInC := fun w => (s!"extern size_t {w}(void);", s!"{w}()") },
   { arch := .arm64, platform := "aarch64-", program := "arm64-entry", package := "arm64"
     wordInC := fun _ => ("extern unsigned long getauxval(unsigned long);", "getauxval(16)") }]

/-- The CPU of a build that runs where it builds. -/
def machine? (arch : TargetArch) : Option Machine :=
  machines.find? fun m => m.arch == arch && System.Platform.target.startsWith m.platform && System.Platform.target.endsWith "-linux-gnu"

/-- A function that may get an image; `offer` reads this. -/
structure Request where
  decl : String
  symbol : String
  ordinary : String
  owned : Bool
  /-- the bits of an element of the array -/
  elem : Nat
  deriving ToJson

/-- A request, and the compiled type of the result. -/
structure Asked extends Request where
  result : LNIRType

/-- The declaration that calls the machine code: the names in it, and the type of its result. -/
structure Wrapper extends ArrayWrapper where
  result : LNIRType

def Wrapper.decl (w : Wrapper) : LNIR0.Decl := match w.result with
  | .scalar t => wordWrapper w.toArrayWrapper t
  | _ => arrayWrapper w.toArrayWrapper

def Wrapper.sigs (w : Wrapper) : List (String × List LNIRType × LNIRType) := match w.result with
  | .scalar _ => w.wordSigs
  | _ => w.toArrayWrapper.sigs

/-- What `offer` says about the object that it wrote. -/
structure Offer where
  /-- the symbols of the machine code that the object defines -/
  plans : List String
  /-- the name of the function that makes the word for the CPU -/
  cpuWord : String
  /-- the functions that get an image, with the theorem about each: `decl`, `entry` and `bits`, those of a result that is a word, are read here -/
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

/-- The helper: the one of the flag, or the one built in the repository of this compiler. -/
def Machine.helper (m : Machine) (asked : String) : IO (Except String System.FilePath) := do
  if asked == "off" then return .error s!"{m.flag} off"
  let path : System.FilePath ← if !asked.isEmpty then pure ⟨asked⟩ else do
    let some repo := (← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent) | return .error s!"no {m.program}"
    pure (repo / "verification" / "machine-code" / m.package / "entry" / ".lake" / "build" / "bin" / m.program)
  return if ← path.pathExists then .ok path else .error s!"no program {path}"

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

/-- The function that reads the word for the CPU. -/
def Offer.reader (o : Offer) : String := s!"__lnir_const_{o.cpuWord}"

/-- The word is made once, at the first call, in the way of `EmitC` for a closed term. `ws` read it as a constant of stock's C. -/
def onceInC (m : Machine) (o : Offer) (ws : List Wrapper) : String :=
  let w := o.cpuWord
  let (declared, made) := m.wordInC w
  let read := s!"lean_usize_once(&{w}_value, &{w}_once, {w}_init)"
  s!"\n{declared}\nstatic lean_once_cell_t {w}_once = LEAN_ONCE_CELL_INITIALIZER;\n" ++
    s!"static size_t {w}_value;\nstatic size_t {w}_init(void) \{ return {made}; }\n" ++
    BuildExe.constReadWrappers
      { moduleName := "", decls := ws.map (·.decl), constReads := [(o.reader, "size_t", read)] }

/-- The bits of a result that is a word. -/
def wordBits : LNIRType → Option Nat
  | .scalar t => some t.bits
  | _ => none

/-- The wrappers of the functions that the helper accepted. -/
def wrappers (rs : List Asked) (o : Offer) : List Wrapper :=
  rs.filterMap fun r => do
    let j ← o.functions.find? fun j => (j.getObjValAs? String "decl").toOption == some r.decl
    let entry ← (j.getObjValAs? String "entry").toOption
    guard (o.plans.contains entry && (j.getObjValAs? Nat "bits").toOption == wordBits r.result)
    return { name := r.symbol, entry, cpuWord := o.reader, ordinary := r.ordinary, owned := r.owned, result := r.result }

/-- The wrappers as a module of their own. With `--lto=thin` too it becomes an ELF object, which `check` can read. -/
def wrapperModule (ws : List Wrapper) : LNIR0.Module :=
  { moduleName := "wrappers", decls := ws.map (·.decl), externSigs := (ws.flatMap (·.sigs)).eraseDups }

/-- Gives each `w.name` to the wrapper. Calls inside the module become calls of an extern function, so nothing is inlined. -/
def install (machine : Machine) (ws : List Wrapper) (o : Offer) (m : LNIR0.Module) (fallbacks : List (String × String))
    (stockC : String) : Except String (LNIR0.Module × List (String × String) × String) := do
  for s in o.cpuWord :: o.plans ++ ws.map (·.ordinary) do
    if occurs s stockC || m.decls.any (·.name == s) then throw s!"the program has the name {s}"
  let mut c := stockC ++ onceInC machine o ws
  for w in ws do c ← renameInC c w.name w.ordinary
  let new (n : String) : String := ((ws.find? (·.name == n)).map (·.ordinary)).getD n
  let sigs := ws.filter (fun w => !m.externSigs.any (·.1 == w.name)) |>.map fun w => (w.name, [LNIRType.obj], w.result)
  return ({ m with decls := m.decls.map fun d => { d with name := new d.name }, externSigs := m.externSigs ++ sigs },
    fallbacks.map fun (n, why) => (new n, why), c)

/-! ## The functions to ask about -/

def wordTypes : List Name := [``UInt8, ``UInt16, ``UInt32, ``UInt64]

/-- The bits of an element of the array that a function takes. -/
def elemBits? (type : Expr) : MetaM (Option Nat) := do
  let .forallE _ a _ _ ← Meta.whnf type | return none
  let (``Array, #[e]) := (← Meta.whnf a).getAppFnArgs | return none
  let e ← Meta.whnf e
  return (wordTypes.zip [8, 16, 32, 64]).findSome? fun (t, bits) => if e.isConstOf t then some bits else none

/-- The operations of a type of words that are functions of the runtime without an effect. -/
def onWord : List String := ["add", "sub", "mul", "div", "mod", "land", "lor", "xor", "shiftLeft", "shiftRight", "complement", "neg", "decEq",
  "decLt", "decLe", "toNat", "ofNat", "ofNatLT", "ofNatTruncate", "toUInt8", "toUInt16", "toUInt32", "toUInt64", "toUSize"]

/-- A function without a body in the program that has no effect besides its result. The equation does not see an effect such as
    that of `dbgTrace`. `Array.uset` writes to an array that nobody else has, or to a copy. -/
def quiet (n : Name) : Bool :=
  (LCNFIngest.matchScalarPrimOp? n).isSome || (wordTypes.contains n.getPrefix && onWord.any (n == n.getPrefix ++ .mkSimple ·)) ||
    [``Array.size, ``Array.usize, ``Array.uget, ``Array.ugetBorrowed, ``Array.uset, ``Array.push, ``Array.emptyWithCapacity, ``Array.mkEmpty,
     ``USize.ofNat, ``USize.decLt, ``USize.decEq, ``USize.add, ``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``Nat.mod, ``Nat.div, ``Nat.add,
     ``Nat.sub, ``Nat.mul, ``Nat.land, ``Nat.beq, ``Nat.ble, ``Bool.toUInt8, ``Bool.toUInt16, ``Bool.toUInt32, ``Bool.toUInt64].contains n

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

/-- Whether a function has the type of a chain, from an array of words to one, or that of a loop that gives a word. -/
def onWords (type : Expr) : MetaM Bool :=
  Meta.withReducible do
    let .forallE _ a b _ ← Meta.whnf type | return false
    if b.hasLooseBVars then return false
    let isWord (e : Expr) : MetaM Bool := return wordTypes.any (← Meta.whnf e).isConstOf
    let areWords (e : Expr) : MetaM Bool := do
      let (``Array, #[e]) := (← Meta.whnf e).getAppFnArgs | return false
      isWord e
    areWords a <&&> (isWord b <||> areWords b)

/-- The request for `n`, or why its ordinary code stays. -/
def request (env : Environment) (n : Name) (stockC : String) : CoreM (Except String Asked) := do
  let symbol := LCNFIngest.mangleDeclName "" n
  let user := (privateToUserName? n).getD n
  if (toString n).toName != n || (getExportNameFor? env n).isSome || (Compiler.getImplementedBy? env n).isSome ||
      user.components.any (·.toString.startsWith "_") then return .error "name"
  let some sig ← Compiler.LCNF.getImpureSignature? n | return .error "no compiled code"
  let compiled (e : Expr) := (LCNFIngest.classifyImpureType? e).toOption
  let #[p] := sig.params | return .error "arguments"
  let some result := compiled sig.type | return .error "arguments"
  unless compiled p.type == some .obj && [.obj, .scalar .i8, .scalar .i16, .scalar .i32, .scalar .i64].contains result do
    return .error "arguments"
  if let some c := (← BuildExe.reachedCalls n).find? (!quiet ·) then return .error s!"reaches {c}"
  unless calledInC stockC symbol do return .error "no call"
  let some c := env.find? n | return .error "no definition"
  let some elem ← (elemBits? c.type).run' | return .error "arguments"
  return .ok { decl := toString n, symbol, ordinary := symbol ++ "__ordinary", owned := !p.borrow, elem, result }

/-- The functions on an array of words, in source order: requests, and the others with the reason. -/
def choose (stockC : String) : CoreM (Except String (List Asked × List Json)) := do
  let env ← getEnv
  let mut names := #[]
  for (n, _) in (Compiler.LCNF.impureExt.getState env).toList do
    if let some (.defnInfo ci) := env.find? n then
      if n != `main && ci.levelParams.isEmpty && ci.safety == .safe && (← (onWords ci.type).run') then names := names.push n
  if names.isEmpty then return .error "no function on an array of words"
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

def tryPrepare (machine : Machine) (helperPath : String) (result : IO.Ref Outcome) : BuildExe.Prepare := fun m fallbacks stockC => do
  let refuse (why : String) (refused : List Json := []) := do
    let o := ordinary why
    result.set { o with fields := o.fields ++ if refused.isEmpty then [] else [("refused", toJson refused)] }
    return (m, fallbacks, stockC)
  let (rs, refused) ← match ← choose stockC with
    | .ok answer => pure answer
    | .error why => return ← refuse why
  if rs.isEmpty then return ← refuse "every function refused" refused
  let exe ← match ← machine.helper helperPath with
    | .ok exe => pure exe
    | .error why => return ← refuse why
  let dir ← IO.FS.createTempDir
  let run (command : String) (args : Array String) := IO.Process.output
    { cmd := exe.toString, args := #[command] ++ args, env := #[("LEAN_ABORT_ON_PANIC", "1")] }
  try
    writeModule (← getEnv) (dir / "Main.olean")
    IO.FS.writeFile (dir / "request.json") (Json.mkObj [("sysroot", (← BuildExe.resolveLeanSysroot).toString),
      ("main", (dir / "Main.olean").toString), ("functions", toJson (rs.map (·.toRequest)))]).compress
    let out ← run "offer" #[dir.toString]
    if out.exitCode != 0 then return ← refuse s!"{machine.program} offer (exit code {out.exitCode}): {tail (out.stdout ++ out.stderr)}" refused
    let o : Offer ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "offer.json")) >>= fromJson?)
    let refused := refused ++ o.refused
    let ws := wrappers rs o
    if ws.isEmpty then return ← refuse "every function refused" refused
    let some (callers, _) ← ArtifactCache.emitCachedModuleLLVMExtAttr? (wrapperModule ws) machine.arch
      | return ← refuse "the wrapper is not lowered" refused
    let changed ← match install machine ws o m fallbacks stockC with
      | .ok changed => pure changed
      | .error why => return ← refuse why refused
    let check (file callers stock : String) : IO Unit := do
      let out ← run "check" #[file, ",".intercalate o.plans, callers, stock]
      match out.exitCode, Json.parse out.stdout >>= Json.getObj? with
      | 0, .ok fields => result.modify fun r => { r with fields := r.fields ++ fields.toList }
      | code, _ => throw <| .userError s!"[lean-native] the linked program was refused (exit code {code}): {tail (out.stdout ++ out.stderr)}"
    result.set { fields := [("path", "image"), ("functions", toJson o.functions), ("refused", toJson refused)]
                 image? := some { object := ← IO.FS.readBinFile (dir / "image.o"), callers, check } }
    return changed
  catch e => refuse s!"offer: {← e.toMessageData.toString}" refused
  finally IO.FS.removeDirAll dir

/-- Why no function of this build can get an image, whatever the program is. -/
def buildRefusal (arch : TargetArch) (fromOlean : Bool) : Option String :=
  if (machine? arch).isNone then some "not x86-64 or AArch64 Linux"
  else if fromOlean then some "--from-olean"
  else none

/-- The field `image` of a receipt. -/
def withField (json : String) (o : Outcome) : String :=
  (json.dropEnd 1).toString ++ s!",\"image\":{(Json.mkObj o.fields).compress}}"

end LeanNative.Driver.ImageRoute
