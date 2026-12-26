import LeanNative.Driver.Par

/-! # Functions of the program that run proved x86-64 machine code

The machine code, its proof, the wrapper and the checker are in `verification/machine-code/x86-64/entry`, which depends on this
package. So they are reached through its program `x86-entry`: `offer` gives the object with the code and the LLVM text of the
wrappers, `check` looks at the linked program. Without that program the build is the ordinary one.

`x86-entry` decides which functions get an image: only those for which the kernel accepts an equation. This module picks the
functions it asks about, and refuses those whose compiled code may do more than the definition says.

The function `f` keeps its symbol, which the wrapper takes; its ordinary code gets a new name and runs when the image cannot. -/

namespace LeanNative.Driver.ImageRoute
open Lean LeanNative.IR

-- also in `positionalInput?`
abbrev helperFlag := "--x86-entry"

/-- A function that may get an image; `x86-entry offer` reads this. -/
structure Request where
  decl : String
  symbol : String
  ordinary : String
  owned : Bool
  deriving ToJson

/-- What `x86-entry offer` says about the files that it wrote. -/
structure Offer where
  plans : List String
  /-- to be called at the start of `main` -/
  init : String
  /-- the symbols that the files define, besides those of the functions -/
  symbols : List String
  /-- the functions that get an image, with the theorem about each -/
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

/-- The program `x86-entry`: the one of the flag, or the one built in the repository of this compiler. -/
def helper (asked : String) : IO (Except String System.FilePath) := do
  if asked == "off" then return .error s!"{helperFlag} off"
  let path : System.FilePath ← if !asked.isEmpty then pure ⟨asked⟩ else do
    let some repo := (← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent) | return .error "no x86-entry"
    pure (repo / "verification" / "machine-code" / "x86-64" / "entry" / ".lake" / "build" / "bin" / "x86-entry")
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

def setupLine := "  argv = lean_setup_args(argc, argv);"

/-- `init` is called before the runtime starts a thread. -/
def callInit (stockC init : String) : Except String String := do
  let [before, after] := stockC.splitOn s!"\n{setupLine}\n" | throw "main is not the one of stock"
  let some n := (before.splitOn "\nint main(")[1]? | throw "main is not the one of stock"
  unless !occurs "\n}" n do throw "main is not the one of stock"
  return s!"{before}\n  extern void {init}(void);\n  {init}();\n{setupLine}\n{after}"

/-- Gives each `r.symbol` to the wrapper. Calls inside the module become calls of an extern function, so nothing is inlined. -/
def install (rs : List Request) (o : Offer) (m : LNIR0.Module) (fallbacks : List (String × String)) (stockC : String) :
    Except String (LNIR0.Module × List (String × String) × String) := do
  for s in o.symbols ++ rs.map (·.ordinary) do
    if occurs s stockC || m.decls.any (·.name == s) then throw s!"the program has the name {s}"
  let mut c ← callInit stockC o.init
  for r in rs do c ← renameInC c r.symbol r.ordinary
  let new (n : String) : String := ((rs.find? (·.symbol == n)).map (·.ordinary)).getD n
  let sigs := rs.filter (fun r => !m.externSigs.any (·.1 == r.symbol)) |>.map fun r => (r.symbol, [LNIRType.obj], LNIRType.obj)
  return ({ m with decls := m.decls.map fun d => { d with name := new d.name }, externSigs := m.externSigs ++ sigs },
    fallbacks.map fun (n, why) => (new n, why), c)

/-! ## The functions to ask about -/

/-- A function without a body in the program that has no effect besides its result. The equation does not see an effect such as
    that of `dbgTrace`. -/
def quiet (n : Name) : Bool :=
  (LCNFIngest.matchScalarPrimOp? n).isSome ||
    [``Array.size, ``Array.usize, ``Array.uget, ``Array.ugetBorrowed, ``Array.push, ``Array.emptyWithCapacity, ``Array.mkEmpty,
     ``USize.ofNat, ``USize.decLt, ``USize.decEq, ``USize.add, ``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``Nat.mod, ``Nat.div, ``Nat.add,
     ``Nat.sub, ``Nat.mul, ``Nat.land, ``Nat.beq, ``Nat.ble, ``UInt32.toNat, ``UInt32.ofNat].contains n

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

def onWords (type : Expr) : MetaM Bool :=
  Meta.withReducible do
    match ← Meta.whnf type with
    | .forallE _ a b _ => return !b.hasLooseBVars && (← isWords a) && (← isWords b)
    | _ => return false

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
  return .ok { decl := toString n, symbol, ordinary := symbol ++ "__ordinary", owned := !p.borrow }

/-- The functions on `Array UInt32`, in source order: requests, and the others with the reason. -/
def choose (stockC : String) : CoreM (Except String (List Request × List Json)) := do
  let env ← getEnv
  let mut names := #[]
  for (n, _) in (Compiler.LCNF.impureExt.getState env).toList do
    if let some (.defnInfo ci) := env.find? n then
      if n != `main && ci.levelParams.isEmpty && ci.safety == .safe && (← (onWords ci.type).run') then names := names.push n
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

def tryPrepare (helperPath : String) (result : IO.Ref Outcome) : BuildExe.Prepare := fun m fallbacks stockC => do
  let refuse (why : String) (refused : List Json := []) := do
    let o := ordinary why
    result.set { o with fields := o.fields ++ if refused.isEmpty then [] else [("refused", toJson refused)] }
    return (m, fallbacks, stockC)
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
    IO.FS.writeFile (dir / "request.json") (Json.mkObj [("sysroot", (← BuildExe.resolveLeanSysroot).toString),
      ("main", (dir / "Main.olean").toString), ("functions", toJson rs)]).compress
    let out ← run "offer" #[dir.toString]
    if out.exitCode != 0 then return ← refuse s!"x86-entry offer (exit code {out.exitCode}): {tail (out.stdout ++ out.stderr)}" refused
    let o : Offer ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "offer.json")) >>= fromJson?)
    let refused := refused ++ o.refused
    let accepted := rs.filter fun r => o.functions.any fun j => (j.getObjValAs? String "decl").toOption == some r.decl
    if accepted.isEmpty then return ← refuse "every function refused" refused
    let changed ← match install accepted o m fallbacks stockC with
      | .ok changed => pure changed
      | .error why => return ← refuse why refused
    let check (file callers : String) : IO Unit := do
      let out ← run "check" (#[file, callers] ++ o.plans)
      match out.exitCode, Json.parse out.stdout >>= Json.getObj? with
      | 0, .ok fields => result.modify fun r => { r with fields := r.fields ++ fields.toList }
      | code, _ => throw <| .userError s!"[lean-native] the linked program was refused (exit code {code}): {tail (out.stdout ++ out.stderr)}"
    result.set { fields := [("path", "image"), ("functions", toJson o.functions), ("refused", toJson refused)]
                 image? := some { object := ← IO.FS.readBinFile (dir / "image.o"), callers := ← IO.FS.readFile (dir / "wrapper.ll"), check } }
    return changed
  catch e => refuse s!"offer: {← e.toMessageData.toString}" refused
  finally IO.FS.removeDirAll dir

/-- Why no function of this build can get an image, whatever the program is. -/
def buildRefusal (arch : TargetArch) (ltoMode : String) (fromOlean : Bool) : Option String :=
  if arch != .x86_64 || !System.Platform.target.startsWith "x86_64-" || !System.Platform.target.endsWith "-linux-gnu" then
    some "not x86-64 Linux"
  else if fromOlean then some "--from-olean"
  -- the checker reads the caller's machine code
  else if ltoMode != "off" then some s!"--lto {ltoMode}"
  else none

/-- The field `image` of a receipt. -/
def withField (json : String) (o : Outcome) : String :=
  (json.dropEnd 1).toString ++ s!",\"image\":{(Json.mkObj o.fields).compress}}"

end LeanNative.Driver.ImageRoute
