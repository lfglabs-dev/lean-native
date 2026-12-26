import LeanNative.Driver.ImageRoute
import LeanNative.Transform.Replace.WordWrapper

/-! # Which functions of the program are asked about, and what they may call

`ImageRoute` was made for one filter. Here is the same route for every function on an array of words that `x86-entry` can read: the
functions that the compiled code may reach are those of filters, maps and loops, and of all operations on words. The rest is taken
from `ImageRoute`: the files, the change of the symbols, the check of the linked program, the receipt. A function that gives a word
gets the wrapper `wordWrapper`. -/

namespace LeanNative.Driver.ProgramRoute
open Lean LeanNative.IR LeanNative.Replace ImageRoute

def wordTypes : List Name := [``UInt8, ``UInt16, ``UInt32, ``UInt64]

/-- The operations of a type of words that are functions of the runtime without an effect. -/
def onWord : List String := ["add", "sub", "mul", "div", "mod", "land", "lor", "xor", "shiftLeft", "shiftRight", "complement", "neg", "decEq",
  "decLt", "decLe", "toNat", "ofNat", "ofNatLT", "ofNatTruncate", "toUInt8", "toUInt16", "toUInt32", "toUInt64", "toUSize"]

/-- A function without a body in the program that has no effect besides its result. `Array.uset` writes to an array that nobody else
    has, or to a copy. -/
def quiet (n : Name) : Bool :=
  ImageRoute.quiet n || n == ``Array.uset || (wordTypes.contains n.getPrefix && onWord.any (n == n.getPrefix ++ .mkSimple ·)) ||
    [``Bool.toUInt8, ``Bool.toUInt16, ``Bool.toUInt32, ``Bool.toUInt64].contains n

/-- A request, and the compiled type of the result. -/
structure Asked extends Request where
  result : LNIRType

/-- Whether a function has the type of a chain, from an array of words to one, or that of a loop that gives a word. -/
def asked (type : Expr) : MetaM Bool :=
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
  if let some c := (← BuildExe.reachedCalls n).find? (!ProgramRoute.quiet ·) then return .error s!"reaches {c}"
  unless calledInC stockC symbol do return .error "no call"
  return .ok { decl := toString n, symbol, ordinary := symbol ++ "__ordinary", owned := !p.borrow, result }

/-- The functions on an array of words, in source order: requests, and the others with the reason. -/
def choose (stockC : String) : CoreM (Except String (List Asked × List Json)) := do
  let env ← getEnv
  let mut names := #[]
  for (n, _) in (Compiler.LCNF.impureExt.getState env).toList do
    if let some (.defnInfo ci) := env.find? n then
      if n != `main && ci.levelParams.isEmpty && ci.safety == .safe && (← (asked ci.type).run') then names := names.push n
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

/-- A function that gets an image: one that gives an array, or one that gives a word. -/
inductive Wrapper where
  | array (w : ArrayWrapper)
  | word (w : WordWrapper)

def Wrapper.names : Wrapper → ArrayWrapper
  | .array w => w
  | .word w => w.toArrayWrapper

def Wrapper.decl : Wrapper → LNIR0.Decl
  | .array w => arrayWrapper w
  | .word w => wordWrapper w

def Wrapper.sigs : Wrapper → List (String × List LNIRType × LNIRType)
  | .array w => w.sigs
  | .word w => w.sigs

/-- The wrappers of the functions that `x86-entry` accepted. For a function that gives a word it says from how many elements on the
machine code is faster, `least`, and which bits of the word for the CPU it needs, `mask`. -/
def wrappers (rs : List Asked) (o : Offer) : List Wrapper :=
  rs.filterMap fun r => do
    let j ← o.functions.find? fun j => (j.getObjValAs? String "decl").toOption == some r.decl
    let entry ← (j.getObjValAs? String "entry").toOption
    guard (o.plans.contains entry)
    let w : ArrayWrapper := { name := r.symbol, entry, cpuWord := o.reader, ordinary := r.ordinary, owned := r.owned }
    match r.result with
    | .scalar t =>
      let number (field : String) : Option (BitVec 64) := (j.getObjValAs? Nat field).toOption.map (.ofNat 64)
      return .word { w with result := t, least := ← number "least", mask := ← number "mask" }
    | _ => return .array w

/-- The wrappers as a module of their own, as in `ImageRoute`. -/
def wrapperModule (ws : List Wrapper) : LNIR0.Module :=
  { moduleName := "wrappers", decls := ws.map (·.decl), externSigs := (ws.flatMap (·.sigs)).eraseDups }

/-- `ImageRoute.install` for both kinds of wrapper. -/
def install (ws : List Wrapper) (o : Offer) (m : LNIR0.Module) (fallbacks : List (String × String)) (stockC : String) :
    Except String (LNIR0.Module × List (String × String) × String) := do
  let (m', fallbacks, c) ← ImageRoute.install (ws.map (·.names)) o m fallbacks stockC
  -- the call of a function that gives a word says so
  let added := m'.externSigs.drop m.externSigs.length |>.map fun (s, ps, t) =>
    (s, ps, ((ws.find? (·.names.name == s)).map (·.decl.retTy)).getD t)
  return ({ m' with externSigs := m.externSigs ++ added }, fallbacks, c)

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
      ("main", (dir / "Main.olean").toString), ("functions", toJson (rs.map (·.toRequest)))]).compress
    let out ← run "offer" #[dir.toString]
    if out.exitCode != 0 then return ← refuse s!"x86-entry offer (exit code {out.exitCode}): {tail (out.stdout ++ out.stderr)}" refused
    let o : Offer ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "offer.json")) >>= fromJson?)
    let refused := refused ++ o.refused
    let ws := ProgramRoute.wrappers rs o
    if ws.isEmpty then return ← refuse "every function refused" refused
    let some (callers, _) ← ArtifactCache.emitCachedModuleLLVMExtAttr? (ProgramRoute.wrapperModule ws) .x86_64
      | return ← refuse "the wrapper is not lowered" refused
    let changed ← match ProgramRoute.install ws o m fallbacks stockC with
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

end LeanNative.Driver.ProgramRoute
