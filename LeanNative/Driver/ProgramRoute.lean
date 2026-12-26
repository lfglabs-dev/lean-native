import LeanNative.Driver.ImageRoute

/-! # Which functions of the program are asked about, and what they may call

`ImageRoute` was made for one filter. Here is the same route for every function on an array of words that `x86-entry` can read: the
functions that the compiled code may reach are those of filters, maps and loops, and of all operations on words. The rest is taken
from `ImageRoute`: the files, the change of the symbols, the check of the linked program, the receipt. -/

namespace LeanNative.Driver.ProgramRoute
open Lean LeanNative.IR ImageRoute

/-- A function without a body in the program that has no effect besides its result. `Array.uset` writes to an array that nobody else
    has, or to a copy. -/
def quiet (n : Name) : Bool :=
  ImageRoute.quiet n || [``Array.uset, ``UInt32.complement].contains n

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
  if let some c := (← BuildExe.reachedCalls n).find? (!ProgramRoute.quiet ·) then return .error s!"reaches {c}"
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

end LeanNative.Driver.ProgramRoute
