import LeanNative.Driver.Par

/-! # Functions of the program that run proved x86-64 machine code

The machine code, its proof, the wrapper and the checker are in `verification/machine-code/x86-64/entry`, which depends on this
package. So they are reached through its program `x86-entry`: `offer` gives the object with the code and the LLVM text of the
wrappers, `check` looks at the linked program. Without that program the build is the ordinary one.

The function `f` keeps its symbol, which the wrapper takes; its ordinary code gets a new name and runs when the image cannot. -/

namespace LeanNative.Driver.ImageRoute
open Lean LeanNative.IR

-- both also in `positionalInput?`
abbrev helperFlag := "--x86-entry"
abbrev fnFlag := "--x86-entry-fn"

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
  functions : List Json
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

def request (n : Name) : CoreM (Except String Request) := do
  let some sig ← Compiler.LCNF.getImpureSignature? n | return .error s!"{n}: no compiled function"
  let #[p] := sig.params | return .error s!"{n}: not one argument"
  let isObj (e : Expr) := (LCNFIngest.classifyImpureType? e).toOption == some .obj
  unless isObj p.type && isObj sig.type do return .error s!"{n}: not on objects"
  let symbol := LCNFIngest.mangleDeclName "" n
  return .ok { decl := toString n, symbol, ordinary := symbol ++ "__ordinary", owned := !p.borrow }

/-- The functions that are to get an image. -/
def choose (fn : String) : CoreM (Except String (List Request)) := do
  if fn.isEmpty then return .error s!"no {fnFlag}"
  return (← request fn.toName).map ([·])

def tryPrepare (helperPath fn : String) (result : IO.Ref Outcome) : BuildExe.Prepare := fun m fallbacks stockC => do
  let refuse (why : String) := do
    result.set (ordinary why)
    return (m, fallbacks, stockC)
  let exe ← match ← helper helperPath with
    | .ok exe => pure exe
    | .error why => return ← refuse why
  let rs ← match ← choose fn with
    | .ok rs => pure rs
    | .error why => return ← refuse why
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeFile (dir / "request.json") (toJson rs).compress
    let out ← IO.Process.output { cmd := exe.toString, args := #["offer", dir.toString], env := #[("LEAN_ABORT_ON_PANIC", "1")] }
    if out.exitCode != 0 then return ← refuse s!"x86-entry offer: {tail (out.stdout ++ out.stderr)}"
    let o : Offer ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "offer.json")) >>= fromJson?)
    let changed ← match install rs o m fallbacks stockC with
      | .ok changed => pure changed
      | .error why => return ← refuse why
    let check (file callers : String) : IO Unit := do
      let out ← IO.Process.output { cmd := exe.toString, args := #["check", file, callers] ++ o.plans
                                    env := #[("LEAN_ABORT_ON_PANIC", "1")] }
      let answer := Json.parse out.stdout
      match out.exitCode, answer >>= Json.getObj? with
      | 0, .ok fields => result.modify fun r => { r with fields := r.fields ++ fields.toList }
      | code, _ => throw <| .userError s!"[lean-native] the linked program was refused (exit code {code}): {tail (out.stdout ++ out.stderr)}"
    result.set { fields := [("path", "image"), ("functions", toJson o.functions)]
                 image? := some { object := ← IO.FS.readBinFile (dir / "image.o"), callers := ← IO.FS.readFile (dir / "wrapper.ll"), check } }
    return changed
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
