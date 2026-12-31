import Entry.Files
import Entry.Accept

/-!
# `x86-entry`: the part of `lean-native build-exe` that needs the CPU model

`x86-entry offer DIR` reads `DIR/request.json`, the functions of the program that may get an entry. It looks for proofs (`Gate.lean`)
and writes them in `DIR`, and `DIR/offer.json`.
`x86-entry accept DIR` decides about each proof (`Accept.lean`) and writes `DIR/image.o` and `DIR/accepted.json`.
`x86-entry check FILE PLAN,PLAN... FUNCTION,... OBJECT...` looks at the linked program `FILE`; the `OBJECT`s are those with the callers:
the wrappers with the function that asks for the feature word, and stock's object, which has none. Only the `FUNCTION`s may call the codes and
the function that makes the feature word; the object that defines these must not be an `OBJECT`. It prints the fields for the receipt, or the
reason of the refusal, and then ends with exit code 1.
-/

open Lean Entry

/-- A function of the program: its Lean name, its symbol, the symbol of its ordinary code, and whether it owns its argument. -/
structure Request where
  decl : String
  symbol : String
  ordinary : String
  owned : Bool
  deriving FromJson, ToJson

/-- `sysroot` is the toolchain, `lib` the compiled root package; `main` is the program's module, an `.olean` file; `declared` are the
symbols of its functions. -/
structure Question where
  sysroot : String
  lib : String
  declared : List String
  main : String
  functions : List Request
  deriving FromJson

/-- The compiled `Entry.Spec` of the package that this program was built in. -/
def specFile : IO System.FilePath := do
  let some build := (← IO.appPath).parent >>= (·.parent) | throw (.userError "no package around x86-entry")
  return build / "lib" / "lean" / "Entry" / "Spec.olean"

/-- What `offer` hands to `accept`. -/
structure Offer where
  mainSha256 : String
  found : List Gate.Found
  refused : List Json
  deriving FromJson, ToJson

def question (dir : System.FilePath) : IO Question := do
  IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "request.json")) >>= fromJson?)

def refusal (decl why : String) : Json := Json.mkObj [("decl", decl), ("reason", why)]

unsafe def offer (dir : System.FilePath) : IO Unit := do
  let q ← question dir
  let some mainSha256 := (← LeanNative.Replace.Gate.digests #[q.main])[0]? | throw (.userError "no digest")
  let answers ← Gate.findAll q.sysroot (← specFile) q.main dir (q.functions.map (·.decl.toName))
  let both := q.functions.zip answers
  let found := both.filterMap (·.2.toOption)
  let refused := both.filterMap fun | (r, .error why) => some (refusal r.decl why) | _ => none
  IO.FS.writeFile (dir / "offer.json") (toJson { mainSha256, found, refused : Offer }).compress

def accept (dir : System.FilePath) : IO Unit := do
  searchPathRef.set []
  let q ← question dir
  let o : Offer ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "offer.json")) >>= fromJson?)
  let files : Gate.Files := { sysroot := q.sysroot, lib := q.lib, spec := ← specFile, main := q.main, mainSha256 := o.mainSha256 }
  let mut uses := []
  let mut refused := o.refused
  for r in q.functions do
    if let some f := o.found.find? (·.fn == r.decl) then
      match ← Gate.accept files f r.symbol q.declared with
      | .ok a => uses := uses ++ [(r, f, a)]
      | .error why => refused := refused ++ [refusal r.decl why]
  let plans := Files.plans.filter fun p => uses.any fun (_, _, a) => a.plan.name == p.name
  IO.FS.writeBinFile (dir / "image.o") (← IO.ofExcept (Files.object plans))
  let functions := uses.map fun (r, f, a) => Json.mkObj [("decl", r.decl), ("symbol", r.symbol), ("entry", a.plan.name),
    ("theorem", f.thm), ("statement", a.statement), ("table", Json.mkObj (a.table.map fun ((m, d) : String × String) => (m, toJson d)))]
  IO.FS.writeFile (dir / "accepted.json") (Json.mkObj [("plans", toJson (plans.map (·.name))), ("cpuWord", Files.cpuWordName),
    ("functions", toJson functions), ("refused", toJson refused)]).compress

def check (file : String) (names allowed objects : List String) : IO (Except String Json) := do
  let bytes ← IO.FS.readBinFile file
  let called ← objects.mapM (IO.FS.readBinFile ⟨·⟩)
  return do
    let ps ← names.mapM fun n => match Files.plans.find? (·.name == n) with
      | some p => pure p
      | none => throw s!"no plan {n}"
    let images ← Files.checked bytes (allowed.map (·.toUTF8)) called ps
    return Json.mkObj [("checked", "accepted"), ("images", toJson images), ("executable_sha256", Sha256.hex bytes)]

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["offer", dir] => offer dir; return 0
  | ["accept", dir] => accept dir; return 0
  | "check" :: file :: names :: allowed :: objects =>
    match ← check file (names.splitOn ",") (allowed.splitOn ",") objects with
    | .ok j => IO.println j.compress; return 0
    | .error e => IO.println e; return 1
  | _ => IO.eprintln "x86-entry offer DIR | accept DIR | check FILE PLAN,PLAN... FUNCTION,... OBJECT..."; return 2
