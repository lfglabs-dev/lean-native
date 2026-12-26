import Entry.Files
import Entry.Name
import Rules.Gate
import Entry.FoldWrapper

/-!
# `x86-entry`: the part of `lean-native build-exe` that needs the CPU model

`x86-entry offer DIR` reads `DIR/request.json`, the functions of the program that may get an entry. It decides about each (`Gate.lean`)
and writes `DIR/image.o`, `DIR/wrapper.ll` and `DIR/offer.json`.
`x86-entry check FILE CALLER PLAN...` looks at the linked program `FILE`; `CALLER` is the object made from the wrappers. It
prints the fields for the receipt, or the reason of the refusal, and then ends with exit code 1.
-/

open Lean Entry

/-- A function of the program: its Lean name, its symbol, the symbol of its ordinary code, and whether it owns its argument. -/
structure Request where
  decl : String
  symbol : String
  ordinary : String
  owned : Bool
  deriving FromJson, ToJson

/-- `sysroot` is the toolchain; `main` is the program's module, an `.olean` file. -/
structure Question where
  sysroot : String
  main : String
  functions : List Request
  deriving FromJson

/-- The folder with the compiled `Rules.Term`, `Rules.Total`, `Rules.Wide` and `Rules.Join`, next to the package that this program was built in. -/
def termFiles : IO System.FilePath := do
  let some all := (List.range 6).foldl (fun p _ => p >>= (·.parent)) (some (← IO.appPath)) | throw (.userError "no package around x86-entry")
  return all / "rules" / ".lake" / "build" / "lib" / "lean" / "Rules"

unsafe def offer (dir : System.FilePath) : IO Unit := do
  let q : Question ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "request.json")) >>= fromJson?)
  let answers ← Gate.acceptAll makers q.sysroot (← termFiles) q.main (q.functions.map (·.decl.toName))
  let both := q.functions.zip answers
  let refused := both.filterMap fun | (r, .error why) => some (Json.mkObj [("decl", r.decl), ("reason", why)]) | _ => none
  let uses := both.filterMap fun | (r, .ok a) => some (r, a) | _ => none
  let plans := (uses.map (·.2.plan)).foldl (fun ps p => if ps.any (·.name == p.name) then ps else ps ++ [p]) []
  IO.FS.writeBinFile (dir / "image.o") (← IO.ofExcept (Files.object plans))
  let use (r : Request) (a : Gate.Accepted Plan) : Wrapper.Use := { symbol := r.symbol, ordinary := r.ordinary, entry := a.plan.name, owned := r.owned }
  let arrays := uses.filterMap fun (r, a) => if a.word?.isNone then some (use r a) else none
  let words := uses.filterMap fun (r, a) => return { use r a with bits := ← [(8, .i8), (16, .i16), (32, .i32), (64, .i64)].lookup (← a.word?) }
  -- for the tests: an entry is called for short arrays too
  let always := (← IO.getEnv "X86_ENTRY_ALWAYS").isSome
  let least (n : String) : FoldWrapper.Least := match if always then none else plans.find? (·.name == n) with
    | some p => ⟨least p, mask p.needs⟩
    | none => ⟨0, 0⟩
  IO.FS.writeFile (dir / "wrapper.ll") (FoldWrapper.text Files.cpuWordName least arrays words)
  let functions := uses.map fun (r, a) => Json.mkObj [("decl", r.decl), ("symbol", r.symbol), ("entry", a.plan.name),
    ("theorem", a.statement), ("axioms", toJson (a.axioms.map toString))]
  let names := plans.map (·.name)
  IO.FS.writeFile (dir / "offer.json") (Json.mkObj [("plans", toJson names), ("init", Wrapper.initName),
    ("symbols", toJson (names ++ [Files.cpuWordName, Wrapper.initName])), ("functions", toJson functions),
    ("refused", toJson refused)]).compress

def check (file caller : String) (names : List String) : IO (Except String Json) := do
  let (bytes, called) := (← IO.FS.readBinFile file, ← IO.FS.readBinFile caller)
  return do
    let ps ← names.mapM fun n => match planOf? n with
      | some p => pure p
      | none => throw s!"no plan {n}"
    let images ← Files.checked bytes called ps
    return Json.mkObj [("checked", "accepted"), ("images", toJson images), ("executable_sha256", Sha256.hex bytes)]

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["offer", dir] => offer dir; return 0
  | "check" :: file :: caller :: names =>
    match ← check file caller names with
    | .ok j => IO.println j.compress; return 0
    | .error e => IO.println e; return 1
  | _ => IO.eprintln "x86-entry offer DIR | check FILE CALLER PLAN..."; return 2
