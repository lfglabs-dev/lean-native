import Entry.Count
import Entry.Files
import Entry.Name
import Rules.Gate

/-!
# `arm64-entry`: the part of `lean-native build-exe` that needs the CPU model

`arm64-entry offer DIR` reads `DIR/request.json`, the functions of the program that may get an entry. It decides about each (`Gate.lean`, `Count.lean`)
and writes `DIR/image.o` and `DIR/offer.json`.
`arm64-entry check FILE PLAN,PLAN... OBJECT...` looks at the linked program `FILE`; the `OBJECT`s are those with the callers: the wrappers,
and stock's object. It prints the fields for the receipt, or the reason of the refusal, and then ends with exit code 1.
-/

open Lean Entry

/-- A function of the program: its Lean name, its symbol, the symbol of its ordinary code, whether it owns its argument, and
the bits of an element. -/
structure Request where
  decl : String
  symbol : String
  ordinary : String
  owned : Bool
  elem : Nat
  deriving FromJson, ToJson

/-- `sysroot` is the toolchain; `main` is the program's module, an `.olean` file. -/
structure Question where
  sysroot : String
  main : String
  functions : List Request
  deriving FromJson

/-- The folder with the compiled `Rules.Term`, `Rules.Total`, `Rules.Wide` and `Rules.Join`, next to the package that this program was built in. -/
def termFiles : IO System.FilePath := do
  let some all := (List.range 6).foldl (fun p _ => p >>= (·.parent)) (some (← IO.appPath)) | throw (.userError "no package around arm64-entry")
  return all / "rules" / ".lake" / "build" / "lib" / "lean" / "Rules"

unsafe def offer (dir : System.FilePath) : IO Unit := do
  let q : Question ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "request.json")) >>= fromJson?)
  let answers ← Gate.acceptAll makers q.sysroot (← termFiles) q.main (q.functions.map (·.decl.toName))
  let both := (q.functions.zip answers).map fun (r, a) => (r, a.bind fun a => match Count.loses r.elem a.plan with
    | some why => .error why
    | none => .ok a)
  let refused := both.filterMap fun | (r, .error why) => some (Json.mkObj [("decl", r.decl), ("reason", why)]) | _ => none
  let uses := both.filterMap fun | (r, .ok a) => some (r, a) | _ => none
  let plans := (uses.map (·.2.plan)).foldl (fun ps p => if ps.any (·.name == p.name) then ps else ps ++ [p]) []
  IO.FS.writeBinFile (dir / "image.o") (← IO.ofExcept (Files.object plans))
  let functions := uses.map fun (r, a) => Json.mkObj [("decl", r.decl), ("symbol", r.symbol), ("entry", a.plan.name),
    ("bits", toJson a.word?), ("theorem", a.statement), ("axioms", toJson (a.axioms.map toString))]
  IO.FS.writeFile (dir / "offer.json") (Json.mkObj [("plans", toJson (plans.map (·.name))), ("cpuWord", Files.cpuWordName),
    ("functions", toJson functions), ("refused", toJson refused)]).compress

def check (file : String) (names objects : List String) : IO (Except String Json) := do
  let bytes ← IO.FS.readBinFile file
  let called ← objects.mapM (IO.FS.readBinFile ⟨·⟩)
  return do
    let ps ← names.mapM fun n => match planOf? n with
      | some p => pure p
      | none => throw s!"no plan {n}"
    let images ← Files.checked bytes called ps
    return Json.mkObj [("checked", "accepted"), ("images", toJson images), ("executable_sha256", Sha256.hex bytes)]

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["offer", dir] => offer dir; return 0
  | "check" :: file :: names :: objects =>
    match ← check file (names.splitOn ",") objects with
    | .ok j => IO.println j.compress; return 0
    | .error e => IO.println e; return 1
  | _ => IO.eprintln "arm64-entry offer DIR | check FILE PLAN,PLAN... OBJECT..."; return 2
