import Entry.Files
import Entry.Wrapper

/-!
# `x86-entry`: the part of `lean-native build-exe` that needs the CPU model

`x86-entry offer DIR` reads `DIR/request.json`, the functions of the program that may get an entry, and writes `DIR/image.o`,
`DIR/wrapper.ll` and `DIR/offer.json`.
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

def offer (dir : System.FilePath) : IO Unit := do
  let rs : List Request ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "request.json")) >>= fromJson?)
  let uses := rs.map fun r => (r, filterPlan)
  IO.FS.writeBinFile (dir / "image.o") (← IO.ofExcept (Files.object [filterPlan]))
  IO.FS.writeFile (dir / "wrapper.ll") (Wrapper.text Files.cpuWordName (uses.map fun (r, p) =>
    { symbol := r.symbol, ordinary := r.ordinary, entry := p.name, owned := r.owned }))
  let functions := uses.map fun (r, p) => Json.mkObj [("decl", r.decl), ("symbol", r.symbol), ("entry", p.name)]
  IO.FS.writeFile (dir / "offer.json") (Json.mkObj [("plans", toJson [filterPlan.name]), ("init", Wrapper.initName),
    ("symbols", toJson [filterPlan.name, Files.cpuWordName, Wrapper.initName]), ("functions", toJson functions)]).compress

def check (file caller : String) (names : List String) : IO (Except String Json) := do
  let (bytes, called) := (← IO.FS.readBinFile file, ← IO.FS.readBinFile caller)
  return do
    let ps ← names.mapM fun n => match Files.plans.find? (·.name == n) with
      | some p => pure p
      | none => throw s!"no plan {n}"
    let images ← Files.checked bytes called ps
    return Json.mkObj [("checked", "accepted"), ("images", toJson images), ("executable_sha256", Sha256.hex bytes)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["offer", dir] => offer dir; return 0
  | "check" :: file :: caller :: names =>
    match ← check file caller names with
    | .ok j => IO.println j.compress; return 0
    | .error e => IO.println e; return 1
  | _ => IO.eprintln "x86-entry offer DIR | check FILE CALLER PLAN..."; return 2
