import LeanNative.Driver.OptFacts

/-!
# `build-exe --clang-remarks FILE` (`LeanNative.Driver.ClangRemarks`)

What clang's vectorizers did with the loops of each Lean function, as records in the format of `--opt-facts`. The compiler
that makes the program is not asked: the same command runs once more for its remarks, and that output is dropped. With
ThinLTO the loops are vectorized by the linker, so then the link runs twice.
-/

namespace LeanNative.Driver.ClangRemarks
open Lean (Json toJson)
open LeanNative.Transform.Decision

def flag := "--clang-remarks"

/-- The two passes that turn scalar code into vector code, and what a site of each is. -/
def passes : List (String × SiteKind) := [("loop-vectorize", .loop), ("slp-vectorizer", .group)]

/-- One entry of clang's file. `status` is `Passed`, `Missed` or `Analysis`. -/
structure Remark where
  status : String
  pass : String
  name : String
  function : String
  deriving Repr, DecidableEq

/-- A Lean symbol holds no `.`; LLVM adds suffixes with one to the copies it makes (`f.llvm.123`). -/
def symbolOf (function : String) : String := (function.splitOn ".").headD ""

/-- The remarks of one file. An entry begins with `--- !Status`; its own fields begin a line. An entry without the three
fields is an error: another version of clang may write another format. -/
def parse (text : String) : Except String (List Remark) := do
  let entries := (("\n" ++ text).splitOn "\n--- !").drop 1
  if entries.isEmpty && !text.trimAscii.isEmpty then throw "no remark found in clang's file"
  entries.mapM fun entry => do
    let lines := entry.splitOn "\n"
    let field (key : String) : Except String String :=
      match lines.find? (·.startsWith (key ++ ":")) with
      | some l => .ok ((l.drop (key.length + 1)).trimAscii.toString.replace "'" "")
      | none => .error s!"a remark of clang without {key}"
    return { status := (lines.headD "").trimAscii.toString, pass := ← field "Pass", name := ← field "Name",
             function := symbolOf (← field "Function") }

/-- Splits after each element that satisfies `last`. What follows the last one is a part of its own. -/
def splitAfter {α : Type} (last : α → Bool) : List α → List (List α)
  | [] => []
  | x :: xs =>
    if last x then [x] :: splitAfter last xs
    else match splitAfter last xs with
      | [] => [[x]]
      | part :: parts => (x :: part) :: parts

/-- No remark is lost or counted twice. -/
theorem flatten_splitAfter {α : Type} (last : α → Bool) (xs : List α) : (splitAfter last xs).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold splitAfter
    split
    · simp [ih]
    · split <;> rename_i h <;> rw [h] at ih <;> simp_all

/-- The remark that ends those of one loop: what was done with it, or `MissedDetails` after the reasons against it. That
vectors do not pay is followed by whether interleaving does. In the other pass each remark is a site. -/
def lastOfSite (r : Remark) : Bool :=
  r.pass != "loop-vectorize" || r.status == "Passed" || (r.status == "Missed" && r.name != "VectorizationNotBeneficial")

/-- The remarks that say that a loop holds a call without a vector version. -/
def isCall (name : String) : Bool := name == "CantVectorizeLibcall" || name == "CantVectorizeCall"

/-- The reason of a site that got no vectors: a call if there is one, else what clang names first. The list has all that
clang names, with their numbers. -/
def refusal (names : List String) : String × List (String × Nat) :=
  let names := match names.filter (· != "MissedDetails") with | [] => names | reasons => reasons
  ((names.find? isCall).getD (names.headD ""), names.eraseDups.map fun n => (n, names.count n))

def isVector (r : Remark) : Bool :=
  r.status == "Passed" && (r.pass != "loop-vectorize" || r.name == "Vectorized")

/-- A record and all obstacles that clang names there. -/
abbrev Site := Record × List (String × Nat)

/-- The sites of one function in one pass; `site` counts in clang's order. -/
def sitesOf (kind : SiteKind) (function : String) (rs : List Remark) : List Site :=
  (splitAfter lastOfSite rs).zipIdx.map fun (site, i) =>
    if site.any isVector then (⟨function, kind, i, none⟩, [])
    else let (reason, all) := refusal (site.map (·.name)); (⟨function, kind, i, some (reason, none)⟩, all)

/-- One stage per pass, with the functions of `lean` only. -/
def stages (lean : List String) (rs : List Remark) : List (String × List Site) :=
  passes.map fun (pass, kind) =>
    let mine := rs.filter fun r => r.pass == pass && lean.contains r.function
    (pass, (mine.map (·.function)).eraseDups.flatMap fun f => sitesOf kind f (mine.filter (·.function == f)))

def siteJson (s : Site) : Json :=
  let json := OptFacts.recordJson s.1
  if s.2.isEmpty then json else json.setObjVal! "obstacles" (.mkObj (s.2.map fun (n, count) => (n, toJson count)))

/-- A stage of `--opt-facts`, with the obstacles of each site. The reasons are those that clang gave, not a closed list. -/
def stageJson (i : Nat) (pass : String) (sites : List Site) : Json :=
  let records := sites.map (·.1)
  (OptFacts.stageJson i { pass, sites := records, reasons := ((records.filterMap (·.why?)).map (·.1)).eraseDups }).setObjVal!
    "decisions" (.arr (sites.toArray.map siteJson))

/-- `others`: functions with remarks that are no Lean functions, such as the runtime and the C `main`. -/
def render (source ltoMode : String) (lean : List String) (rs : List Remark) : Json :=
  .mkObj [("schema", .str "lean-native-clang-remarks/1"), ("source", .str source), ("lto", .str ltoMode),
    ("stages", .arr ((stages lean rs).zipIdx.map fun ((pass, sites), i) => stageJson i pass sites).toArray),
    ("others", toJson ((rs.map (·.function)).eraseDups.filter (!lean.contains ·)))]

/-- The text of the file. -/
def text (source ltoMode : String) (lean : List String) (rs : List Remark) : String :=
  (render source ltoMode lean rs).compress ++ "\n"

/-- The files of `--opt-facts` and `--clang-remarks`. Both follow the same rule: the name is free. -/
def sinks (args : List String) : IO (Option OptFacts.Sink × Option OptFacts.Sink) := do
  let facts ← OptFacts.Sink.ofArgs args
  let remarks ← OptFacts.Sink.ofArgs args flag
  if remarks.isSome && facts.map (·.file) == remarks.map (·.file) then
    throw <| IO.userError s!"[lean-native] {OptFacts.flag} and {flag} name the same file"
  return (facts, remarks)

private def passList : String := "|".intercalate (passes.map (·.1))

/-- Calls `run`, which made the output of the build from `args`, once more. With `link` the remarks are those of LLD. LLD
writes one file per module and names them after `file`, which may be empty. The last `-o` counts. -/
def collect (run : Array String → IO Unit) (args : Array String) (link : Bool) : IO (List Remark) :=
  IO.FS.withTempDir fun dir => do
    let file := (dir / "remarks.yaml").toString
    let ask := if link then #[s!"-Wl,--opt-remarks-filename,{file}", s!"-Wl,--opt-remarks-passes,{passList}"]
      else #["-fsave-optimization-record", s!"-foptimization-record-file={file}", s!"-foptimization-record-passes={passList}"]
    run (args ++ ask ++ #["-o", (dir / "dropped").toString])
    let files := (← dir.readDir).filter (·.fileName.startsWith "remarks.yaml")
    if files.isEmpty then throw <| IO.userError s!"[lean-native] {flag}: clang wrote no remarks"
    let mut all := []
    for f in files.qsort (·.fileName < ·.fileName) do
      match parse (← IO.FS.readFile f.path) with
      | .ok rs => all := all ++ rs
      | .error e => throw <| IO.userError s!"[lean-native] {flag}: {e}"
    return all

end LeanNative.Driver.ClangRemarks
