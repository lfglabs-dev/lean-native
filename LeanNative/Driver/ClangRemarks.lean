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

/-- The reason of a site that got no vectors: a call if there is one, else what clang names first. `numbers` has them all. -/
def refusal (names : List String) : String × Bool × List (String × Nat) :=
  let names := match names.filter (· != "MissedDetails") with | [] => names | reasons => reasons
  ((names.find? isCall).getD (names.headD ""), true, names.eraseDups.map fun n => (n, names.count n))

def isVector (r : Remark) : Bool :=
  r.status == "Passed" && (r.pass != "loop-vectorize" || r.name == "Vectorized")

/-- The records of one function in one pass; `site` counts in clang's order. -/
def records (kind : SiteKind) (function : String) (rs : List Remark) : List Record :=
  (splitAfter lastOfSite rs).zipIdx.map fun (site, i) =>
    { decl := function, kind, site := i, why? := if site.any isVector then none else some (refusal (site.map (·.name))) }

/-- One stage per pass, with the functions of `lean` only. -/
def stages (lean : List String) (rs : List Remark) : List Stage :=
  passes.map fun (pass, kind) =>
    let mine := rs.filter fun r => r.pass == pass && lean.contains r.function
    let sites := (mine.map (·.function)).eraseDups.flatMap fun f => records kind f (mine.filter (·.function == f))
    { pass, sites, reasons := ((sites.filterMap (·.why?)).map fun w => (w.1, w.2.1)).eraseDups }

/-- `others`: functions with remarks that are no Lean functions, such as the runtime and the C `main`. -/
def render (source ltoMode : String) (lean : List String) (rs : List Remark) : Json :=
  .mkObj [("schema", .str "lean-native-clang-remarks/1"), ("source", .str source), ("lto", .str ltoMode),
    ("stages", .arr ((stages lean rs).zipIdx.map fun (s, i) => OptFacts.stageJson i s).toArray),
    ("others", toJson ((rs.map (·.function)).eraseDups.filter (!lean.contains ·)))]

private def passList : String := "|".intercalate (passes.map (·.1))

/-- Runs a command of clang once more. With `link` the remarks are those of LLD. LLD writes one file per module and names
them after `file`, which may be empty. The last `-o` counts. -/
def collect (run : String → Array String → Option String → IO String) (clang : String) (args : Array String)
    (input? : Option String) (link : Bool) : IO (List Remark) :=
  IO.FS.withTempDir fun dir => do
    let file := (dir / "remarks.yaml").toString
    let ask := if link then #[s!"-Wl,--opt-remarks-filename,{file}", s!"-Wl,--opt-remarks-passes,{passList}"]
      else #["-fsave-optimization-record", s!"-foptimization-record-file={file}", s!"-foptimization-record-passes={passList}"]
    let _ ← run clang (args ++ ask ++ #["-o", (dir / "dropped").toString]) input?
    let files := (← dir.readDir).filter (·.fileName.startsWith "remarks.yaml")
    if files.isEmpty then throw <| IO.userError s!"[lean-native] {flag}: clang wrote no remarks"
    let mut all := []
    for f in files.qsort (·.fileName < ·.fileName) do
      match parse (← IO.FS.readFile f.path) with
      | .ok rs => all := all ++ rs
      | .error e => throw <| IO.userError s!"[lean-native] {flag}: {e}"
    return all

/-- Writes the file. An error of the file system ends the build. -/
def write (file source ltoMode : String) (lean : List String) (rs : List Remark) : IO Unit := do
  try ArtifactCache.writeFileAtomic file ((render source ltoMode lean rs).compress ++ "\n")
  catch e => throw <| IO.userError s!"[lean-native] {flag}: cannot write {file}: {e}"

end LeanNative.Driver.ClangRemarks
