import LeanNative.Driver.OptFacts

/-!
# `build-exe --clang-remarks FILE` (`LeanNative.Driver.ClangRemarks`)

What clang's vectorizers did with the loops of each Lean function, as records in the format of `--opt-facts`. The compiler
that makes the program is not asked: the same command runs once more for its remarks, and that output is dropped. With
ThinLTO the loops are vectorized by the linker, so then the link runs twice. An error of that second run ends the build; it
never changes which program is built.
-/

namespace LeanNative.Driver.ClangRemarks
open Lean (Json toJson)
open LeanNative.Transform.Decision

def flag := "--clang-remarks"

/-- The two passes that turn scalar code into vector code, and what a site of each is. -/
def passes : List (String × SiteKind) := [("loop-vectorize", .loop), ("slp-vectorizer", .group)]

/-- One entry of clang's file. `status` is one of `statuses`. -/
structure Remark where
  status : String
  pass : String
  name : String
  function : String
  deriving Repr, DecidableEq

/-- The kinds of remarks that LLVM writes (`YAMLRemarkSerializer.cpp`). -/
def statuses : List String := ["Passed", "Missed", "Analysis", "AnalysisFPCommute", "AnalysisAliasing", "Failure"]

/-- A name in parts, the last one first, without the suffixes of LLVM's copies. `number`: one was dropped just before. -/
def dropSuffixes (number : Bool) : List String → List String
  | [] => []
  | part :: rest =>
    if rest.isEmpty then [part]
    else if number && ["llvm", "specialized", "cold"].contains part then dropSuffixes false rest
    else if !part.isEmpty && part.all (·.isDigit) then dropSuffixes true rest
    else part :: rest

/-- The function that a copy was made of. LLVM names its copies `f.llvm.123` (ThinLTO), `f.specialized.1`, `f.cold.1` and,
if a name is taken, `f.1`. Any other name stays as it is. -/
def symbolOf (function : String) : String :=
  match ".".intercalate (dropSuffixes false (function.splitOn ".").reverse).reverse with
  | "" => function
  | name => name

/-! ## The file

LLVM writes a small part of YAML (`YAMLRemarkSerializer.cpp`): `--- !Kind`, fields in a fixed order, `...`. Only `Args` and a
long `DebugLoc` go over several lines. The file is cut into remarks first, at the lines that begin with `...`, and then each
remark into fields by the indentation, so nothing that is open reaches the next one. All of it is checked, also what nobody
reads here. Any other form is an error with its line: another version of clang may write another format. -/

/-- The one-letter escapes of YAML. -/
def escapes : List (Char × Nat) := [('0', 0), ('a', 7), ('b', 8), ('t', 9), ('n', 10), ('v', 11), ('f', 12), ('r', 13), ('e', 27),
  (' ', 32), ('"', 34), ('/', 47), ('\\', 92), ('N', 0x85), ('_', 0xA0), ('L', 0x2028), ('P', 0x2029)]

/-- The text after an opening `"`, up to the closing one, which has to be the last character. -/
def unescape : List Char → Except String (List Char)
  | [] => throw "a quoted name without its end"
  | '"' :: rest => if rest.isEmpty then return [] else throw "a quoted name without its end"
  | '\\' :: c :: rest => do
    let digits := if c == 'x' then 2 else if c == 'u' then 4 else if c == 'U' then 8 else 0
    let hex := rest.take digits
    let some code := if digits == 0 then escapes.lookup c else
        if hex.length == digits && hex.all (fun d => "0123456789abcdefABCDEF".contains d) then
          some (hex.foldl (fun n d => 16 * n + (if d.isDigit then d.toNat - 48 else d.toLower.toNat - 87)) 0) else none
      | throw s!"a name with an unknown escape: \\{c}"
    unless code.isValidChar do throw s!"a name with an unknown escape: \\{c}"
    return Char.ofNat code :: (← unescape (rest.drop digits))
  | c :: rest => return c :: (← unescape rest)
termination_by l => l.length
decreasing_by all_goals simp <;> omega

/-- A text as LLVM writes it (`needsQuotes` in `YAMLTraits.h`): plain if it has only letters, digits and `_-^., ` or a tab; in
single quotes, where `''` stands for one quote; or in double quotes with escapes, for control characters and all outside
ASCII. -/
def scalar (text : String) : Except String String := do
  if text.startsWith "'" then
    let inner := ((text.drop 1).dropEnd 1).toString
    if text.length < 2 || !text.endsWith "'" || (inner.replace "''" "").contains '\'' then throw "a quoted name without its end"
    return inner.replace "''" "'"
  if text.startsWith "\"" then return String.ofList (← unescape (text.toList.drop 1))
  if text.isEmpty then throw "an empty name"
  if text.startsWith "-" || text.trimAscii.toString != text || !text.toList.all (fun c => c.isAlphanum || "_-^., \t".contains c) then
    throw s!"a name in another form: {text}"
  return text

/-- A line of the file with its number. -/
abbrev Line := Nat × String

def fail {α : Type} (n : Nat) (why : String) : Except String α := throw s!"line {n} of clang's file: {why}"

def spaces (l : String) : Nat := (l.toList.takeWhile (· == ' ')).length

/-- `key: value`, where only the lines of `more` are deeper than the key. -/
structure Field where
  line : Nat
  key : String
  value : String
  more : List Line

/-- The fields whose keys stand after `indent` spaces. -/
def fields (indent : Nat) (lines : List Line) : Except String (List Field) :=
  (lines.splitBy fun _ (_, l) => spaces l > indent).mapM fun
    | [] => throw "no line"
    | (n, l) :: more => do
      let text := l.toList.drop indent
      let key := text.takeWhile fun c => c.isAlphanum || c == '_'
      let value := text.drop (key.length + 1)
      unless spaces l == indent && !key.isEmpty && text[key.length]? == some ':' && (value.isEmpty || value.head? == some ' ') do
        fail n s!"unknown field: {l}"
      return { line := n, key := String.ofList key, value := String.ofList (value.dropWhile (· == ' ')), more }

def Field.fail {α : Type} (f : Field) (why : String) : Except String α := ClangRemarks.fail f.line why

/-- A text on one line. -/
def Field.text (f : Field) : Except String String := do
  if let (n, _) :: _ := f.more then ClangRemarks.fail n "a field over several lines"
  match scalar f.value with
  | .ok text => return text
  | .error why => f.fail why

def isNumber (text : String) : Bool := !text.isEmpty && text.toList.all (·.isDigit)

def Field.number (f : Field) : Except String Unit := do
  unless isNumber f.value && f.more.isEmpty do f.fail s!"{f.key} is no number"

/-- `{ File: a.c, Line: 1, Column: 2 }`. In a long line LLVM goes to a new line after a `, `. -/
def Field.location (f : Field) : Except String Unit := do
  let whole := String.join (f.value :: f.more.map fun (_, l) => (l.drop (spaces l)).toString)
  let ok := match (whole.splitOn ", ").reverse with
    | column :: line :: file =>
      let file := ", ".intercalate file.reverse
      column.startsWith "Column: " && column.endsWith " }" && isNumber ((column.drop 8).dropEnd 2).toString &&
        line.startsWith "Line: " && isNumber (line.drop 6).toString &&
        file.startsWith "{ File: " && ((scalar (file.drop 8).toString) matches .ok _)
    | _ => false
  unless ok do f.fail s!"{f.key} is no location"

/-- The value of `Args`: a list, each entry with one text under a key of its own and perhaps a location. A text with several
line breaks stands below its key, after `|`. -/
def Field.args (f : Field) : Except String Unit := do
  unless f.value.isEmpty do f.fail "Args is no list"
  for entry in f.more.splitBy fun _ (_, l) => !l.startsWith "  - " do
    let (n, first) :: rest := entry | continue
    unless first.startsWith "  - " do ClangRemarks.fail n "Args is no list"
    let text :: location ← fields 4 ((n, "    " ++ (first.drop 4).toString) :: rest) | continue
    if text.value == "|" then
      unless !text.more.isEmpty && text.more.all (spaces ·.2 ≥ 6) do text.fail "a text without its lines"
    else discard text.text
    match location with
    | [] => pure ()
    | [l] => if l.key == "DebugLoc" then l.location else l.fail s!"unknown field: {l.key}"
    | _ :: l :: _ => l.fail s!"unknown field: {l.key}"

/-- The fields of a remark in LLVM's order. -/
def keys : List String := ["Pass", "Name", "DebugLoc", "Function", "Hotness", "Args"]

/-- One remark: the lines up to the first that begins with `...`. -/
def remark (lines : List Line) : Except String Remark := do
  let (n, first) :: rest := lines | throw "no line"
  unless first.startsWith "--- !" do fail n "no remark begins here"
  let status := (first.drop 5).toString
  unless statuses.contains status do fail n s!"unknown kind of remark: {status}"
  let (stop, last) := rest.getLastD (n, first)
  if let some (n, _) := rest.find? (·.2.startsWith "---") then fail n "a remark begins inside another"
  unless last.startsWith "..." do fail stop "the file ends inside a remark"
  unless last == "..." do fail stop s!"unknown field: {last}"
  let mut seen : List (String × String) := []
  for f in ← fields 0 rest.dropLast do
    unless keys.contains f.key do f.fail s!"unknown field: {f.key}: {f.value}"
    if (seen.lookup f.key).isSome then f.fail s!"a second {f.key}"
    if seen.any fun (key, _) => keys.idxOf f.key < keys.idxOf key then f.fail s!"{f.key} is not in its place"
    let mut value := ""
    match f.key with
    | "DebugLoc" => f.location
    | "Hotness" => f.number
    | "Args" => f.args
    | _ =>
      value ← f.text
      if value.isEmpty then f.fail "an empty name"
    if f.key == "Pass" && (passes.lookup value).isNone then f.fail s!"a pass that was not asked for: {value}"
    seen := (f.key, value) :: seen
  let field (key : String) : Except String String :=
    match seen.lookup key with
    | some value => .ok value
    | none => fail stop s!"the remark that ends here has no {key}"
  return { status, pass := ← field "Pass", name := ← field "Name", function := symbolOf (← field "Function") }

/-- The remarks of one file. -/
def parse (text : String) : Except String (List Remark) := do
  if text.isEmpty then return []
  let lines := (text.splitOn "\n").zipIdx 1 |>.map fun (l, n) => (n, l)
  let whole := text.endsWith "\n"
  let rs ← ((if whole then lines.dropLast else lines).splitBy fun (_, l) _ => !l.startsWith "...").mapM remark
  unless whole do fail lines.length "the last line has no end"
  return rs

/-! ## Which remarks belong to one loop

A location is no help: the program is compiled without debug information. So the kinds and names decide, as in `processLoop`
of `LoopVectorize.cpp` in the LLVM of the toolchain (23.1.3, `0d261d1c`). It handles one loop after the other. Most ways out
of it write a closing remark, and the remarks before that are its reasons. **What does not fit is not guessed at**: such a
group is counted as `cannot-tell`.

`processLoop` leaves a loop without a closing remark if the runtime checks are known to fail (and an outer loop, which only a
hidden option lets in). If there are too many checks, `TooManyMemoryRuntimeChecks` stands right before that and closes. Else
nothing does: such a loop is not counted anywhere, or, if the planning said something about it, that stands before the remarks
of the next loop. The names do not show that, so a group with an `openPlanning` is `cannot-tell`. -/

/-- Closing remarks that stand alone. After `TooManyMemoryRuntimeChecks` LLVM leaves the loop as it is and says nothing more. -/
def closesAlone : List String := ["TooManyMemoryRuntimeChecks", "MissedExplicitlyDisabled", "MissedTransformsDisabled",
  "MissedForceOnly", "AllDisabled", "UncountableEarlyExitLoopsDisabled", "UncountableEarlyExitSideEffectLoopsDisabled",
  "UncountableEarlyExitUnsupported"]

/-- Why a loop is not interleaved: closes a loop as `Missed`, after `VectorizationNotBeneficial`; as `Analysis` it comes
before `Vectorized`. -/
def interleaving : List String := ["InterleavingNotBeneficial", "InterleavingNotBeneficialAndDisabled", "InterleavingAvoided",
  "InterleavingUnsafe", "InterleavingBeneficialButDisabled", "HistogramPreventsScalarInterleaving",
  "PartialAliasingVectorization", "EEWithSideEffectsPreventsInterleaving"]

/-- What can follow the `Passed` of the same loop. -/
def afterwards : List String := ["VectorMixedPrecision", "VectorizationDead", "VectorizationCodeSize"]

/-- Why the planning ends without a plan. No runtime checks are made then, so `VectorizationNotBeneficial` always follows. -/
def noPlan : List String := ["VectorizationMultiUseReductionPredicate", "CantVersionLoopWithOptForSize",
  "CantVersionLoopWithDivergentTarget", "SingleIterationLoop", "TripCountWrapped", "LowTripCount", "UnknownLoopCountComplexCFG",
  "NoTailLoopWithOptForSize", "TooManySCEVRunTimeChecks"]

/-- What else the planning says. Then the loop may get vectors, or not, or be left without another remark. No rule of
`verdict` allows these names, so they always give `cannot-tell`. -/
def openPlanning : List String := ["VectorizationFactor", "ScalableVectorizationDisabled", "ScalableVFUnfeasible", "InvalidCost",
  "InvalidUserVF", "UnsupportedEpilogueTailFoldingPolicy"]

/-- Why a loop cannot have vectors. `MissedDetails` follows. -/
def obstacles : List String := ["CFGNotUnderstood", "UnsupportedPhi", "NoInductionVariable", "NoIntegerInductionVariable",
  "NonReductionValueUsedOutsideLoop", "CantVectorizeLibcall", "CantVectorizeIntrinsic", "CantVectorizeInstructionReturnType",
  "CantVectorizeStore", "CantVectorizeNontemporalStore", "CantVectorizeNontemporalLoad",
  "CantVectorizeUnsafeDependencyForEELoopWithSideEffects", "CantVectorizeStoreToLoopInvariantAddress", "IfConversionDisabled",
  "LoopContainsUnsupportedSwitch", "LoopContainsUnsupportedTerminator", "NoCFGForSelect", "UnsupportedOuterLoop",
  "UnsupportedUncountableLoop", "NoLatchEarlyExit", "RecurrencesInEarlyExitLoop", "EarlyExitTooManySuccessors",
  "UnknownLatchExitCountEarlyExitLoop", "WritesInEarlyExitLoop", "UnsafeOperationsEarlyExitLoop", "NonReadOnlyEarlyExitLoop",
  "EarlyExitLoopWithStridedFaultOnlyFirstLoad", "NoConditionLoadForEarlyExitLoop", "EarlyExitLoadInvariantAddress",
  "ConditionalUncountableExitLoad", "CantVectorizeAliasWithCriticalUncountableExitLoad", "LoopInvariantStoresInEELoop",
  "NotInnerMostLoop", "CantComputeNumberOfIterations", "CantVectorizeInstruction", "NonSimpleLoad", "NonSimpleStore",
  "CantIdentifyArrayBounds", "CantCheckMemDepsAtRunTime", "CantInsertRuntimeCheckWithConvergent", "UnsafeDep", "NoImplicitFloat",
  "UnsafeFP", "CantReorderFPOps", "CantReorderMemOps"]

/-- The closing remark of a loop. In the other pass each remark is a site. -/
def closes (r : Remark) : Bool :=
  r.pass != "loop-vectorize" || r.status == "Passed" || closesAlone.contains r.name ||
    (r.status == "Missed" && (r.name == "MissedDetails" || interleaving.contains r.name))

/-- Between `x` and the next remark `y` a new loop begins. -/
def apart (x y : Remark) : Bool :=
  (closes x || afterwards.contains x.name) &&
    !(x.pass == "loop-vectorize" && (x.status == "Passed" || afterwards.contains x.name) && afterwards.contains y.name)

/-- Splits between neighbours that `cut` says. -/
def splitBetween {α : Type} (cut : α → α → Bool) : List α → List (List α)
  | [] => []
  | [x] => [[x]]
  | x :: y :: xs =>
    if cut x y then [x] :: splitBetween cut (y :: xs)
    else match splitBetween cut (y :: xs) with
      | [] => [[x]]
      | part :: parts => (x :: part) :: parts

/-- Cutting loses no remark and doubles none. This holds for every `cut`: it says nothing about whether the cuts are where one
loop ends and the next begins. That is the work of `apart`, which is tested and not proved. -/
theorem flatten_splitBetween {α : Type} (cut : α → α → Bool) (xs : List α) : (splitBetween cut xs).flatten = xs := by
  match xs with
  | [] => rfl
  | [x] => rfl
  | x :: y :: xs =>
    have ih := flatten_splitBetween cut (y :: xs)
    unfold splitBetween
    split
    · simp [ih]
    · split <;> rename_i h <;> rw [h] at ih <;> simp_all

/-- What the remarks of one group say. -/
inductive Verdict where
  /-- What clang said about the loop before, such as why it is not interleaved too, is not kept. -/
  | vectorized
  /-- With what clang names against it, in its order. -/
  | refused (names : List String)
  /-- No loop of `processLoop` writes these remarks, or its closing remark is not there. They may be of several loops. -/
  | cannotTell
  deriving Repr, DecidableEq

def verdict (group : List Remark) : Verdict :=
  -- "loop not vectorized" although the source asked for it; `processLoop` never writes this kind
  if group.any (·.status == "Failure") then .cannotTell else
  let before := group.takeWhile (!closes ·)
  match group.drop before.length with
  | [] => .cannotTell
  | last :: after =>
    let names := before.map (·.name)
    let only (allowed : List String) (rs : List Remark) := rs.all fun r => r.status != "Passed" && allowed.contains r.name
    -- vectors do not pay, said with the same status as the remark that has to follow
    let noGain (status : String) := match before.reverse with
      | r :: rest => r.name == "VectorizationNotBeneficial" && r.status == status && only noPlan rest
      | [] => false
    if last.pass != "loop-vectorize" then
      if last.status == "Passed" then .vectorized else if last.status == "Missed" then .refused [last.name] else .cannotTell
    else if last.status == "Passed" then
      if last.name == "Vectorized" && only interleaving before && !after.any (·.name == "VectorizationDead") then
        .vectorized
      else if last.name == "Interleaved" && noGain "Analysis" then .refused names
      else .cannotTell
    else if if closesAlone.contains last.name then before.isEmpty
      else if last.name == "MissedDetails" then only obstacles before
      else noGain "Missed" then .refused (names ++ [last.name])
    else .cannotTell

/-- The remark that says that a loop holds a call without a vector version. -/
def isCall (name : String) : Bool := name == "CantVectorizeLibcall"

/-- All that clang names, with their numbers. -/
def counts (names : List String) : List (String × Nat) := names.eraseDups.map fun n => (n, names.count n)

/-- The reason of a site that got no vectors: a call if there is one, else what clang names first. The list has all that
clang names. -/
def refusal (names : List String) : String × List (String × Nat) :=
  let names := match names.filter (· != "MissedDetails") with | [] => names | reasons => reasons
  ((names.find? isCall).getD (names.headD ""), counts names)

/-- A site: its record and, if it got no vectors, all that clang names there. With vectors `names` is empty. If `known` is
false the remarks do not say what happened, and `names` has all of them. -/
structure Site where
  record : Record
  names : List (String × Nat) := []
  known : Bool := true

/-- The sites of one function in one pass; `site` counts in clang's order. -/
def sitesOf (kind : SiteKind) (function : String) (rs : List Remark) : List Site :=
  (splitBetween apart rs).zipIdx.map fun (group, i) =>
    match verdict group with
    | .vectorized => { record := ⟨function, kind, i, none⟩ }
    | .refused names =>
      let (reason, all) := refusal names
      { record := ⟨function, kind, i, some (reason, none)⟩, names := all }
    | .cannotTell =>
      { record := ⟨function, kind, i, some ("cannot-tell", none)⟩, names := counts (group.map (·.name)), known := false }

/-- One stage per pass, with the functions of `lean` only. -/
def stages (lean : List String) (rs : List Remark) : List (String × List Site) :=
  passes.map fun (pass, kind) =>
    let mine := rs.filter fun r => r.pass == pass && lean.contains r.function
    (pass, (mine.map (·.function)).eraseDups.flatMap fun f => sitesOf kind f (mine.filter (·.function == f)))

def siteJson (s : Site) : Json :=
  let names := Json.mkObj (s.names.map fun (n, count) => (n, toJson count))
  if s.known then
    let json := OptFacts.recordJson s.record
    if s.names.isEmpty then json else json.setObjVal! "obstacles" names
  else .mkObj [("decl", .str s.record.decl), ("kind", .str s.record.kind.code), ("site", toJson s.record.site),
    ("outcome", "cannot-tell"), ("remarks", names)]

/-- A stage of `--opt-facts`, with the obstacles of each site. The reasons are those that clang gave, not a closed list.
`considered` counts the sites with a known end, `cannot_tell` the other groups of remarks. -/
def stageJson (i : Nat) (pass : String) (sites : List Site) : Json :=
  let records := (sites.filter (·.known)).map (·.record)
  let json := OptFacts.stageJson i { pass, sites := records, reasons := ((records.filterMap (·.why?)).map (·.1)).eraseDups }
  (json.setObjVal! "decisions" (.arr (sites.toArray.map siteJson))).setObjVal! "cannot_tell" (toJson (sites.countP (!·.known)))

/-- `others`: functions with remarks that are no Lean functions, such as the runtime and the C `main`. An empty list of
remarks does not say why it is empty, so it is not reported as "no loops". -/
def render (source ltoMode : String) (lean : List String) (rs : List Remark) : Json :=
  let note : List (String × Json) := if rs.isEmpty then [("note", "clang wrote no remarks")] else []
  .mkObj <| [("schema", .str "lean-native-clang-remarks/2"), ("source", .str source), ("lto", .str ltoMode),
    ("remarks", toJson rs.length),
    ("stages", .arr ((stages lean rs).zipIdx.map fun ((pass, sites), i) => stageJson i pass sites).toArray),
    ("others", toJson ((rs.map (·.function)).eraseDups.filter (!lean.contains ·)))] ++ note

/-- The text of the file. -/
def text (source ltoMode : String) (lean : List String) (rs : List Remark) : String :=
  (render source ltoMode lean rs).compress ++ "\n"

/-- The files of `--opt-facts` and `--clang-remarks`. Both follow the same rule: the name is free. `kernel-install` does not
look again (`early := false`): `build-exe` did, and an error there would be taken for a refusal of the kernel. -/
def sinks (args : List String) (early : Bool := true) : IO (Option OptFacts.Sink × Option OptFacts.Sink) :=
  return (← OptFacts.Sink.ofArgs args (early := early), ← OptFacts.Sink.ofArgs args flag early)

private def passList : String := "|".intercalate (passes.map (·.1))

/-- Calls `run`, which made the output of the build from `args`, once more. With `link` the remarks are those of LLD. LLD
writes one file per module and names them after `file`; one without remarks is empty. The last `-o` counts. -/
def collect (run : Array String → IO Unit) (args : Array String) (link : Bool) : IO (List Remark) :=
  IO.FS.withTempDir fun dir => do
    let file := (dir / "remarks.yaml").toString
    let ask := if link then #[s!"-Wl,--opt-remarks-filename,{file}", s!"-Wl,--opt-remarks-passes,{passList}"]
      else #["-fsave-optimization-record", s!"-foptimization-record-file={file}", s!"-foptimization-record-passes={passList}"]
    run (args ++ ask ++ #["-o", (dir / "dropped").toString])
    let files := (← dir.readDir).filter (·.fileName.startsWith "remarks.yaml")
    if files.isEmpty then throw <| IO.userError s!"[lean-native] {flag}: clang wrote no file of remarks"
    let mut all := []
    for f in files.qsort (·.fileName < ·.fileName) do
      match parse (← IO.FS.readFile f.path) with
      | .ok rs => all := all ++ rs
      | .error e => throw <| IO.userError s!"[lean-native] {flag}: {f.fileName}: {e}"
    return all

end LeanNative.Driver.ClangRemarks
