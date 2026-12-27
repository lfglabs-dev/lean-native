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

LLVM writes a small part of YAML (`YAMLRemarkSerializer.cpp`): `--- !Kind`, fields in a fixed order, `...`. The file is cut
into remarks first, at the lines that begin with `...`, so nothing that is open reaches the next one. Each remark is read
into a `Document`, and **the document is written again as LLVM writes it: the remark is taken only if the two are equal, byte
for byte**. So the reader need not look for wrong forms, and may read more than LLVM writes. What it says about a form is
only a help; the comparison decides. Another version of clang may write another format, and then this is an error with its
line.

The writer follows `YAMLTraits.cpp`, `YAMLTraits.h` (`needsQuotes`), `YAMLParser.cpp` (`escape`) and `Unicode.cpp`
(`isPrintable`) of the LLVM of the toolchain (23.1.3, `0d261d1c`). -/

/-- Where a remark stands. LLVM holds both numbers in 32 bits. -/
structure Location where
  file : String
  line : Nat
  column : Nat

/-- An entry of `Args`: one text under a key of its own, which is a word in LLVM's sources, and perhaps a location. -/
structure Entry where
  key : String
  text : String
  location : Option Location

/-- All that LLVM writes about one remark. -/
structure Document where
  status : String
  pass : String
  name : String
  location : Option Location
  function : String
  hotness : Option Nat
  args : List Entry

/-! ### Writing -/

/-- From U+00A0 on: how many characters are printable, how many after them are not, and so on in turn. This is the table of
`sys::unicode::isPrintable`; after its end nothing is printable. -/
def printableRuns : String := "\
  728 2 6 4 7 1 1 1 20 1 397 1 38 1 56 1 57 6 27 4 6 17 22 1 192 1 48 2 59 2 101 14 59 2 49 2 15 1 28 2 1 1 11 5 32 7 \
  75 1 161 1 8 2 2 2 22 1 7 1 1 3 4 2 9 2 2 2 4 8 1 4 2 1 5 2 25 2 3 1 6 4 2 2 22 1 7 1 2 1 2 1 2 2 1 1 5 4 2 2 3 3 1 \
  7 4 1 1 7 17 10 3 1 9 1 3 1 22 1 7 1 2 1 5 2 10 1 3 1 3 2 1 15 4 2 12 7 7 1 3 1 8 2 2 2 22 1 7 1 2 1 5 2 9 2 2 2 3 5 \
  5 4 2 1 5 2 18 10 2 1 6 3 3 1 4 3 2 1 1 1 2 3 2 3 3 3 12 4 5 3 3 1 4 2 1 6 1 14 21 5 13 1 3 1 23 1 16 2 9 1 3 1 4 7 \
  2 1 3 1 2 2 4 2 10 7 22 1 3 1 23 1 10 1 5 2 9 1 3 1 4 7 2 5 3 1 4 2 10 1 3 12 13 1 3 1 51 1 3 1 6 4 16 2 26 1 3 1 18 \
  3 24 1 9 1 1 2 7 3 1 4 6 1 1 1 8 6 10 2 3 12 58 4 29 37 2 1 1 1 5 1 24 1 1 1 23 2 5 1 1 1 7 1 10 2 4 32 72 1 36 4 39 \
  1 36 1 15 1 13 37 198 1 1 5 1 2 377 1 4 2 7 1 1 1 4 2 41 1 4 2 33 1 4 2 7 1 1 1 4 2 15 1 57 1 4 2 67 2 32 3 26 6 86 \
  2 6 2 669 3 89 7 22 9 24 9 20 12 13 1 3 1 2 12 94 2 10 6 10 6 14 1 11 6 89 7 43 5 70 10 31 1 12 4 12 4 1 3 42 2 5 11 \
  44 4 26 6 11 3 62 2 65 1 29 2 11 6 10 6 14 2 65 15 77 1 166 8 60 3 15 3 62 5 43 2 11 8 43 5 534 2 6 2 38 2 6 2 8 1 1 \
  1 1 1 1 1 31 2 53 1 15 1 14 2 6 1 19 2 3 1 9 1 11 5 24 7 49 16 2 2 81 11 33 15 140 4 666 22 11 21 1812 2 382 5 45 1 \
  1 5 1 2 56 7 2 14 24 9 7 1 7 1 7 1 7 1 7 1 7 1 7 1 7 1 126 2 4 28 26 1 89 12 214 26 80 1 86 2 103 5 43 1 94 1 86 9 \
  48 1 29293 3 55 9 348 20 184 8 222 4 1 14 60 3 10 6 56 8 70 8 12 6 116 11 30 3 78 1 11 4 33 1 55 9 14 2 10 2 103 24 \
  28 10 6 2 6 2 6 9 7 1 7 1 62 2 126 2 10 6 11172 12 23 4 49 8452 366 2 106 38 7 12 5 5 26 1 5 1 1 1 2 1 2 1 650 32 42 \
  6 51 1 19 1 4 4 5 1 135 4 190 3 6 2 6 2 6 2 3 3 7 1 7 13 2 2 12 1 26 1 19 1 2 1 15 2 14 34 123 5 3 4 45 3 88 1 13 3 \
  1 47 46 130 29 3 49 15 28 4 36 9 30 5 43 5 30 1 37 4 14 42 158 2 10 6 36 4 36 4 40 8 52 11 12 1 15 1 7 1 2 1 11 1 15 \
  1 7 1 2 3 52 12 311 9 22 10 8 24 6 1 42 1 14 64 6 2 1 1 44 1 2 3 1 2 23 1 72 8 9 48 19 1 2 5 33 3 27 5 27 38 56 4 20 \
  2 50 1 2 5 8 1 3 1 29 2 3 4 10 7 9 7 64 32 39 4 12 9 54 3 29 2 27 5 26 7 4 12 7 80 73 55 51 13 51 7 46 8 10 6 38 3 \
  29 8 2 208 31 1 42 1 3 2 2 16 6 1 38 1 56 8 42 22 26 38 28 20 23 9 78 4 36 9 62 1 5 13 25 7 10 6 53 1 18 8 39 9 96 1 \
  20 11 18 1 47 62 7 1 1 1 4 1 15 1 11 6 59 5 10 6 4 1 8 2 2 2 22 1 7 1 2 1 5 1 10 2 2 2 3 2 1 6 1 5 7 2 7 3 5 11 10 1 \
  1 2 1 1 38 1 10 1 1 2 1 1 4 1 10 1 2 8 2 29 92 1 5 30 72 8 10 166 54 2 38 34 69 11 10 6 13 19 58 6 10 6 20 28 27 2 \
  15 4 23 185 60 100 83 12 8 2 1 2 8 1 2 1 30 1 2 2 12 9 10 70 8 2 46 2 11 27 72 8 83 13 73 7 11 85 8 88 34 14 10 6 9 \
  1 45 1 14 10 29 3 32 2 22 1 14 73 7 1 2 1 44 3 1 1 2 1 9 8 10 6 6 1 2 1 37 1 2 1 6 7 10 6 44 4 10 6 2 238 25 7 17 1 \
  41 3 29 85 1 15 50 13 923 102 324 12 311 2313 99 13 1072 16 22 10 3995 5 583 6841 58 1734 569 7 31 1 10 4 81 1 10 6 \
  30 2 6 10 70 10 10 1 7 1 21 5 19 432 58 6 30 2 10 150 91 5 25 2 25 44 75 4 57 7 17 64 5 11 7 9 7387 36 34 95 115 13 \
  914 14 51 7709 4 1 7 1 2 1 297 9 1 29 3 2 1 14 5 7 396 2308 107 5 13 3 9 7 10 2 4 3936 253 3 436 6 23 1 3 8 33 2 46 \
  2 23 9 116 60 246 10 115 8 203 10 50 62 20 12 20 12 87 9 25 135 85 1 71 1 2 2 1 2 2 2 4 1 12 1 1 1 7 1 65 1 4 2 8 1 \
  7 1 28 1 4 1 5 1 1 3 7 1 341 1 292 2 702 15 5 1 15 80 29 995 130 14 7 54 58 1 17 2 7 1 2 1 5 5 62 33 1 112 45 3 14 2 \
  10 4 2 320 31 17 58 5 1 464 42 214 43 4 1 192 31 1 22 8 2 224 7 1 4 1 2 1 15 1 197 2 16 41 76 4 10 4 2 785 68 76 61 \
  194 4 1 27 1 2 1 1 2 1 1 10 1 4 1 1 1 1 6 1 4 1 1 1 1 1 1 3 1 2 1 1 2 1 1 1 1 1 1 1 1 1 1 2 1 1 2 4 1 7 1 4 1 4 1 1 \
  1 10 1 17 5 3 1 5 1 17 52 2 270 44 4 100 12 15 2 15 1 15 1 37 10 175 55 29 13 44 4 9 7 2 14 6 154 986 2 17 3 13 3 \
  220 4 12 4 28 4 56 8 10 6 40 8 30 2 12 4 2 14 9 39 344 8 14 2 13 3 71 1 1 3 18 1 13 3 12 5 147 1 103 1029 42720 32 \
  4383 1 5774 2 7473 15 622 2466 542 1506 4939 5 8490 39814 11328 656576 240"

/-- Whether LLVM leaves a character from U+0080 on as it is. -/
def isPrintable (code : Nat) : Bool :=
  let rec go (start : Nat) (printable : Bool) : List String → Bool
    | [] => false
    | run :: runs =>
      let next := start + run.toNat!
      if code < next then printable else go next (!printable) runs
  code ≥ 0xA0 && go 0xA0 true (printableRuns.splitOn " ")

/-- The escapes with a letter that LLVM writes. -/
def escapes : List (Char × Nat) := [('0', 0), ('a', 7), ('b', 8), ('t', 9), ('n', 10), ('v', 11), ('f', 12), ('r', 13), ('e', 27),
  ('"', 34), ('\\', 92), ('N', 0x85), ('_', 0xA0), ('L', 0x2028), ('P', 0x2029)]

/-- A character between double quotes. -/
def escape (c : Char) : String :=
  let code := c.toNat
  match escapes.find? (·.2 == code) with
  | some (letter, _) => String.ofList ['\\', letter]
  | none =>
    if (0x20 ≤ code && code < 0x80) || isPrintable code then c.toString
    else
      let hex := (Nat.toDigits 16 code).map (·.toUpper)
      let (letter, digits) := if hex.length ≤ 2 then ('x', 2) else if hex.length ≤ 4 then ('u', 4) else ('U', 8)
      String.ofList ('\\' :: letter :: List.replicate (digits - hex.length) '0' ++ hex)

/-- What YAML would read as a number (`isNumeric`). -/
def isNumeric (text : String) : Bool :=
  let digits (l : List Char) := l.dropWhile (·.isDigit)
  let exponent : List Char → Bool
    | [] => true
    | e :: rest =>
      let rest := match rest with | '+' :: l | '-' :: l => l | l => l
      (e == 'e' || e == 'E') && !rest.isEmpty && (digits rest).isEmpty
  let whole := text.toList
  let unsigned := match whole with | '+' :: l | '-' :: l => l | l => l
  if [".nan", ".NaN", ".NAN"].contains text || [".inf", ".Inf", ".INF"].contains (String.ofList unsigned) then true
  else match whole with
  | '0' :: 'o' :: l => !l.isEmpty && l.all fun c => '0' ≤ c && c ≤ '7'
  | '0' :: 'x' :: l => !l.isEmpty && l.all fun c => "0123456789abcdefABCDEF".contains c
  | _ => match unsigned with
    | [] => false
    | '.' :: l => (l.headD ' ').isDigit && exponent (digits l)
    | c :: _ => c.isDigit && match digits unsigned with
      | '.' :: l => exponent (digits l)
      | l => exponent l

/-- A text as LLVM writes it (`needsQuotes`): in double quotes with escapes if it has a control character or one outside
ASCII, else in single quotes if YAML could take it for something else, else plain. -/
def written (text : String) : String :=
  let l := text.toList
  let blank (c : Char) := c == ' ' || c == '\t'
  if l.any fun c => (c.toNat < 0x20 && c != '\t') || c.toNat ≥ 0x7F then s!"\"{String.join (l.map escape)}\""
  else if l.isEmpty || blank (l.headD ' ') || blank (l.getLastD ' ') || "-?:\\,[]{}#&*!|>'\"%@`".contains (l.headD ' ') ||
      ["null", "Null", "NULL", "~", "true", "True", "TRUE", "false", "False", "FALSE"].contains text || isNumeric text ||
      !l.all (fun c => c.isAlphanum || "_-^., \t".contains c) then s!"'{text.replace "'" "''"}'"
  else text

def blanks (n : Nat) : String := "".pushn ' ' n

/-- `key: value`. The value stands in column 17, or after one space if the key is longer. -/
def Document.field (key value : String) : String := s!"{key}:{blanks (max 1 (16 - key.length))}{value}"

/-- `{ File: a.c, Line: 1, Column: 2 }`, which begins in the column `start`. After a `, ` that ends behind column 70 LLVM goes
to a new line. It counts bytes. -/
def Location.written (start : Nat) (l : Location) : String :=
  let file := "{ File: " ++ ClangRemarks.written l.file
  let (text, _) := [s!"Line: {l.line}", s!"Column: {l.column}"].foldl (init := (file, start + file.utf8ByteSize))
    fun (text, column) next =>
      let (gap, column) := if column + 2 > 70 then (", \n" ++ blanks (start + 2), start + 2) else (", ", column + 2)
      (text ++ gap ++ next, column + next.utf8ByteSize)
  text ++ " }"

/-- The text of an entry. With several line breaks it is a block of lines, without quotes: a NUL ends it, a last line break
adds no line, and a `\r` before a line break is part of that (`line_iterator`). -/
def Entry.value (text : String) : String :=
  if text.toList.count '\n' ≤ 1 then written text
  else
    let lines := (String.ofList (text.toList.takeWhile (· != '\x00')) |>.replace "\r\n" "\n").splitOn "\n"
    let lines := if lines.getLast? == some "" then lines.dropLast else lines
    " |" ++ String.join (lines.map ("\n      " ++ ·))

/-- A remark as LLVM writes it. -/
def Document.written (d : Document) : String :=
  let location (indent : String) (start : Nat) (l : Option Location) :=
    (l.map fun l => indent ++ field "DebugLoc" (l.written start)).toList
  "\n".intercalate <| [s!"--- !{d.status}", field "Pass" (ClangRemarks.written d.pass), field "Name" (ClangRemarks.written d.name)] ++
    location "" 17 d.location ++ [field "Function" (ClangRemarks.written d.function)] ++
    (d.hotness.map fun n => field "Hotness" (toString n)).toList ++ (if d.args.isEmpty then [] else ["Args:"]) ++
    (d.args.flatMap fun a => ("  - " ++ field a.key (Entry.value a.text)) :: location "    " 21 a.location) ++ ["..."]

/-! ### Reading -/

/-- The text after an opening `"`, up to the closing one, which has to be the last character. -/
def unescape : List Char → Except String (List Char)
  | [] => throw "a quoted name without its end"
  | '"' :: rest => if rest.isEmpty then return [] else throw "a quoted name without its end"
  | '\\' :: c :: rest => do
    let digits := if c == 'x' then 2 else if c == 'u' then 4 else if c == 'U' then 8 else 0
    let hex := rest.take digits
    let some code := if digits == 0 then escapes.lookup c else
        if hex.length == digits && hex.all (fun d => "0123456789ABCDEF".contains d) then
          some (hex.foldl (fun n d => 16 * n + (if d.isDigit then d.toNat - 48 else d.toNat - 55)) 0) else none
      | throw s!"a name with an unknown escape: \\{c}"
    unless code.isValidChar do throw s!"a name with an unknown escape: \\{c}"
    return Char.ofNat code :: (← unescape (rest.drop digits))
  | c :: rest => return c :: (← unescape rest)
termination_by l => l.length
decreasing_by all_goals simp <;> omega

/-- The text that stands for itself, in single quotes, where `''` is one quote, or in double quotes with escapes. -/
def scalar (text : String) : Except String String := do
  if text.startsWith "'" then
    let inner := ((text.drop 1).dropEnd 1).toString
    if text.length < 2 || !text.endsWith "'" || (inner.replace "''" "").contains '\'' then throw "a quoted name without its end"
    return inner.replace "''" "'"
  if text.startsWith "\"" then return String.ofList (← unescape (text.toList.drop 1))
  return text

/-- A line of the file with its number. -/
abbrev Line := Nat × String

def fail {α : Type} (n : Nat) (why : String) : Except String α := throw s!"line {n} of clang's file: {why}"

def spaces (l : String) : Nat := (l.toList.takeWhile (· == ' ')).length

/-- `key: value`, and the lines after it that are deeper than the key. -/
structure Field where
  line : Nat
  key : String
  value : String
  more : List Line

/-- The fields whose keys stand after `indent` spaces. -/
def fields (indent : Nat) (lines : List Line) : List Field :=
  (lines.splitBy fun _ (_, l) => spaces l > indent).filterMap fun
    | [] => none
    | (line, l) :: more =>
      let text := l.toList.drop indent
      let key := text.takeWhile (· != ':')
      some { line, key := String.ofList key, value := String.ofList ((text.drop (key.length + 1)).dropWhile (· == ' ')), more }

def Field.fail {α : Type} (f : Field) (why : String) : Except String α := ClangRemarks.fail f.line why

def Field.text (f : Field) : Except String String :=
  match scalar f.value with
  | .ok text => return text
  | .error why => f.fail why

/-- A number below `2 ^ bits`. -/
def number? (bits : Nat) (text : String) : Option Nat := text.toNat?.filter (· < 2 ^ bits)

def Field.location (f : Field) : Except String Location := do
  let whole := String.join (f.value :: f.more.map fun (_, l) => (l.drop (spaces l)).toString)
  let column :: line :: file := (whole.splitOn ", ").reverse | f.fail "DebugLoc is no location"
  let .ok file := scalar ((", ".intercalate file.reverse).drop "{ File: ".length).toString | f.fail "DebugLoc is no location"
  let some line := number? 32 (line.drop "Line: ".length).toString | f.fail "DebugLoc is no location"
  let some column := number? 32 ((column.drop "Column: ".length).dropEnd " }".length).toString | f.fail "DebugLoc is no location"
  return { file, line, column }

/-- The entries of `Args`. The lines of a block get the longer line break, so that a `\r` at their end is not lost. -/
def Field.args (f : Field) : Except String (List Entry) :=
  (f.more.splitBy fun _ (_, l) => !l.startsWith "  - ").mapM fun entry => do
    let text :: more := fields 4 (entry.modifyHead fun (n, l) => (n, "    " ++ (l.drop 4).toString)) | f.fail "Args is no list"
    unless !text.key.isEmpty && text.key.toList.all (fun c => c.isAlphanum || c == '_') do text.fail "an entry of Args without a key"
    let value ← if text.value == "|" then pure <| String.join (text.more.map fun (_, l) => (l.drop 6).toString ++ "\r\n") else text.text
    return { key := text.key, text := value, location := ← (more.find? (·.key == "DebugLoc")).mapM (·.location) }

/-- One remark: the lines up to the first that begins with `...`. -/
def remark (lines : List Line) : Except String Remark := do
  let (n, first) :: rest := lines | throw "no line"
  unless first.startsWith "--- !" do fail n "no remark begins here"
  let status := (first.drop 5).toString
  unless statuses.contains status do fail n s!"unknown kind of remark: {status}"
  let (stop, last) := rest.getLastD (n, first)
  if let some (n, _) := rest.find? (·.2.startsWith "---") then fail n "a remark begins inside another"
  unless last.startsWith "..." do fail stop "the file ends inside a remark"
  let all := fields 0 rest.dropLast
  let field? (key : String) := all.find? (·.key == key)
  let name (key : String) : Except String String := do
    let some f := field? key | fail stop s!"the remark that ends here has no {key}"
    let text ← f.text
    if text.isEmpty then f.fail "an empty name" else return text
  let hotness ← (field? "Hotness").mapM fun f => do
    let some n := number? 64 f.value | f.fail "Hotness is no number"
    return n
  let location ← (field? "DebugLoc").mapM (·.location)
  let args ← (field? "Args").mapM (·.args)
  let d : Document :=
    { status, location, hotness, pass := ← name "Pass", name := ← name "Name", function := ← name "Function", args := args.getD [] }
  -- this decides
  let again := d.written.splitOn "\n"
  unless lines.map (·.2) == again do
    let same := ((lines.zip again).takeWhile fun ((_, l), l') => l == l').length
    let (n, l) := lines[same]?.getD (stop, last)
    fail n s!"LLVM does not write this so: {l}"
  if (passes.lookup d.pass).isNone then fail (n + 1) s!"a pass that was not asked for: {d.pass}"
  return { status, pass := d.pass, name := d.name, function := symbolOf d.function }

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
