import LeanNative.Driver.Main

/-!
# Tests of `--clang-remarks`

The format on written entries, then clang itself: a loop it vectorizes, one with a call, one whose stores may overlap in a
way it cannot test, and two loops in one function. Then two whole builds with ThinLTO, one with a loop that is vectorized in
the link and one without a remark, and a source that leaves the folder. That an error of the remarks run does not change the program with a kernel is in
`verification/first-kernel/check.py`.
-/

namespace LeanNative.Tests.ClangRemarks
open LeanNative.Driver LeanNative.Driver.ClangRemarks LeanNative.Transform.Decision

def entry (status pass name function : String) : String :=
  s!"--- !{status}\nPass:            {pass}\nName:            {name}\nFunction:        {function}\nArgs:\n  - String:          'Name: x'\n...\n"

def loop (status name : String) (function := "l_f") : String := entry status "loop-vectorize" name function

/-- What the groups of remarks of `l_f` say: `applied`, a reason or `cannot-tell`. -/
def told (entries : List String) : Option (List String) :=
  (parse (String.join entries)).toOption.map fun rs => ((stages ["l_f"] rs).headD ("", [])).2.map fun s =>
    (s.record.why?.map (·.1)).getD "applied"

def analysis := loop "Analysis"
def missed := loop "Missed"
def vectorized := loop "Passed" "Vectorized"

#guard told [] == some []
#guard told [analysis "NoCFGForSelect", analysis "CantVectorizeLibcall", missed "MissedDetails"] == some ["CantVectorizeLibcall"]
-- two loops of one function stay apart, and a call in the second is not a reason of the first
#guard told [analysis "UnsafeDep", missed "MissedDetails", analysis "CantVectorizeLibcall", missed "MissedDetails"] ==
  some ["UnsafeDep", "CantVectorizeLibcall"]
-- a loop that is switched off closes with an `Analysis`
#guard told [analysis "AllDisabled", vectorized] == some ["AllDisabled", "applied"]
#guard closesAlone.all fun n => told [loop (if n.startsWith "Missed" then "Missed" else "Analysis") n, vectorized] == some [n, "applied"]
-- vectors do not pay: one loop, not two; interleaving is said with the same status
#guard interleaving.all fun n => told [missed "VectorizationNotBeneficial", missed n, vectorized] ==
  some ["VectorizationNotBeneficial", "applied"]
#guard told [analysis "VectorizationNotBeneficial", loop "Passed" "Interleaved"] == some ["VectorizationNotBeneficial"]
#guard interleaving.all fun n => told [analysis n, vectorized] == some ["applied"]
-- what follows `Passed` belongs to that loop, not to the next one
#guard told [vectorized, analysis "VectorMixedPrecision", analysis "VectorMixedPrecision", analysis "UnsafeDep", missed "MissedDetails"] ==
  some ["applied", "UnsafeDep"]
#guard told [vectorized, vectorized] == some ["applied", "applied"]
-- LLVM leaves a loop with too many runtime checks without another remark; the next loop is another one
#guard told [loop "AnalysisAliasing" "TooManyMemoryRuntimeChecks", vectorized] == some ["TooManyMemoryRuntimeChecks", "applied"]
#guard told [vectorized, loop "AnalysisAliasing" "TooManyMemoryRuntimeChecks", analysis "UnsafeDep", missed "MissedDetails"] ==
  some ["applied", "TooManyMemoryRuntimeChecks", "UnsafeDep"]
-- without a plan there are no checks, and the loop always has its closing remark
#guard noPlan.all fun n => told [analysis n, missed "VectorizationNotBeneficial", missed "InterleavingNotBeneficial", vectorized] ==
  some [n, "applied"]
#guard noPlan.all fun n => told [analysis n, vectorized] == some ["cannot-tell"] &&
  told [analysis n, missed "MissedDetails"] == some ["cannot-tell"]
-- after these a loop can end without a closing remark, so the next remarks may be of another loop, whatever they are
#guard openPlanning.all fun n => [[vectorized], [analysis "UnsafeDep", missed "MissedDetails"], [analysis "CantReorderMemOps", missed "MissedDetails"],
    [missed "VectorizationNotBeneficial", missed "InterleavingNotBeneficial"], [loop "AnalysisAliasing" "TooManyMemoryRuntimeChecks"],
    [analysis "VectorizationNotBeneficial", loop "Passed" "Interleaved"], [analysis "AllDisabled"], []].all fun rest =>
  told (analysis n :: rest ++ if rest.isEmpty then [] else [vectorized]) == some ("cannot-tell" :: if rest.isEmpty then [] else ["applied"])
#guard told [missed "MissedDetails"] == some ["MissedDetails"]
/-! What no loop writes is not guessed at. -/
-- an obstacle, then success: a loop before that ended without a closing remark, or a rule that is not known here
#guard told [analysis "UnsafeDep", vectorized] == some ["cannot-tell"]
-- cut off after the reasons
#guard told [analysis "UnsafeDep"] == some ["cannot-tell"]
#guard told [missed "VectorizationNotBeneficial"] == some ["cannot-tell"]
#guard told [missed "VectorizationNotBeneficial", vectorized, vectorized] == some ["cannot-tell", "applied"]
#guard told [missed "InterleavingNotBeneficial"] == some ["cannot-tell"]
-- names that LLVM 23 does not have, and another kind of success
#guard told [analysis "SomethingNew", missed "MissedDetails"] == some ["cannot-tell"]
#guard told [missed "SomethingNew", vectorized] == some ["cannot-tell"]
#guard told [loop "Passed" "SomethingNew"] == some ["cannot-tell"]
-- clang itself says that these vectors never run
#guard told [vectorized, analysis "VectorizationDead", vectorized] == some ["cannot-tell", "applied"]
-- LLVM's warning that a loop got no vectors although the source asked for it. It is not lost, whatever its name and place
#guard ["FailedRequestedVectorization", "VectorizationFactor", "InterleavingAvoided"].all fun n =>
  told [loop "Failure" n, vectorized] == some ["cannot-tell"]
#guard told [vectorized, loop "Failure" "VectorMixedPrecision", vectorized] == some ["cannot-tell", "applied"]
#guard told [vectorized, loop "Failure" "FailedRequestedVectorization"] == some ["applied", "cannot-tell"]
-- the lists do not overlap, so the order of the tests in `verdict` does not matter
#guard (closesAlone ++ interleaving ++ afterwards ++ noPlan ++ openPlanning ++ obstacles ++ ["MissedDetails", "VectorizationNotBeneficial"]).Nodup

/-! ## Names -/

-- a copy made by LLVM counts for its function, and the runtime does not count
#guard told [loop "Passed" "Vectorized" "l_f.llvm.12", loop "Passed" "Vectorized" "ln_pool_sumsq"] == some ["applied"]
#guard ["f.llvm.12", "f.specialized.1", "f.cold.1", "f.3", "f.specialized.2.llvm.7", "f"].all (symbolOf · == "f")
#guard ["f.part", "f.llvm", "f.llvm.x", "a.b.c", ".5", "f.", "f.llvm."].all fun n => symbolOf n == n
#guard symbolOf "a.b.llvm.3" == "a.b"
#guard told [loop "Passed" "Vectorized" "'l_f'"] == none
#guard told [loop "Passed" "Vectorized" "'l_''f'"] == some []
#guard (scalar "'l_''f'").toOption == some "l_'f"
-- as clang writes them, see `odd` below; a backslash in single quotes is only a backslash
#guard [("\"l_has\\nnewline\"", "l_has\nnewline"), ("\"l_'\\n\\\"\\\\\"", "l_'\n\"\\"), ("\"l_\\x01z\"", "l_\x01z"), ("\"l_\\Lu\"", "l_\u2028u"),
    ("\"l_é\"", "l_é"), ("'l_\\n'", "l_\\n"), ("'l_\"q'", "l_\"q"), ("' lead'", " lead"), ("l has space", "l has space"),
    ("l,x^y-z", "l,x^y-z"), ("\"é😀\\0\\e\\_\\uE000\\x81\"", "é😀\x00\x1b\u00a0\ue000\u0081"), ("l\tx", "l\tx"),
    ("'0x1F'", "0x1F"), ("'-1.5e+3'", "-1.5e+3"), ("'.5'", ".5"), ("0x", "0x"), ("1e", "1e"), ("0o8", "0o8"), ("'~'", "~"), ("'null'", "null"),
    ("nullx", "nullx"), ("''", ""), ("'a/b'", "a/b")].all fun (text, name) =>
  (scalar text).toOption == some name && written name == text
#guard written (Char.ofNat 0xE0001).toString == "\"\\U000E0001\""

/-! ## What is not a remark of LLVM is an error that names the line

A remark is taken only if `Document.written` gives back the same bytes. So these are examples, and not a list of what is checked. -/

def says (text : String) : String := match parse text with | .ok _ => "accepted" | .error e => e
def good : String := vectorized
def missingName : String := "--- !Missed\nPass:            loop-vectorize\nFunction:        l_f\n...\n"

/-- The answer when the bytes are not those of LLVM. -/
def not (line : Nat) (text : String) : String := s!"line {line} of clang's file: LLVM does not write this so: {text}"

/-- `good` with other text after its key `Args`. -/
def args (text : String) : String := good.replace "Args:\n  - String:          'Name: x'\n" s!"Args:{text}\n"

#guard says good == "accepted" && says "" == "accepted"
#guard says (good ++ missingName) == "line 11 of clang's file: the remark that ends here has no Name"
#guard says "{\"another\": \"format\"}" == "line 1 of clang's file: no remark begins here"
#guard says (loop "Passed" "") == "line 3 of clang's file: an empty name"
#guard says (loop "Passed" "''") == "line 3 of clang's file: an empty name"
#guard says (loop "Passed" "Vectorized" "") == "line 4 of clang's file: an empty name"
#guard says (loop "Unknown" "Vectorized") == "line 1 of clang's file: unknown kind of remark: Unknown"
#guard says (good ++ good.replace " !Passed" "") == "line 8 of clang's file: no remark begins here"
#guard says (good.replace "l_f\n" "l_f\n  more\n") == not 5 "  more"
#guard says (good.replace "l_f" "'l_f") == "line 4 of clang's file: a quoted name without its end"
#guard says (good.replace "l_f" "'l_'f'") == "line 4 of clang's file: a quoted name without its end"
#guard ["\"l_f", "\"l_\"f\"", "\"l_f\\\"", "\"", "\"l_f\\"].all fun n =>
  says (good.replace "l_f" n) == "line 4 of clang's file: a quoted name without its end"
#guard [("\"l_\\qf\"", "q"), ("\"l\\/\\n\"", "/"), ("\"l_\\u00e9\"", "u"), ("\"l_\\x6\"", "x"), ("\"\\uD800\"", "u"), ("\"\\U00110000\"", "U"), ("\"\\u+123\"", "u")].all fun (n, c) =>
  says (good.replace "l_f" n) == s!"line 4 of clang's file: a name with an unknown escape: \\{c}"
#guard says (good.replace "l_f" "\"\"") == "line 4 of clang's file: an empty name"
#guard ["l:f", "[l_f]", "-l", "l_f'", "l #f", "lé"].all fun n =>
  says (good.replace "l_f" n) == not 4 s!"Function:        {n}"
-- quotes without need, the other kind of quotes, an escape for a character that stands for itself, and one that needs an escape
#guard ["'l_f'", "\"l_f\"", "\"l:f\"", "'l_é'", "\"l_\\u00E9\"", "\"l_\\xE9\"", "\"l_\\nf\\x66\"", "\"\\x01\\n\\x0A\"", "\"l_\x01f\"",
    "\"l_\ue000\"", "\"l_\u2028\"", "1", "null", " l_f", "l_f "].all fun n => says (good.replace "l_f" n) == not 4 s!"Function:        {n}"
#guard says (good ++ good.replace "loop-vectorize" "loop-unroll") == "line 9 of clang's file: a pass that was not asked for: loop-unroll"
#guard says "--- !Missed\nPass: loop-vectorize\nName: x\n...\n" == "line 4 of clang's file: the remark that ends here has no Function"
#guard ["Name:            x", "Extra: x"].all fun l => says (good.replace "Args:" s!"{l}\nArgs:") == not 5 l
#guard says (good.replace "...\n" "") == "line 6 of clang's file: the file ends inside a remark"
-- a remark ends at its `...`, whatever is open: a quote does not swallow the next one
#guard says (good.replace "'Name: x'" "'it''s\n...\n--- !Missed'" ++ good) == "line 6 of clang's file: a quoted name without its end"
#guard says (good.replace "'Name: x'\n...\n" "'bad\n...\n--- !Invalid\nPass: wrong\nName: 'x\n...\n") ==
  "line 6 of clang's file: a quoted name without its end"
#guard ["'unclosed\n...\n", "\"unclosed\n...\n"].all fun open_ => says (args s!"\n  - String:          {open_}--- !BogusKind\nPass:            wrong\nName:            'x'") ==
  "line 6 of clang's file: a quoted name without its end"
#guard says (args "\n  - String:          'unclosed\n--- !BogusKind\nPass:            wrong\nName:            'x'") ==
  "line 7 of clang's file: a remark begins inside another"
#guard ["more'", "  more'"].all fun l => says (args s!"\n  - String:          'closed '\n{l}") == not 7 l
#guard says (good.replace "...\n" "" ++ good) == "line 7 of clang's file: a remark begins inside another"
#guard says (good.replace "...\n" "... \n") == not 7 "... "
#guard says (good.dropEnd 1).toString == "line 7 of clang's file: the last line has no end"
-- a key ends with `: `, or with `:` at the end of its line, and the keys have LLVM's order
#guard says (good.replace "Pass:            " "Pass:") == not 2 "Pass:loop-vectorize"
#guard says (good.replace "  - String:          " "  - String:") == not 6 "  - String:'Name: x'"
#guard says (good.replace "Function:        l_f\n" "" |>.replace "Name:   " "Function:        l_f\nName:   ") ==
  not 3 "Function:        l_f"
#guard says (good.replace "Vectorized" "Vectorized ") == not 3 "Name:            Vectorized "
/-- As clang writes a call that it inlines, whose names have line breaks, in a file with a long name. -/
def location (more : String) : String :=
  "DebugLoc:        { File: 'a-long/name, Line: 7, of-a-file-in-folders.c', \n" ++ more ++ "                   Line: 4, Column: 80 }"
#guard ["\n  - String:          ''", "\n  - Cost:            '4'\n  - String:          \"a\\nb\"", "\n  - Callee:          foo\n    " ++ location "    ",
    "\n  - Callee:           |\n      a\n      ...\n      \n    " ++ location "    " ++ "\n  - String:          x",
    "\n  - Callee:           |\n      a\r\n      b\n  - AKeyOfSixteenChr: x\n  - AKeyThatIsVeryLong: x"].all fun text =>
  says (args text) == "accepted"
#guard says (good.replace "Function" (location "" ++ "\nFunction") |>.replace "Args" "Hotness:         30\nArgs") == "accepted"
#guard ["", " [broken", " []", " x", "\n  String: x", "\n   - String: x", "\n - String: x",
    "\n  - ", "\n  - x", "\n  -  String: x", "\n  - String: x\n   DebugLoc: x", "\n  - String: x\n    String: x", "\n  - String: x\n\n",
    "\n  - String: x\n    more", "\n  - String:", "\n  - String: x\n      more", "\n  - String: |", "\n  - String: |\n     x", "\n  - String: [x]",
    "\n  - String: \"x", "\n  - String: 'x'y'", "\n  - Callee: x\n    DebugLoc: { File: a.c }", "\n  - :                x",
    "\n  - a b:             x"].all fun text => says (args text) != "accepted" && says (args (text.replace ": " ":          ")) != "accepted"
-- a block has two lines or more, without a NUL
#guard ["", "\n      a", "\n      a\n      b\x00", "\n      a\n     b"].all fun text => says (args s!"\n  - Callee:           |{text}") != "accepted"
def atLoc (text : String) : String := says (good.replace "Function" s!"DebugLoc:        {text}\nFunction")
#guard atLoc "{ File: a.c, Line: 1, Column: 2 }" == "accepted"
#guard ["x", "", "{ File: a.c, Line: 1 }", "{ File: a.c, Line: 1, Column: 2", "{ File: a.c, Line: x, Column: 2 }", "{ File: 'a.c, Line: 1, Column: 2 }",
    "{ Line: 1, File: a.c, Column: 2 }", "{ File: a.c, Line: 1, \nColumn: 2 }", "{ File: a.c, Line: 1, \n                   Column: 2 }",
    "{ File: a.c, Line: 1,\n  Column: 2 }", "{ File: a.c, Line: 1, Column: 2 } ", "{ File: a.c, Line: 1, Column: 2 }\r",
    "{ File: a.c, Li\n  ne: 1, Column: 2 }", "{ File: a.c, Line: 1, Column: 1\n  2 }", "{ File: a.c, Line: 01, Column: 2 }",
    "{ File: a.c, Line: 1_0, Column: 2 }", "{ File: a.c, Line: 4294967296, Column: 2 }"].all fun text => atLoc text != "accepted"
#guard says (good.replace "Function" "DebugLoc: { File: a.c, Line: 1, Column: 2 }\nFunction") != "accepted"
-- a long line goes on behind the first `, ` that ends after column 70, and only there
def longLine (letters : Nat) (first second : String) : String :=
  atLoc s!"\{ File: {"".pushn 'a' letters}, {first}Line: 1234, {second}Column: 2 }"
def goesOn := "\n                   "
#guard (List.range 60).all fun n => [("", ""), (goesOn, ""), ("", goesOn), (goesOn, goesOn)].all fun (first, second) =>
  (longLine n first second == "accepted") ==
    (n > 0 && (first, second) == if 17 + 8 + n + 2 > 70 then (goesOn, "") else if 17 + 8 + n + 14 > 70 then ("", goesOn) else ("", ""))
#guard says (good.replace "Args" "Hotness:         '3'\nArgs") == "line 5 of clang's file: Hotness is no number"
#guard says (good.replace "Args" "Hotness:         18446744073709551615\nArgs") == "accepted"
#guard says (good.replace "Args" "Hotness:         18446744073709551616\nArgs") == "line 5 of clang's file: Hotness is no number"

def names : List String := ["CantVectorizeLibcall", "UnsafeDep", "CantVectorizeLibcall"]
#guard refusal names == ("CantVectorizeLibcall", [("CantVectorizeLibcall", 2), ("UnsafeDep", 1)])

#guard (OptFacts.outputOf ["a.lean", "--clang-remarks", "r.json"] flag).toOption == some "r.json"
#guard (OptFacts.outputOf ["a.lean", "--clang-remarks"] flag).toOption == none
#guard (OptFacts.outputOf ["a.lean", "--opt-facts", "f.json"] flag).toOption == some ""
#guard positionalInput? ["--clang-remarks", "r.json", "a.lean"] == some "a.lean"

-- the file: all obstacles stand at their site, and the counts are those of `--opt-facts`
def written : Lean.Json := render "M" "off" ["l_f"] ((parse (String.join [loop "Analysis" "UnsafeDep", loop "Analysis" "CantVectorizeLibcall",
  loop "Missed" "MissedDetails", loop "Passed" "Vectorized", loop "Passed" "Vectorized" "main", analysis "SomethingNew"])).toOption.getD [])
#guard (written.getObjVal? "stages" >>= (·.getArrVal? 0)).toOption == some (json% { stage: 0, pass: "loop-vectorize",
  considered: 2, applied: 1, not_applied: 1, cannot_tell: 1, reasons: [{ reason: "CantVectorizeLibcall", sites: 1 }],
  decisions: [{ decl: "l_f", kind: "loop", site: 0, outcome: "not-applied", reason: "CantVectorizeLibcall",
      obstacles: { UnsafeDep: 1, CantVectorizeLibcall: 1 } },
    { decl: "l_f", kind: "loop", site: 1, outcome: "applied" },
    { decl: "l_f", kind: "loop", site: 2, outcome: "cannot-tell", remarks: { SomethingNew: 1 } }] })
#guard (written.getObjVal? "others").toOption == some (json% ["main"])
-- no remarks at all are not "no loops"
#guard (written.getObjVal? "note").toOption.isNone
#guard ((render "M" "thin" ["l_f"] []).getObjVal? "note").toOption == some "clang wrote no remarks"

-- the rule of `--opt-facts` for its file
run_cmd do
  let dir ← IO.FS.createTempDir
  try
    let path (name : String) := (dir / name).toString
    let refused (args : List String) (why : String) : IO Unit := do
      match ← ((sinks args).toBaseIO : IO _) with
      | .ok _ => throw <| IO.userError s!"accepted: {args}"
      | .error e => unless ((toString e).splitOn why).length == 2 do throw e
    IO.FS.writeFile (dir / "taken") "earlier"
    let _ ← IO.Process.run { cmd := "ln", args := #["-s", path "nowhere", path "dangling"] }
    for name in ["taken", "dangling"] do
      refused [flag, path name] s!"{flag}: {path name} exists; it stays as it is"
      let (said, code) ← IO.FS.withIsolatedStreams (runMain ["build-exe", path "input", "-o", path "o", flag, path name])
      unless code == 1 && (said.splitOn "exists; it stays as it is").length == 2 do throwError "{code} {said}"
    -- two outputs in one file are refused before anything is built, however the paths are written
    IO.FS.createDir (dir / "sub")
    let _ ← IO.Process.run { cmd := "ln", args := #["-s", "sub", path "link"] }
    let same := [path "sub/new", path "sub/./new", path "sub//new", path "sub/../sub/new", path "link/new", path "missing/../sub/new"]
    for file in same.drop 1 do
      unless (← OptFacts.place same.head!) == (← OptFacts.place file) do throwError "{file} is another place"
    for file in [path "sub/new2", path "new", path "sub"] do
      if (← OptFacts.place same.head!) == (← OptFacts.place file) then throwError "{file} is the same place"
    unless (← OptFacts.place "x") == (← IO.currentDir) / "x" do throwError "a name without a folder"
    -- the check is made only for a report, so each command here asks for one
    let report := [flag, path "report"]
    let options := ["-o", "--backend-receipt", "--receipt-out", OptFacts.flag, flag]
    for (a, i) in options.zipIdx do
      for b in options.drop (i + 1) do
        if (a, b) == ("--backend-receipt", "--receipt-out") then continue  -- these two may
        for other in same do
          let o := (if a == "-o" then [] else ["-o", path "o"]) ++ if b == flag then [] else report
          let (said, code) ← IO.FS.withIsolatedStreams (runMain (["build-exe", path "input", a, path "sub/new", b, other] ++ o))
          unless code == 1 && (said.splitOn s!"{a} and {b} name the same file").length == 2 do throwError "{a} {b} {other}: {code} {said}"
    for args in [["build-exe", path "input", "-o", path "o", flag, path "./o.lnir.ll"],
        ["emit-llvm", path "input", "-o", path "o", OptFacts.flag, path "sub/../o"]] do
      let (said, code) ← IO.FS.withIsolatedStreams (runMain args)
      unless code == 1 && (said.splitOn "name the same file").length == 2 do throwError "{args}: {code} {said}"
    -- also when the last name is a link: to a file, over other links, to a file that is not there yet, or into a folder
    let ln (args : List String) : IO Unit := discard <| IO.Process.run { cmd := "ln", args := args.toArray, cwd := some (dir / "sub") }
    IO.FS.writeFile (dir / "sub/there") "earlier"
    for (target, name) in [("there", "l1"), ("l1", "l2"), ("later", "n1"), ("n1", "n2"), (path "link/n2", "n3"), ("../sub/n1", "n4"),
        ("round", "round"), ("b", "a"), ("a", "b"), ("folder", "f")] do ln ["-s", target, name]
    ln ["there", "hard"]; ln ["-s", "hard", "l3"]
    let before := (← (dir / "sub").readDir).size
    let shared (args : List String) (why : String) : IO Unit := do
      let (said, code) ← IO.FS.withIsolatedStreams (runMain args)
      unless code == 1 && (said.splitOn why).length == 2 do throw <| IO.userError s!"{args}: {code} {said}"
      unless (← (dir / "sub").readDir).size == before && (← IO.FS.readFile (dir / "sub/there")) == "earlier" &&
          !(← (dir / "o").pathExists) do throw <| IO.userError s!"{args}: something was written"
    for (a, b) in [("there", "l1"), ("l1", "l2"), ("l2", "there"), ("later", "n1"), ("n2", "later"), ("n3", "n2"), ("n4", "later"), ("f/x", "folder/x"),
        ("there", "hard"), ("l3", "l2")] do
      for (x, y) in [("-o", "--backend-receipt"), ("--receipt-out", "-o")] do
        shared (["build-exe", path "input", x, path s!"sub/{a}", y, path s!"sub/{b}"] ++ report) "name the same file"
    for option in options do for name in ["round", "a"] do
      -- the file of these two must not be there at all
      let why := if [OptFacts.flag, flag].contains option then "exists; it stays as it is" else "too many links"
      shared (["build-exe", path "input", option, path s!"sub/{name}"] ++ if option == flag then [] else report) why
    -- without a report nobody looks: the build goes on, to its input, which is not there. The whole build with a `readlink` and a
    -- `test` that fail is in `verification/first-kernel/check.py`
    for args in [["build-exe", path "input", "-o", path "sub/there", "--receipt-out", path "sub/hard"],
        ["build-exe", path "input", "-o", path "sub/round"], ["emit-llvm", path "input", "-o", path "sub/round"]] do
      shared args "no such file or directory"
    -- the LLVM text of `-o` over a link to the file of the remarks
    ln ["-s", "remarks", "p.lnir.ll"]
    let before := before + 1
    let (said, code) ← IO.FS.withIsolatedStreams
      (runMain ["build-exe", path "input", "-o", path "sub/p", flag, path "sub/remarks", "--backend=hybrid", "--no-kernel", "--lto=off"])
    unless code == 1 && (said.splitOn s!"the LLVM text of -o and {flag} name the same file").length == 2 do throwError "{code} {said}"
    unless (← (dir / "sub").readDir).size == before do throwError "something was written"
    -- the outputs of `emit-llvm`, over a link and over two, to a file that is not there
    ln ["-s", path "sub/facts", "ir"]; ln ["-s", "ir", "ir2"]
    for name in ["ir", "ir2"] do
      let (said, code) ← IO.FS.withIsolatedStreams (runMain ["emit-llvm", path "input", "-o", path s!"sub/{name}", OptFacts.flag, path "sub/facts"])
      unless code == 1 && (said.splitOn s!"-o and {OptFacts.flag} name the same file").length == 2 do throwError "{name}: {code} {said}"
      if ← (dir / "sub/facts").pathExists then throwError "{name}: something was written"
    -- two files with several names each are different, and so is one that is not there
    IO.FS.writeFile (dir / "sub/other") "earlier"; ln ["other", "other2"]
    for (a, b) in [("there", "other"), ("hard", "later"), ("n1", "other")] do
      if ← OptFacts.sameFile (← OptFacts.place (path s!"sub/{a}")) (← OptFacts.place (path s!"sub/{b}")) then throwError "{a} is {b}"
    IO.FS.removeFile (dir / "link")
    IO.FS.removeDirAll (dir / "sub")
    let (said, code) ← IO.FS.withIsolatedStreams
      (runMain ["build-exe", path "input", "-o", path "o", flag, path "new", "--dataflow-workers=2"])
    unless code == 1 && (said.splitOn "do not go together").length == 2 do throwError "{code} {said}"
    unless (← IO.FS.readFile (dir / "taken")) == "earlier" && (← dir.readDir).size == 2 do throwError "a file changed"
    let (_, some remarks) ← sinks [flag, path "new"] | throwError "no sink"
    IO.FS.writeFile (dir / "new") "in between"
    match ← ((OptFacts.publish (some remarks)).toBaseIO : IO _) with
    | .ok _ => throwError "a file was replaced"
    | .error e => unless ((toString e).splitOn s!"{flag}: cannot create").length == 2 do throwError "{e}"
  finally IO.FS.removeDirAll dir

def loops : String := "
unsigned other(unsigned);
unsigned l_sum(unsigned *a, int n) { unsigned s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
unsigned l_call(unsigned *a, int n) { unsigned s = 0; for (int i = 0; i < n; i++) s += other(a[i]); return s; }
void l_two(unsigned *restrict a, unsigned *restrict b, int n) {
#pragma clang loop vectorize(disable) interleave(disable)
  for (int i = 0; i < n; i++) a[i] += 3;
  for (int i = 0; i < n; i++) b[i] += 7;
}
void l_chain(unsigned *a, int n) { for (int i = 1; i < n; i++) a[i] = a[i - 1] * 3 + a[i]; }
#define EACH(X) X(0, 1) X(1, 2) X(2, 3) X(3, 4) X(4, 5) X(5, 6) X(6, 7) X(7, 8) X(8, 9) X(9, 10) X(10, 11) X(11, 12) X(12, 13) \\
  X(13, 14) X(14, 15) X(15, 16) X(16, 17) X(17, 18) X(18, 19) X(19, 0)
#define POINTER(i, j) unsigned *p##i,
#define ADD(i, j) p##i[k] += p##j[k];
void l_checks(EACH(POINTER) unsigned *restrict b, int n) {
  for (int k = 0; k < n; k++) { EACH(ADD) }
  for (int k = 0; k < n; k++) b[k] = b[k] * 5u + 1u;
}
void l_silent(unsigned *restrict a, unsigned *restrict b, int n) {
#pragma clang loop vectorize_width(4, scalable)
  for (int i = 0; i < 1000; i++) a[(unsigned char)i] += 7;
  for (int i = 0; i < n; i++) b[i] = b[i] * 5u + 1u;
}
int main(void) { return 0; }
"

/-- The first and the last character of each run of printable characters, and those beside them: clang shows whether
`printableRuns` is the table of the toolchain. -/
def edges : String :=
  let ends := (printableRuns.splitOn " ").foldl (init := [0xA0]) fun l run => (l.headD 0 + run.toNat!) :: l
  String.ofList <| ends.flatMap fun n => ([n - 1, n].filter fun n => n.isValidChar && n ≥ 0x80).map Char.ofNat

/-- Names for which clang needs each form of YAML's, as C writes them and as they are. -/
def odd : List (String × String) := [("l_" ++ edges, "l_" ++ edges), ("l_has\\nnewline", "l_has\nnewline"), ("l_'\\n\\\"\\\\", "l_'\n\"\\"), ("l_\\001z", "l_\x01z"),
  ("l_é", "l_é"), ("l_'q", "l_'q"), ("l_\\\\n", "l_\\n"), ("l has space", "l has space"), ("l:x", "l:x"), ("-x", "-x")]

run_cmd do
  let clang ← BuildExe.resolveClangBin (← BuildExe.resolveLeanSysroot)
  let dir ← IO.FS.createTempDir
  try
    let c := (dir / "loops.c").toString
    IO.FS.writeFile c <| loops ++ String.join (odd.zipIdx.map fun ((written, _), i) => s!"void odd{i}(unsigned *a, int n) " ++
      s!"__asm__(\"{written}\");\nvoid odd{i}(unsigned *a, int n) \{ for (int i = 0; i < n; i++) a[i] += {i + 3}; }\n")
    let run (args : Array String) : IO Unit := discard <| BuildExe.runCheckedCmd clang args
    -- for both processors, whichever this one is. For ARM64 clang's LoopIdiomVectorize, which runs before the vectorizer,
    -- looks at the pragmas too and writes the same remark under the same name: a loop with vectors switched off counts twice
    -- there. No C that this compiler writes has such a pragma; the runtime has one, in a function that is never inlined
    for (cpu, off) in [("x86_64", ["AllDisabled"]), ("aarch64", ["AllDisabled", "AllDisabled"])] do
      let rs ← collect run #["-c", "-O3", s!"--target={cpu}-linux-gnu", c, "-o", (dir / "loops.o").toString] false
      if ← (dir / "loops.o").pathExists then throwError "the second run wrote the object of the build"
      let some s := (stages (["l_sum", "l_call", "l_two", "l_chain", "l_checks", "l_silent"] ++ odd.map (·.2)) rs).head? | throwError "no stage"
      let say (f : String) := (s.2.filter (·.record.decl == f)).map fun r => (r.record.why?.map (·.1)).getD "applied"
      unless say "l_sum" == ["applied"] do throwError "{cpu}: l_sum: {say "l_sum"}"
      unless say "l_call" == ["CantVectorizeLibcall"] do throwError "{cpu}: l_call: {say "l_call"}"
      unless say "l_two" == off ++ ["applied"] do throwError "{cpu}: l_two: {say "l_two"}"
      unless say "l_chain" == ["UnsafeDep"] do throwError "{cpu}: l_chain: {say "l_chain"}"
      -- more than 128 checks for two pointers at a time: clang leaves the first loop without a closing remark
      unless say "l_checks" == ["TooManyMemoryRuntimeChecks", "applied"] do throwError "{cpu}: l_checks: {say "l_checks"}"
      -- the checks of the first loop surely fail, and clang says only that it does not take the width
      unless say "l_silent" == ["cannot-tell"] do throwError "{cpu}: l_silent: {say "l_silent"}"
      for (_, name) in odd do unless say name == ["applied"] do throwError "{cpu}: {name}: {say name}"
    -- with locations, in files whose names get longer: LLVM breaks the line at both places
    let named := String.join <| (List.range 60).map fun n =>
      s!"#line 1234 \"/{"".pushn 'a' n}\"\nvoid at{n}(unsigned *a, int n) \{ for (int i = 0; i < n; i++) a[i] += 3; }\n"
    IO.FS.writeFile c named
    let rs ← collect run #["-c", "-O3", "-gline-tables-only", c, "-o", (dir / "loops.o").toString] false
    unless (List.range 60).all fun n => rs.any fun r => r.function == s!"at{n}" && r.name == "Vectorized" do throwError "locations: {repr rs}"
    let failed ← ((collect run #["-c", "-O3", c ++ ".missing"] false).toBaseIO : IO _)
    if let .ok _ := failed then throwError "a failed command was dropped"
  finally IO.FS.removeDirAll dir

/-- A program as the driver links it: `body` is C text that stands for stock's. The function that is passed runs when the
program is linked, before the remarks are asked for. -/
def built (body ltoMode : String) (linked : System.FilePath → IO Unit := fun _ => pure ()) (cpu? : Option CpuLevel.Cpu := none) :
    IO Lean.Json := do
  let dir ← IO.FS.createTempDir
  try
    let sink : OptFacts.Sink := { file := dir / "r.json" |>.toString, text := ← IO.mkRef "", flag }
    let exe := dir / "p"
    discard <| BuildExe.buildExecutableFromClassified { moduleName := "M", decls := [] }
      { (default : BackendReceipt) with mode := .hybrid } body exe.toString (ltoMode := ltoMode) (cpu? := cpu?) (remarksOut := some sink)
      (linked := do unless ← exe.pathExists do throw <| IO.userError "not linked"
                    linked exe)
    IO.ofExcept (Lean.Json.parse (← sink.text.get))
  finally IO.FS.removeDirAll dir

def loopProgram : String := "#include <lean/lean.h>
LEAN_EXPORT uint32_t l_sum(uint32_t *a, size_t n) {
uint32_t s = 0; for (size_t i = 0; i < n; i++) s += a[i]; return s;
}
uint32_t (*volatile l_kept)(uint32_t *, size_t) = l_sum;
int main(int argc, char **argv) { return l_kept((uint32_t *)argv, argc); }
"

-- the driver's own link with ThinLTO gives the loop that clang vectorizes there; so does a build without LTO. A program
-- without a remark is not one "without loops"
run_cmd do
  for lto in ["thin", "off"] do
    let said ← built loopProgram lto
    let count (k : String) := (said.getObjVal? "stages" >>= (·.getArrVal? 0) >>= (·.getObjValAs? Nat k)).toOption
    unless count "applied" == some 1 && count "considered" == some 1 && count "cannot_tell" == some 0 do throwError "{lto}: {said}"
    unless (said.getObjVal? "note").toOption.isNone do throwError "{lto}: {said}"
    let none ← built "int main(void) { return 0; }\n" lto
    unless (none.getObjVal? "note").toOption == some "clang wrote no remarks" do throwError "{lto}: {none}"
  -- a toolchain that cannot link the bitcode of stock's code: here no bitcode reaches the link, and the compile has all
  let before ← BuildExe.bundledFatLto.get
  BuildExe.bundledFatLto.set (some (Task.pure (.ok false)))
  try
    let said ← built loopProgram "thin"
    unless (said.getObjVal? "stages" >>= (·.getArrVal? 0) >>= (·.getObjValAs? Nat "applied")).toOption == some 1 do throwError "{said}"
  finally BuildExe.bundledFatLto.set before
  -- an error after the link is an error of the build
  match ← ((built loopProgram "off" fun _ => throw <| IO.userError "planted").toBaseIO : IO _) with
  | .ok _ => throwError "an error was dropped"
  | .error e => unless (toString e) == "planted" do throwError "{e}"

-- `--cpu`: the remarks are those of the program for that processor. Only from x86-64-v3 on one instruction loads from
-- several addresses, and clang vectorizes this loop only there
run_cmd do
  unless IR.TargetArch.hostDefault == .x86_64 && !System.Platform.isOSX do return
  let clang ← BuildExe.resolveClangBin (← BuildExe.resolveLeanSysroot)
  let v3 ← CpuLevel.resolve (fun args input => BuildExe.runCheckedCmd clang args input) "x86-64-v3" .x86_64
  let program := loopProgram.replace "s += a[i]" "s += a[a[i]]"
  for lto in ["thin", "off"] do
    for (cpu?, applied) in [(none, 0), (some v3, 1)] do
      let said ← built program lto (cpu? := cpu?)
      unless (said.getObjVal? "stages" >>= (·.getArrVal? 0) >>= (·.getObjValAs? Nat "applied")).toOption == some applied do
        throwError "{lto} {applied}: {said}"

-- a source that leaves the folder does not take the relative paths of the command line with it, also if it is refused
run_cmd do
  let here ← IO.currentDir
  let dir ← IO.FS.createTempDir
  try
    let file := (dir / "leaves.lean").toString
    for refused in [false, true] do
      IO.FS.writeFile file (s!"#eval (IO.Process.setCurrentDir {dir.toString.quote} : IO Unit)\n" ++
        s!"#eval (do IO.FS.writeFile \"left\" \"\" : IO Unit)\n" ++ if refused then "#eval (throw (IO.userError \"\") : IO Unit)\n" else "")
      let done ← ((IO.FS.withIsolatedStreams <| BuildExe.withElaboratedFile file `Main (pure ())).toBaseIO : IO _)
      let now ← IO.currentDir
      IO.Process.setCurrentDir here
      unless now == here && (done matches .error _) == refused && (← (dir / "left").pathExists) do throwError "{refused}: {now}"
      IO.FS.removeFile (dir / "left")
    let failed ← ((BuildExe.keepingFolder (do IO.Process.setCurrentDir dir; throw <| IO.userError "") : IO Unit).toBaseIO : IO _)
    let now ← IO.currentDir
    IO.Process.setCurrentDir here
    unless now == here && failed matches .error _ do throwError "after an error: {now}"
  finally IO.FS.removeDirAll dir

end LeanNative.Tests.ClangRemarks
