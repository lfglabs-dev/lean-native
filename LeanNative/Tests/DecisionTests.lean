import LeanNative.Driver.Main

/-!
# Decision records

For each default pass a program it rewrites, and nearly the same program where it must do nothing, with the exact list of
sites and reasons recorded for both. Then the JSON, the flag and the errors of `--opt-facts`.
-/

namespace LeanNative.Tests.Decision
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform LeanNative.Transform.Decision

def u64 : LNIRType := .scalar .i64
def word (id : Nat) : Param := { id, ty := .scalar .i64 }
def object (id : Nat) : Param := { id, ty := .obj }
def decl (name : String) (params : List Param) (body : Code) (retTy : LNIRType := .scalar .i64) : Decl :=
  { name, params, retTy, body }
def module (decls : List Decl) : Module := { moduleName := "M", decls }

/-- What the pass says about the sites of declaration `f`, in order: the kind, the site and the outcome. -/
def said (p : RecordedPass) (decls : List Decl) : List String :=
  (p.trace (module decls)).2.filterMap fun r =>
    if r.decl == "f" then some s!"{r.kind.code} {r.site} {(r.why?.map (·.1)).getD "applied"}" else none

def changes (p : RecordedPass) (decls : List Decl) : Bool :=
  ((p.pass.runModule (module decls)).decls.zip decls).any fun (a, b) => a.body != b.body

/-- The pass rewrites `good`, does nothing in `bad`, and records exactly these sites. -/
def tells (p : RecordedPass) (good bad : List Decl) (inGood inBad : List String) : Bool :=
  changes p good && said p good == inGood && !changes p bad && said p bad == inBad

/-! ## inline-cases -/

def callee := decl "g" [word 0] (.letOp 1 u64 (.add .i64) [0, 0] (.ret 1))
def caller (args : List Nat) := decl "f" [word 0] (.call 1 u64 "g" args (.ret 1))
#guard tells inlineCases [callee, caller [0]] [{ callee with recursive := true }, caller [0]]
  ["call 1 applied"] ["call 1 recursive-callee"]
#guard tells inlineCases [callee, caller [0]] [callee, caller [0, 0]]
  ["call 1 applied"] ["call 1 argument-count"]
#guard tells inlineCases [callee, caller [0]] [caller [0]]
  ["call 1 applied"] ["call 1 external-callee"]

/-! ## copy-forward -/

def copied (k : Code) (ty : LNIRType := u64) := [decl "f" [word 0] (.letOp 1 ty .copy [0] k)]
#guard tells copyForward (copied (.letOp 2 u64 (.add .i64) [1, 1] (.ret 2)))
  (copied (.letLit 0 u64 (.word .i64 7) (.ret 1)))
  ["copy 1 applied"] ["copy 1 source-rebound-later"]
#guard tells copyForward (copied (.ret 1)) (copied (.ret 1) (.scalar .i32))
  ["copy 1 applied"] ["copy 1 type-differs"]

/-! ## fold-scalar-init -/

def record (offset : Nat) := [decl "f" [word 0] <|
  .letLit 1 u64 (.word .i64 0) <| .alloc 2 0 [] [(1, .i64)] <|
  .letLit 3 (.scalar .i32) (.word .i32 (BitVec.ofNat 64 offset)) <|
  .call 4 .unit "lean_native_rt_ctor_set_uint64" [2, 3, 0] <|
  .letOp 5 u64 (.projScalar 0 .i64) [2] <| .rcDec 2 1 <| .ret 5]
def setter := decl "lean_native_rt_ctor_set_uint64" [object 0, { id := 1, ty := .scalar .i32 }, word 2] (.ret 0) .unit
#guard tells foldScalarInit (record 0) (record 8)
  ["record 2 applied"] ["record 2 setter-out-of-order"]
#guard tells foldScalarInit (record 0) (record 0 ++ [setter])
  ["record 2 applied"] ["record 2 setter-redefined"]

/-! ## scalar-join-args -/

def joined (first : ScalarTy) (consumer : Code) := [decl "f" [word 0, { id := 1, ty := .scalar first }] <|
  .jp 0 [object 2] consumer <|
  .cases 0 [.litAlt (.word .i64 0) (.alloc 3 0 [] [(0, .i64), (0, .i64)] (.jmp 0 [3])),
    .litAlt (.word .i64 1) (.alloc 4 0 [] [(0, .i64), (0, .i64)] (.jmp 0 [4]))] none]
def reads : Code := .letOp 5 u64 (.projScalar 0 .i64) [2] <| .rcDec 2 1 <| .ret 5
#guard tells scalarJoinArgs (joined .i64 reads) (joined .i64 (.ret 2))
  ["join 0 applied"] ["join 0 object-used-otherwise"]

-- a pair is built, but no branch jumps with it: nothing "differs" here
#guard tells scalarJoinArgs (joined .i64 reads)
  [decl "f" [word 0] (.jp 0 [object 2] reads (.alloc 3 0 [] [(0, .i64), (0, .i64)] (.rcDec 3 1 (.ret 0))))]
  ["join 0 applied"] ["join 0 entry-path-not-direct"]

/-! ## unbox-scalar-tuple -/

def tuple (k : Code) := [decl "f" [word 0] (.alloc 1 0 [] [(0, .i64)] k)]
#guard tells unboxScalarTuple (tuple (.letOp 2 u64 (.projScalar 0 .i64) [1] (.rcDec 1 1 (.ret 2))))
  (tuple (.ret 1))
  ["tuple 1 applied", "scalar-field 2 applied"] ["tuple 1 returned"]
#guard tells unboxScalarTuple (tuple (.rcDec 1 1 (.ret 0)))
  (tuple (.call 2 u64 "h" [1] (.ret 2)))
  ["tuple 1 applied"] ["tuple 1 passed-to-call"]

/-! ## perceus-reuse -/

def borrowed (k : Code) := [decl "f" [object 0] (.rcInc 0 1 k)]
#guard tells perceusReuse
  (borrowed (.letOp 1 u64 (.projScalar 0 .i64) [0] (.rcDec 0 1 (.ret 1))))
  (borrowed (.call 1 u64 "h" [0] (.rcDec 0 1 (.ret 1))))
  ["retain 0 applied", "release 0 no-allocation-follows"] ["retain 0 call-before-release", "release 0 no-allocation-follows"]

/-! ## word-peephole -/

def scaled (n : Nat) := [decl "f" [word 0] <|
  .letLit 1 u64 (.word .i64 (BitVec.ofNat 64 n)) (.letOp 2 u64 (.mul .i64) [0, 1] (.ret 2))]
#guard tells wordPeephole (scaled 8) (scaled 7)
  ["word 2 applied"] ["word 2 no-identity"]

def seven (k : Code) := [decl "f" [word 0, word 1] (.letLit 2 u64 (.word .i64 7) k)]
def choose (args : List Nat) := seven (.letOp 3 u64 (.select .i64) args (.ret 3))
-- the pass asks only whether both choices are the same and what the condition is
#guard tells wordPeephole (choose [2, 0, 1]) (choose [0, 2, 1]) ["word 3 applied"] ["word 3 operands-unknown"]
-- a constant of another size plays no part
#guard tells wordPeephole (seven (.letOp 3 u64 (.not .i64) [2] (.ret 3)))
  (seven (.letOp 3 (.scalar .i32) (.not .i32) [2] (.ret 3))) ["word 3 applied"] ["word 3 operands-unknown"]
-- every site once and in order, with its own reason
#guard said wordPeephole (seven <| .letOp 3 u64 (.add .i64) [0, 1] <| .letOp 4 u64 (.mul .i64) [0, 2] <|
    .letOp 5 u64 (.sub .i64) [1, 1] <| .letOp 6 u64 (.bxor .i64) [0, 0] <| .letOp 7 u64 (.add .i64) [2, 1] <| .ret 7)
  == ["word 3 operands-unknown", "word 4 no-identity", "word 5 applied", "word 6 applied", "word 7 no-identity"]

/-! ## nat-countdown-spec -/

def countdown (k : Code) := [{ decl "f" [object 0, word 1] (NatCountdownSpec.source k) with recursive := true }]
def step : Code := .call 7 u64 "f" [5, 6] (.ret 7)
#guard tells natCountdownSpec (countdown step) ((countdown step).map ({ · with recursive := false }))
  ["declaration 0 applied"] ["declaration 0 not-recursive"]
#guard tells natCountdownSpec (countdown step) (countdown (.ret 6))
  ["declaration 0 applied"] ["declaration 0 step-not-scalar"]
#guard tells natCountdownSpec (countdown step)
  (countdown step ++ [decl "lean_native_rt_nat_sub" [object 0, object 1] (.ret 0) .obj])
  ["declaration 0 applied"] ["declaration 0 runtime-function-redefined"]

/-! ## The JSON -/

open LeanNative.Driver

def everything : Module := module <| [callee, caller [0]] ++ scaled 8 ++ scaled 7 ++ tuple (.ret 1)

#guard ((optimizeWith true everything).1.decls.map (·.body)) == (optimizeModuleCore everything).decls.map (·.body)
#guard (optimizeWith true everything).2.length == defaultPasses.length
#guard (optimizeWith false everything).2.isEmpty

/-- In every stage the three outcomes add up to the sites, and the reasons to the sites without a rewrite. -/
def balanced (facts : Lean.Json) : Except String Bool := do
  let stages ← (← facts.getObjVal? "stages").getArr?
  stages.allM fun s => do
    let n (o : Lean.Json) (key : String) := do (← o.getObjVal? key).getNat?
    let byReason ← (← (← s.getObjVal? "reasons").getArr?).mapM (n · "sites")
    let sites ← (← s.getObjVal? "decisions").getArr?
    return (← n s "applied") + (← n s "refused") + (← n s "not_eligible") == (← n s "considered") &&
      sites.size == (← n s "considered") && byReason.sum + (← n s "applied") == (← n s "considered")

#guard (balanced (OptFacts.render "M" (module []) (optimizeWith true everything).2 [] [])).toOption == some true

/-- `f` calls a name that nothing provides, and `g`, which has to be native. -/
def blocked := module [callee, decl "f" [word 0] (.call 1 u64 "nowhere" [0] (.call 2 u64 "g" [1] (.ret 2)))]
#guard OptFacts.unresolved blocked ["g"] "f" == ["nowhere"]
#guard OptFacts.unresolved { blocked with externSigs := [("nowhere", [u64], u64)] } ["g"] "f" == []
#guard OptFacts.unresolved blocked [] "f" == ["nowhere", "g"]

/-! ## The flag -/

#guard (OptFacts.outputOf ["a.lean", "-o", "a"]).toOption == some ""
#guard (OptFacts.outputOf ["a.lean", "--opt-facts", "f.json"]).toOption == some "f.json"
#guard (OptFacts.outputOf ["--opt-facts=f.json", "a.lean"]).toOption == some "f.json"
#guard (OptFacts.outputOf ["a.lean", "--opt-facts"]).toOption == none
#guard (OptFacts.outputOf ["a.lean", "--opt-facts="]).toOption == none
#guard (OptFacts.outputOf ["--opt-facts", "-o", "a", "a.lean"]).toOption == none
#guard (OptFacts.outputOf ["--opt-facts", "f", "--opt-facts=g"]).toOption == none
#guard positionalInput? ["--opt-facts", "f.json", "a.lean"] == some "a.lean"
#guard findFlagVal ["--opt-facts", "f.json"] "--opt" "-O3" == "-O3"

run_cmd do
  let dir ← IO.FS.createTempDir
  try
    let path (name : String) := (dir / name).toString
    let sink (name : String) (others : List String := []) : IO (Option OptFacts.Sink) :=
      OptFacts.Sink.ofArgs [OptFacts.flag, path name] others
    let run (facts : Option OptFacts.Sink) (mode := BackendMode.hybrid) : IO (Module × BackendReceipt) :=
      BuildExe.classifyFromIngested "M" everything [("k", "why")] mode (facts := facts)
    let (plain, plainReceipt) ← run none
    let facts ← sink "facts.json"
    let (recorded, receipt) ← run facts
    unless reprStr recorded == reprStr plain && receipt == plainReceipt do throwError "records changed the build"
    if ← (dir / "facts.json").pathExists then throwError "written before the build was over"
    OptFacts.publish facts
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "facts.json")))
    unless (← IO.ofExcept (balanced json)) do throwError "the counts do not add up"
    let unreached ← IO.ofExcept (json.getObjVal? "never_reached_a_pass")
    unless unreached == .arr #[OptFacts.fallbackJson "k" "why"] do throwError "{unreached.compress}"
    -- a build that is refused leaves no file; `lnir` does not take this module
    if let .ok _ ← ((run (← sink "refused.json") .lnir).toBaseIO : IO _) then throwError "lnir took the module"
    if ← (dir / "refused.json").pathExists then throwError "a refused build left a file"
    -- a path below a file cannot be written
    if let .ok _ ← ((OptFacts.publish (← sink "facts.json/below")).toBaseIO : IO _) then throwError "a write error was dropped"
    -- refused before anything starts: the input, another output, whatever way it is written, a Lean file, a directory
    IO.FS.createDir (dir / "sub")
    IO.FS.writeFile (dir / "input") "def x := 0"
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", path "input", path "link"] }
    for (name, others) in [("input", [path "input"]), ("link", [path "input"]), ("sub/../input", [path "input"]),
        ("input", [path "link"]), ("new", ["", path "new"]), ("sub/../new", [path "new"]), ("A.lean", []), ("A.olean", []),
        ("sub", [])] do
      if let .ok _ ← ((sink name others).toBaseIO : IO _) then throwError "{name} was accepted beside {others}"
    let some _ ← sink "new" [path "input", path "newer", ""] | throwError "no sink"
    -- the same through the command line, for each output of the two commands
    let input := path "input"
    for args in [["emit-llvm", input, OptFacts.flag, input], ["emit-llvm", input, "-o", path "o", OptFacts.flag, path "o"],
        ["build-exe", input, OptFacts.flag, input], ["build-exe", input, "-o", path "o", OptFacts.flag, path "o"],
        ["build-exe", input, "-o", path "o", OptFacts.flag, path "o.lnir.ll"],
        ["build-exe", input, "--backend-receipt", path "o", OptFacts.flag, path "o"],
        ["build-exe", input, "--receipt-out", path "o", OptFacts.flag, path "o"]] do
      let (said, code) ← IO.FS.withIsolatedStreams (runMain args)
      unless code == 1 && (said.splitOn "is also the input or another output").length == 2 do throwError "{args}: {code} {said}"
      unless (← IO.FS.readFile input) == "def x := 0" do throwError "{args}: the input changed"
      if ← (dir / "o").pathExists then throwError "{args}: an output was written"
  finally IO.FS.removeDirAll dir

end LeanNative.Tests.Decision
