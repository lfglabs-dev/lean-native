import LeanNative.Driver.Main

/-!
# Decision records

For each default pass a program it rewrites, and the same program with one fault, which must be recorded with the
reason of that fault. Then the JSON, the flag and the errors of `--opt-facts`.
-/

namespace LeanNative.Tests.Decision
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform LeanNative.Transform.Decision

def u64 : LNIRType := .scalar .i64
def word (id : Nat) : Param := { id, ty := .scalar .i64 }
def object (id : Nat) : Param := { id, ty := .obj }
def decl (name : String) (params : List Param) (body : Code) (retTy : LNIRType := .scalar .i64) : Decl :=
  { name, params, retTy, body }
def module (decls : List Decl) : Module := { moduleName := "M", decls }

/-- What the pass says about the sites of declaration `f`. -/
def said (p : RecordedPass) (decls : List Decl) : List String :=
  (p.trace (module decls)).2.filterMap fun r =>
    if r.decl == "f" then some ((r.why?.map (·.1)).getD "applied") else none

def changes (p : RecordedPass) (decls : List Decl) : Bool :=
  ((p.pass.runModule (module decls)).decls.zip decls).any fun (a, b) => a.body != b.body

/-- The pass rewrites `good` and records it; in `bad` it does nothing, for the reason `why`. -/
def tells (p : RecordedPass) (good bad : List Decl) (why : String) : Bool :=
  changes p good && (said p good).contains "applied" &&
  !changes p bad && !(said p bad).contains "applied" && (said p bad).contains why

/-! ## inline-cases -/

def callee := decl "g" [word 0] (.letOp 1 u64 (.add .i64) [0, 0] (.ret 1))
def caller (args : List Nat) := decl "f" [word 0] (.call 1 u64 "g" args (.ret 1))
#guard tells inlineCases [callee, caller [0]] [{ callee with recursive := true }, caller [0]] "recursive-callee"
#guard tells inlineCases [callee, caller [0]] [callee, caller [0, 0]] "argument-count"
#guard tells inlineCases [callee, caller [0]] [caller [0]] "external-callee"

/-! ## copy-forward -/

def copied (k : Code) (ty : LNIRType := u64) := [decl "f" [word 0] (.letOp 1 ty .copy [0] k)]
#guard tells copyForward (copied (.letOp 2 u64 (.add .i64) [1, 1] (.ret 2)))
  (copied (.letLit 0 u64 (.word .i64 7) (.ret 1))) "source-rebound-later"
#guard tells copyForward (copied (.ret 1)) (copied (.ret 1) (.scalar .i32)) "type-differs"

/-! ## fold-scalar-init -/

def record (offset : Nat) := [decl "f" [word 0] <|
  .letLit 1 u64 (.word .i64 0) <| .alloc 2 0 [] [(1, .i64)] <|
  .letLit 3 (.scalar .i32) (.word .i32 (BitVec.ofNat 64 offset)) <|
  .call 4 .unit "lean_native_rt_ctor_set_uint64" [2, 3, 0] <|
  .letOp 5 u64 (.projScalar 0 .i64) [2] <| .rcDec 2 1 <| .ret 5]
def setter := decl "lean_native_rt_ctor_set_uint64" [object 0, { id := 1, ty := .scalar .i32 }, word 2] (.ret 0) .unit
#guard tells foldScalarInit (record 0) (record 8) "setter-out-of-order"
#guard tells foldScalarInit (record 0) (record 0 ++ [setter]) "setter-redefined"

/-! ## scalar-join-args -/

def joined (first : ScalarTy) (consumer : Code) := [decl "f" [word 0, { id := 1, ty := .scalar first }] <|
  .jp 0 [object 2] consumer <|
  .cases 0 [.litAlt (.word .i64 0) (.alloc 3 0 [] [(0, .i64), (0, .i64)] (.jmp 0 [3])),
    .litAlt (.word .i64 1) (.alloc 4 0 [] [(0, .i64), (0, .i64)] (.jmp 0 [4]))] none]
def reads : Code := .letOp 5 u64 (.projScalar 0 .i64) [2] <| .rcDec 2 1 <| .ret 5
#guard tells scalarJoinArgs (joined .i64 reads) (joined .i64 (.ret 2)) "object-used-otherwise"

/-! ## unbox-scalar-tuple -/

def tuple (k : Code) := [decl "f" [word 0] (.alloc 1 0 [] [(0, .i64)] k)]
#guard tells unboxScalarTuple (tuple (.letOp 2 u64 (.projScalar 0 .i64) [1] (.rcDec 1 1 (.ret 2))))
  (tuple (.ret 1)) "returned"
#guard tells unboxScalarTuple (tuple (.rcDec 1 1 (.ret 0)))
  (tuple (.call 2 u64 "h" [1] (.ret 2))) "passed-to-call"

-- Two sites in one declaration, each with its own reason: both are recorded.
#guard said unboxScalarTuple [decl "f" [word 0] <|
    .alloc 1 0 [] [(0, .i64)] <| .alloc 2 0 [] [(0, .i64)] <| .call 3 u64 "h" [1] (.ret 2)]
  == ["allocation-before-release", "call-before-release"]

/-! ## perceus-reuse -/

def borrowed (k : Code) := [decl "f" [object 0] (.rcInc 0 1 k)]
#guard tells perceusReuse
  (borrowed (.letOp 1 u64 (.projScalar 0 .i64) [0] (.rcDec 0 1 (.ret 1))))
  (borrowed (.call 1 u64 "h" [0] (.rcDec 0 1 (.ret 1)))) "call-before-release"

/-! ## word-peephole -/

def scaled (n : Nat) := [decl "f" [word 0] <|
  .letLit 1 u64 (.word .i64 (BitVec.ofNat 64 n)) (.letOp 2 u64 (.mul .i64) [0, 1] (.ret 2))]
#guard tells wordPeephole (scaled 8) (scaled 7) "no-identity"

/-! ## nat-countdown-spec -/

def countdown (k : Code) := [{ decl "f" [object 0, word 1] (NatCountdownSpec.source k) with recursive := true }]
def step : Code := .call 7 u64 "f" [5, 6] (.ret 7)
#guard tells natCountdownSpec (countdown step) ((countdown step).map ({ · with recursive := false })) "not-recursive"
#guard tells natCountdownSpec (countdown step) (countdown (.ret 6)) "step-not-scalar"
#guard tells natCountdownSpec (countdown step)
  (countdown step ++ [decl "lean_native_rt_nat_sub" [object 0, object 1] (.ret 0) .obj]) "runtime-function-redefined"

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

/-- Calls below the third level stay; the pass takes them when it runs again. -/
def chain := (List.range 5).map fun i => decl s!"f{i}" [word 0] (.call 1 u64 s!"f{i + 1}" [0] (.ret 1))
#guard onceMore (optimizeModuleCore (module (chain ++ [decl "f5" [word 0] (.ret 0)]))) |>.any fun (p, ds) =>
  p == "inline-cases" && ds.contains "f0"
#guard onceMore (optimizeModuleCore everything) |>.all (·.2.isEmpty)
#guard (onceMore everything).map (·.1) == (recordedPasses.eraseIdx 5 |>.eraseIdx 5).map (·.pass.name)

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
    let run (file : String) : IO (Module × BackendReceipt) :=
      BuildExe.classifyFromIngested "M" everything [("k", "why")] .hybrid (factsOut := file)
    let file := (dir / "facts.json").toString
    let (plain, plainReceipt) ← run ""
    if ← (dir / "facts.json").pathExists then throwError "a file without the flag"
    let (recorded, receipt) ← run file
    unless reprStr recorded == reprStr plain && receipt == plainReceipt do throwError "records changed the build"
    let facts ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
    unless (← IO.ofExcept (balanced facts)) do throwError "the counts do not add up"
    let unreached ← IO.ofExcept (facts.getObjVal? "never_reached_a_pass")
    unless unreached == .arr #[OptFacts.fallbackJson "k" "why"] do throwError "{unreached.compress}"
    -- a path below a file cannot be written
    if let .ok _ ← ((run (file ++ "/below")).toBaseIO : IO _) then throwError "a write error was dropped"
  finally IO.FS.removeDirAll dir

end LeanNative.Tests.Decision
