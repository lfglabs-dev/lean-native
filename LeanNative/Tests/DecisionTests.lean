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
    if r.decl == "f" then
      some s!"{r.kind.code} {r.site} {Driver.OptFacts.outcome r}{(r.why?.map fun (code, _) => s!" {code}").getD ""}" else none

def changes (p : RecordedPass) (decls : List Decl) : Bool :=
  ((p.pass.runModule (module decls)).decls.zip decls).any fun (a, b) => a.body != b.body

/-- The pass rewrites `good`, does nothing in `bad`, and records exactly these sites. -/
def tells (p : RecordedPass) (good bad : List Decl) (inGood inBad : List String) : Bool :=
  changes p good && said p good == inGood && !changes p bad && said p bad == inBad

/-! ## inline-cases -/

def callee := decl "g" [word 0] (.letOp 1 u64 (.add .i64) [0, 0] (.ret 1))
def caller (args : List Nat) := decl "f" [word 0] (.call 1 u64 "g" args (.ret 1))
#guard tells inlineCases [callee, caller [0]] [{ callee with recursive := true }, caller [0]]
  ["call 1 applied"] ["call 1 refused recursive-callee"]
#guard tells inlineCases [callee, caller [0]] [callee, caller [0, 0]]
  ["call 1 applied"] ["call 1 refused argument-count"]
#guard tells inlineCases [callee, caller [0]] [caller [0]]
  ["call 1 applied"] ["call 1 not-eligible external-callee"]

-- `f` is never a candidate in `f`, wherever the call to it comes from; `g` is one until it is inlined
def calls (name callee : String) := decl name [word 0] (.call 1 u64 callee [0] (.ret 1))
#guard said inlineCases [calls "f" "g", calls "g" "f"] == ["call 1 applied", "call 4 not-eligible self-call"]
#guard said inlineCases [calls "f" "g", calls "g" "h", calls "h" "g"]
  == ["call 1 applied", "call 4 applied", "call 7 refused already-inlined-on-path"]

def chosen (scrut lit : Nat) := [decl "f" [word 0] <| .letLit 1 u64 (.word .i64 7) <|
  .cases scrut [.litAlt (.word .i64 (BitVec.ofNat 64 lit)) (.ret 1)] none]
#guard tells inlineCases (chosen 1 7) (chosen 0 7) ["cases 1 applied"] ["cases 0 not-eligible scrutinee-unknown"]
#guard tells inlineCases (chosen 1 7) (chosen 1 8) ["cases 1 applied"] ["cases 1 refused no-matching-arm"]
def opened (binds : List (VarId × ScalarTy)) := [decl "f" [word 0] <| .alloc 1 0 [] [(0, .i64)] <|
  .cases 1 [.ctorAlt 0 [] binds (.ret 0)] none]
#guard tells inlineCases (opened [(2, .i64)]) (opened [(2, .i32)]) ["cases 1 applied"] ["cases 1 refused arm-shape"]
#guard tells inlineCases (opened [(2, .i64)]) (opened [(0, .i64)]) ["cases 1 applied"] ["cases 1 refused arm-names-clash"]

/-! ## copy-forward -/

def copied (k : Code) (ty : LNIRType := u64) := [decl "f" [word 0] (.letOp 1 ty .copy [0] k)]
#guard tells copyForward (copied (.letOp 2 u64 (.add .i64) [1, 1] (.ret 2)))
  (copied (.letLit 0 u64 (.word .i64 7) (.ret 1)))
  ["copy 1 applied"] ["copy 1 refused source-rebound-later"]
#guard tells copyForward (copied (.ret 1)) (copied (.ret 1) (.scalar .i32))
  ["copy 1 applied"] ["copy 1 refused type-differs"]

/-! ## fold-scalar-init -/

def record (offset : Nat) := [decl "f" [word 0] <|
  .letLit 1 u64 (.word .i64 0) <| .alloc 2 0 [] [(1, .i64)] <|
  .letLit 3 (.scalar .i32) (.word .i32 (BitVec.ofNat 64 offset)) <|
  .call 4 .unit "lean_native_rt_ctor_set_uint64" [2, 3, 0] <|
  .letOp 5 u64 (.projScalar 0 .i64) [2] <| .rcDec 2 1 <| .ret 5]
def setter := decl "lean_native_rt_ctor_set_uint64" [object 0, { id := 1, ty := .scalar .i32 }, word 2] (.ret 0) .unit
#guard tells foldScalarInit (record 0) (record 8)
  ["record 2 applied"] ["record 2 refused setter-out-of-order"]
#guard tells foldScalarInit (record 0) (record 0 ++ [setter])
  ["record 2 applied"] ["record 2 refused setter-redefined"]

/-- A record with fields of the given types, all zero, and what follows it. -/
def zeroed (types : List ScalarTy) (k : Code) := [decl "f" [word 0] <|
  types.foldr (fun t => .letLit (10 + t.bits) (.scalar t) (.word t 0)) <|
  .alloc 2 0 [] (types.map fun t => (10 + t.bits, t)) k]
def set (offset : Nat) (fn : String) (args : List VarId) (k : Code) (at' : VarId := 3) : Code :=
  .letLit at' (.scalar .i32) (.word .i32 (BitVec.ofNat 64 offset)) (.call (at' + 1) .unit fn args k)
def set64 := "lean_native_rt_ctor_set_uint64"
def set32 := "lean_native_rt_ctor_set_uint32"
def after (types : List ScalarTy) (k : Code) := said foldScalarInit (zeroed types k)
-- without a setter there is nothing to refuse, whatever else is wrong; with one there is
#guard said foldScalarInit [decl "f" [word 0] (.letLit 1 u64 (.word .i64 0) (.alloc 1 0 [] [(0, .i64)] (.ret 1)))]
  == ["record 1 not-eligible no-setter-follows"]
#guard said foldScalarInit [decl "f" [word 0] <| .letLit 1 u64 (.word .i64 0) <| .alloc 1 0 [] [(0, .i64)] <|
    set 0 set64 [1, 3, 0] (.ret 0)] == ["record 1 refused target-rebound"]
#guard after [.i64] (set 0 set64 [9, 3, 0] (.ret 0)) == ["record 2 not-eligible no-setter-follows"]
#guard after [.i64] (set 0 set64 [9, 3, 0] (set 0 set64 [2, 5, 0] (.ret 0) 5))
  == ["record 2 refused setter-for-another-object"]
#guard after [.i64] (.letLit 7 u64 (.word .i64 1) (set 0 set64 [2, 3, 7] (.ret 0)))
  == ["record 2 refused writes-stop-early"]
-- a call that only looks like a setter
#guard after [.i64] (set 0 "h" [2, 3, 0] (.ret 0)) == ["record 2 not-eligible no-setter-follows"]
#guard after [.i64] (set 0 "h" [2, 3, 0] (set 0 set64 [2, 5, 0] (.ret 0) 5)) == ["record 2 refused writes-stop-early"]
#guard after [.i64] (set 0 set32 [2, 3, 0] (.ret 0)) == ["record 2 refused setter-of-another-type"]
#guard after [.i64] (set 0 set64 [2, 9, 0] (.ret 0)) == ["record 2 refused writes-stop-early"]
-- the second field starts at 4, which is no place for eight bytes
#guard after [.i32, .i64] (set 0 set32 [2, 3, 42] (set 4 set64 [2, 5, 0] (.rcDec 2 1 (.ret 0)) 5))
  == ["record 2 refused field-not-aligned"]

/-! ## scalar-join-args -/

def joined (first : ScalarTy) (consumer : Code) := [decl "f" [word 0, { id := 1, ty := .scalar first }] <|
  .jp 0 [object 2] consumer <|
  .cases 0 [.litAlt (.word .i64 0) (.alloc 3 0 [] [(0, .i64), (0, .i64)] (.jmp 0 [3])),
    .litAlt (.word .i64 1) (.alloc 4 0 [] [(0, .i64), (0, .i64)] (.jmp 0 [4]))] none]
def reads : Code := .letOp 5 u64 (.projScalar 0 .i64) [2] <| .rcDec 2 1 <| .ret 5
#guard tells scalarJoinArgs (joined .i64 reads) (joined .i64 (.ret 2))
  ["join 0 applied"] ["join 0 refused object-used-otherwise"]

-- a pair is built, but nothing jumps with it: no join could take its fields
#guard tells scalarJoinArgs (joined .i64 reads)
  [decl "f" [word 0] (.jp 0 [object 2] reads (.alloc 3 0 [] [(0, .i64), (0, .i64)] (.rcDec 3 1 (.ret 0))))]
  ["join 0 applied"] ["join 0 not-eligible scalar-pair-not-passed"]

/-- What is said of a join whose entry is `k`. -/
def entered (k : Code) (param := object 2) (body := reads) := said scalarJoinArgs [decl "f" [word 0] (.jp 0 [param] body k)]
def pair (d : VarId) (k : Code) : Code := .alloc d 0 [] [(0, .i64), (0, .i64)] k
-- the pass looks for the pair before it looks at the parameter
#guard entered (.jmp 0 [0]) (word 2) (.ret 2) == ["join 0 not-eligible no-scalar-pair-built"]
#guard entered (pair 3 (.jmp 0 [3])) (word 2) (.ret 2) == ["join 0 not-eligible parameter-not-owned-object"]
-- another object is passed on; the body, which would not do either, is not the reason
#guard entered (pair 3 (.alloc 4 0 [] [] (.jmp 0 [4]))) (body := .ret 2) == ["join 0 not-eligible scalar-pair-not-passed"]
-- the pass does not look behind a call, but there is a pair
#guard entered (.call 3 u64 "h" [0] (pair 4 (.jmp 0 [4]))) == ["join 0 refused entry-path-not-direct"]

/-! ## unbox-scalar-tuple -/

def tuple (k : Code) := [decl "f" [word 0] (.alloc 1 0 [] [(0, .i64)] k)]
#guard tells unboxScalarTuple (tuple (.letOp 2 u64 (.projScalar 0 .i64) [1] (.rcDec 1 1 (.ret 2))))
  (tuple (.ret 1))
  ["tuple 1 applied", "scalar-field 2 applied"] ["tuple 1 not-eligible returned"]
#guard tells unboxScalarTuple (tuple (.rcDec 1 1 (.ret 0)))
  (tuple (.call 2 u64 "h" [1] (.ret 2)))
  ["tuple 1 applied"] ["tuple 1 not-eligible passed-to-call"]

def unboxed (k : Code) := said unboxScalarTuple (tuple k)
-- a step stops the walk to the release only if there is a release and the object stays here
#guard unboxed (.call 2 u64 "h" [0] (.ret 1)) == ["tuple 1 not-eligible returned"]
#guard unboxed (.rcInc 2 1 (.call 3 u64 "h" [1, 2] (.ret 3))) == ["tuple 1 not-eligible passed-to-call"]
#guard unboxed (.cases 0 [.litAlt (.word .i64 0) (.ret 0)] (some (.alloc 2 0 [1] [] (.ret 2))))
  == ["tuple 1 not-eligible stored-in-object", "tuple 2 not-eligible returned"]
#guard unboxed (.call 2 u64 "h" [0] (.ret 2)) == ["tuple 1 not-eligible no-release"]
#guard unboxed (.call 2 u64 "h" [0] (.letLit 1 u64 (.word .i64 0) (.rcDec 1 1 (.ret 2)))) == ["tuple 1 not-eligible no-release"]
#guard unboxed (.call 2 u64 "h" [0] (.rcDec 1 1 (.ret 2))) == ["tuple 1 refused call-before-release"]
#guard unboxed (.cases 0 [.litAlt (.word .i64 0) (.rcDec 1 1 (.ret 0))] (some .unreachable))
  == ["tuple 1 refused branch-before-release"]

-- a name bound again has not been forgotten; the tuple that held it has
#guard unboxed (.cases 2 [.ctorAlt 0 [1] [] (.letOp 3 .obj (.projObj 0) [1] (.ret 3))] none)
  == ["tuple 1 not-eligible no-release", "obj-field 3 not-eligible origin-unknown"]
#guard unboxed (.cases 2 [.ctorAlt 0 [] [(0, .i64)] (.letOp 3 u64 (.projScalar 0 .i64) [1] (.ret 3))] none)
  == ["tuple 1 not-eligible no-release", "scalar-field 3 refused forgotten-at-rebinding"]
#guard unboxed (.letOp 2 (.scalar .i32) (.projScalar 0 .i32) [1] (.rcDec 1 1 (.ret 2)))
  == ["tuple 1 refused read-before-release", "scalar-field 2 refused type-differs"]
#guard unboxed (.letOp 2 u64 (.projScalar 8 .i64) [1] (.rcDec 1 1 (.ret 2)))
  == ["tuple 1 refused read-before-release", "scalar-field 2 refused no-such-field"]

def boxed (s : ScalarTy) (k : Code) := [decl "f" [{ id := 0, ty := .scalar s }] (.letOp 1 .obj (.box s) [0] k)]
def unbox (s : ScalarTy) : Code := .letOp 2 (.scalar s) (.unbox s) [1] (.ret 2)
#guard tells unboxScalarTuple (boxed .i16 (unbox .i16)) (boxed .i16 (unbox .i32))
  ["box 1 applied", "unbox 2 applied"] ["box 1 refused still-used", "unbox 2 refused type-differs"]
#guard tells unboxScalarTuple (boxed .i16 (unbox .i16)) (boxed .i64 (unbox .i64))
  ["box 1 applied", "unbox 2 applied"] ["box 1 refused too-wide", "unbox 2 refused too-wide"]
#guard tells unboxScalarTuple (boxed .i16 (unbox .i16)) (boxed .i16 (.call 3 u64 "h" [1] (unbox .i16)))
  ["box 1 applied", "unbox 2 applied"] ["box 1 not-eligible passed-to-call", "unbox 2 refused forgotten-at-call"]
#guard said unboxScalarTuple [decl "f" [object 1] (unbox .i64)] == ["unbox 2 not-eligible origin-unknown"]
#guard said unboxScalarTuple (boxed .i16 (.letOp 2 (.scalar .i32) (.unbox .i16) [1] (.ret 2)))
  == ["box 1 refused still-used", "unbox 2 not-eligible malformed"]

def holding (k : Code) := [decl "f" [object 0] (.alloc 1 0 [0] [] k)]
def field (idx : Nat) : Code := .letOp 2 .obj (.projObj idx) [1] (.rcInc 2 1 (.rcDec 1 1 (.ret 2)))
#guard tells unboxScalarTuple (holding (field 0)) (holding (field 1))
  ["tuple 1 refused retain-before-release", "obj-field 2 applied"]
  ["tuple 1 refused read-before-release", "obj-field 2 refused no-such-field"]
#guard tells unboxScalarTuple [decl "f" [object 0] (.rcDec 0 0 (.ret 0))] [decl "f" [object 0] (.rcDec 0 1 (.ret 0))]
  ["release 0 applied"] []

/-! ## perceus-reuse -/

def borrowed (k : Code) := [decl "f" [object 0] (.rcInc 0 1 k)]
#guard tells perceusReuse
  (borrowed (.letOp 1 u64 (.projScalar 0 .i64) [0] (.rcDec 0 1 (.ret 1))))
  (borrowed (.call 1 u64 "h" [0] (.rcDec 0 1 (.ret 1))))
  ["retain 0 applied", "release 0 not-eligible no-allocation-follows"]
  ["retain 0 refused call-before-release", "release 0 not-eligible no-allocation-follows"]

def kept (k : Code) := said perceusReuse (borrowed k)
-- a step stands before the release only if there is one
#guard kept (.call 1 u64 "h" [0] (.ret 1)) == ["retain 0 not-eligible no-release"]
#guard kept (.alloc 1 0 [0] [] (.ret 1)) == ["retain 0 not-eligible no-release"]
#guard kept (.letLit 0 u64 (.word .i64 0) (.rcDec 0 1 (.ret 0)))
  == ["retain 0 not-eligible no-release", "release 0 not-eligible no-allocation-follows"]
#guard kept (.rcDec 2 1 (.ret 0)) == ["retain 0 not-eligible no-release", "release 2 not-eligible no-allocation-follows"]
#guard kept (.rcDec 2 1 (.rcDec 0 1 (.ret 2))) == ["retain 0 refused other-release-first",
  "release 2 not-eligible no-allocation-follows", "release 0 not-eligible no-allocation-follows"]
#guard kept (.cases 0 [.litAlt (.imm 0) (.rcDec 0 1 (.ret 2))] (some (.ret 0)))
  == ["retain 0 refused branch-before-release", "release 0 not-eligible no-allocation-follows"]
-- the release has already become the `reuse` of the allocation behind it
#guard kept (.rcDec 0 1 (.alloc 1 0 [] [] (.ret 1))) == ["retain 0 refused taken-by-reuse", "release 0 applied"]

/-! ## word-peephole -/

def scaled (n : Nat) := [decl "f" [word 0] <|
  .letLit 1 u64 (.word .i64 (BitVec.ofNat 64 n)) (.letOp 2 u64 (.mul .i64) [0, 1] (.ret 2))]
#guard tells wordPeephole (scaled 8) (scaled 7)
  ["word 2 applied"] ["word 2 refused no-identity"]

def seven (k : Code) := [decl "f" [word 0, word 1] (.letLit 2 u64 (.word .i64 7) k)]
def choose (args : List Nat) := seven (.letOp 3 u64 (.select .i64) args (.ret 3))
-- the pass asks only whether both choices are the same and what the condition is
#guard tells wordPeephole (choose [2, 0, 1]) (choose [0, 2, 1]) ["word 3 applied"] ["word 3 not-eligible operands-unknown"]
-- a constant of another size plays no part
#guard tells wordPeephole (seven (.letOp 3 u64 (.not .i64) [2] (.ret 3)))
  (seven (.letOp 3 (.scalar .i32) (.not .i32) [2] (.ret 3))) ["word 3 applied"] ["word 3 not-eligible operands-unknown"]
-- every site once and in order, with its own reason
#guard said wordPeephole (seven <| .letOp 3 u64 (.add .i64) [0, 1] <| .letOp 4 u64 (.mul .i64) [0, 2] <|
    .letOp 5 u64 (.sub .i64) [1, 1] <| .letOp 6 u64 (.bxor .i64) [0, 0] <| .letOp 7 u64 (.add .i64) [2, 1] <| .ret 7)
  == ["word 3 not-eligible operands-unknown", "word 4 refused no-identity", "word 5 applied", "word 6 applied", "word 7 refused no-identity"]

-- on the left a constant counts only where the operands may be swapped
def constant (op : ScalarTy → PrimOp) (args : List VarId) := said wordPeephole (seven (.letOp 3 u64 (op .i64) args (.ret 3)))
#guard [PrimOp.sub, .udiv, .urem, .shl, .lshr].all fun op =>
  constant op [2, 0] == ["word 3 not-eligible operands-unknown"] && constant op [0, 2] == ["word 3 refused no-identity"]
#guard [PrimOp.add, .mul, .band, .bor, .bxor].all fun op =>
  constant op [2, 0] == ["word 3 refused no-identity"] && constant op [0, 2] == ["word 3 refused no-identity"]
#guard said wordPeephole [decl "f" [word 0] (.letLit 1 u64 (.word .i64 0) (.letOp 2 u64 (.shl .i64) [1, 0] (.ret 2)))]
  == ["word 2 not-eligible operands-unknown"]
#guard constant .add [2] == ["word 3 not-eligible no-rule"]

/-! ## nat-countdown-spec -/

def countdown (k : Code) := [{ decl "f" [object 0, word 1] (NatCountdownSpec.source k) with recursive := true }]
def step : Code := .call 7 u64 "f" [5, 6] (.ret 7)
#guard tells natCountdownSpec (countdown step) ((countdown step).map ({ · with recursive := false }))
  ["declaration 0 applied"] ["declaration 0 not-eligible not-recursive"]
#guard tells natCountdownSpec (countdown step) (countdown (.ret 6))
  ["declaration 0 applied"] ["declaration 0 refused step-not-scalar"]
#guard tells natCountdownSpec (countdown step)
  (countdown step ++ [decl "lean_native_rt_nat_sub" [object 0, object 1] (.ret 0) .obj])
  ["declaration 0 applied"] ["declaration 0 refused runtime-function-redefined"]

-- the patterns of the pass in their order: parameters and result, recursion, the test, the step
def counts (params : List Param) (body : Code) (recursive := true) :=
  said natCountdownSpec [{ decl "f" params body with recursive }]
#guard counts [word 0] (.ret 0) == ["declaration 0 not-eligible signature"]
#guard counts [word 0] (.ret 0) false == ["declaration 0 not-eligible signature"]
#guard counts [object 0, word 1] (.ret 1) == ["declaration 0 not-eligible no-nat-test"]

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
    let sink (name : String) : IO (Option OptFacts.Sink) := OptFacts.Sink.ofArgs [OptFacts.flag, path name]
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
    -- a file of records is replaced; anything else is refused, before anything starts and again before the file is written
    let kept (name : String) : IO Bool := return (← IO.FS.readFile (dir / name)) == "def x := 0"
    let link (target name : String) := IO.Process.output { cmd := "ln", args := #["-s", path target, path name] }
    OptFacts.publish (← sink "facts.json")
    IO.FS.createDir (dir / "sub")
    IO.FS.writeFile (dir / "input") "def x := 0"
    IO.FS.writeFile (dir / "empty") ""
    IO.FS.writeFile (dir / "short") (OptFacts.head.dropEnd 1).toString
    let _ ← link "input" "link"
    let _ ← link "new" "early"
    for name in ["input", "link", "sub/../input", "empty", "short", "sub"] do
      if let .ok _ ← ((sink name).toBaseIO : IO _) then throwError "{name} was accepted"
    let late ← sink "new"
    IO.FS.writeFile (dir / "early") "def x := 0"
    if let .ok _ ← ((OptFacts.publish late).toBaseIO : IO _) then throwError "another output was replaced"
    unless (← kept "new") && (← kept "input") do throwError "a file changed"
    for command in ["emit-llvm", "build-exe"] do
      let (said, code) ← IO.FS.withIsolatedStreams (runMain [command, path "input", "-o", path "o", OptFacts.flag, path "input"])
      unless code == 1 && (said.splitOn "holds no decision records").length == 2 do throwError "{command}: {code} {said}"
      if !(← kept "input") || (← (dir / "o").pathExists) then throwError "{command} wrote something"
  finally IO.FS.removeDirAll dir

end LeanNative.Tests.Decision
