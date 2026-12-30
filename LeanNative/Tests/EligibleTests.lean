import LeanNative.Tests.DecisionTests
import LeanNative.Transform.Eligible.Pipeline

/-!
# Eligibility tests

For each default pass a program that its test accepts and the pass rewrites, one that it skips, and a planted test
that is too narrow and must be caught losing the rewrite. Then how often the scalar rounds must run.
-/

namespace LeanNative.Tests.Eligible
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform LeanNative.Transform.Eligible
open LeanNative.Tests.Decision (u64 word object decl module callee caller copied zeroed written joined reads tuple boxed borrowed known newBox
  countdown recur looped next again nat mistyped divided)

/-- The declarations that `test` skips although the pass changes them. -/
def lost (pass : LNIRPass) (test : Module → Decl → Bool) (decls : List Decl) : List String :=
  let m := module decls
  (decls.zip (pass.runModule m).decls).filterMap fun (d, d') =>
    if !test m d && !d.exactEq d' then some d.name else none

/-- `narrow` loses the rewrite of `f` in `good`, the real test does not, and `f` is skipped in `idle`. The default
refuses everything; each pass also has a planted test of its own. -/
def guards (g : GatedPass) (good idle : List Decl) (narrow : Module → Decl → Bool := fun _ _ => false) : Bool :=
  lost g.pass narrow good == ["f"] && (lost g.pass g.eligible good).isEmpty &&
  idle.all fun d => d.name != "f" || !g.eligible (module idle) d

/-- A planted fault: only the first instruction counts. -/
def atHead (p : Code → Bool) (_ : Module) (d : Decl) : Bool := p d.body

/-- `x * 8`, a shift. -/
def scaled := [decl "f" [word 0] (.letLit 1 u64 (.word .i64 8) (.letOp 2 u64 (.mul .i64) [0, 1] (.ret 2)))]
def idle := [decl "f" [word 0] (.ret 0)]
def isCall : Code → Bool | .call .. => true | _ => false
def isAlloc : Code → Bool | .alloc .. => true | _ => false
def isJoin : Code → Bool | .jp .. => true | _ => false
def isCopy : Code → Bool | .letOp _ _ .copy _ _ => true | _ => false

#guard guards Eligible.inlineCases [callee, caller [0]] [caller [0]]
#guard guards Eligible.inlineCases [callee, caller [0]] [{ callee with recursive := true }, caller [0]]
#guard guards Eligible.inlineCases
  [callee, decl "f" [word 0] (.letLit 2 u64 (.word .i64 1) (.call 1 u64 "g" [0] (.ret 1)))] idle (atHead isCall)
-- `InlineGuard` refuses the result (two declarations with one name): the stage changes nothing, inlining alone would
#guard let m := module [callee, callee, caller [0]]
  (Eligible.inlineCases.run m).decls == m.decls && !((InlineCases.runModule m).decls == m.decls)
#guard guards Eligible.copyForward (copied (.ret 1)) idle
#guard guards Eligible.copyForward
  [decl "f" [word 0] (.letLit 2 u64 (.word .i64 1) (.letOp 1 u64 .copy [0] (.ret 1)))] idle (atHead isCopy)
#guard guards Eligible.foldScalarInit (zeroed [.i64] written) idle (atHead isAlloc)
#guard guards Eligible.scalarJoinArgs ((joined reads).map fun d => { d with body := .letLit 9 u64 (.word .i64 1) d.body }) idle (atHead isJoin)
#guard guards Eligible.unboxScalarTuple (tuple (.rcDec 1 1 (.ret 0))) (tuple (.ret 1))
-- The pass also deletes a release of no references. A test that takes it for a real one loses that.
#guard guards Eligible.unboxScalarTuple [decl "f" [object 0, word 1] (.rcDec 0 0 (.ret 1))] idle fun _ d =>
  match d.body with
  | .rcDec x 0 k => Eligible.UnboxScalarTuple.eligible { d with body := .rcDec x 1 k }
  | _ => Eligible.UnboxScalarTuple.eligible d
#guard guards Eligible.unboxScalarArray Decision.unboxArrayGood idle (atHead isCall)
#guard guards Eligible.unboxScalarArray Decision.unboxArrayGood
  (Decision.unboxArrayGood ++ [decl "lean_native_rt_array_size" [object 0] (.letLit 1 u64 (.word .i64 0) (.ret 1))])
#guard guards Eligible.bitpackArray Decision.bitpackGood idle (atHead isCall)
#guard guards Eligible.bitpackArray Decision.bitpackGood
  (Decision.bitpackGood ++ [decl "lean_native_rt_mk_array" [object 0, object 1] (.ret 0) .obj])
#guard guards Eligible.perceusReuse
  (borrowed (.letOp 1 u64 (.projScalar 0 .i64) [0] (.rcDec 0 1 (.ret 1)))) idle
#guard guards Eligible.kWayLoopReassoc [decl "f" [] (LeanNative.Dataflow.squareBody 0 8 0)] idle
#guard guards Eligible.simdLoopSpecialize [decl "f" [] (LeanNative.Dataflow.swarZeroRefBody 8 0)] idle
#guard guards Eligible.selectConvert Decision.selectGuardGood idle
-- a list of operations without the multiplication
#guard guards Eligible.wordPeephole scaled idle fun _ d =>
  hit (fun | .letOp _ _ (.mul _) _ _ => false | c => Eligible.WordPeephole.shape c) d.body
-- the second parameter is a word, not an object
#guard guards Eligible.natCountdownSpec (countdown recur) ((countdown recur).map ({ · with recursive := false })) fun _ d =>
  Eligible.NatCountdownSpec.eligible d && d.params.all (·.ty == .obj)
-- `sink-box-drop` runs in the same stage: the drop moves to the allocation, without a pair of counts to cancel
#guard guards Eligible.perceusReuse [decl "f" [object 5] (known <| .rcDec 5 1 <| .letOp 7 u64 (.add .i64) [6, 6] <|
  .alloc 1 0 [] [(7, .i64)] (.ret 1))] idle fun _ d => hit (fun | .rcInc .. => true | _ => false) d.body
def loop := looped (next (nat "add") (again [5, 1, 5]))
#guard guards Eligible.rangeSpec loop (loop ++ [mistyped])
#guard guards Eligible.rangeSpec loop (looped (next (nat "add") (again [0, 1, 2]))) (atHead isCall)
#guard guards Eligible.signedDivBranch (divided 7 (.sdiv .i32) [0, 1]) (divided 7 (.udiv .i32) [0, 1])
#guard guards Eligible.signedDivBranch (divided 7 (.srem .i32) [2, 1]) idle fun _ d =>
  hit (fun | .letOp _ _ (.sdiv _) _ _ => true | _ => false) d.body

#guard (optimizeSkipping Decision.everything).decls.map (·.body) ==
  (optimizeModuleCore Decision.everything).decls.map (·.body)

/-! ## Rounds of copy-forward and unbox-scalar-tuple -/

def round (d : Decl) : Decl := UnboxScalarTuple.runDecl (CopyForward.runDecl d)

/-- The rounds that still change `d`, at most `bound`. -/
def rounds : Nat → Decl → Nat
  | 0, _ => 0
  | bound + 1, d => if (round d).exactEq d then 0 else rounds bound (round d) + 1

/-- `n` objects around a word, one in the other, and the way back to the word. Each round opens one of them. -/
def nested (n : Nat) : Decl :=
  let read := (List.range (n - 1)).foldr (fun i k => .letOp (n + 2 + i) .obj (.projObj 0) [n + 1 + i] k)
    (.letOp (3 * n) u64 (.projScalar 0 .i64) [2 * n] (.rcDec (n + 1) 1 (.ret (3 * n))))
  decl "f" [word 0] <| .alloc 2 0 [] [(0, .i64)] <|
    (List.range (n - 1)).foldr (fun i k => .alloc (i + 3) 0 [i + 2] [] k) read

/-- An allocation is left. -/
def allocates (d : Decl) : Bool := hit (fun | .alloc .. => true | _ => false) d.body

def optimized (n : Nat) : Decl := (optimizeModuleCore (module [nested n])).decls.head!

-- Two objects need the second round, as in the pipeline. Three need a third: one allocation stays without it.
#guard rounds 9 (nested 1) == 2 && allocates (round (nested 2)) && !allocates (optimized 2)
#guard allocates (optimized 3) && !allocates (round (optimized 3))
#guard rounds 9 (nested 5) == 6

end LeanNative.Tests.Eligible
