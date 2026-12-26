import LeanNative.Tests.DecisionTests
import LeanNative.Transform.Eligible.Pipeline

/-!
# Eligibility tests

For each default pass a program that its test accepts and the pass rewrites, one that it skips, and a planted test
that is too narrow and must be caught losing the rewrite. Then how often the scalar rounds must run.
-/

namespace LeanNative.Tests.Eligible
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform LeanNative.Transform.Eligible
open LeanNative.Tests.Decision (u64 word object decl module callee caller copied tuple borrowed scaled countdown step)

/-- The declarations that `test` skips although the pass changes them. -/
def lost (pass : LNIRPass) (test : Module → Decl → Bool) (decls : List Decl) : List String :=
  let m := module decls
  (decls.zip (pass.runModule m).decls).filterMap fun (d, d') =>
    if !test m d && !d.exactEq d' then some d.name else none

/-- `narrow` loses the rewrite of `f` in `good`, the real test does not, and `f` is skipped in `idle`. -/
def guards (g : GatedPass) (good idle : List Decl) (narrow : Module → Decl → Bool := fun _ _ => false) : Bool :=
  lost g.pass narrow good == ["f"] && (lost g.pass g.eligible good).isEmpty &&
  idle.all fun d => d.name != "f" || !g.eligible (module idle) d

/-- A planted fault: only the first instruction counts. -/
def atHead (p : Code → Bool) (_ : Module) (d : Decl) : Bool := p d.body

def idle := [decl "f" [word 0] (.ret 0)]
def isCall : Code → Bool | .call .. => true | _ => false
def isCopy : Code → Bool | .letOp _ _ .copy _ _ => true | _ => false

#guard guards Eligible.inlineCases [callee, caller [0]] [caller [0]]
#guard guards Eligible.inlineCases [callee, caller [0]] [{ callee with recursive := true }, caller [0]]
#guard guards Eligible.inlineCases
  [callee, decl "f" [word 0] (.letLit 2 u64 (.word .i64 1) (.call 1 u64 "g" [0] (.ret 1)))] idle (atHead isCall)
#guard guards Eligible.copyForward (copied (.ret 1)) idle
#guard guards Eligible.copyForward
  [decl "f" [word 0] (.letLit 2 u64 (.word .i64 1) (.letOp 1 u64 .copy [0] (.ret 1)))] idle (atHead isCopy)
#guard guards Eligible.foldScalarInit (Decision.record 0) idle
#guard guards Eligible.scalarJoinArgs (Decision.joined .i64 Decision.reads) idle
#guard guards Eligible.unboxScalarTuple (tuple (.rcDec 1 1 (.ret 0))) (tuple (.ret 1))
-- The pass also deletes a release of no references. A test that takes it for a real one loses that.
#guard guards Eligible.unboxScalarTuple [decl "f" [object 0, word 1] (.rcDec 0 0 (.ret 1))] idle fun _ d =>
  match d.body with
  | .rcDec x 0 k => Eligible.UnboxScalarTuple.eligible { d with body := .rcDec x 1 k }
  | _ => Eligible.UnboxScalarTuple.eligible d
#guard guards Eligible.perceusReuse
  (borrowed (.letOp 1 u64 (.projScalar 0 .i64) [0] (.rcDec 0 1 (.ret 1)))) idle
#guard guards Eligible.wordPeephole (scaled 8) idle
#guard guards Eligible.natCountdownSpec (countdown step) ((countdown step).map ({ · with recursive := false }))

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
