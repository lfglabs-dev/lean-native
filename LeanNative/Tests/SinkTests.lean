import LeanNative.Proofs.Passes.UnpackWitness

/-!
# Objects that only some paths need

Functions without a worker: an object that is taken apart again, or that only some paths need, is built only where it
leaves. Every program here is made by hand or by a generator; none is a benchmark. `paths` counts the cells on each path of
a function, so a case shows both where the object went and that it is still there where it is needed.
-/
namespace LeanNative.Tests.Sink
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform LeanNative.Transform.UnpackLoops LeanNative.Analysis.UnpackPlan

def i64 : LNIRType := .scalar .i64

/-- The code `c` as the only function `f`, with a word and an object as parameters. -/
def one (c : Code) (borrow := false) : LNIR0.Module :=
  { moduleName := "sink", externSigs := [("look", [.obj], .obj)], decls := [{ name := "f", params := [{ id := 0, ty := i64 }, { id := 1, ty := .obj, borrow }], retTy := .obj, body := c }] }

mutual
def cellsAlts (J : List (JoinPointId × List Nat)) : List (Alt Code) → List Nat
  | [] => []
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => cellsOn J b ++ cellsAlts J r
def cellsOpt (J : List (JoinPointId × List Nat)) : Option Code → List Nat
  | none => []
  | some d => cellsOn J d
/-- The number of cells that each path of `c` builds, from left to right. -/
def cellsOn (J : List (JoinPointId × List Nat)) : Code → List Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => cellsOn J k
  | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k => (cellsOn J k).map (· + 1)
  | .cases _ as d => cellsAlts J as ++ cellsOpt J d
  | .jp i _ b k => cellsOn ((i, cellsOn J b) :: J) k
  | .guard _ a b => cellsOn J a ++ cellsOn J b
  | .jmp i _ => (J.lookup i).getD []
  | .ret _ | .unreachable => [0]
end

/-- The cells on the paths of `f` in `m`. -/
def paths (m : LNIR0.Module) (f : String := "f") : List Nat := ((m.findDecl? f).map (cellsOn [] ·.body)).getD []

/-- Before and after the stage, and whether the module passes the check of its objects. -/
def moved (c : Code) (borrow := false) : List Nat × List Nat × Bool :=
  let m := one c borrow
  (paths m, paths (unpackLoops m), LeanNative.Analysis.ObjTypes.typed m)

def look (d x : VarId) (k : Code) : Code := .call d .obj "look" [x] k

/-! ## Without joins -/

/-- A pair of the object 1 with itself, which one branch hands out and the other takes apart. -/
def pair (hit miss : Code) : Code :=
  .rcInc 1 1 <| .alloc 2 0 [1, 1] [] <| .cases 0 [.litAlt (.word .i64 0) hit] (some miss)

/-- The first field; the pair dies. -/
def first : Code := .letOp 3 .obj (.projObj 0) [2] <| .rcInc 3 1 <| .rcDec 2 1 (.ret 3)

/-- A second reference that is given back at once, so that the count is not the one at the allocation. -/
def twice (k : Code) : Code := .rcInc 2 1 <| .rcDec 2 1 k

-- Returned, or handed to a function outside, in one branch: built there and nowhere else.
#guard moved (pair (.ret 2) first) == ([1, 1], [1, 0], true)
#guard moved (pair (look 4 2 (.ret 4)) first) == ([1, 1], [1, 0], true)
#guard moved (pair (look 4 2 (.ret 4)) (twice first)) == ([1, 1], [1, 0], true)
-- Needed on every path: not moved, though the new code would be right.
#guard moved (pair (.ret 2) (look 4 2 (.ret 4))) == ([1, 1], [1, 1], true)
#guard unpackLoops (one (pair (.ret 2) (look 4 2 (.ret 4)))) == one (pair (.ret 2) (look 4 2 (.ret 4)))
-- It escapes before the branch.
#guard moved (.rcInc 1 1 <| .alloc 2 0 [1, 1] [] <| look 5 2 <| .cases 0 [.litAlt (.word .i64 0) (.ret 5)] (some (.ret 1))) == ([1, 1], [1, 1], true)
-- Somebody else gets a reference to it: an object with two references is never built, so nothing changes.
#guard moved (pair (.rcInc 2 1 <| look 4 2 <| .rcDec 4 1 (.ret 2)) first) == ([1, 1], [1, 1], true)
-- It is used after the call that it went to, with the reference that the call left.
#guard moved (pair (.rcInc 2 1 <| look 4 2 <| .rcDec 4 1 first) first) == ([1, 1], [1, 1], true)
end LeanNative.Tests.Sink
