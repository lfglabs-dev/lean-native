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

/-- What the other stages leave without this stage and with it, and whether the module passes the check of its objects. -/
def moved (c : Code) (borrow := false) : List Nat × List Nat × Bool :=
  let m := one c borrow
  (paths (optimizeModuleCore m), paths (optimizeAll m), LeanNative.Analysis.ObjTypes.typed m)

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
-- Dropped in one branch.
#guard moved (pair (.ret 2) (.rcDec 2 1 (.ret 1))) == ([1, 1], [1, 0], true)
-- Needed on every path: not moved, though the new code would be right.
#guard moved (pair (.ret 2) (look 4 2 (.ret 4))) == ([1, 1], [1, 1], true)
#guard unpackLoops (one (pair (.ret 2) (look 4 2 (.ret 4)))) == one (pair (.ret 2) (look 4 2 (.ret 4)))
-- It escapes before the branch.
#guard moved (.rcInc 1 1 <| .alloc 2 0 [1, 1] [] <| look 5 2 <| .cases 0 [.litAlt (.word .i64 0) (.ret 5)] (some (.ret 1))) == ([1, 1], [1, 1], true)
-- Somebody else gets a reference to it: an object with two references is never built, so nothing changes.
#guard moved (pair (.rcInc 2 1 <| look 4 2 <| .rcDec 4 1 (.ret 2)) first) == ([1, 1], [1, 1], true)
-- It is used after the call that it went to, with the reference that the call left.
#guard moved (pair (.rcInc 2 1 <| look 4 2 <| .rcDec 4 1 first) first) == ([1, 1], [1, 1], true)

/-! ## Joins -/

/-- `join j(x) { body }` after which one branch jumps with `a` and the other with `b`. -/
def meet (body a b : Code) : Code := .jp 7 [{ id := 9, ty := .obj }] body (.cases 0 [.litAlt (.word .i64 0) a] (some b))

/-- Jump with a fresh object of this tag that has the object 1 as its only field. -/
def fresh (tag : Nat) : Code := .rcInc 1 1 <| .alloc 2 tag [1] [] (.jmp 7 [2])

/-- Takes `x` apart, hands its field to a function outside, and returns what that gives. -/
def apart (x : VarId) : Code := .letOp 10 .obj (.projObj 0) [x] <| .rcInc 10 1 <| .rcDec x 1 <| look 11 10 <| .ret 11

/-- The same, in a way that the tag decides. -/
def byTag : Code := .cases 9 [.ctorAlt 0 [] [] (apart 9)] (some (.rcDec 9 1 (.ret 1)))

-- The later stages take a fresh object apart behind a join without a decision, with this stage and without it.
#guard moved (meet (apart 9) (fresh 0) (look 4 1 (.jmp 7 [4]))) == ([0, 0], [0, 0], true)
-- A fresh object on one edge only. The other edge brings any object, and gets the code as it was.
#guard moved (meet byTag (fresh 0) (look 4 1 (.jmp 7 [4]))) == ([1, 1, 0, 0], [0, 0, 0], true)
-- Two edges with different constructors: each gets the branch for its tag.
#guard moved (meet byTag (fresh 0) (fresh 1)) == ([1, 1, 1, 1], [0, 0], true)
-- The join uses the object itself, on every path.
#guard moved (meet (.ret 9) (fresh 0) (look 4 1 (.jmp 7 [4]))) == ([1, 0], [1, 0], true)
#guard moved (meet (look 4 9 (apart 4)) (fresh 0) (fresh 1)) == ([1, 1], [1, 1], true)
-- The join uses the object itself on one path, and the object goes there.
#guard moved (meet (.cases 0 [.litAlt (.word .i64 5) (.ret 9)] (some (apart 9))) (fresh 0) (fresh 0)) == ([1, 1, 1, 1], [1, 0, 1, 0], true)
-- A join that only passes the object on to the next one.
#guard moved (.jp 8 [{ id := 12, ty := .obj }] (apart 12) (meet (.jmp 8 [9]) (fresh 0) (fresh 1))) == ([0, 0], [0, 0], true)

/-- One fresh object that is a field of two others; each branch takes one of those apart. -/
def sharedField (left right : Code) : Code :=
  .rcInc 1 1 <| .alloc 2 0 [1] [] <| .rcInc 2 1 <| .alloc 3 0 [2] [] <| .alloc 4 1 [2] [] <|
    .cases 0 [.litAlt (.word .i64 0) left] (some right)

-- The field is built, since both of its owners may need it; the owners are not.
#guard moved (sharedField (.rcDec 3 1 <| .rcDec 4 1 <| .ret 1) (.rcDec 4 1 <| .rcDec 3 1 <| .ret 1)) == ([3, 3], [1, 1], true)
-- Each path builds the owners that it needs.
#guard moved (sharedField (.rcDec 3 1 <| .ret 4) (.rcDec 4 1 <| .rcDec 3 1 <| .ret 1)) == ([3, 3], [2, 1], true)
#guard moved (sharedField (look 5 3 <| .rcDec 5 1 <| .ret 4) (.rcDec 4 1 <| .rcDec 3 1 <| .ret 1)) == ([3, 3], [3, 1], true)

/-- A loop that puts a new object in front of what it has and goes on with that. -/
def keeps : Code :=
  .cases 0 [.litAlt (.word .i64 0) (.ret 1)] <| some <| .letLit 2 i64 (.word .i64 1) <| .letOp 3 i64 (.sub .i64) [0, 2] <|
    .alloc 4 1 [1] [] <| .call 5 .obj "f" [3, 4] (.ret 5)
#guard moved keeps == ([0, 1], [0, 1], true)
#guard unpackLoops (one keeps) == one keeps

/-! ## Growth and time

`steps n` makes `n` decisions one after the other. Each gives a fresh object to a join from both edges, the join goes by its tag
and takes it apart, and both ways meet again. With `hold` they meet with a fresh object, so that every join is worth a copy;
copies of all joins would be `2 ^ n` pieces of code. -/

/-- The decisions `n, n-1, …, 1` about the object `x`. -/
def steps (hold : Bool) : Nat → VarId → Code
  | 0, x => .ret x
  | n + 1, x =>
    let v := 20 * (n + 1)
    let field (d : VarId) (k : Code) : Code := .letOp d .obj (.projObj 0) [v] <| .rcInc d 1 <| .rcDec v 1 k
    let meet (x : VarId) : Code := if hold then .alloc (v + 10) 0 [x] [] (.jmp (2 * n + 1) [v + 10]) else .jmp (2 * n + 1) [x]
    .jp (2 * n + 1) [{ id := v + 6, ty := .obj }] (if hold then .letOp (v + 9) .obj (.projObj 0) [v + 6] <| .rcInc (v + 9) 1 <| .rcDec (v + 6) 1 <| steps hold n (v + 9) else steps hold n (v + 6)) <|
    .jp (2 * n + 2) [{ id := v, ty := .obj }]
      (.cases v [.ctorAlt 0 [] [] (field (v + 1) (meet (v + 1)))]
        (some (field (v + 7) (look (v + 8) (v + 7) (meet (v + 8)))))) <|
      .letLit (v + 2) i64 (.word .i64 (BitVec.ofNat 64 n)) <| .letOp (v + 3) (.scalar .i1) (.eq .i64) [0, v + 2] <|
      .cases (v + 3) [.litAlt (.word .i1 0) (.alloc (v + 4) 0 [x] [] (.jmp (2 * n + 2) [v + 4]))]
        (some (.alloc (v + 5) 1 [x] [] (.jmp (2 * n + 2) [v + 5])))

/-- Instructions before and after. -/
def grown (c : Code) : Nat × Nat :=
  let m := one c
  let sz (m : LNIR0.Module) := ((m.findDecl? "f").map (size ·.body)).getD 0
  (sz m, sz (unpackLoops m))

-- Every second join stays, so the code does not grow. With sixty decisions this line also shows that the search makes no copy
-- that it then throws away: it ended only after the last of `3 ^ n` copies before.
#guard grown (steps false 60 1) == (1261, 719)
-- Every join is worth a copy, which doubles the code with each decision. Where it would be more than `growth` times as large,
-- no copy is made.
#guard grown (steps true 3 1) == (79, 99)
#guard grown (steps true 6 1) == (157, 883)
#guard grown (steps true 7 1) == (183, 1779)
#guard grown (steps true 8 1) == (209, 209)
#guard grown (steps true 60 1) == (1561, 1561)

/-! ## Operations on `Nat`s

A call of the runtime needs every object. After a test for small operands the operation needs no call, and the object waits. Each
case is listed with its paths: small operands and a small result, then a result that is not small, where that is possible, then
operands that are not small. On those the object is built before the call. -/

/-- The pair, an operation of the runtime on the object 1 with itself, and then a decision. -/
def waits (ty : LNIRType) (fn : String) (hit miss : Code) : Code :=
  .rcInc 1 1 <| .alloc 2 0 [1, 1] [] <| .call 6 ty fn [1, 1] <| .cases 0 [.litAlt (.word .i64 0) hit] (some miss)

/-- The paths of the new code before the later stages run. -/
def early (c : Code) : List Nat := paths (unpackLoops (one c))

-- The first two are the fast path: built where it is returned, not built where it is taken apart.
#guard ["add", "mul"].all fun o => early (waits .obj s!"lean_native_rt_nat_{o}" (.ret 2) first) == [1, 0, 1, 1, 1, 1]
#guard ["sub", "div", "mod"].all fun o => early (waits .obj s!"lean_native_rt_nat_{o}" (.ret 2) first) == [1, 0, 1, 1]
#guard ["dec_lt", "dec_le", "dec_eq"].all fun o => early (waits (.scalar .i8) s!"lean_native_rt_nat_{o}" (.ret 2) first) == [1, 0, 1, 1]
-- Any other function of the runtime gets no test.
#guard early (waits .obj "lean_native_rt_nat_gcd" (.ret 2) first) == [1, 1]
-- Needed on every path: no test either.
#guard early (waits .obj "lean_native_rt_nat_add" (.ret 2) (.ret 2)) == [1, 1]

/-- `n` additions while the pair waits. -/
def adds : Nat → Code → Code
  | 0, k => k
  | n + 1, k => .call (20 + n) .obj "lean_native_rt_nat_add" [1, 1] (adds n k)

-- On the path that calls the runtime no later operation gets a test, so `n` operations make `n + 1` copies of the code after
-- them, and not `2 ^ n`. Where that would be more than `growth` times the code, the function gets its new code without tests.
#guard (List.range 7).map (fun n => grown (pair (adds n (.ret 2)) first)) == [(9, 14), (10, 41), (11, 69), (12, 98), (13, 128), (14, 19), (15, 20)]
-- In front of the decision the object can only wait with the tests, and here they are too much code.
#guard (List.range 4).map (fun n => grown (waits .obj "lean_native_rt_nat_add" (adds n first) (.ret 2))) == [(10, 47), (11, 78), (12, 110), (13, 13)]

/-! ## An object that the program frees by name

`lean_native_rt_del_object` frees a cell and leaves its fields alone. Lean calls it where an object is not shared and its
fields have moved on. -/

/-- Frees the pair in this way, if nobody shares it. -/
def freed (k : Code) : Code :=
  .letOp 3 (.scalar .i8) .isShared [2] <| .cases 3 [.litAlt (.word .i8 0) (.call 4 .unit deleter [2] k)] (some (.rcDec 2 1 k))

-- Nothing is built, and nothing is freed.
#guard early (.alloc 2 0 [1, 1] [] <| freed (.ret 1)) == [0]
#guard ((unpackLoops (one (.alloc 2 0 [1, 1] [] <| freed (.ret 1)))).findDecl? "f").map (·.body.callees) == some []
-- An object from outside is freed as before.
#guard unpackLoops (one (.call 2 .obj "look" [1] <| freed (.ret 2))) == one (.call 2 .obj "look" [1] <| freed (.ret 2))

end LeanNative.Tests.Sink
