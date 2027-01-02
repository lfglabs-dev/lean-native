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

/-! ### Operations before a join and in its body

A path can go through the code before a join that stays and then through its body. The body comes first and takes what it
needs of the tests of the function; the code before the join has the rest. So no path has more than `Plan.guards` of them. -/

mutual
def testsAlts (J : List (JoinPointId × Nat)) : List (Alt Code) → Nat
  | [] => 0
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => max (testsOn J b) (testsAlts J r)
def testsOpt (J : List (JoinPointId × Nat)) : Option Code → Nat
  | none => 0
  | some d => testsOn J d
/-- The greatest number of calls that ask for a small operand, on a path of `c`. Each test makes two. -/
def testsOn (J : List (JoinPointId × Nat)) : Code → Nat
  | .call _ _ f _ k => testsOn J k + if f == "lean_native_rt_is_scalar" then 1 else 0
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k => testsOn J k
  | .cases _ as d => max (testsAlts J as) (testsOpt J d)
  | .jp i _ b k => testsOn ((i, testsOn J b) :: J) k
  | .guard _ a b => max (testsOn J a) (testsOn J b)
  | .jmp i _ => (J.lookup i).getD 0
  | .ret _ | .unreachable => 0
end

/-- `n` additions of words, so that the limit for the growth is not what stops the tests. -/
def pad : Nat → Code → Code
  | 0, k => k
  | n + 1, k => .letOp (1000 + n) i64 (.add .i64) [0, 0] (pad n k)

/-- `n` additions in front of a join without parameters and `m` in its body, while the pair waits. -/
def around (n m : Nat) : Code :=
  pad 400 <| .rcInc 1 1 <| .alloc 2 0 [1, 1] [] <|
    .jp 7 [] (adds m (.cases 0 [.litAlt (.word .i64 0) (.ret 2)] (some first))) (.letOp 8 i64 (.add .i64) [0, 0] <| adds' n (.jmp 7 []))
where adds' : Nat → Code → Code
  | 0, k => k
  | n + 1, k => .call (200 + n) .obj "lean_native_rt_nat_add" [1, 1] (adds' n k)

/-- The most tests on a path of the new code. -/
def most (c : Code) : Nat := (((unpackLoops (one c)).findDecl? "f").map (testsOn [] ·.body)).getD 0 / 2

-- With the code for the limit as it was, the last two of the first line had 14 and 24 tests. Now they would have to build the
-- pair before the join, which gains nothing, and stay as they are.
#guard [1, 3, 6, 7, 12].map (fun n => most (around n n)) == [2, 6, 12, 0, 0]
#guard [(12, 0), (0, 12), (12, 3), (3, 12), (9, 3), (3, 9)].map (fun (n, m) => most (around n m)) == [12, 12, 0, 0, 12, 12]

/-! ### Growth of loops with a worker

The limit holds for each function and for each worker. The loop takes a pair apart and hands on a new one; in between are `n`
joins, each worth a copy, so a worker with all copies has about `2 ^ n` pieces of code. -/

/-- `n` joins one after the other, each entered with a fresh object of one of two kinds, and then the next round. -/
def joined : Nat → VarId → Code
  | 0, x => .rcInc x 1 <| .alloc 6 0 [x, x] [] <| .call 7 .obj "f" [3, 6] (.ret 7)
  | n + 1, x =>
    let v := 20 * (n + 1)
    .jp n [{ id := v, ty := .obj }] (.letOp (v + 1) .obj (.projObj 0) [v] <| .rcInc (v + 1) 1 <| .rcDec v 1 <| joined n (v + 1)) <|
      .letLit (v + 2) i64 (.word .i64 (BitVec.ofNat 64 n)) <| .letOp (v + 3) (.scalar .i1) (.eq .i64) [0, v + 2] <|
      .cases (v + 3) [.litAlt (.word .i1 0) (.alloc (v + 4) 0 [x] [] (.jmp n [v + 4]))]
        (some (.alloc (v + 5) 1 [x] [] (.jmp n [v + 5])))

def pairLoop (n : Nat) : Code :=
  .cases 0 [.litAlt (.word .i64 0) (.ret 1)] <| some <|
    .letLit 2 i64 (.word .i64 1) <| .letOp 3 i64 (.sub .i64) [0, 2] <|
    .letOp 4 .obj (.projObj 0) [1] <| .rcInc 4 1 <| .letOp 5 .obj (.projObj 1) [1] <| .rcInc 5 1 <| .rcDec 1 1 <| .rcDec 4 1 <|
    joined n 5

/-- The instructions of each function before, and of each function and worker after. -/
def grownAll (m : LNIR0.Module) : List Nat × List Nat :=
  let sz (m : LNIR0.Module) := m.decls.map (size ·.body)
  (sz m, sz (unpackLoops m))

def looped (c : Code) : LNIR0.Module :=
  let m := one c
  { m with decls := m.decls.map ({ · with recursive := true }) }

-- A limit for the functions alone let the worker of the loop over seven joins grow from 99 to 1416 instructions.
#guard [1, 3, 6].map (fun n => grownAll (looped (pairLoop n))) == [([27], [25, 30]), ([51], [91, 96]), ([87], [707, 712])]
#guard [7, 8, 12].map (fun n => grownAll (looped (pairLoop n))) == [([99], [99]), ([111], [111]), ([159], [159])]

/-! ### Time of the search

The size of the code that calls make is a sum over all paths of calls. Every function has one number for it, so a module of
326 instructions does not need `64 ^ 5` steps. The guards below end at once; each of them took more than a minute, or did not
end, when every call was followed again. -/

/-- `n` functions; `f i` calls the functions of `to i` in turn. -/
def web (n : Nat) (to : Nat → List Nat) : LNIR0.Module :=
  { moduleName := "sink", decls := (List.range n).map fun i =>
      { name := s!"f{i}", params := [{ id := 0, ty := .obj }], retTy := .obj
        body := (to i).zipIdx.foldr (fun (g, x) k => .call (x + 1) .obj s!"f{g}" [0] k) (.ret 0) } }

def isQuiet (m : LNIR0.Module) : Bool := (plan id m).decls.isEmpty && (plan id m).workers.isEmpty

-- Each of the first five functions calls the next one 64 times.
#guard isQuiet (web 6 fun i => if i == 5 then [] else List.replicate 64 (i + 1))
-- Each function calls all later ones.
#guard isQuiet (web 60 fun i => (List.range 60).drop (i + 1))
-- Each calls the next one twice, with `2 ^ 199` paths.
#guard isQuiet (web 200 fun i => if i == 199 then [] else [i + 1, i + 1])
/-- `n` edges with a fresh object into a join with `n` literals. -/
def copies (n : Nat) : Code :=
  .jp 1 [{ id := 3, ty := .obj }]
    ((List.range n).foldr (fun i k => .letLit (i + 10) i64 (.word .i64 0) k) (.cases 3 [.ctorAlt 0 [] [] (.rcDec 3 1 (.ret 1))] (some (.ret 3)))) <|
  (List.range n).foldr (fun i k => .cases 0 [.litAlt (.word .i64 (BitVec.ofNat 64 i)) (.alloc (i + 10 + n) 0 [] [] (.jmp 1 [i + 10 + n]))] (some k)) (.ret 1)
-- A literal makes no code, but it counts for `Plan.limit`, so copies of it can not use up time that no limit sees.
#guard grown (copies 800) == (4007, 4007)

/-! ### What counts as a test for small operands

The cost of a path does not count the code for operands that are not small, since it hardly ever runs. Only the exact code of
`UnpackLoops.small` is taken for such a test. -/

def i8 : LNIRType := .scalar .i8

/-- The pair, and then a decision about the lowest bit of the word 0, made with the same `band`. -/
def bit (hit miss : Code) : Code :=
  .rcInc 1 1 <| .alloc 2 0 [1, 1] [] <| .letLit 20 i8 (.word .i8 1) <| .letOp 21 i8 (.trunc .i64 .i8) [0] <|
    .letOp 22 i8 (.band .i8) [21, 20] <| .cases 22 [.litAlt (.word .i8 1) hit] (some miss)

/-- The program itself asks whether the object 1 is a scalar, and the other branch is code like any other. -/
def asks (hit miss : Code) : Code :=
  .call 20 i8 "lean_native_rt_is_scalar" [1] <| .call 21 i8 "lean_native_rt_is_scalar" [1] <| .rcInc 1 1 <| .alloc 2 0 [1, 1] [] <|
    .letOp 22 i8 (.band .i8) [20, 21] <| .cases 22 [.litAlt (.word .i8 1) hit] (some miss)

-- Both branches count. With the second one left out, the first line of each pair saw nothing to gain.
#guard moved (bit (.ret 2) first) == ([1, 1], [1, 0], true)
#guard moved (bit first (.ret 2)) == ([1, 1], [0, 1], true)
#guard moved (asks (.ret 2) first) == ([1, 1], [1, 0], true)
#guard moved (asks first (.ret 2)) == ([1, 1], [0, 1], true)

/-! ### A loop over `Nat`s keeps its words

The later stages give a loop over `Nat`s a copy on machine words, if it has at most `RangePlan.maxSize` instructions. An object
that waits over the operations at the exit needs the tests for small operands, and with them the loop can be too large for that.
So a function may lose a loop inside it only if each round saves an object. `TailCallTests` has a loop where it does. -/

def nat (o : String) (d : VarId) (xs : List VarId) (k : Code) : Code := .call d .obj s!"lean_native_rt_nat_{o}" xs k
def imm (d : VarId) (n : Nat) (k : Code) : Code := .letLit d .obj (.imm n) k

/-- `n` times `x := x * 3 % 1000003 + 7`, from the object `x`. -/
def turns : Nat → VarId → (VarId → Code) → Code
  | 0, x, k => k x
  | n + 1, x, k =>
    let v := x + 10
    imm v 3 <| nat "mul" (v + 1) [x, v] <| .rcDec x 1 <| imm (v + 2) 1000003 <| nat "mod" (v + 3) [v + 1, v + 2] <| .rcDec (v + 1) 1 <|
      imm (v + 4) 7 <| nat "add" (v + 5) [v + 3, v + 4] <| .rcDec (v + 3) 1 <| turns n (v + 5) k

/-- `f n i acc` counts `i` up to `n`. -/
def count (exit : Code) : LNIR0.Module :=
  { moduleName := "sink"
    decls := [{ name := "f", recursive := true, params := [{ id := 0, ty := .obj, borrow := true }, { id := 1, ty := .obj }, { id := 2, ty := .obj }], retTy := .obj
                body := .call 3 i8 "lean_native_rt_nat_dec_lt" [1, 0] <| .cases 3 [.litAlt (.word .i8 0) (.rcDec 1 1 exit), .litAlt (.word .i8 1) round] none }] }
where
  round : Code :=
    nat "add" 20 [2, 1] <| .rcDec 2 1 <| turns 2 20 fun x =>
      imm 25 1 <| nat "add" 26 [1, 25] <| .rcDec 1 1 <| .call 27 .obj "f" [0, 26, x] <| .ret 27

/-- Two objects at the exit, some operations, and then only one of the objects is returned. -/
def oneOfTwo : Code :=
  .rcInc 2 2 <| .alloc 4 1 [2] [] <| .alloc 10 2 [2] [] <| imm 5 1 <| nat "add" 6 [2, 5] <| .rcDec 2 1 <| turns 2 6 fun x =>
    .call 8 i8 "lean_native_rt_nat_dec_lt" [x, 0] <| .rcDec x 1 <|
      .cases 8 [.litAlt (.word .i8 0) (.rcDec 10 1 (.ret 4)), .litAlt (.word .i8 1) (.rcDec 4 1 (.ret 10))] none

/-- The loops inside `f` after all later stages, without this stage and with it. -/
def inner (m : LNIR0.Module) : Nat × Nat :=
  let n (m : LNIR0.Module) := ((m.findDecl? "f").map (loopsIn ·.body)).getD 0
  (n (optimizeModuleCore m), n (optimizeAll m))

-- The object that is not returned would be saved once, and all rounds would call the runtime.
#guard inner (count oneOfTwo) == (2, 2)
#guard unpackLoops (count oneOfTwo) == count oneOfTwo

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

/-! ## Components -/

/-- A graph of 12 names with about `e` edges, made from `seed`. -/
def graph (e seed : Nat) : List (String × String) :=
  (List.range e).map fun i =>
    let r := (seed * 7919 + i * 104729 + (seed + i) * (seed + 3 * i) * 31) % 144
    (toString (r / 12), toString (r % 12))

/-- Two names have the same component if and only if each leads to the other. -/
def sameAsWalks (calls : List (String × String)) : Bool :=
  let fs := (List.range 12).map toString
  let comp := components (nextOf calls) fs
  let to := fs.map fun f => (f, leadsTo calls 12 [f])
  fs.all fun f => fs.all fun g =>
    (comp[f]? == comp[g]?) == ((to.lookup f).any (·.contains g) && (to.lookup g).any (·.contains f))

#guard (List.range 40).all fun seed => [0, 3, 8, 12, 16, 24, 40].all fun e => sameAsWalks (graph e seed)
#guard sameAsWalks ((List.range 12).map fun i => (toString i, toString ((i + 1) % 12)))

end LeanNative.Tests.Sink
