import LeanNative.Transform.SmallLoop

/-!
# Refusals of the loop copy (`LeanNative.Tests.SmallLoopTests`)

One module per condition of `SmallLoop`: the pass must name the reason and return the module
unchanged. The wrong transformation that the proof excludes, entering the loop without the tag test,
is `SmallLoopProofs.untested_not_modRefines`.
-/

namespace LeanNative.Tests.SmallLoop
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.SmallLoop

/-- Count `n` down until the flag is set, then `stop`. `last` is the recursive call. -/
def body (stop last : Code) : Code :=
  .cases 1 [.litAlt (.word .i8 1) stop] <| some <|
  .letLit 3 .obj (.imm 1) <| .call 4 .obj "lean_native_rt_nat_sub" [0, 3] <| .rcDec 0 1 <|
  .letLit 5 .obj (.imm 0) <| .call 6 (.scalar .i8) "lean_native_rt_nat_dec_eq" [4, 5] last

def stop : Code := .rcDec 0 1 (.ret 2)
def last : Code := .call 7 (.scalar .i64) "walk" [4, 6, 2] (.ret 7)

def walk : Decl :=
  { name := "walk", retTy := .scalar .i64, recursive := true, body := body stop last,
    params := [{ id := 0, ty := .obj }, { id := 1, ty := .scalar .i8 }, { id := 2, ty := .scalar .i64 }] }

def mod (ds : List Decl) : Module := { moduleName := "loop", decls := ds }

/-- The pass refuses `d` for the reason `r` and leaves the module alone, also next to a loop. -/
def refuses (d : Decl) (r : Refusal) : Bool :=
  let other := { walk with name := "other", body := body stop (.call 7 (.scalar .i64) "other" [4, 6, 2] (.ret 7)) }
  refusal? d == some r && runModule (mod [d]) == mod [d] &&
    (runModule (mod [d, other])).decls == [d, runDecl other] && runDecl other != other

/-! The loop is built: the natural is a word there, the flag and the accumulator stay. The
entry tests the tag, the tail call does not, since the difference is a known natural. -/
#guard decisions (mod [walk]) == [("walk", none)]
#guard runModule (mod [walk]) == mod [{ walk with body := looped walk }]
#guard (words (bound walk) (marked walk)).map (·.ty) == [.scalar .i64, .scalar .i8, .scalar .i64]
#guard ((looped walk).callees.filter (· == "lean_native_rt_is_scalar")).length == 1

#guard refuses { walk with recursive := false } .notRecursive

/-! Without a use as a natural, and with one only for another variable. -/
#guard refuses { walk with body := .cases 1 [.litAlt (.word .i8 1) stop] (some (.call 7 (.scalar .i64) "walk" [0, 1, 2] (.ret 7))) }
  .noNatParam
#guard refuses { walk with params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i8 }, { id := 2, ty := .scalar .i64 }] }
  .noNatParam

/-! A recursive call whose result is still used is no loop, nor is one that returns another variable. -/
#guard refuses { walk with body := body stop (.call 7 (.scalar .i64) "walk" [4, 6, 2] (.letOp 8 (.scalar .i64) (.add .i64) [7, 2] (.ret 8))) }
  .noTailCall
#guard refuses { walk with body := body stop (.call 7 (.scalar .i64) "walk" [4, 6, 2] (.ret 2)) } .noTailCall
#guard refuses { walk with body := body stop (.call 7 (.scalar .i64) "elsewhere" [4, 6, 2] (.ret 7)) } .noTailCall

/-! The output of the pass is not copied again. -/
#guard refuses (runDecl walk) .specialized
#guard runModule (runModule (mod [walk])) == runModule (mod [walk])

#guard refuses { walk with params := walk.params ++ [{ id := 2, ty := .scalar .i64 }] } .repeatedParam

/-! A module that defines a runtime call of the loop is left alone as a whole. -/
#guard shims.all fun f =>
  let m := mod [walk, { walk with name := f, recursive := false, body := .ret 2 }]
  decisions m == [("walk", some (.definesRuntime f)), (f, some (.definesRuntime f))] && runModule m == m

/-! A tail call with another number of arguments keeps the call. -/
#guard tails (loopOf walk) (known walk) (.call 7 (.scalar .i64) "walk" [4, 6] (.ret 7)) == .call 7 (.scalar .i64) "walk" [4, 6] (.ret 7)

/-! ### Counters as words

`up` is `for i in [0:n]` with a word accumulator. `x` is an object that is released at the end, and
the step is either a literal or read from `x`. -/

def add1 (step : Code → Code) (last : Code) : Code :=
  .call 4 (.scalar .i8) "lean_native_rt_nat_dec_lt" [0, 1] <|
  .cases 4 [.litAlt (.word .i8 1) <|
    .call 5 (.scalar .i64) "lean_native_rt_uint64_of_nat" [0] <| .letOp 6 (.scalar .i64) (.add .i64) [2, 5] <|
    step <| .call 8 .obj "lean_native_rt_nat_add" [0, 7] <| .rcDec 0 1 last]
    (some (.rcDec 0 1 <| .rcDec 1 1 <| .rcDec 3 1 (.ret 2)))

def go (n : VarId) : Code := .call 9 (.scalar .i64) "up" [8, n, 6, 3] (.ret 9)
def lit (n : Nat) : Code → Code := .letLit 7 .obj (.imm n)
def read : Code → Code := .letOp 7 .obj (.projObj 0) [3]

def up (b : Code) : Decl :=
  { name := "up", retTy := .scalar .i64, recursive := true, body := b,
    params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }, { id := 2, ty := .scalar .i64 }, { id := 3, ty := .obj }] }

/-- Down to 0, with the predecessor as a word. -/
def down : Decl :=
  { name := "down", retTy := .scalar .i64, recursive := true,
    params := [{ id := 0, ty := .obj }, { id := 1, ty := .scalar .i64 }],
    body := .letLit 2 .obj (.imm 0) <| .call 3 (.scalar .i8) "lean_native_rt_nat_dec_eq" [0, 2] <|
      .cases 3 [.litAlt (.word .i8 1) (.rcDec 0 1 (.ret 1))] <| some <|
      .letLit 4 .obj (.imm 1) <| .call 5 .obj "lean_native_rt_nat_sub" [0, 4] <| .rcDec 0 1 <|
      .call 6 (.scalar .i64) "lean_native_rt_uint64_of_nat" [5] <| .letOp 7 (.scalar .i64) (.add .i64) [1, 6] <|
      .call 8 (.scalar .i64) "down" [5, 7] (.ret 8) }

def left (d : Decl) : List (String × List Remains) := report (mod [d])

/-- Natural calls in the copy, without the original body. -/
def natCalls (d : Decl) : List String := (head d).callees.filter natCall

/-! With step 1 and a fixed bound nothing remains and no natural call is left. -/
#guard left (up (add1 (lit 1) (go 1))) == [("up", [])] && natCalls (up (add1 (lit 1) (go 1))) == []
#guard left down == [("down", [])] && natCalls down == []

/-! A changed bound that is no known natural keeps a tag test at the tail call. -/
#guard left (up (add1 (lit 1) (.call 10 .obj "other" [3] (go 10)))) == [("up", [.newNatural])]

/-! A counter that is stored or passed on keeps its box. -/
#guard left (up (add1 (lit 1) (.alloc 10 0 [8] [] (go 1)))) == [("up", [.counterEscapes])]
#guard left (up (add1 (lit 1) (.call 10 .obj "other" [8] (go 1)))) == [("up", [.counterEscapes])]

/-! Step 0 and steps that can jump over the end keep the test of the sum, and the old addition for a
sum that is no small natural. A step from an object is tested where it is read. -/
#guard [0, 2, 2^62].all fun n =>
  left (up (add1 (lit n) (go 1))) == [("up", [.stepNotOne])] && natCalls (up (add1 (lit n) (go 1))) == ["lean_native_rt_nat_add"]
#guard left (up (add1 read (go 1))) == [("up", [.readNatural, .stepNotOne])]

/-! No comparison with a bound: the addition stays as it is and the sum is tested. -/
#guard left { walk with body := body stop (.call 8 .obj "lean_native_rt_nat_add" [4, 3] (.call 7 (.scalar .i64) "walk" [8, 6, 2] (.ret 7))) }
  == [("walk", [.newNatural])]

/-! ### Runs

A small interpreter with counted cells, so that a planted fault shows as another result, a leak or a
double release. A natural from 2^63 on is a cell, and boxing drops the top bit, as in the runtime. -/

inductive V
  | nat (n : Nat) (cell : Option Nat)
  | obj (cell : Nat) (fields : List Nat)
  | word (b : BitVec 64)

abbrev Cells := List Nat

def mk (n : Nat) (s : Cells) : V × Cells := if n < 2^63 then (.nat n none, s) else (.nat n (some s.length), s ++ [1])

def flag (b : Bool) : V := .word (if b then 1 else 0)

/-- `limit` is what the tag test accepts. In the runtime it is 2^63. -/
def rt (limit : Nat) (s : Cells) : String → List V → Option (V × Cells)
  | "lean_native_rt_is_scalar", [.nat n _] => some (flag (n < limit), s)
  | "lean_native_rt_unbox", [.nat n _] => some (.word (.ofNat 64 n), s)
  | "lean_native_rt_uint64_of_nat", [.nat n _] => some (.word (.ofNat 64 n), s)
  | "lean_native_rt_box", [.word b] => some (.nat (b.toNat % 2^63) none, s)
  | "lean_native_rt_nat_dec_lt", [.nat n _, .nat m _] => some (flag (n < m), s)
  | "lean_native_rt_nat_dec_eq", [.nat n _, .nat m _] => some (flag (n == m), s)
  | "lean_native_rt_nat_add", [.nat n _, .nat m _] => some (mk (n + m) s)
  | "lean_native_rt_nat_sub", [.nat n _, .nat m _] => some (mk (n - m) s)
  | "lean_native_rt_nat_shiftr", [.nat n _, .nat m _] => some (mk (n >>> m) s)
  | _, _ => none

def op : PrimOp → List V → Option V
  | .add _, [.word a, .word b] => some (.word (a + b))
  | .sub _, [.word a, .word b] => some (.word (a - b))
  | .ult _, [.word a, .word b] => some (flag (a.ult b))
  | .eq _, [.word a, .word b] => some (flag (a == b))
  | .copy, [v] | .zext .., [v] => some v
  | .select _, [.word c, a, b] => some (if c == 0 then b else a)
  | .projObj i, [.obj _ fs] => fs[i]?.map (.nat · none)
  | _, _ => none

def release (s : Cells) : V → Option Cells
  | .nat _ (some c) | .obj c _ => match s[c]? with
    | some (n + 1) => some (s.set c n)
    | _ => none
  | _ => some s

abbrev Env := List (Nat × V)
def look (e : Env) (x : VarId) : Option V := (e.find? (·.1 == x)).map (·.2)

def run (limit : Nat) (d : Decl) : Nat → Env → List (JoinPointId × List Param × Code) → Cells → Code → Option (V × Cells)
  | 0, _, _, _, _ => none
  | f + 1, e, js, s, c => match c with
    | .letLit x _ (.imm n) k => run limit d f ((x, .nat n none) :: e) js s k
    | .letLit x _ (.word _ b) k => run limit d f ((x, .word b) :: e) js s k
    | .letOp x _ o xs k => do run limit d f ((x, ← op o (← xs.mapM (look e))) :: e) js s k
    | .rcDec x _ k => do run limit d f e js (← release s (← look e x)) k
    | .call x _ g xs k => do
      let vs ← xs.mapM (look e)
      let (v, s) ← if g == d.name then run limit d f ((d.params.map (·.id)).zip vs) [] s d.body else rt limit s g vs
      run limit d f ((x, v) :: e) js s k
    | .cases x as df => do
      let .word b ← look e x | none
      let hit := as.findSome? fun | .litAlt (.word _ v) k => if v == b then some k else none | _ => none
      run limit d f e js s (← hit.or df)
    | .jp i ps b k => run limit d f e ((i, ps, b) :: js) s k
    | .jmp i xs => do
      let (_, ps, b) ← js.find? (·.1 == i)
      run limit d f ((ps.map (·.id)).zip (← xs.mapM (look e)) ++ e) js s b
    | .ret x => (look e x).map (·, s)
    | _ => none

/-- The result as a word and the number of references that are left. -/
def result (d : Decl) (i n : Nat) (step : Nat := 1) (limit : Nat := 2^63) : Option (BitVec 64 × Nat) := do
  let (vi, s) := mk i []
  let (vn, s) := mk n s
  let args := if d.params.length == 2 then [vn, .word 5] else [vi, vn, .word 5, .obj s.length [step]]
  match ← run limit d 2000 ((d.params.map (·.id)).zip args) [] (s ++ [if d.params.length == 2 then 0 else 1]) d.body with
  | (.word b, s) => some (b, s.sum)
  | _ => none

/-- Bounds on both sides of the tag limit and of the word limit. -/
def inputs : List (Nat × Nat) :=
  [(0, 0), (0, 1), (0, 9), (7, 3), (2^63 - 3, 2^63 - 1), (2^63 - 3, 2^63), (2^63 - 3, 2^63 + 2), (2^64 - 2, 2^64 + 2)]

def agree (d d' : Decl) (step : Nat := 1) (limit : Nat := 2^63) : Bool :=
  inputs.all fun (i, n) => (result d i n step).isSome && result d i n step == result d' i n step limit

def loops : List Decl := [up (add1 (lit 1) (go 1)), up (add1 (lit 3) (go 1)), up (add1 read (go 1))]

#guard loops.all fun d => fires d && agree d (runDecl d) && agree d (runDecl d) 2 && agree d (runDecl d) (2^62)
#guard [0, 1, 9].all fun n => (result down 0 n).isSome && result down 0 n == result (runDecl down) 0 n

/-- Change every instruction of a body by `f`, down to a depth of `n`. -/
def edit (f : Code → Code) : Nat → Code → Code
  | 0, c => c
  | n + 1, c => match f c with
  | .letLit x t v k => .letLit x t v (edit f n k)
  | .letOp x t o xs k => .letOp x t o xs (edit f n k)
  | .rcDec x r k => .rcDec x r (edit f n k)
  | .call x t g xs k => .call x t g xs (edit f n k)
  | .cases x as df => .cases x (as.map fun
    | .litAlt v b => .litAlt v (edit f n b)
    | .ctorAlt t os ss b => .ctorAlt t os ss (edit f n b)) (df.map (edit f n))
  | .jp i ps b k => .jp i ps (edit f n b) (edit f n k)
  | c => c

def fault (f : Code → Code) (d : Decl) : Decl := { d with body := edit f 2000 (runDecl d).body }

/-! Fault 1: a guard that lets every natural up to 2^64 into the loop. -/
#guard loops.all fun d => !agree d (runDecl d) 1 (2^64 + 1)

/-! Fault 2: the body gets the counter `w` in place of `w - 1`. -/
def stale : Code → Code
  | .letOp x t .copy _ k => .letOp x t .copy [bound down] k
  | c => c
#guard result (fault stale down) 0 1 != result down 0 1

/-! Fault 3: a missing release. For the object it is a leak on the word path. For the bound it is one
only with a big bound, since a small natural has no cell. -/
def keep (x : VarId) : Code → Code
  | .rcDec y n k => if x == y then k else .rcDec y n k
  | c => c
#guard loops.all fun d => result (fault (keep 3) d) 0 9 != result d 0 9
#guard loops.all fun d => result (fault (keep 1) d) 0 9 == result d 0 9 && result (fault (keep 1) d) (2^63) (2^63 + 1) != result d (2^63) (2^63 + 1)

/-! Fault 4: a step other than 1 without the test of the sum. It shows where the counter is used as a
natural after the loop. -/
def noTest : Code → Code
  | .cases x [.litAlt (.word .i1 1) (.call z t "lean_native_rt_box" xs k)] (some _) =>
    .cases x [.litAlt (.word .i1 1) (.call z t "lean_native_rt_box" xs k)] (some (.call z t "lean_native_rt_box" xs k))
  | c => c
def final : Code → Code
  | .rcDec 0 1 (.rcDec 1 1 k) => .letLit 10 .obj (.imm 1) <| .call 11 .obj "lean_native_rt_nat_shiftr" [0, 10] <|
    .call 2 (.scalar .i64) "lean_native_rt_uint64_of_nat" [11] <| .rcDec 0 1 (.rcDec 1 1 k)
  | c => c
def upEnd : Decl := up (match add1 (lit 3) (go 1) with
  | .call z t f xs (.cases x as df) => .call z t f xs (.cases x as (df.map final))
  | c => c)
#guard agree upEnd (runDecl upEnd) && !agree upEnd (fault noTest upEnd)

/-! ### Counters that count down below their bound

`Nat.fold` and `Nat.forM` count `j` down and use `n - j` as the index. With `j ≤ n` tested once at
the entry that difference is a plain subtraction. -/

/-- `b` is what the turn passes for `n` and `j`, after the code `k`. -/
def foldWith (k : Code → Code) (b : List VarId) : Decl :=
  { name := "fold", retTy := .scalar .i64, recursive := true,
    params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }, { id := 2, ty := .scalar .i64 }],
    body := .letLit 3 .obj (.imm 0) <| .call 4 (.scalar .i8) "lean_native_rt_nat_dec_eq" [1, 3] <|
      .cases 4 [.litAlt (.word .i8 1) (.rcDec 0 1 <| .rcDec 1 1 (.ret 2))] <| some <|
      .call 5 .obj "lean_native_rt_nat_sub" [0, 1] <| .call 6 (.scalar .i64) "lean_native_rt_uint64_of_nat" [5] <|
      .rcDec 5 1 <| .letOp 7 (.scalar .i64) (.add .i64) [2, 6] <| .letLit 8 .obj (.imm 1) <|
      .call 9 .obj "lean_native_rt_nat_sub" [1, 8] <| k <|
      .call 10 (.scalar .i64) "fold" (b ++ [7]) (.ret 10) }

def fold : Decl := foldWith (.rcDec 1 1) [0, 9]

/-- The operations of a body. -/
def prims : Nat → Code → List PrimOp
  | 0, _ => []
  | n + 1, c => match c with
  | .letOp _ _ o _ k => o :: prims n k
  | .letLit _ _ _ k | .rcDec _ _ k | .call _ _ _ _ k => prims n k
  | .cases _ as df => (as.flatMap fun | .litAlt _ b | .ctorAlt _ _ _ b => prims n b) ++ (df.map (prims n)).getD []
  | .jp _ _ b k => prims n b ++ prims n k
  | _ => []
def selects (d : Decl) : Nat := ((prims 2000 (head d)).filter (· matches .select _)).length
def unboxes (d : Decl) : Nat := ((runDecl d).body.callees.filter (· == "lean_native_rt_unbox")).length

/-! The pair is found and stays known: `j - 1` keeps its test for 0, `n - j` has none. The entry unboxes
both naturals for the loop and both for the order test, the tail call none. -/
#guard fires fold && pairs fold == [(1, 0)] && selects fold == 1 && unboxes fold == 4
#guard left fold == [("fold", [])] && natCalls fold == []

/-! No pair if a turn changes the bound, or gives the counter a value that is no difference from it.
The index then keeps the test for 0. -/
def changed : List Decl :=
  [foldWith (.rcDec 0 1) [1, 9], foldWith (fun k => .call 11 .obj "lean_native_rt_nat_sub" [0, 8] (.rcDec 0 1 (.rcDec 1 1 k))) [11, 9],
   foldWith (fun k => .call 11 .obj "lean_native_rt_nat_shiftr" [1, 8] (.rcDec 1 1 (.rcDec 9 1 k))) [0, 11]]
#guard changed.all fun d => fires d && pairs d == [] && selects d ≥ 2

def foldResult (d : Decl) (n j : Nat) : Option (BitVec 64 × Nat) := do
  let (vn, s) := mk n []
  let (vj, s) := mk j s
  match ← run (2^63) d 2000 [(0, vn), (1, vj), (2, .word 5)] [] s d.body with
  | (.word b, s) => some (b, s.sum)
  | _ => none

def foldAgree (d d' : Decl) : Bool :=
  [(0, 0), (1, 1), (9, 9), (9, 4), (3, 9), (0, 2), (2^63 - 1, 3), (2^63, 3), (2^64 + 1, 3)].all fun (n, j) =>
    (foldResult d n j).isSome && foldResult d n j == foldResult d' n j

#guard (fold :: changed).all fun d => foldAgree d (runDecl d)

/-! Fault 5: no order test at the entry, or one the wrong way round. -/
def noOrder : Code → Code
  | .cases _ [.litAlt (.word .i1 1) (.jmp ..)] (some k) => k
  | c => c
def swapped : Code → Code
  | .letOp x t (.ult w) [a, b] (.cases y [.litAlt v (.jmp i xs)] k) => .letOp x t (.ult w) [b, a] (.cases y [.litAlt v (.jmp i xs)] k)
  | c => c
#guard !foldAgree fold (fault noOrder fold) && !foldAgree fold (fault swapped fold)

end LeanNative.Tests.SmallLoop
