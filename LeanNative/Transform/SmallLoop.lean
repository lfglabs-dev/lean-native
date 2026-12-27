import LeanNative.IR.LNIR0

/-! Loops over small naturals carry them as unboxed words.
A self-recursive declaration gets a second copy of its body as a join point. In that copy
every parameter used as a natural number is a tagged immediate, passed as its word and boxed
again at the head, so the backend sees the tag and drops the paths for big naturals. Inside the
copy, operations on such naturals work on the words, and the backend drops the boxes that are not
used. A tail call tests the arguments that are not known to be immediates: immediates go to the
join point, anything else to the original. -/
namespace LeanNative.Transform.SmallLoop
open LeanNative.IR LeanNative.IR.LNIR0

/-- Runtime calls whose object arguments are all natural numbers. -/
def natCall (f : String) : Bool :=
  "lean_native_rt_nat_".toList.isPrefixOf f.toList ||
    ["lean_native_rt_uint8_of_nat", "lean_native_rt_uint16_of_nat", "lean_native_rt_uint32_of_nat",
     "lean_native_rt_uint64_of_nat", "lean_native_rt_usize_of_nat"].contains f

mutual
/-- `x` is an argument of a `natCall`. -/
def natUse (x : VarId) : Code → Bool
  | .call _ _ f xs k => (natCall f && xs.contains x) || natUse x k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k => natUse x k
  | .cases _ as df => natUseAlts x as || natUseOpt x df
  | .jp _ _ b k => natUse x b || natUse x k
  | .guard _ f r => natUse x f || natUse x r
  | .jmp .. | .ret _ | .unreachable => false
def natUseAlts (x : VarId) : List (Alt Code) → Bool
  | [] => false
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => natUse x b || natUseAlts x as
def natUseOpt (x : VarId) : Option Code → Bool
  | none => false
  | some b => natUse x b
end

/-- At most `n` instructions in a line and then a tail call. -/
def nearTail (fn : String) : Nat → Code → Bool
  | _, .call z _ f _ (.ret z') => f == fn && z == z'
  | n + 1, .call _ _ _ _ k | n + 1, .letLit _ _ _ k | n + 1, .letOp _ _ _ _ k | n + 1, .rcInc _ _ k
  | n + 1, .rcDec _ _ k => nearTail fn n k
  | _, _ => false

/-- Go to the loop `j` if `x ≤ y` for all pairs of immediates in the list, else to `no`. -/
def ordered (j : JoinPointId) (no : Code) (ids : List VarId) : Nat → List (VarId × VarId) → Code
  | _, [] => .jmp j ids
  | n, (x, y) :: r =>
    .call n (.scalar .i64) "lean_native_rt_unbox" [x] <| .call (n + 1) (.scalar .i64) "lean_native_rt_unbox" [y] <|
    .letOp (n + 2) (.scalar .i1) (.ult .i64) [n + 1, n] <|
    .cases (n + 2) [.litAlt (.word .i1 1) no] (some (ordered j no ids (n + 3) r))

/-- Go to the loop `j` if every marked argument is an immediate and the pairs `le` are in order, else
to `no`. An argument in `ks` is known to be an immediate, and its word is in slot `w + x`. -/
def enter (w : Nat) (ks : List VarId) (le : List (VarId × VarId)) (j : JoinPointId) (no : Code) :
    Nat → List (Bool × VarId) → List VarId → Code
  | n, [], acc => ordered j no acc.reverse n le
  | n, (false, x) :: r, acc => enter w ks le j no n r (x :: acc)
  | n, (true, x) :: r, acc =>
    if ks.contains x then enter w ks le j no n r ((w + x) :: acc) else
    .call n (.scalar .i8) "lean_native_rt_is_scalar" [x] <|
      .cases n [.litAlt (.word .i8 1) <|
        .call (n + 1) (.scalar .i64) "lean_native_rt_unbox" [x] <| enter w ks le j no (n + 2) r ((n + 1) :: acc)]
        (some no)

structure Loop where
  fn : String
  /-- The original body. -/
  o : JoinPointId
  j : JoinPointId
  w : Nat
  mask : List Bool
  /-- The parameters. -/
  ps : List VarId
  /-- `x ≤ y` holds for these parameters at the start of every turn. -/
  le : List (VarId × VarId)
def Loop.n (l : Loop) : Nat := l.w + l.w

/-- What the loop copy knows about its variables. -/
structure Known where
  /-- `x` is a small natural and its word is in slot `w + x`. -/
  small : List VarId := []
  /-- `x` is the natural 1. -/
  one : List VarId := []
  /-- `z` is the flag `x < y`. -/
  flag : List (VarId × VarId × VarId) := []
  /-- `x < y`. -/
  lt : List (VarId × VarId) := []
  /-- `x ≤ y`. -/
  le : List (VarId × VarId) := []
  /-- The parameters, while they and the heap are as at the start of the turn: it can still go
  back to the original body. -/
  back : Option (List VarId) := none
  /-- The next tail call leaves the loop: it stays a call. -/
  out : Bool := false

/-- Forget `x`, which gets a new value. -/
def Known.kill (K : Known) (x : VarId) : Known :=
  { small := K.small.filter (· != x), one := K.one.filter (· != x),
    flag := K.flag.filter fun f => f.1 != x && f.2.1 != x && f.2.2 != x,
    lt := K.lt.filter fun f => f.1 != x && f.2 != x, le := K.le.filter fun f => f.1 != x && f.2 != x,
    back := K.back.filter (!·.contains x), out := K.out }

/-- Something may have happened. -/
def Known.go (K : Known) : Known := { K with back := none }

/-- What holds where the flag `x` is set. -/
def Known.on (K : Known) (x : VarId) : Known :=
  { K with lt := (K.flag.filter (·.1 == x)).map (·.2) ++ K.lt }

/-- `x` is a small natural, and 1 if `one` is set. -/
def Known.learn (K : Known) (x : VarId) (one : Bool) : Known :=
  { K with small := x :: K.small, one := if one then x :: K.one else K.one }

/-- `z` becomes `x - y`: a small natural up to `x`, and up to everything that `x` is up to. -/
def Known.minus (K : Known) (z x : VarId) : Known :=
  let K' := (K.kill z).learn z false
  { K' with le := if z == x then K'.le else (z, x) :: (K'.le.filter (·.1 == x)).map (fun f => (z, f.2)) ++ K'.le }

/-- The argument for the parameter `p`. -/
def Loop.arg (l : Loop) (xs : List VarId) (p : VarId) : VarId := (((l.ps.zip xs).find? (·.1 == p)).map (·.2)).getD p

/-- The pairs that a jump to the loop with the arguments `xs` has to test. -/
def Loop.todo (l : Loop) (K : Known) (xs : List VarId) : List (VarId × VarId) :=
  (l.le.map fun p => (l.arg xs p.1, l.arg xs p.2)).filter (!K.le.contains ·)

/-- The flag `b` as the literal of an alternative. -/
def isFlag (b : BitVec 64) : Lit → Bool
  | .word .i8 v => v == b
  | _ => false

def isProj : PrimOp → Bool
  | .projObj _ => true
  | _ => false

/-- Test a bound or step that the turn reads from an object, and take its word. -/
def testSmall (l : Loop) (no : Code) (x : VarId) (k : Code) : Code :=
  .call l.n (.scalar .i8) "lean_native_rt_is_scalar" [x] <|
    .cases l.n [.litAlt (.word .i8 1) (.call (l.w + x) (.scalar .i64) "lean_native_rt_unbox" [x] k)] (some no)

/-- Is the known natural `x` 1? -/
def testOne (l : Loop) (x : VarId) (yes no : Code) : Code :=
  .letLit l.n (.scalar .i64) (.word .i64 1) <| .letOp (l.n + 1) (.scalar .i1) (.eq .i64) [l.w + x, l.n] <|
    .cases (l.n + 1) [.litAlt (.word .i1 1) yes] (some no)

/-- `x + 1` on words, for a known `x` below another known natural. -/
def addOne (l : Loop) (z x y : VarId) (k : Code) : Code :=
  .letOp (l.w + z) (.scalar .i64) (.add .i64) [l.w + x, l.w + y] <| .call z .obj "lean_native_rt_box" [l.w + z] k

/-- `x + y` on words, for known `x` and `y`. A sum of 2^63 or more is no small natural and takes `no`. -/
def addStep (l : Loop) (z x y : VarId) (k no : Code) : Code :=
  .letOp (l.w + z) (.scalar .i64) (.add .i64) [l.w + x, l.w + y] <|
  .letLit l.n (.scalar .i64) (.word .i64 (BitVec.ofNat 64 (2^63))) <|
  .letOp (l.n + 1) (.scalar .i1) (.ult .i64) [l.w + z, l.n] <|
  .cases (l.n + 1) [.litAlt (.word .i1 1) (.call z .obj "lean_native_rt_box" [l.w + z] k)] (some no)

/-- The step of a counter that is not known to be 1. The code up to the tail call is short. Step 1 has
its own way, since `x + 1` needs no test. A sum that is no small natural leaves the loop. -/
def stepAt (l : Loop) (K : Known) (ty : LNIRType) (f : String) (xs : List VarId) (k : Code) : Option (VarId × VarId) :=
  match xs with
  | [x, y] =>
    if ty == .obj && f == "lean_native_rt_nat_add" && K.small.contains x && K.small.contains y &&
      !K.one.contains y && K.lt.any (·.1 == x) && nearTail l.fn 8 k then some (x, y) else none
  | _ => none

/-- A call on known naturals as word operations. The result is boxed again, for uses as an object. -/
def natWord (l : Loop) (K : Known) (z : VarId) (ty : LNIRType) (f : String) : List VarId → Option (Known × (Code → Code))
  | [x] => if ty == .scalar .i64 && f == "lean_native_rt_uint64_of_nat" && K.small.contains x then
      some (K.kill z, .letOp z ty .copy [l.w + x]) else none
  | [x, y] =>
    if K.small.contains x && K.small.contains y then
      if ty == .scalar .i8 && f == "lean_native_rt_nat_dec_lt" then
        some ({ K.kill z with flag := if z == x || z == y then (K.kill z).flag else (z, x, y) :: (K.kill z).flag }, fun k =>
          .letOp l.n (.scalar .i1) (.ult .i64) [l.w + x, l.w + y] <| .letOp z ty (.zext .i1 .i8) [l.n] k)
      else if ty == .scalar .i8 && f == "lean_native_rt_nat_dec_eq" then
        some (K.kill z, fun k =>
          .letOp l.n (.scalar .i1) (.eq .i64) [l.w + x, l.w + y] <| .letOp z ty (.zext .i1 .i8) [l.n] k)
      else if ty == .obj && f == "lean_native_rt_nat_sub" then
        if K.le.contains (y, x) || K.lt.contains (y, x) then
          some (K.minus z x, fun k => .letOp (l.w + z) (.scalar .i64) (.sub .i64) [l.w + x, l.w + y] <|
            .call z .obj "lean_native_rt_box" [l.w + z] k)
        else some (K.minus z x, fun k =>
          .letOp l.n (.scalar .i1) (.ult .i64) [l.w + x, l.w + y] <|
          .letOp (l.n + 1) (.scalar .i64) (.sub .i64) [l.w + x, l.w + y] <|
          .letLit (l.n + 2) (.scalar .i64) (.word .i64 0) <|
          .letOp (l.w + z) (.scalar .i64) (.select .i64) [l.n, l.n + 2, l.n + 1] <|
          .call z .obj "lean_native_rt_box" [l.w + z] k)
      else if ty == .obj && f == "lean_native_rt_nat_add" && K.one.contains y && K.lt.any (·.1 == x) then
        some ((K.kill z).learn z false, addOne l z x y)
      else none
    else none
  | _ => none

mutual
/-- The body of the loop: tail calls go to the loop, operations on known naturals use their words. -/
def tails (l : Loop) (K : Known) : Code → Code
  | .call z t f xs (.ret z') =>
    let c := .call z t f xs (.ret z')
    if !K.out && f == l.fn && z == z' && xs.length == l.mask.length then
      enter l.w K.small (l.todo K xs) l.j c l.n (l.mask.zip xs) [] else c
  | .call z t f xs k => match natWord l K z t f xs with
    | some (K', g) => g (tails l K' k)
    | none =>
      match stepAt l K t f xs k with
      | some (x, y) => testOne l y (addOne l z x y (tails l ((K.kill z).learn z false) k)) <|
          addStep l z x y (tails l ((K.kill z).learn z false) k) <| .call z t f xs (tails l { out := true } k)
      | none => .call z t f xs (tails l (K.kill z).go k)
  | .letLit d .obj (.imm n) k =>
    if n < 2^63 then
      .letLit d .obj (.imm n) <| .letLit (l.w + d) (.scalar .i64) (.word .i64 (BitVec.ofNat 64 n)) <|
        tails l ((K.kill d).learn d (n == 1)) k
    else .letLit d .obj (.imm n) (tails l (K.kill d) k)
  | .letLit d t v k => .letLit d t v (tails l (K.kill d) k)
  | .letOp d t op xs k =>
    match if t == .obj && isProj op && natUse d k then (K.kill d).back else none with
    | some ps => .letOp d t op xs <| testSmall l (.jmp l.o ps) d <| tails l ((K.kill d).learn d false) k
    | none => .letOp d t op xs (tails l (K.kill d) k)
  | .alloc d tag os ss k => .alloc d tag os ss (tails l (K.kill d).go k)
  | .reuse d x tag os ss k => .reuse d x tag os ss (tails l (K.kill d).go k)
  | .rcInc x n k => .rcInc x n (tails l K.go k)
  | .rcDec x n k => .rcDec x n (tails l K.go k)
  | .cases x as df => .cases x (tailsAlts l K x as) (tailsOpt l (if as.any isZero then K.on x else K) df)
  | .jp i ps b k => .jp i ps (tails l (ps.foldl (fun K p => K.kill p.id) K).go b) (tails l K k)
  | .guard g f r => .guard g (tails l K f) (tails l K r)
  | .jmp i xs => .jmp i xs
  | .ret x => .ret x
  | .unreachable => .unreachable
def tailsAlts (l : Loop) (K : Known) (x : VarId) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt v b :: as => .litAlt v (tails l (if isFlag 1 v then K.on x else K) b) :: tailsAlts l K x as
  | .ctorAlt t os ss b :: as =>
    .ctorAlt t os ss (tails l ((os ++ ss.map (·.1)).foldl Known.kill K) b) :: tailsAlts l K x as
def tailsOpt (l : Loop) (K : Known) : Option Code → Option Code
  | none => none
  | some b => some (tails l K b)
def isZero : Alt Code → Bool
  | .litAlt v _ => isFlag 0 v
  | _ => false
end

mutual
def hasTail (fn : String) : Code → Bool
  | .call z _ f _ (.ret z') => f == fn && z == z'
  | .call _ _ _ _ k | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k => hasTail fn k
  | .cases _ as df => hasTailAlts fn as || hasTailOpt fn df
  | .jp _ _ b k => hasTail fn b || hasTail fn k
  | .guard _ f r => hasTail fn f || hasTail fn r
  | .jmp .. | .ret _ | .unreachable => false
def hasTailAlts (fn : String) : List (Alt Code) → Bool
  | [] => false
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => hasTail fn b || hasTailAlts fn as
def hasTailOpt (fn : String) : Option Code → Bool
  | none => false
  | some b => hasTail fn b
end

def small (d : Decl) (p : Param) : Bool := p.ty == .obj && natUse p.id d.body

/-- The loop parameters: the word `w + id` in place of a marked parameter. -/
def words (w : Nat) : List (Bool × Param) → List Param
  | [] => []
  | (false, p) :: r => p :: words w r
  | (true, p) :: r => { id := w + p.id, ty := .scalar .i64 } :: words w r

def rebox (w : Nat) (b : Code) : List (Bool × Param) → Code
  | [] => b
  | (false, _) :: r => rebox w b r
  | (true, p) :: r => .call p.id .obj "lean_native_rt_box" [w + p.id] (rebox w b r)

def marked (d : Decl) : List (Bool × Param) := d.params.map fun p => (small d p, p)

/-- All variables of the declaration are below this. -/
def bound (d : Decl) : Nat := d.maxVar + 1

/-- The join point holding the unchanged body. -/
def orig (d : Decl) : JoinPointId := d.body.maxJp + 1

mutual
/-- The calls of a body. -/
def calls : Code → List (VarId × String × List VarId)
  | .call z _ f xs k => (z, f, xs) :: calls k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k => calls k
  | .cases _ as df => callsAlts as ++ callsOpt df
  | .jp _ _ b k => calls b ++ calls k
  | .guard _ f r => calls f ++ calls r
  | .jmp .. | .ret _ | .unreachable => []
def callsAlts : List (Alt Code) → List (VarId × String × List VarId)
  | [] => []
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => calls b ++ callsAlts as
def callsOpt : Option Code → List (VarId × String × List VarId)
  | none => []
  | some b => calls b
end

/-- The parameters that are words in the loop. -/
def nats (d : Decl) : List VarId := ((marked d).filter (·.1)).map (·.2.id)

/-- Counters `y` with a bound `x` where the body computes `x - y`, every tail call passes `x`
unchanged, and it passes `y` or `y - _` for `y`. `Nat.fold` and `Nat.forM` count this way. With `y ≤ x`
tested at the entry, no turn has to test it again. This only selects: `Loop.todo` checks each jump. -/
def pairs (d : Decl) : List (VarId × VarId) :=
  let cs := calls d.body
  let ps := d.params.map (·.id)
  let keeps (y x : VarId) := cs.all fun (_, f, xs) => f != d.name ||
    (ps.zip xs).all fun (p, a) => if p == x then a == x else p != y || a == y ||
      cs.any fun (z, g, us) => z == a && g == "lean_native_rt_nat_sub" && us.head? == some y
  (cs.filterMap fun
    | (_, f, [x, y]) => if f == "lean_native_rt_nat_sub" && (nats d).contains x && (nats d).contains y && keeps y x
      && x != y then some (y, x) else none
    | _ => none).eraseDups

def loopOf (d : Decl) : Loop :=
  { fn := d.name, o := orig d, j := orig d + 1, w := bound d, mask := (marked d).map (·.1),
    ps := d.params.map (·.id), le := pairs d }

/-- Why the pass leaves a declaration as it is. -/
inductive Refusal
  | notRecursive
  /-- No boxed parameter is an argument of a `natCall`. -/
  | noNatParam
  | noTailCall
  /-- A body that already unboxes a natural was specialized before. -/
  | specialized
  | repeatedParam
  /-- The module itself defines a runtime call that the loop uses. -/
  | definesRuntime (fn : String)
  deriving Repr, DecidableEq

/-- The first reason against a copy of the body, `none` if the loop is built. -/
def refusal? (d : Decl) : Option Refusal :=
  if !d.recursive then some .notRecursive
  else if !(marked d).any (·.1) then some .noNatParam
  else if !hasTail d.name d.body then some .noTailCall
  else if d.body.callees.contains "lean_native_rt_unbox" then some .specialized
  else if (d.params.map (·.id)).Nodup then none
  else some .repeatedParam

def fires (d : Decl) : Bool := (refusal? d).isNone

/-- What the loop copy knows at its head. -/
def known (d : Decl) : Known := { small := nats d, le := pairs d, back := some (d.params.map (·.id)) }

def head (d : Decl) : Code := rebox (bound d) (tails (loopOf d) (known d) d.body) (marked d)

def looped (d : Decl) : Code :=
  .jp (orig d) d.params d.body <| .jp (loopOf d).j (words (bound d) (marked d)) (head d) <|
    let xs := d.params.map (·.id)
    enter (bound d) [] ((loopOf d).todo {} xs) (loopOf d).j (.jmp (orig d) xs) (loopOf d).n ((marked d).map fun q => (q.1, q.2.id)) []

def runDecl (d : Decl) : Decl := if fires d then { d with body := looped d } else d

/-- The runtime calls that the loop adds or replaces. -/
def shims : List String :=
  ["lean_native_rt_is_scalar", "lean_native_rt_unbox", "lean_native_rt_box", "lean_native_rt_nat_dec_lt",
   "lean_native_rt_nat_dec_eq", "lean_native_rt_nat_sub", "lean_native_rt_nat_add", "lean_native_rt_uint64_of_nat"]

/-- The module must not define them. -/
def blocked? (m : Module) : Option Refusal :=
  (shims.find? fun f =>
    (m.decls.find? (·.name == f)).isSome).map .definesRuntime

def enabled (m : Module) : Bool := m.decls.any fires && (blocked? m).isNone

/-- The decision for each declaration: the reason against the loop, or `none` where it is built. -/
def decisions (m : Module) : List (String × Option Refusal) :=
  m.decls.map fun d => (d.name, (blocked? m).or (refusal? d))

/-- What still separates a loop copy from a loop on plain words. Each case is handled in the copy, so
none of them is a reason against it. -/
inductive Remains
  /-- A tail call passes a natural that the turn does not know, such as a changed bound: its tag is
  tested each turn. -/
  | newNatural
  /-- A bound or step is read from an object each turn, and its tag is tested there. -/
  | readNatural
  /-- The step is not known to be 1: the sum is tested each turn, and one that is no small natural
  leaves the loop. -/
  | stepNotOne
  /-- A known natural is stored, returned or passed to a function: its box is needed. -/
  | counterEscapes
  deriving Repr, DecidableEq

mutual
/-- What remains in the code of a copy. `K` holds the known naturals.
A call of the function itself leaves the loop and does not count. -/
def remains (fn : String) (K : List VarId) : Code → List Remains
  | .call _ _ "lean_native_rt_is_scalar" _ (.cases _ [.litAlt _ k] (some (.jmp ..))) => .readNatural :: remains fn K k
  | .call _ _ "lean_native_rt_is_scalar" _ (.cases _ [.litAlt _ k] (some (.call ..))) => .newNatural :: remains fn K k
  | .call z _ "lean_native_rt_box" _ k => remains fn (z :: K) k
  | .call _ _ f xs k =>
    (if f != fn && !"lean_native_rt_".toList.isPrefixOf f.toList && xs.any K.contains then [.counterEscapes] else []) ++ remains fn K k
  | .letOp _ _ (.add .i64) _ (.letLit _ _ (.word .i64 0x8000000000000000#64) k) => .stepNotOne :: remains fn K k
  | .alloc _ _ xs _ k | .reuse _ _ _ xs _ k =>
    (if xs.any K.contains then [.counterEscapes] else []) ++ remains fn K k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => remains fn K k
  | .cases _ as df => remainsAlts fn K as ++ remainsOpt fn K df
  | .jp _ _ b k => remains fn K b ++ remains fn K k
  | .guard _ f r => remains fn K f ++ remains fn K r
  | .ret x => if K.contains x then [.counterEscapes] else []
  | .jmp .. | .unreachable => []
def remainsAlts (fn : String) (K : List VarId) : List (Alt Code) → List Remains
  | [] => []
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => remains fn K b ++ remainsAlts fn K as
def remainsOpt (fn : String) (K : List VarId) : Option Code → List Remains
  | none => []
  | some b => remains fn K b
end

/-- What remains in the loops of a module. -/
def report (m : Module) : List (String × List Remains) :=
  if enabled m then (m.decls.filter fires).map fun d => (d.name, (remains d.name [] (head d)).eraseDups) else []

def runModule (m : Module) : Module :=
  if enabled m then { m with decls := m.decls.map runDecl } else m

end LeanNative.Transform.SmallLoop
