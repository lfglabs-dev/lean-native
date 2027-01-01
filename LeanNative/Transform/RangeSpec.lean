import LeanNative.Analysis.ObjTypes
import LeanNative.Analysis.RangeFacts
import LeanNative.Transform.Guarded
import LeanNative.Transform.Outline

/-!
# Machine arithmetic for `Nat`s with a proved range (`LeanNative.Transform.RangeSpec`)

`tr` walks a body with a set of facts and replaces a `Nat` runtime call by a machine word operation when
the facts show that the exact result fits. It is translator and checker in one: join points carry a
certificate (`Cfg.certs`, `Loop.cert`) from the untrusted planner, and `tr` fails unless every jump
establishes it. A self tail call becomes a jump to a loop header that keeps the word of each small `Nat`
in a parameter of its own. Where a fact is missing, a run-time test chooses between the improved and the
original code. A bound on a field of an object holds only as long as the heap does not change (`calm`).

Every reference variable keeps its value; only variables numbered `M` and above are new. The word of `x`
lives in `M + x`.
-/

namespace LeanNative.Transform.RangeSpec
open LeanNative.Analysis.ObjTypes (typed isFnAddr objParams)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Analysis.RangeFacts LeanNative.Transform.Guarded

abbrev i64 : LNIRType := .scalar .i64

structure Loop where
  fn      : String
  id      : JoinPointId
  params  : List Param
  cert    : Facts
  dropped : List VarId := []
  deriving Repr, Inhabited

/-- `strict` makes a self tail call that misses the certificate an error, which the planner reads. -/
structure Cfg where
  M      : Nat
  loop   : Option Loop := none
  certs  : List (JoinPointId × Facts) := []
  hints  : List (VarId × Nat) := []
  strict : Bool := false
  boxRet : Bool := false
  deriving Repr, Inhabited

/-- What `tr` knows about a join point in scope. -/
structure Header where
  id     : JoinPointId
  params : List Param
  cert   : Facts
  deriving Repr, Inhabited

/-- Rejection: the join point (`none` for the loop) and the facts a jump could not establish. -/
abbrev Out := Except (Option JoinPointId × Facts)

inductive Arith where
  | add | sub | mul | div | mod
  deriving Repr, DecidableEq, Inhabited

def Arith.sym : Arith → String
  | .add => "lean_native_rt_nat_add" | .sub => "lean_native_rt_nat_sub" | .mul => "lean_native_rt_nat_mul"
  | .div => "lean_native_rt_nat_div" | .mod => "lean_native_rt_nat_mod"

def Arith.eval : Arith → Nat → Nat → Nat
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·) | .div => (· / ·) | .mod => (· % ·)

def arith? (f : String) : Option Arith :=
  [Arith.add, .sub, .mul, .div, .mod].find? (·.sym == f)

def cmpSym : Cmp → String
  | .lt => "lean_native_rt_nat_dec_lt" | .le => "lean_native_rt_nat_dec_le" | .eq => "lean_native_rt_nat_dec_eq"

def cmp? (f : String) : Option Cmp := [Cmp.lt, .le, .eq].find? (cmpSym · == f)

def cmpOp : Cmp → ScalarTy → PrimOp
  | .lt => .ult | .le => .ule | .eq => .eq

/-- `Nat` to word shims and the word they produce. -/
def ofNat : List (String × ScalarTy) :=
  [("lean_native_rt_uint64_of_nat", .i64), ("lean_native_rt_usize_of_nat", .usize),
   ("lean_native_rt_uint32_of_nat", .i32), ("lean_native_rt_uint8_of_nat", .i8)]

/-- Word to `Nat` shims and the word they take. -/
def toNat : List (String × ScalarTy) :=
  [("lean_native_rt_uint64_to_nat", .i64), ("lean_native_rt_usize_to_nat", .usize),
   ("lean_native_rt_uint32_to_nat", .i32), ("lean_native_rt_uint16_to_nat", .i16),
   ("lean_native_rt_uint8_to_nat", .i8)]

/-- Shims returning a size, and a bound on it. An array element takes eight bytes of a 64-bit space. -/
def sizes : List (String × Nat) :=
  [("lean_native_rt_array_get_size", 2 ^ 61 - 1), ("lean_native_rt_byte_array_size", 2 ^ 63 - 1),
   ("lean_native_rt_string_utf8_byte_size", 2 ^ 63 - 1)]

/-- Shims the rewrite interprets or emits; a module that defines one of them is left alone. -/
def shims : List String :=
  [Arith.add, .sub, .mul, .div, .mod].map Arith.sym ++ [Cmp.lt, .le, .eq].map cmpSym ++
    ofNat.map (·.1) ++ toNat.map (·.1) ++ sizes.map (·.1) ++
    ["lean_native_rt_box", "lean_native_rt_unbox", "lean_native_rt_is_scalar"]

/-- The code a binding becomes, given its continuation, and the facts it adds. -/
abbrev Step := (Code → Code) × Facts

/-- Rebind `d` from its word when `k` still reads the boxed `.obj` variable `d`. -/
def finish (M : Nat) (d : VarId) (ty : LNIRType) (k : Code) : Code :=
  if k.usesVar d then .call d ty "lean_native_rt_box" [M + d] k else k

/-- `d ≤ a + h`, so `d` stays below everything that `a` keeps a distance of `h` from. -/
def stepped (a : VarId) (h : Nat) (d : VarId) : Facts → Facts
  | [] => []
  | .le x y k :: Γ => if x = a ∧ y ≠ d ∧ h ≤ k then .le d y (k - h) :: stepped a h d Γ else stepped a h d Γ
  | _ :: Γ => stepped a h d Γ

/-- The word operation for `d := op a b` and what it says about `d`, if the exact result is below `2^63`. -/
def arith (M : Nat) (Γ : Facts) (op : Arith) (d a b : VarId) (ty : LNIRType) : Option Step :=
  match rngOf Γ a, rngOf Γ b with
  | some (la, ha), some (lb, hb) =>
    let word (o : PrimOp) (fs : Facts) : Option Step := some (fun k => .letOp (M + d) i64 o [M + a, M + b] (finish M d ty k), fs)
    match op with
    | .add => if ha + hb < 2 ^ 63 then
        word (.add .i64)
        ([.rng d (la + lb) (ha + hb), .le a d lb, .le b d la] ++ (stepped a hb d Γ ++ stepped b ha d Γ)) else none
    | .mul => if ha * hb < 2 ^ 63 then word (.mul .i64) [.rng d (la * lb) (ha * hb)] else none
    | .div => word (.udiv .i64) [.rng d 0 ha]
    | .mod => word (.urem .i64) (if 0 < lb then [.rng d 0 (min ha (hb - 1)), .le d b 1] else [.rng d 0 ha])
    | .sub =>
      if atLeast 0 (gap Γ b a) then word (.sub .i64) [.rng d (la - hb) (ha - lb), .le d a lb]
      else some (fun k =>
        .letLit (2 * M) i64 (.word .i64 0) <| .letOp (2 * M + 1) (.scalar .i1) (.ult .i64) [M + a, M + b] <|
        .letOp (2 * M + 2) i64 (.sub .i64) [M + a, M + b] <|
        .letOp (M + d) i64 (.select .i64) [2 * M + 1, 2 * M, 2 * M + 2] (finish M d ty k), [.rng d 0 ha, .le d a 0])
  | _, _ => none

inductive Test where
  | small (x : VarId) (hi : Nat)
  | upto (x : VarId) (hi : Nat)
  | least (x : VarId) (lo : Nat)
  | le (x y : VarId)
  | field (x : VarId) (i hi : Nat)
  deriving Repr, DecidableEq, Inhabited

def testFacts : List Test → Facts
  | [] => []
  | .small x hi :: ts => .nat x :: .rng x 0 hi :: testFacts ts
  | .upto x hi :: ts => .rng x 0 hi :: testFacts ts
  | .least x lo :: ts => .rng x lo (2 ^ 63 - 1) :: testFacts ts
  | .le x y :: ts => .le x y 0 :: testFacts ts
  | .field x i hi :: ts => .fld x i hi :: testFacts ts

/-- Tests leave a pending bit in `2 * M`: is `x` immediate and at most `hi`,
    is the word of `x` at most `hi` or at least `lo`, is `x ≤ y`, is field `i` of `x` immediate and at most `hi`. -/
def testSteps (M : Nat) (t : Test) : List Instr :=
  let i8 : LNIRType := .scalar .i8
  let conj (a b : VarId) : List Instr :=
    [.op (2 * M + 1) (.scalar .i1) (.ule .i64) [a, b], .op (2 * M + 2) i8 (.zext .i1 .i8) [2 * M + 1],
     .op (2 * M) i8 (.band .i8) [2 * M, 2 * M + 2]]
  match t with
  | .small x hi =>
    .read (M + x) i64 "lean_native_rt_unbox" [x] :: .read (2 * M + 1) i8 "lean_native_rt_is_scalar" [x] ::
    .op (2 * M) i8 (.band .i8) [2 * M, 2 * M + 1] :: .lit (2 * M + 3) i64 (.word .i64 (BitVec.ofNat 64 hi)) ::
    conj (M + x) (2 * M + 3)
  | .upto x hi => .lit (2 * M + 3) i64 (.word .i64 (BitVec.ofNat 64 hi)) :: conj (M + x) (2 * M + 3)
  | .least x lo => .lit (2 * M + 3) i64 (.word .i64 (BitVec.ofNat 64 lo)) :: conj (2 * M + 3) (M + x)
  | .le x y => conj (M + x) (M + y)
  | .field x i hi =>
    .op (2 * M + 4) .obj (.projObj i) [x] :: .read (2 * M + 5) i64 "lean_native_rt_unbox" [2 * M + 4] ::
    .read (2 * M + 1) i8 "lean_native_rt_is_scalar" [2 * M + 4] ::
    .op (2 * M) i8 (.band .i8) [2 * M, 2 * M + 1] :: .lit (2 * M + 3) i64 (.word .i64 (BitVec.ofNat 64 hi)) ::
    conj (2 * M + 5) (2 * M + 3)

/-- `if every test holds then fast else slow`. -/
def branch (M : Nat) (ts : List Test) (fast slow : Code) : Code :=
  guarded (.lit (2 * M) (.scalar .i8) (.word .i8 1) :: ts.flatMap (testSteps M)) (2 * M) fast slow

/-- Tests in order: a relation may use the word of a variable tested before it. -/
def testsOk (M : Nat) (Γ : Facts) : List Test → Facts → Bool
  | [], _ => true
  | .small x hi :: ts, seen =>
    decide (x < M) && decide (hi < 2 ^ 63) && !isNat Γ x && !isNat seen x && testsOk M Γ ts (.nat x :: seen)
  | .upto x n :: ts, seen | .least x n :: ts, seen =>
    decide (n < 2 ^ 63) && (isNat Γ x || isNat seen x) && testsOk M Γ ts seen
  | .le x y :: ts, seen => isNat seen x && isNat seen y && testsOk M Γ ts seen
  | .field x _ hi :: ts, seen => decide (x < M) && decide (hi < 2 ^ 63) && testsOk M Γ ts seen

def natsOf : Facts → List VarId
  | [] => []
  | .nat x :: C => x :: natsOf C
  | _ :: C => natsOf C

/-- Word parameters of a join point, one per small `Nat` of its certificate. -/
def wordParams (M : Nat) (C : Facts) : List Param := (natsOf C).map fun x => { id := M + x, ty := i64 }

def pick (ps : List Param) (args : List VarId) (x : VarId) : VarId :=
  match (ps.zip args).find? (·.1.id == x) with
  | some (_, a) => a
  | none => x

def noDup : List VarId → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDup xs

/-- A certificate speaks about the parameters only, and never about a comparison outcome. -/
def certOk (M : Nat) (ps : List Param) (C : Facts) : Bool :=
  let ids := ps.map (·.id)
  noDup ids && ids.all (· < M) && noDup (natsOf C) && C.all fun
    | .nat x | .rng x .. | .fld x .. => ids.contains x
    | .le x y _ => ids.contains x && ids.contains y
    | .cmp .. => false

def jump (M : Nat) (Γ : Facts) (who : Option JoinPointId) (id : JoinPointId) (ps : List Param) (C : Facts)
    (args : List VarId) : Out Code :=
  if ps.length == args.length && args.all (· < M) then
    match missing Γ C (pick ps args) with
    | [] => .ok (.jmp id (args ++ (natsOf C).map (M + pick ps args ·)))
    | fs => .error (who, fs)
  else .error (who, [])

def keptParams (L : Loop) : List Param :=
  L.params.filter fun p => !L.dropped.contains p.id

def keptArgs (L : Loop) (args : List VarId) : List VarId :=
  (L.params.zip args).filterMap fun (p, a) => if L.dropped.contains p.id then none else some a

def jumpLoop (M : Nat) (Γ : Facts) (L : Loop) (args : List VarId) : Out Code :=
  if L.params.length == args.length && args.all (· < M) then
    match missing Γ L.cert (pick L.params args) with
    | [] => .ok (.jmp L.id (keptArgs L args ++ (natsOf L.cert).map (M + pick L.params args ·)))
    | fs => .error (none, fs)
  else .error (none, [])

def bound (M : Nat) (xs : List VarId) (k : Out Code) : Out Code :=
  if xs.all (· < M) then k else .error (none, [])

/-- The largest number the word `a` of type `s` can hold. -/
def top (Γ : Facts) (a : VarId) (s : ScalarTy) : Nat :=
  match rngOf Γ a with
  | some (_, h) => min h (2 ^ s.bits - 1)
  | none => 2 ^ s.bits - 1

/-- The rewrite of `d := f args`, with the facts it adds. -/
def callRule (M : Nat) (Γ : Facts) (d : VarId) (ty : LNIRType) (f : String) (args : List VarId) :
    Option Step :=
  match args with
  | [a, b] =>
    if a != d && b != d && isNat Γ a && isNat Γ b then
      match arith? f with
      | some op => (arith M Γ op d a b ty).map fun (e, fs) => (e, .nat d :: fs)
      | none =>
        (cmp? f).map fun op =>
          match decided Γ op.rel a b with
          | some t => (.letLit d ty (.word .i8 (if t then 1 else 0)), [.cmp d op.rel a b])
          | none => (fun k => .letOp (2 * M) (.scalar .i1) (cmpOp op .i64) [M + a, M + b]
              (.letOp d ty (.zext .i1 .i8) [2 * M] k), [.cmp d op.rel a b])
    else none
  | [a] =>
    if a == d then none else
    match ofNat.lookup f with
    | some s => if isNat Γ a then some (.letOp d ty (.trunc .i64 s) [M + a], []) else none
    | none =>
      match toNat.lookup f with
      | some s =>
        if top Γ a s < 2 ^ 63 then
          some (fun k => .letOp (M + d) i64 (.zext s .i64) [a] (finish M d ty k), [.nat d, .rng d 0 (top Γ a s)])
        else none
      | none => (sizes.lookup f).map fun hi =>
        (fun k => .call d ty f [a] (.call (M + d) i64 "lean_native_rt_unbox" [d] k), [.nat d, .rng d 0 hi])
  | _ => none

/-- The facts after the call of `f`, before those about its result. A call that `callRule` replaces leaves the heap
    alone, except one that returns a size: it is still made. -/
def after (M : Nat) (Γ : Facts) (d : VarId) (ty : LNIRType) (f : String) (args : List VarId) : Facts :=
  if (callRule M Γ d ty f args).isSome && (sizes.lookup f).isNone then Γ else calm Γ

/-- The rewrite of a primitive `d := op args`, with the facts it adds. -/
def opRule (M : Nat) (Γ : Facts) (d : VarId) (ty : LNIRType) (op : PrimOp) (args : List VarId) :
    Step :=
  let same (fs : Facts) : Step := (Code.letOp d ty op args, fs)
  let compare (c : Cmp) (a b : VarId) : Step :=
    if a == d || b == d then same [] else
    match decided Γ c.rel a b with
    | some t => (Code.letLit d ty (.word .i1 (if t then 1 else 0)), [Fact.cmp d c.rel a b])
    | none => same [.cmp d c.rel a b]
  match op, args with
  | .ult _, [a, b] => compare .lt a b
  | .ule _, [a, b] => compare .le a b
  | .eq _, [a, b] => compare .eq a b
  | .zext .., [a] => if a == d then same [] else same (carry a d (kill Γ d))
  | .box s, [a] =>
    if a == d then same [] else
    (fun k => .letOp d ty op args (.letOp (M + d) i64 (.zext s .i64) [a] k), [.nat d, .rng d 0 (2 ^ s.bits - 1)])
  | .unbox s, [a] => if isNat Γ a then (Code.letOp d ty (.trunc .i64 s) [M + a], []) else same []
  | .add s, [a, b] =>
    if a == d || b == d then same [] else
    match rngOf Γ a, rngOf Γ b with
    | some (la, ha), some (lb, hb) =>
      if ha + hb < 2 ^ s.bits then same [.rng d (la + lb) (ha + hb), .le a d lb, .le b d la] else same []
    | _, _ => same []
  | .urem _, [a, b] =>
    if a == d || b == d then same [] else
    match rngOf Γ a, rngOf Γ b with
    | some (_, ha), some (lb, hb) => if 0 < lb then same [.rng d 0 (min ha (hb - 1)), .le d b 1] else same []
    | _, _ => same []
  | .projObj i, [x] =>
    if x == d then same [] else
    match fieldOf Γ x i with
    | some hi => (fun k => .letOp d ty op args (.call (M + d) i64 "lean_native_rt_unbox" [d] k), [.nat d, .rng d 0 hi])
    | none => same []
  | _, _ => same []

def litRule (M : Nat) (d : VarId) (ty : LNIRType) (l : Lit) : Step :=
  match l with
  | .imm n =>
    if n < 2 ^ 63 then
      (fun k =>
        .letLit (M + d) i64 (.word .i64 (BitVec.ofNat 64 n))
          (if k.usesVar d then .letLit d ty l k else k),
       [.nat d, .rng d n n])
    else (.letLit d ty l, [])
  | .word s w => (.letLit d ty l, [.rng d (s.clamp w).toNat (s.clamp w).toNat])
  | .unit => (.letLit d ty l, [])

def isRet (d : VarId) : Code → Bool
  | .ret x => x == d
  | _ => false

def pushHeader (H : Header) (Δ : List Header) : List Header := H :: Δ.filter (·.id != H.id)

/-- The jump for `d := f args; ret d` when `f` is the function being compiled. -/
def tail? (cfg : Cfg) (Γ : Facts) (d : VarId) (f : String) (args : List VarId) (k : Code) : Option (Out Code) :=
  match cfg.loop with
  | some L => if f == L.fn && isRet d k then some (jumpLoop cfg.M Γ L args) else none
  | none => none

/-- The parameters that hold objects, in order. Only a variable that holds an object is tested: the C code of
    `is_scalar` looks at the lowest bit of whatever it gets. `ObjTypes.typed` makes the declared types true. -/
def objs (ps : List Param) : List VarId := (ps.map (·.id)).filter (objParams ps).contains

def loopIs (cfg : Cfg) (id : JoinPointId) : Bool :=
  match cfg.loop with
  | some L => L.id == id
  | none => false

/-- The tests the planner asks for on the variables just bound; `[]` for none. -/
def wanted (cfg : Cfg) (split : Bool) (Γ : Facts) (ds : List VarId) : List Test :=
  let ts := ds.filterMap fun d => (cfg.hints.lookup d).map fun hi => if isNat Γ d then .upto d hi else .small d hi
  if split && testsOk cfg.M Γ ts [] then ts else []

def certOf (cfg : Cfg) (split : Bool) (id : JoinPointId) : Facts :=
  match split, cfg.certs.find? (·.1 == id) with
  | true, some (_, C) => C
  | _, _ => []

/-- Continue with the tests the planner wants on `ds`; the untested arm runs no further tests. -/
def gate (cfg : Cfg) (split : Bool) (Γ : Facts) (ds : List VarId) (go : Bool → Facts → Out Code) : Out Code :=
  match wanted cfg split Γ ds with
  | [] => go split Γ
  | t :: ts => do
    return branch cfg.M (t :: ts) (← go split (testFacts (t :: ts) ++ Γ)) (← go false Γ)

mutual
def tr (cfg : Cfg) (split : Bool) (Δ : List Header) (Γ : Facts) : Code → Out Code
  | .letLit d ty l k => bound cfg.M [d] do
    let (e, fs) := litRule cfg.M d ty l
    return e (← tr cfg split Δ (fs ++ kill Γ d) k)
  | .letOp d ty op args k => bound cfg.M (d :: args) do
    let (e, fs) := opRule cfg.M Γ d ty op args
    return e (← gate cfg split (fs ++ kill Γ d) (if ty == .obj && !isFnAddr op then [d] else []) fun s Γ => tr cfg s Δ Γ k)
  | .alloc d t os ss k => bound cfg.M (d :: os ++ ss.map (·.1)) do
    return .alloc d t os ss (← tr cfg split Δ (kill (calm Γ) d) k)
  | .reuse d x t os ss k => bound cfg.M (d :: x :: os ++ ss.map (·.1)) do
    return .reuse d x t os ss (← tr cfg split Δ (kill (calm Γ) d) k)
  | .rcInc x n k => bound cfg.M [x] do
    if isNat Γ x then tr cfg split Δ Γ k else return .rcInc x n (← tr cfg split Δ (calm Γ) k)
  | .rcDec x n k => bound cfg.M [x] do
    if isNat Γ x then tr cfg split Δ Γ k else return .rcDec x n (← tr cfg split Δ (calm Γ) k)
  | .call d ty f args k => bound cfg.M (d :: args) <|
    let (e, fs) := (callRule cfg.M Γ d ty f args).getD (.call d ty f args, [])
    let plain : Out Code := do
      return e (← gate cfg split (fs ++ kill (after cfg.M Γ d ty f args) d) (if ty == .obj then [d] else []) fun s Γ => tr cfg s Δ Γ k)
    match tail? cfg Γ d f args k with
    | some (.ok c) => .ok c
    | some (.error e) => if cfg.strict && split then .error e else plain
    | none => plain
  | .cases x as df => bound cfg.M [x] do
    return .cases x (← trAlts cfg split Δ Γ x as) (← trOpt cfg split Δ Γ df)
  | .jp i ps body k =>
    let C := certOf cfg split i
    if certOk cfg.M ps C && !loopIs cfg i then do
      let Δ' := pushHeader ⟨i, ps, C⟩ Δ
      let body' ← gate cfg split (C ++ (ps.map (·.id)).foldl kill (calm Γ)) (objs ps) fun s Γ => tr cfg s Δ' Γ body
      return .jp i (ps ++ wordParams cfg.M C) body' (← tr cfg split Δ' Γ k)
    else .error (some i, [])
  | .jmp i args =>
    match Δ.find? (·.id == i) with
    | some H => jump cfg.M Γ (some i) i H.params H.cert args
    | none => .error (some i, [])
  | .guard c a b => bound cfg.M c.readVars do
    return .guard c (← tr cfg split Δ Γ a) (← tr cfg split Δ Γ b)
  | .ret x => bound cfg.M [x] (
    if cfg.boxRet && split && isNat Γ x then
      .ok (.call x .obj "lean_native_rt_box" [cfg.M + x] (.ret x))
    else .ok (.ret x))
  | .unreachable => .ok .unreachable

def trAlts (cfg : Cfg) (split : Bool) (Δ : List Header) (Γ : Facts) (x : VarId) :
    List (Alt Code) → Out (List (Alt Code))
  | [] => .ok []
  | .litAlt l b :: as => do
    return .litAlt l (← tr cfg split Δ (refine Γ x l Γ ++ Γ) b) :: (← trAlts cfg split Δ Γ x as)
  | .ctorAlt t os ss b :: as => do
    let ds := os ++ ss.map (·.1)
    let b' ← bound cfg.M ds (tr cfg split Δ (ds.foldl kill Γ) b)
    return .ctorAlt t os ss b' :: (← trAlts cfg split Δ Γ x as)

def trOpt (cfg : Cfg) (split : Bool) (Δ : List Header) (Γ : Facts) : Option Code → Out (Option Code)
  | none => .ok none
  | some c => do return some (← tr cfg split Δ Γ c)
end

/-- The planner's answer: names, run-time tests on the parameters, loop certificate. -/
structure Plan where
  cfg   : Cfg
  tests : List Test
  deriving Repr, Inhabited

/-- `d` as a loop with the certificate `L.cert`, entered from its parameters under the facts `Γ`. -/
def loopOf (cfg : Cfg) (split : Bool) (L : Loop) (Γ : Facts) (d : Decl) : Out Code := do
  let cfg := { cfg with loop := some L, boxRet := split && d.retTy == .obj }
  let body ← tr cfg split [] L.cert d.body
  if !(L.dropped.all fun x => (natsOf L.cert).contains x && !body.usesVar x) then .error (none, []) else
  let enter ← jumpLoop cfg.M Γ L (d.params.map (·.id))
  return .jp L.id (keptParams L ++ wordParams cfg.M L.cert) body enter

/-- The object fields that a body reads before it does anything else, of objects it does not bind there. A test
    on entry may read them too. -/
def heads : Code → List (VarId × Nat)
  | .letLit d _ _ k => (heads k).filter (·.1 != d)
  | .letOp d ty (.projObj i) [x] k => (if ty == .obj then [(x, i)] else []) ++ (heads k).filter (·.1 != d)
  | .letOp d _ _ _ k => (heads k).filter (·.1 != d)
  | _ => []

/-- The loop around the entry tests: the same parameters, no certificate. -/
def Loop.outer (L : Loop) : Loop := { L with id := L.id + 1, cert := [], dropped := [] }

/-- The fast loop as a join point of its own, so that it is entered at one place: a pass that looks for a loop
    finds it as it would without the outer loop, which LLVM leaves out of it too. -/
def Loop.shared (L : Loop) : Loop := { L with id := L.id + 2, dropped := [] }

/-- The settings for the slow arm: a returned call of itself jumps to the outer loop. -/
def Cfg.slow (cfg : Cfg) (L : Loop) : Cfg := { cfg with loop := some L.outer, boxRet := false }

/-- What the start of a round fixes about its variables. `(v, x, true)`: `v` is the parameter `x` as the round got it.
    `(v, x, false)`: `v` is a `Nat` not below it. -/
abbrev Ups := List (VarId × VarId × Bool)

def Ups.drop (U : Ups) (d : VarId) : Ups := U.filter (·.1 != d)
/-- `d` is bound to a copy of `v`. -/
def Ups.copy (U : Ups) (d v : VarId) : Ups := (U.filter (·.1 == v)).map (fun (_, x, e) => (d, x, e)) ++ U.drop d
/-- `d` is bound to a `Nat` not below any of `vs`. Without `eraseDups` a chain of sums would double the list with each link. -/
def Ups.above (U : Ups) (d : VarId) (vs : List VarId) : Ups :=
  ((U.filter fun u => vs.contains u.1).map fun (_, x, _) => (d, x, false)).eraseDups ++ U.drop d

/-- If the test fails for a round, does it fail for the next one too, where the parameter `x` is `arg x`? For the test of a
    field this asks for the same object only. If the round writes to the field the test may hold later, and then only the
    fast loop is missed. -/
def Test.stays (U : Ups) (arg : VarId → VarId) : Test → Bool
  | .small x _ | .upto x _ => U.any fun (v, y, _) => v == arg x && y == x
  | .least x _ | .field x _ _ => U.contains (arg x, x, true)
  | .le x y => U.any (fun (v, z, _) => v == arg x && z == x) && U.contains (arg y, y, true)

mutual
/-- Does each entry test that fails for a round fail for all later ones, on every path to a returned call of `fn`
    itself? Then the way back to the tests is of no use. `false` where this is not seen. Writes to a tested field are not
    looked for (`Test.stays`). -/
def stay (fn : String) (ps : List Param) (ts : List Test) (U : Ups) : Code → Bool
  | .letLit d _ _ k | .alloc d _ _ _ k | .reuse d _ _ _ _ k => stay fn ps ts (U.drop d) k
  | .letOp d _ .copy [x] k => stay fn ps ts (U.copy d x) k
  | .letOp d _ _ _ k => stay fn ps ts (U.drop d) k
  | .rcInc _ _ k | .rcDec _ _ k => stay fn ps ts U k
  | .call d _ f args k =>
    if f == fn && isRet d k then ts.all (·.stays U (pick ps args))
    else stay fn ps ts (if arith? f == some .add then U.above d args else U.drop d) k
  | .cases _ as df => stayAlts fn ps ts U as && stayOpt fn ps ts U df
  | .jp _ qs b k => stay fn ps ts (qs.foldl (fun U q => U.drop q.id) U) b && stay fn ps ts U k
  | .guard _ a b => stay fn ps ts U a && stay fn ps ts U b
  | .jmp .. | .ret _ | .unreachable => true

def stayAlts (fn : String) (ps : List Param) (ts : List Test) (U : Ups) : List (Alt Code) → Bool
  | [] => true
  | .litAlt _ b :: as => stay fn ps ts U b && stayAlts fn ps ts U as
  | .ctorAlt _ os ss b :: as =>
    stay fn ps ts ((os ++ ss.map (·.1)).foldl Ups.drop U) b && stayAlts fn ps ts U as

def stayOpt (fn : String) (ps : List Param) (ts : List Test) (U : Ups) : Option Code → Bool
  | none => true
  | some c => stay fn ps ts U c
end

/-- Rewrite a declaration by a plan: test the parameters, then run the fast code or the slow arm, which runs the original
    code. With a loop (`cfg.loop = some L`) each call of itself that the slow arm returns at once is a jump to a second copy
    of the tests, so the fast loop starts once all of them hold; only where `stay` accepts the body is the slow arm a loop of
    its own. Without one the calls stay.
    A call of itself can be left where it is not returned at once, and in the fast arm where the certificate may
    not hold for the next round. -/
def trDecl (p : Plan) (d : Decl) : Out Code :=
  let M := p.cfg.M
  let own (x : VarId) := (objParams d.params).contains x
  if !(testsOk M [] p.tests [] && p.tests.all fun | .small x _ => own x | .field x i _ => (heads d.body).contains (x, i) | _ => true) then .error (none, []) else
  match p.cfg.loop with
  | none => do
    let fast ← tr p.cfg true [] (testFacts p.tests) d.body
    if p.tests.isEmpty then return fast else return branch M p.tests fast (← tr p.cfg false [] [] d.body)
  | some L =>
    if L.fn == d.name && decide (L.params = d.params) && certOk M d.params L.cert then do
      if stay d.name d.params p.tests (d.params.map fun q => (q.id, q.id, true)) d.body then
        let fast ← loopOf p.cfg true L (testFacts p.tests) d
        return branch M p.tests fast (← loopOf p.cfg false { L with cert := [], dropped := [] } [] d)
      else
      let fast ← loopOf p.cfg true L L.cert d
      let enter ← jumpLoop M (testFacts p.tests) L.shared (d.params.map (·.id))
      let slow ← tr (p.cfg.slow L) false [] [] d.body
      let start ← jumpLoop M [] L.outer (d.params.map (·.id))
      return .jp L.shared.id (keptParams L.shared ++ wordParams M L.cert) fast (branch M p.tests enter
        (.jp L.outer.id (keptParams L.outer ++ wordParams M []) (branch M p.tests enter slow) start))
    else .error (none, [])

def runDecl (plan : Decl → Option Plan) (d : Decl) : Decl :=
  match plan d with
  | some p =>
    match trDecl p d with
    | .ok body => { d with body }
    | .error _ => d
  | none => d

def clear (m : Module) : Bool := m.decls.all fun d => !shims.contains d.name

/-- Every declaration rewritten. -/
def rewrite (plan : Decl → Option Plan) (m : Module) : Module := { m with decls := m.decls.map (runDecl plan) }

/-- What a body reads up to its first choice. In a loop this choice says whether a round follows. -/
def readFirst : Code → List VarId
  | .letLit _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .jp _ _ _ k => readFirst k
  | .letOp _ _ _ xs k | .call _ _ _ xs k => xs ++ readFirst k
  | .cases x _ _ => [x]
  | _ => []

mutual
/-- The calls in `c`, each with a mark for every argument: is it a literal of `c` or one of `lits`? -/
def litCalls (lits : List VarId) : Code → List (String × List Bool)
  | .letLit d _ _ k => litCalls (d :: lits) k
  | .call _ _ f xs k => (f, xs.map lits.contains) :: litCalls lits k
  | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => litCalls lits k
  | .cases _ as df => litCallsAlts lits as ++ litCallsOpt lits df
  | .jp _ _ a b | .guard _ a b => litCalls lits a ++ litCalls lits b
  | .jmp .. | .ret _ | .unreachable => []

def litCallsAlts (lits : List VarId) : List (Alt Code) → List (String × List Bool)
  | [] => []
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => litCalls lits b ++ litCallsAlts lits as

def litCallsOpt (lits : List VarId) : Option Code → List (String × List Bool)
  | none => []
  | some c => litCalls lits c
end

/-- The calls of `litCalls` in the whole module, without those of a function by itself. -/
def outerCalls (m : Module) : List (String × List Bool) :=
  m.decls.flatMap fun d => (litCalls [] d.body).filter (·.1 != d.name)

/-- Does one of the `calls` pass literals for all parameters that `d` reads up to its first choice? Then LLVM can know how
    many rounds follow, once it has copied the loop into this caller. -/
def counted (calls : List (String × List Bool)) (d : Decl) : Bool :=
  let first := (d.params.map (·.id)).map (readFirst d.body).contains
  first.contains true && calls.any fun (f, lits) => f == d.name && (first.zip lits).all fun (x, l) => !x || l

/-- The loop around the tests, which `Outline` moves to a function of its own where the loop is `counted`. What stays is
    small, and has one way into the fast loop: LLVM can copy it into the caller and count the rounds, if it decides to.
    Elsewhere the caller learns nothing from that, and has more to keep in registers, so the loop stays in `d`. -/
def site (calls : List (String × List Bool)) (d : Decl) (p : Option Plan) : Option JoinPointId :=
  match p.bind (·.cfg.loop) with
  | some L => if counted calls d then some L.outer.id else none
  | none => none

/-- The pass. `plan` is untrusted: `trDecl` checks all it uses. `typed` makes sure that a variable declared `.obj`,
    which `trDecl` may test, holds an object. The loop around the tests becomes a function of its own where `site` says so. -/
def runModule (plan : Decl → Option Plan) (m : Module) : Module :=
  if clear m && typed m then
    let calls := outerCalls m
    Outline.run (m.decls.map fun d => let p := plan d; (runDecl (fun _ => p) d, site calls d p)) m
  else m

end LeanNative.Transform.RangeSpec
