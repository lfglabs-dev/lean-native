import LeanNative.Transform.RangeSpec

/-!
# Untrusted planner for `Transform.RangeSpec` (`LeanNative.Analysis.RangePlan`)

Guesses facts for the loop and for every join point, asks `trDecl` which of them a jump fails to
establish, removes those and asks again until none fails. Nothing here is trusted: a wrong guess costs
an optimization, not a result.
-/

namespace LeanNative.Analysis.RangePlan
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Analysis.RangeFacts LeanNative.Transform.RangeSpec

/-- Operands of `Nat` shims, results that need a test before use, tail-call and jump arguments. -/
structure Scan where
  nats   : List VarId := []
  opaq   : List VarId := []
  subs   : List (VarId × VarId) := []
  divs   : List VarId := []
  cmps   : List VarId := []
  tails  : List (List VarId) := []
  jumps  : List (JoinPointId × List VarId) := []
  joins  : List (JoinPointId × List Param) := []
  /-- `(d, x, i)`: `d` is field `i` of `x`. -/
  projs  : List (VarId × VarId × Nat) := []
  /-- `(d, x)`: `d` is a copy of `x`. An inner copy comes before the one it copies. -/
  copies : List (VarId × VarId) := []
  /-- Results that can be much smaller than an operand after one step: of `/`, `%` and `shrinks`, not of `-`. -/
  drops  : List VarId := []
  deriving Inhabited

/-- Other shims on `Nat` with a result that can be much smaller than an operand. -/
def shrinks : List String :=
  ["shiftr", "land", "lxor", "gcd", "log2"].map ("lean_native_rt_nat_" ++ ·)

def Scan.call (s : Scan) (d : VarId) (ty : LNIRType) (f : String) (args : List VarId) : Scan :=
  if (arith? f).isSome || (cmp? f).isSome then
    { s with
      nats := args.foldl (fun l x => if l.contains x then l else x :: l) s.nats
      subs := match arith? f, args with | some .sub, [a, b] => (b, a) :: s.subs | _, _ => s.subs
      cmps := if (cmp? f).isSome then args ++ s.cmps else s.cmps
      drops := match arith? f with | some .div | some .mod => d :: s.drops | _ => s.drops
      divs := match arith? f, args with | some .mod, [_, b] | some .div, [_, b] => b :: s.divs | _, _ => s.divs }
  else if (ofNat.lookup f).isSome then
    { s with nats := args.foldl (fun l x => if l.contains x then l else x :: l) s.nats }
  else if (toNat.lookup f).isSome || (sizes.lookup f).isSome then s
  else { s with
    opaq := if ty == .obj then d :: s.opaq else s.opaq
    drops := if shrinks.contains f then d :: s.drops else s.drops }

mutual
def scan (fn : String) (s : Scan) : Code → Scan
  | .letLit _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => scan fn s k
  | .letOp d ty op args k =>
    scan fn { s with
      opaq := if ty == .obj then d :: s.opaq else s.opaq
      projs := match op, args with | .projObj i, [x] => (d, x, i) :: s.projs | _, _ => s.projs
      copies := match op, args with | .copy, [x] => (d, x) :: s.copies | _, _ => s.copies } k
  | .call d ty f args k =>
    if f == fn && isRet d k then { s with tails := args :: s.tails } else scan fn (s.call d ty f args) k
  | .cases _ as df => scanOpt fn (scanAlts fn s as) df
  | .jp i ps b k => scan fn (scan fn { s with joins := (i, ps) :: s.joins } b) k
  | .jmp i args => { s with jumps := (i, args) :: s.jumps }
  | .guard _ a b => scan fn (scan fn s a) b
  | .ret _ | .unreachable => s

def scanAlts (fn : String) (s : Scan) : List (Alt Code) → Scan
  | [] => s
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => scanAlts fn (scan fn s b) as

def scanOpt (fn : String) (s : Scan) : Option Code → Scan
  | none => s
  | some c => scan fn s c
end

/-- Values that flow into a wanted parameter are wanted too. This goes over all jumps and returned calls three times. -/
def flow (s : Scan) (ps : List Param) (want : List VarId) : List VarId :=
  let add (ps : List Param) (args : List VarId) (w : List VarId) :=
    (ps.zip args).foldl (fun w (p, a) => if w.contains p.id && !w.contains a then a :: w else w) w
  let once (w : List VarId) :=
    s.jumps.foldl (fun w (i, args) => match s.joins.lookup i with | some ps => add ps args w | none => w)
      (s.tails.foldl (fun w args => add ps args w) w)
  once (once (once want))

/-- A size small enough that a product of two and a sum still fit. -/
def small : Nat := 2 ^ 31 - 1
def wide : Nat := 2 ^ 62

def guess (s : Scan) (want : List VarId) (ps : List Param) : Facts :=
  let xs := ps.filterMap fun p => if p.ty == .obj && want.contains p.id then some p.id else none
  xs.flatMap (fun x => .nat x :: [small, 2 ^ 32, 2 ^ 40, wide, 2 ^ 63 - 1].map (.rng x 0 ·) ++
      if s.divs.contains x then [.rng x 1 (2 ^ 63 - 1)] else []) ++
    s.subs.eraseDups.filterMap fun (a, b) => if a != b && xs.contains a && xs.contains b then some (.le a b 0) else none

/-- Drop what a jump fails to establish, until the plan is accepted. -/
def settle (d : Decl) : Nat → Plan → Option Plan
  | 0, _ => none
  | n + 1, p =>
    match trDecl p d with
    | .ok _ => some p
    | .error (_, []) => none
    | .error (none, fs) => settle d n { p with cfg := { p.cfg with
        loop := p.cfg.loop.map fun L => { L with cert := L.cert.filter (!fs.contains ·) } } }
    | .error (some i, fs) => settle d n { p with cfg := { p.cfg with
        certs := p.cfg.certs.map fun (j, C) => (j, if j == i then C.filter (!fs.contains ·) else C) } }

def loopTests (C : Facts) : List Test :=
  (natsOf C).map (fun x =>
    let hi := match rngOf C x with
      | some (_, h) => min h (2 ^ 63 - 1)
      | none => small
    .small x hi) ++ C.filterMap fun
    | .rng x 1 _ => if (natsOf C).contains x then some (.least x 1) else none
    | .le x y _ => if (natsOf C).contains x && (natsOf C).contains y then some (.le x y) else none
    | .fld x i hi => some (.field x i hi)
    | _ => none

/-- What decides whether a copy pays: instructions, operations on `Nat`, and whether some are done already. -/
structure Size where
  size : Nat := 0
  ops  : Nat := 0
  done : Bool := false
  deriving Repr, Inhabited

def isOp (f : String) : Bool := (arith? f).isSome || (cmp? f).isSome || (ofNat.lookup f).isSome

mutual
/-- Counts a body once, without the arms that a failed test on the byte `g` takes. -/
def measure (g : Option VarId) (s : Size) : Code → Size
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k =>
    measure g { s with size := s.size + 1 } k
  | .call _ _ f _ k =>
    measure g { size := s.size + 1, ops := if isOp f then s.ops + 1 else s.ops,
                done := s.done || f == "lean_native_rt_is_scalar" || f == "lean_native_rt_unbox" } k
  | .cases x as df =>
    let s := measureAlts g { s with size := s.size + 1 } as
    if g == some x then s else measureOpt g s df
  | .jp _ _ b k => measure g (measure g { s with size := s.size + 1 } b) k
  | .guard _ a b => measure g (measure g s a) b
  | .jmp .. | .ret _ | .unreachable => { s with size := s.size + 1 }

def measureAlts (g : Option VarId) (s : Size) : List (Alt Code) → Size
  | [] => s
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => measureAlts g (measure g s b) as

def measureOpt (g : Option VarId) (s : Size) : Option Code → Size
  | none => s
  | some c => measure g s c
end

/-- Read-only O(1) UTF-8 codepoint cursor/size runtime shims (excluding O(n) / allocating `utf8_set` and `utf8_extract`). -/
def cheapUtf8 (f : String) : Bool :=
  ["get", "get_fast", "next", "next_fast", "prev", "at_end", "byte_size"].any fun s =>
    f == "lean_native_rt_string_utf8_" ++ s

/-- Another function, which may well be a loop itself, or an O(n) operation on strings. Read-only O(1) UTF-8
    cursor/size primitives (`cheapUtf8`) and the other scalar/object shims are a few instructions, and a
    constant is a load; mutating/slicing `utf8_set` and `utf8_extract` remain costly. -/
def costly (f : String) : Bool :=
  if f.startsWith "lean_native_rt_" then
    f.startsWith "lean_native_rt_string_" && !cheapUtf8 f
  else !f.startsWith "__lnir_const_"

/-- A shim that loads or stores an array, `ByteArray`, or `FloatArray` element, or stores a UTF-8 string element. -/
def stores (f : String) : Bool :=
  f == "lean_native_rt_string_utf8_set" ||
    ["array_push", "array_set", "array_fset", "array_uset",
     "array_get", "array_get_borrowed", "array_fget", "array_fget_borrowed",
     "array_uget", "array_uget_borrowed"].any fun s =>
      f == "lean_native_rt_" ++ s || f == "lean_native_rt_byte_" ++ s || f == "lean_native_rt_float_" ++ s

mutual
/-- Whether `c` reaches a jump back to `target` (directly or through nested non-shadowing join points). -/
def reachesJp (target : JoinPointId) (js : List (JoinPointId × Bool)) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => reachesJp target js k
  | .cases _ as df => reachesJpAlts target js as || reachesJpOpt target js df
  | .jp i _ b k =>
    if i == target then reachesJp target js k
    else reachesJp target ((i, reachesJp target js b) :: js) k
  | .jmp i _ => i == target || (js.lookup i).getD false
  | .guard _ a b => reachesJp target js a || reachesJp target js b
  | .ret _ | .unreachable => false

def reachesJpAlts (target : JoinPointId) (js : List (JoinPointId × Bool)) : List (Alt Code) → Bool
  | [] => false
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => reachesJp target js b || reachesJpAlts target js as

def reachesJpOpt (target : JoinPointId) (js : List (JoinPointId × Bool)) : Option Code → Bool
  | none => false
  | some c => reachesJp target js c
end

mutual
/-- Whether `c` defines at least one cyclic join-point loop `.jp i _ b _` whose body reaches `.jmp i _`. -/
def hasCyclicJp : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => hasCyclicJp k
  | .cases _ as df => hasCyclicJpAlts as || hasCyclicJpOpt df
  | .jp i _ b k => reachesJp i [] b || hasCyclicJp b || hasCyclicJp k
  | .guard _ a b => hasCyclicJp a || hasCyclicJp b
  | .jmp .. | .ret _ | .unreachable => false

def hasCyclicJpAlts : List (Alt Code) → Bool
  | [] => false
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => hasCyclicJp b || hasCyclicJpAlts as

def hasCyclicJpOpt : Option Code → Bool
  | none => false
  | some c => hasCyclicJp c
end

/-- Does a path come back to the start of the loop (either a self-tail-call or a cyclic `.jp` latch), does such a path
    call a closure (`applies`) or allocate/reuse a constructor (`allocs`), how many costly calls does the longest one
    make, and does one load or store an element (`store`)? `self` and `work` look only at paths to a self-tail-call that do not go
    round an inner loop: is there one, and does one allocate or make a call that is not `cheap`? Allocating rounds still
    admit register-only (`Fact.fld`-free) plans because `RangeSpec.tr` clears heap field facts via `calm` across
    `.alloc`/`.reuse`. -/
structure Round where
  back    : Bool := false
  applies : Bool := false
  allocs  : Bool := false
  calls   : Nat := 0
  store   : Bool := false
  self    : Bool := false
  work    : Bool := false
  deriving Repr, Inhabited

/-- Arithmetic or a comparison on numbers that are not `Float`, a conversion between them, a size, or the read of a constant. -/
def cheap (f : String) : Bool :=
  (["nat_", "int_", "int32_", "int64_", "uint8_", "uint16_", "uint32_", "uint64_", "usize_"].any fun s =>
    f.startsWith ("lean_native_rt_" ++ s)) ||
  (sizes.lookup f).isSome || f == "lean_native_rt_array_size" || f == "lean_native_rt_sarray_size" ||
  f == "lean_native_rt_string_length" || f.startsWith "__lnir_const_"

def Round.or (a b : Round) : Round :=
  ⟨a.back || b.back, a.applies || b.applies, a.allocs || b.allocs, max a.calls b.calls, a.store || b.store,
    a.self || b.self, a.work || b.work⟩
def Round.payApply (r : Round) : Round := { r with applies := r.applies || r.back, work := r.work || r.self }
def Round.payAlloc (r : Round) : Round := { r with allocs := r.allocs || r.back, work := r.work || r.self }
def Round.spend (r : Round) (f : String) : Round :=
  if !r.back then r else { r with
    calls := if costly f then r.calls + 1 else r.calls
    store := r.store || stores f
    work := r.work || (r.self && !cheap f) }

mutual
def round (fn : String) (js : List (JoinPointId × Round)) : Code → Round
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => round fn js k
  | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k => (round fn js k).payAlloc
  | .call d _ f _ k =>
    if f == fn && isRet d k then { back := true, self := true }
    else if f.startsWith "lean_native_rt_apply" then (round fn js k).payApply else (round fn js k).spend f
  | .cases _ as df => (roundAlts fn js as).or (roundOpt fn js df)
  | .jp i _ b k =>
    let rb :=
      if reachesJp i [] b then
        round fn ((i, { back := true }) :: js) b
      else round fn js b
    round fn ((i, rb) :: js) k
  | .jmp i _ => (js.lookup i).getD {}
  | .guard _ a b => (round fn js a).or (round fn js b)
  | .ret _ | .unreachable => {}

def roundAlts (fn : String) (js : List (JoinPointId × Round)) : List (Alt Code) → Round
  | [] => {}
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => (round fn js b).or (roundAlts fn js as)

def roundOpt (fn : String) (js : List (JoinPointId × Round)) : Option Code → Round
  | none => {}
  | some c => round fn js c
end

/-- Is it of use to test again after a round `r` of the slow arm? Yes if there is a path to a self-tail-call past
    all inner loops and no such path does other work than `cheap` calls: often LLVM then finds a closed form for the fast loop,
    so that even a countdown from above `2 ^ 63` ends once it gets there. With other
    work `2 ^ 63` rounds mostly do not end in either form, and it is of use only if a parameter gets a value that can have
    become small at once, by `/`, `%` or one of `shrinks`, also through copies and join points. Other ways to a small value
    are not looked at: more arithmetic after these, a constant, another parameter, results of other functions and values read
    from memory. The way back to the tests is not free: it puts the fast loop into an outer loop, and on x86-64 `lower_bound`,
    `matmul` and `max_subarray` were slower with it. -/
def Scan.again (s : Scan) (r : Round) (ps : List Param) : Bool :=
  -- Until nothing new is found, each turn finds the argument for one more parameter, so this many follow a value through any chain.
  let turns := s.joins.foldl (fun n (_, ps) => n + ps.length) (ps.length + 1)
  let turn (w : List VarId) :=
    s.copies.foldl (fun w (d, x) => if w.contains d && !w.contains x then x :: w else w) (flow s ps w)
  (r.self && !r.work) || (!s.drops.isEmpty &&
    s.drops.any (Nat.repeat turn turns (ps.filterMap fun p => if p.ty == .obj then some p.id else none)).contains)

/-- Each list of tests inside the loop that is tried has at most this many: `plans` cuts it in `start`, through which
    every list goes. Without a limit the time to plan grows with the cube of their number. -/
def maxOps : Nat := 6
def maxSize : Nat := 256
/-- Instructions a plan may add for each `Nat` operation it removes from the path where all tests hold. -/
def maxGrowth : Nat := 40
/-- Operations a copy must remove for each costly call of a round. A round that loads or stores an element (`stores`)
    feeds or updates an inner per-element call, so its operations are the entry to the inner loop; any other round only passes the call on. -/
def perCall (r : Round) : Nat := if r.store then 3 else 8
/-- A test inside the loop goes if leaving it out saves at least this many instructions for each operation lost. -/
def perOp : Nat := 60

/-- Instructions the plan adds and operations it removes from the path where all tests hold. One instruction is not counted
    if the plan makes a loop: the head of the slow loop or of the loop around the tests, which only leads to code counted already. -/
def effect (before : Size) (p : Plan) (d : Decl) : Nat × Nat :=
  match trDecl p d with
  | .ok c => ((measure none {} c).size - before.size - (if p.cfg.loop.isSome then 1 else 0), before.ops - (measure (some (2 * p.cfg.M)) {} c).ops)
  | .error _ => (0, 0)

/-- Leave out groups of tests inside the loop, one group after the other. A group goes if it costs more code than it
    gives, or if it removes no more operations than it has tests: a test takes about as long as the check that an
    operation on `Nat` makes itself. -/
def trim (before : Size) (d : Decl) (start : List (VarId × Nat) → Option Plan) : List (List VarId) → Plan → Plan
  | [], p => p
  | g :: gs, p =>
    if !g.all fun x => (p.cfg.hints.lookup x).isSome then trim before d start gs p else
    match start (p.cfg.hints.filter fun h => !g.contains h.1) with
    | none => trim before d start gs p
    | some q =>
      let (add, gone) := effect before p d
      let (add', gone') := effect before q d
      let lost := gone - gone'
      trim before d start gs (if add' < add && (lost ≤ g.length || add' + perOp * lost ≤ add) then q else p)

/-- Each test alone, then each pair: two operands of one operation are of use only together. -/
def groups (xs : List VarId) : List (List VarId) :=
  xs.map ([·]) ++ xs.flatMap fun x => xs.filterMap fun y => if x < y then some [x, y] else none

/-- `(y, x, i)`: `y` is field `i` of the parameter `x`, which every round reads at its start and passes on
    unchanged. One test before the loop can stand for a test of `y` in each round. -/
def fixed (s : Scan) (want : List VarId) (d : Decl) : List (VarId × VarId × Nat) :=
  let hs := heads d.body
  s.projs.filter fun (y, x, i) => want.contains y && hs.contains (x, i) &&
    s.tails.all fun args => (d.params.zip args).all fun (p, a) => p.id != x || a == x

/-- Why a declaration gets no plan, in the order in which the planner tests. -/
inductive Kept where
  /-- It reads a tag or unboxes already. -/
  | done
  /-- It has no arithmetic or comparison on `Nat`s and no conversion of one to a word. -/
  | noOps
  /-- It has more than `maxSize` instructions. -/
  | size
  /-- A round of the loop makes too many costly calls for the operations on `Nat` that there are. -/
  | calls
  /-- It does not call itself in tail position. -/
  | noLoop
  /-- A round of the loop allocates or calls a closure. -/
  | round
  /-- No plan was found that hands a small `Nat` to the next round and removes enough operations for its size, for
  its tests inside the loop and for the costly calls of a round. -/
  | noGain

/-- Prune certified `.obj` loop parameters from `L` that are unused inside the specialized loop body. -/
def dropDeadLoopObjs (d : Decl) (p : Plan) : Plan :=
  match p.cfg.loop with
  | none => p
  | some L =>
    let allNats := natsOf L.cert
    if allNats.isEmpty then p else
    let cfg1 := { p.cfg with loop := some { L with dropped := allNats }, boxRet := d.retTy == .obj }
    match tr cfg1 true [] L.cert d.body with
    | .error _ => p
    | .ok body1 =>
      let cand := allNats.filter (!body1.usesVar ·)
      if cand.isEmpty then p else
      let p' := { p with cfg := { p.cfg with loop := some { L with dropped := cand } } }
      match trDecl p' d with
      | .ok _ => p'
      | .error _ => p

/-- Plans for `d`: first those that test the `fixed` fields before the loop, if no round allocates/reuses. In each
    group the plan that removes most comes first. Declarations without self-tail-calls receive either a zero-test flat /
    internal-`jp` plan or, when `hasCyclicJp d.body`, an entry-tested cyclic-`jp` plan carrying unboxed small `Nat`s. -/
def plans (before : Size) (d : Decl) : Except Kept (List Plan) :=
  let s := scan d.name {} d.body
  let r := round d.name [] d.body
  let M := d.maxVar + 1
  let want := flow s d.params s.nats
  let opaq := s.opaq.filter want.contains
  let certs := s.joins.map fun (i, ps) => (i, guess s want ps)
  let own := d.params.filterMap fun p => if p.ty == .obj && want.contains p.id then some p.id else none
  let cfg : Cfg := { M, certs, strict := true }
  let held := if r.allocs then [] else (fixed s want d).take maxOps
  if s.tails.isEmpty then
    let flat? := (settle d 64 { cfg, tests := [] }).filter fun p =>
      let (add, gone) := effect before p d
      0 < gone && add ≤ maxGrowth * gone
    if !hasCyclicJp d.body then
      match flat? with
      | some p => .ok [p]
      | none => .error .noLoop
    else if r.applies then
      match flat? with
      | some p => .ok [p]
      | none => .error .round
    else
      let jpGroup (held : List (VarId × VarId × Nat)) : List Plan :=
        let flds := (held.map fun (_, x, i) => Fact.fld x i small).eraseDups
        let baseCert := flds ++ guess s want d.params
        let hints := ((opaq.filter fun y => !held.any (·.1 == y)).take maxOps).map (·, small)
        let mkTests (dropXs : List VarId) : List Test :=
          loopTests (baseCert.filter fun
            | .nat x | .rng x _ _ => !dropXs.contains x
            | .le x y _ => !dropXs.contains x && !dropXs.contains y
            | _ => true)
        let startJp (dropXs : List VarId) (hs : List (VarId × Nat)) : Option Plan :=
          (settle d 64 { cfg := { cfg with hints := hs.take maxOps }, tests := mkTests dropXs }).filter fun p =>
            flds.all (fun f => p.tests.any fun | .field x i hi => f == .fld x i hi | _ => false) &&
              p.cfg.certs.any fun (_, C) => !(natsOf C).isEmpty
        let allJpOwn := s.joins.flatMap fun (_, ps) =>
          ps.filterMap fun p => if p.ty == .obj && want.contains p.id then some p.id else none
        let certifiedJp (p : Plan) := p.cfg.certs.flatMap fun (_, C) => natsOf C
        let sumsJp (first : Option Plan) (hs : List (VarId × Nat)) : Option Plan × List (VarId × Nat) :=
          let lost := match first with | some p => allJpOwn.filter (!(certifiedJp p).contains ·) | none => allJpOwn
          let extra := (s.jumps.flatMap fun (i, args) => match s.joins.lookup i with
            | some ps => (ps.zip args).filterMap fun (p, a) =>
              if lost.contains p.id && !(ps.any (·.id == a)) && !(d.params.any (·.id == a)) && !(hs.lookup a).isSome then
                some (a, wide)
              else none
            | none => []).eraseDups
          if extra.isEmpty then (first, hs) else
            let hs' := (extra ++ hs).take maxOps
            match startJp [] hs' with
            | some p =>
              if (certifiedJp p).length > ((first.map certifiedJp).getD []).length then (some p, hs') else (first, hs)
            | none => (first, hs)
        let pruneTests (hs : List (VarId × Nat)) (p0 : Plan) : Plan :=
          (natsOf baseCert).foldl (init := (p0, ([] : List VarId))) (fun (cur, dropped) x =>
            match startJp (x :: dropped) hs with
            | none => (cur, dropped)
            | some q =>
              let (add, gone) := effect before cur d
              let (add', gone') := effect before q d
              if gone' == gone && add' ≤ add then (q, x :: dropped) else (cur, dropped)) |>.1
        let raw :=
          if hints.isEmpty then [sumsJp (startJp [] []) [], (startJp [] [], [])]
          else [sumsJp (startJp [] hints) hints, sumsJp (startJp [] []) [], (startJp [] hints, hints), (startJp [] [], [])]
        let cands := raw.filterMap fun (po, hs) => po.map fun p =>
          let p' := pruneTests hs p
          trim before d (fun hs' => startJp [] hs') (groups (p'.cfg.hints.map (·.1))) p'
        cands
      let allJp := (if held.isEmpty then jpGroup [] else jpGroup held ++ jpGroup []) ++ flat?.toList
      if allJp.isEmpty then .error .noGain else .ok allJp
  else if r.applies then .error .round
  else
  let group (held : List (VarId × VarId × Nat)) : List Plan :=
    let flds := (held.map fun (_, x, i) => Fact.fld x i small).eraseDups
    let hints := ((opaq.filter fun y => !held.any (·.1 == y)).take maxOps).map (·, small)
    let again := s.again r d.params
    let startWith (bounds : List Nat) (hints : List (VarId × Nat)) : Option Plan :=
      let xs := d.params.filterMap fun p => if p.ty == .obj && want.contains p.id then some p.id else none
      let pGuess := xs.flatMap (fun x => .nat x :: bounds.map (.rng x 0 ·) ++
          if s.divs.contains x then [.rng x 1 (2 ^ 63 - 1)] else []) ++
        s.subs.eraseDups.filterMap fun (a, b) => if a != b && xs.contains a && xs.contains b then some (.le a b 0) else none
      let cert := flds ++ pGuess
      let loop : Loop := { fn := d.name, id := d.body.maxJp + 1, params := d.params, cert }
      (settle d 64 { cfg := { cfg with loop, hints := hints.take maxOps }, tests := loopTests cert, again }).filter fun p =>
        flds.all fun f => p.cfg.loop.any (·.cert.contains f)
    let start := startWith [small, 2 ^ 32, 2 ^ 40, wide, 2 ^ 63 - 1]
    let carried (p : Plan) := match p.cfg.loop with
      | some L => s.tails.any fun args => (d.params.zip args).any fun (q, a) => q.id != a && (natsOf L.cert).contains q.id
      | none => false
    let certified (p : Plan) := match p.cfg.loop with | some L => natsOf L.cert | none => []
    let base0 := start []
    let full? := if hints.isEmpty && !s.subs.isEmpty then
      (startWith [2 ^ 63 - 1] []).filter fun p =>
        match base0 with
        | some q => (certified p).length ≥ (certified q).length && (effect before p d).2 ≥ (effect before q d).2
        | none => true
    else none
    let sums (first : Option Plan) (hints : List (VarId × Nat)) : Option Plan :=
      let lost := match first with | some p => own.filter (!(certified p).contains ·) | none => own
      let sums := s.tails.flatMap fun args => (d.params.zip args).filterMap fun (p, a) =>
        if lost.contains p.id && !(d.params.any (·.id == a)) && !(hints.lookup a).isSome then some (a, wide) else none
      if sums.isEmpty then first else match start (sums.eraseDups ++ hints) with
        | some p => if (certified p).length > ((first.map certified).getD []).length then some p else first
        | none => first
    let final (p : Plan) : Plan := match p.cfg.loop with | some L => { p with tests := loopTests L.cert } | none => p
    let all := full? :: (if hints.isEmpty then [sums base0 []] else [sums (start hints) hints, sums base0 [], base0])
    let again (hints : List (VarId × Nat)) := ((start hints).map final).filter carried
    let trimmed (p : Plan) := trim before d again (groups (p.cfg.hints.map (·.1))) p
    -- A counter that stays small needs no test on the bound it is compared with.
    let counters := (s.tails.flatMap fun args => (d.params.zip args).filterMap fun (p, a) =>
      if s.cmps.contains p.id && !d.params.any (·.id == a) then some a else none).eraseDups
    let narrow (p : Plan) : Option Plan :=
      if counters.isEmpty || p.cfg.hints.isEmpty then none else
        (again (counters.map (·, small) ++ p.cfg.hints.filter (!counters.contains ·.1))).map trimmed
    let score (p : Plan) : Int := let (add, gone) := effect before p d; perOp * (gone - p.cfg.hints.length : Int) - add
    let best (p : Plan) : Plan :=
      let q := dropDeadLoopObjs d (trimmed p)
      match (narrow p).map (dropDeadLoopObjs d) with
      | some r => if score q < score r then r else q
      | none => q
    ((all.filterMap (·.map final)).filter carried).map best
  .ok (if held.isEmpty then group [] else group held ++ group [])

/-- Only a loop repays the test, and only if a round hands a small `Nat` to the next one, no round calls a
    closure (allocating rounds require at least 3 eliminated operations and suppress field-holding assumptions),
    the copy adds few instructions for each operation it removes, and it removes more than the tests inside the
    loop and the calls of a round weigh. -/
def choose (d : Decl) : Except Kept Plan :=
  let s := measure none {} d.body
  if s.done then .error .done
  else if s.ops == 0 then .error .noOps
  else if s.size > maxSize then .error .size
  else
  let r := round d.name [] d.body
  if s.ops < perCall r * r.calls then .error .calls else
  match plans s d with
  | .error why => .error why
  | .ok ps =>
    match ps.find? fun p =>
      let (add, gone) := effect s p d
      0 < gone && (!r.allocs || 3 ≤ gone) && add ≤ maxGrowth * gone &&
        2 * p.cfg.hints.length ≤ gone && perCall r * r.calls ≤ gone with
    | some p => .ok p
    | none => .error .noGain

def plan (d : Decl) : Option Plan := (choose d).toOption

theorem plan_eq (d : Decl) : plan d =
    let s := measure none {} d.body
    if s.done || s.ops == 0 || s.size > maxSize then none else
    let r := round d.name [] d.body
    if s.ops < perCall r * r.calls then none else
    ((plans s d).toOption.getD []).find? fun p =>
      let (add, gone) := effect s p d
      0 < gone && (!r.allocs || 3 ≤ gone) && add ≤ maxGrowth * gone &&
        2 * p.cfg.hints.length ≤ gone && perCall r * r.calls ≤ gone := by
  unfold plan choose
  dsimp only
  cases (measure none {} d.body).done <;> cases (measure none {} d.body).ops == 0 <;>
    by_cases h : (measure none {} d.body).size > maxSize <;> try simp [h, Except.toOption]
  by_cases h : (measure none {} d.body).ops < perCall (round d.name [] d.body) * (round d.name [] d.body).calls
  · simp [h]
  simp only [h, ↓reduceIte]
  cases plans (measure none {} d.body) d with
  | error => simp
  | ok ps =>
    simp only [Option.getD_some]
    cases List.find? _ ps <;> rfl

end LeanNative.Analysis.RangePlan
