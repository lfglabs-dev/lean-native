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
  tails  : List (List VarId) := []
  jumps  : List (JoinPointId × List VarId) := []
  joins  : List (JoinPointId × List Param) := []
  ops    : Nat := 0
  size   : Nat := 0
  done   : Bool := false
  deriving Inhabited

def Scan.call (s : Scan) (d : VarId) (ty : LNIRType) (f : String) (args : List VarId) : Scan :=
  if (arith? f).isSome || (cmp? f).isSome then
    { s with
      nats := args.foldl (fun l x => if l.contains x then l else x :: l) s.nats, ops := s.ops + 1
      subs := match arith? f, args with | some .sub, [a, b] => (b, a) :: s.subs | _, _ => s.subs
      divs := match arith? f, args with | some .mod, [_, b] | some .div, [_, b] => b :: s.divs | _, _ => s.divs }
  else if (ofNat.lookup f).isSome then
    { s with nats := args.foldl (fun l x => if l.contains x then l else x :: l) s.nats, ops := s.ops + 1 }
  else if (toNat.lookup f).isSome || (sizes.lookup f).isSome then s
  else if f == "lean_native_rt_is_scalar" || f == "lean_native_rt_unbox" then { s with done := true }
  else if ty == .obj then { s with opaq := d :: s.opaq } else s

mutual
def scan (fn : String) (s : Scan) : Code → Scan
  | .letLit _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k =>
    scan fn { s with size := s.size + 1 } k
  | .letOp d ty _ _ k =>
    scan fn { s with size := s.size + 1, opaq := if ty == .obj then d :: s.opaq else s.opaq } k
  | .call d ty f args k =>
    let s := { s with size := s.size + 1 }
    if f == fn && isRet d k then { s with tails := args :: s.tails } else scan fn (s.call d ty f args) k
  | .cases _ as df => scanOpt fn (scanAlts fn { s with size := s.size + 1 } as) df
  | .jp i ps b k => scan fn (scan fn { s with size := s.size + 1, joins := (i, ps) :: s.joins } b) k
  | .jmp i args => { s with size := s.size + 1, jumps := (i, args) :: s.jumps }
  | .guard _ a b => scan fn (scan fn s a) b
  | .ret _ | .unreachable => { s with size := s.size + 1 }

def scanAlts (fn : String) (s : Scan) : List (Alt Code) → Scan
  | [] => s
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => scanAlts fn (scan fn s b) as

def scanOpt (fn : String) (s : Scan) : Option Code → Scan
  | none => s
  | some c => scan fn s c
end

/-- Values that flow into a wanted parameter are wanted too. -/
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
  xs.flatMap (fun x => .nat x :: [small, 2 ^ 32, 2 ^ 40, wide].map (.rng x 0 ·) ++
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
  (natsOf C).map (.small · small) ++ C.filterMap fun
    | .rng x 1 _ => if (natsOf C).contains x then some (.least x 1) else none
    | .le x y _ => if (natsOf C).contains x && (natsOf C).contains y then some (.le x y) else none
    | _ => none

def maxOps : Nat := 6
/-- Without a loop a test pays only if it serves several operations. -/
def minOps : Nat := 3
def maxSize : Nat := 256
/-- The pass copies the whole body, so it needs an operation on `Nat` in every `maxShare` instructions. -/
def maxShare : Nat := 16

def plan (d : Decl) : Option Plan :=
  let s := scan d.name {} d.body
  if s.done || s.ops == 0 || s.size > maxSize || s.size > maxShare * s.ops then none else
  let M := d.maxVar + 1
  let want := flow s d.params s.nats
  let hints := ((s.opaq.filter want.contains).take maxOps).map (·, small)
  let certs := s.joins.map fun (i, ps) => (i, guess s want ps)
  let own := d.params.filterMap fun p => if p.ty == .obj && want.contains p.id then some p.id else none
  let cfg : Cfg := { M, certs, hints, strict := true }
  if s.tails.isEmpty then
    if s.ops < minOps then none else
    settle d 64 { cfg, tests := own.map (.small · small) }
  else
    let start (hints : List (VarId × Nat)) : Option Plan :=
      let cert := guess s want d.params
      let loop : Loop := { fn := d.name, id := d.body.maxJp + 1, params := d.params, cert }
      settle d 64 { cfg := { cfg with loop, hints }, tests := loopTests cert }
    let certified (p : Plan) := match p.cfg.loop with | some L => natsOf L.cert | none => []
    let first := start hints
    let lost := match first with | some p => own.filter (!(certified p).contains ·) | none => own
    let sums := s.tails.flatMap fun args => (d.params.zip args).filterMap fun (p, a) =>
      if lost.contains p.id && !(d.params.any (·.id == a)) && !(hints.lookup a).isSome then some (a, wide) else none
    let best := if sums.isEmpty then first else match start (sums.eraseDups ++ hints) with
      | some p => if (certified p).length > ((first.map certified).getD []).length then some p else first
      | none => first
    best.map fun p => match p.cfg.loop with | some L => { p with tests := loopTests L.cert } | none => p

end LeanNative.Analysis.RangePlan
