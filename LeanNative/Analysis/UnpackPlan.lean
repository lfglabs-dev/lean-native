import LeanNative.Transform.UnpackLoops

/-!
# Which loops are unpacked (`LeanNative.Analysis.UnpackPlan`)

An untrusted search. It runs `emit` on the functions of a module, learns from each failure what objects a
recursive function is handed, and widens the shape until the new code of every worker fits its own calls. A loop for
which the new code shows no saved cell stays as it is.
-/

namespace LeanNative.Analysis.UnpackPlan

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.UnpackLoops

mutual
def sizeAlt : Alt Code → Nat
  | .ctorAlt _ _ _ b => size b
  | .litAlt _ b => size b
def sizeAlts : List (Alt Code) → Nat
  | [] => 0
  | a :: r => sizeAlt a + sizeAlts r + 1
def sizeOpt : Option Code → Nat
  | none => 0
  | some d => size d
def size : Code → Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => size k + 1
  | .cases _ as d => sizeAlts as + sizeOpt d + 1
  | .jp _ _ b k => size b + size k + 1
  | .guard _ a b => size a + size b + 1
  | .jmp .. | .ret _ | .unreachable => 1
end

/-- What is known of a join point: whether taking each parameter apart is of use. -/
abbrev Joins := List (JoinPointId × List Bool)

mutual
def takenAlts (good : String → Bool) (K : Bool) (J : Joins) : List (Alt Code) → List VarId
  | [] => []
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => taken good K J b ++ takenAlts good K J r
def takenOpt (good : String → Bool) (K : Bool) (J : Joins) : Option Code → List VarId
  | none => []
  | some d => taken good K J d
/-- The objects that are taken apart again in code we see. -/
def taken (good : String → Bool) (K : Bool) (J : Joins) : Code → List VarId
  | .letLit _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .reuse _ _ _ _ _ k => taken good K J k
  | .letOp _ _ op as k =>
    let r := taken good K J k
    match op with | .projObj _ | .projScalar .. | .ctorTag | .isShared => as ++ r | _ => r
  | .alloc d _ os _ k => let r := taken good K J k; if r.contains d then os ++ r else r
  | .call _ _ f as k =>
    let r := taken good K J k
    if good f then as ++ r else if f == setter then as.take 1 ++ r else r
  | .cases y as d => y :: (takenAlts good K J as ++ takenOpt good K J d)
  | .jp i ps b k =>
    let r := taken good K J b
    r ++ taken good K ((i, ps.map fun p => r.contains p.id) :: J) k
  | .guard _ a b => taken good K J a ++ taken good K J b
  | .jmp i as => match J.lookup i with
    | some fs => ((as.zip fs).filter (·.2)).map (·.1)
    | none => as
  | .ret y => if K then [y] else []
  | .unreachable => []
end

mutual
def dropsAlts (x : VarId) : List (Alt Code) → Bool
  | [] => false
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => drops x b || dropsAlts x r
def dropsOpt (x : VarId) : Option Code → Bool
  | none => false
  | some d => drops x d
/-- Whether a path of the code gives back a reference to `x`. -/
def drops (x : VarId) : Code → Bool
  | .rcDec y _ k => x == y || drops x k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .call _ _ _ _ k => drops x k
  | .cases _ as d => dropsAlts x as || dropsOpt x d
  | .jp _ _ b k | .guard _ b k => drops x b || drops x k
  | .jmp .. | .ret _ | .unreachable => false
end

/-- Whether an object `x` that was just built is taken apart again, or dropped on a path that does not need it. -/
def useful (good : String → Bool) (K : Bool) (J : Joins) (k : Code) (x : VarId) : Bool := drops x k || (taken good K J k).contains x

mutual
def plainAlts : List (Alt Code) → Bool
  | [] => true
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => plain b && plainAlts r
def plainOpt : Option Code → Bool
  | none => true
  | some d => plain d
/-- No jump, and no call of a function of the module. -/
def plain : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => plain k
  | .call .. | .jp .. | .jmp .. | .guard .. | .unreachable => false
  | .cases _ as d => plainAlts as && plainOpt d
  | .ret _ => true
end

mutual
def retTyAlts (own : LNIRType) (tys : List (VarId × LNIRType)) (dflt : LNIRType) : List (Alt Code) → LNIRType
  | [] => dflt
  | .ctorAlt _ _ _ b :: _ | .litAlt _ b :: _ => retTy own tys b
def retTyOpt (own : LNIRType) (tys : List (VarId × LNIRType)) : Option Code → LNIRType
  | none => own
  | some d => retTy own tys d
/-- The type of what `k` returns, if the binding of that variable is seen. -/
def retTy (own : LNIRType) (tys : List (VarId × LNIRType)) : Code → LNIRType
  | .letLit x t _ k | .letOp x t _ _ k | .call x t _ _ k => retTy own ((x, t) :: tys) k
  | .alloc x _ _ _ k | .reuse x _ _ _ _ k => retTy own ((x, .obj) :: tys) k
  | .rcInc _ _ k | .rcDec _ _ k | .jp _ _ _ k | .guard _ _ k => retTy own tys k
  | .cases _ as d => retTyAlts own tys (retTyOpt own tys d) as
  | .ret x => (tys.lookup x).getD own
  | .jmp .. | .unreachable => own
end

def fuse (x : VarId) (k : Code) (env : List VarId) : Option (List VarId) :=
  if plain k && size k ≤ 40 && useful (fun _ => false) false [] k x then
    let xs := env.filter fun y => y != x && k.usesVar y
    if xs.length ≤ 4 then some xs else none
  else none

mutual
def flagsAlts (i : Option JoinPointId) : List (Alt Code) → List (List VarId)
  | [] => []
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => flags i b ++ flagsAlts i r
def flagsOpt (i : Option JoinPointId) : Option Code → List (List VarId)
  | none => []
  | some d => flags i d
/-- The arguments of every jump to `i`; for `none`, the variables that say whether an object is shared. -/
def flags (i : Option JoinPointId) : Code → List (List VarId)
  | .letOp x _ .isShared _ k => if i.isNone then [x] :: flags i k else flags i k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => flags i k
  | .cases _ as d => flagsAlts i as ++ flagsOpt i d
  | .jp _ _ b k | .guard _ b k => flags i b ++ flags i k
  | .jmp j as => if i == some j then [as] else []
  | .ret _ | .unreachable => []
end

/-- The parameters that every jump gives such a variable. -/
def flagParams (sh : List VarId) (ps : List Param) (jumps : List (List VarId)) : List VarId :=
  if jumps.isEmpty then [] else
  (ps.zipIdx.filter fun (_, n) => jumps.all fun as => as[n]?.any sh.contains).map (·.1.id)

/-- What a path to a jump knows: virtual objects, literals, and variables that say whether an object is shared. -/
structure Known where
  virt : VarId → Bool
  lits : List VarId := []
  rc   : List VarId := []

def Known.none (N : Known) : Known := { N with virt := fun _ => false }

mutual
def handedAlts (good : String → Bool) (i : JoinPointId) (N : Known) : List (Alt Code) → List (List Bool)
  | [] => []
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => handed good i N b ++ handedAlts good i N r
/-- Without the branch for a shared object. -/
def handedOwn (good : String → Bool) (i : JoinPointId) (N : Known) : List (Alt Code) → List (List Bool)
  | [] => []
  | .ctorAlt _ _ _ b :: r => handed good i N b ++ handedOwn good i N r
  | .litAlt (.word _ v) b :: r => (if v.toNat == 0 then handed good i N b else []) ++ handedOwn good i N r
  | .litAlt _ b :: r => handed good i N b ++ handedOwn good i N r
def handedOpt (good : String → Bool) (i : JoinPointId) (N : Known) : Option Code → List (List Bool)
  | none => []
  | some d => handed good i N d
/-- For every jump to `i`: which arguments are virtual objects or literals there. A call that stays builds every object.
    A jump from a branch for a shared object does not count: what is built there is a copy, and such paths are rare. -/
def handed (good : String → Bool) (i : JoinPointId) (N : Known) : Code → List (List Bool)
  | .letLit x _ _ k => handed good i { N with lits := x :: N.lits } k
  | .alloc x _ _ _ k => handed good i { N with virt := fun y => y == x || N.virt y } k
  | .letOp x _ op _ k => handed good i (if op == .isShared then { N with rc := x :: N.rc } else N) k
  | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => handed good i N k
  | .call x _ f _ k =>
    if good f then handed good i { N with virt := (· == x) } k else if f == setter then handed good i N k else handed good i N.none k
  | .cases x as d =>
    if N.rc.contains x then
      let own := handedOwn good i N as
      if own.isEmpty then handedOpt good i N d else own
    else handedAlts good i N as ++ handedOpt good i N d
  | .jp j ps b k =>
    handed good i { N.none with rc := flagParams N.rc ps (flags (some j) k) ++ N.rc } b ++ (if i == j then [] else handed good i N k)
  | .guard _ a b => handed good i N a ++ handed good i N b
  | .jmp j as => if i == j then [as.map fun a => N.virt a || N.lits.contains a] else []
  | .ret _ | .unreachable => []
end

/-- A body worth more than a few operations, and no jump hands it a virtual object or a literal that it takes apart. -/
def share (good : String → Bool) (K : Bool) (J : Joins) (virt : VarId → Bool) (i : JoinPointId) (ps : List Param)
    (body k : Code) : Bool :=
  3 < size body &&
    let r := taken good K J body
    let want := ps.map fun p => r.contains p.id
    !want.contains true || (handed good i { virt } k).all fun as => (want.zip as).all fun (a, b) => !(a && b)

mutual
def staysAlts (good : String → Bool) : List (Alt Code) → Bool
  | [] => false
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => stays good b || staysAlts good r
def staysOpt (good : String → Bool) : Option Code → Bool
  | none => false
  | some d => stays good d
/-- Whether a call that stays may follow. -/
def stays (good : String → Bool) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => stays good k
  | .call _ _ f _ k => !(good f || f == setter) || stays good k
  | .cases _ as d => staysAlts good as || staysOpt good d
  | .jp _ _ b k | .guard _ b k => stays good b || stays good k
  | .jmp .. | .ret _ | .unreachable => false
end

/-- The object `v` dies here, a virtual object still has it as a field, and a call follows that needs all objects. -/
def early (good : String → Bool) (s : Cells) (v : SV) (m : Nat) (k : Code) : Bool :=
  match v with
  | .cell c => (match s.get c with
      | some (.virt rc _ _ _) => rc == m
      | _ => false) &&
    s.any (fun (_, o) => match o with
      | .virt _ _ os _ => os.contains v
      | .real _ => false) && stays good k
  | _ => false

/-- The instructions of `f` with those of what it calls, if it does not reach itself. -/
def expanded (m : Module) : Nat → String → Option Nat
  | 0, _ => none
  | n + 1, f => match m.findDecl? f with
    | none => some 0
    | some d => if d.recursive || d.body.callees.contains f then some 0 else
      d.body.callees.foldl (fun a g => do return (← a) + (← expanded m n g)) (some (size d.body))

def planOf (guards : Nat) (m : Module) (workers : List Worker) (wanted : List String) (plain : List String := []) : Plan :=
  let calls (d : Decl) (fs : List String) := d.body.callees.any fs.contains
  let rec_ := (m.decls.filter fun d => d.body.callees.contains d.name).map (·.name)
  let once (f : String) := (m.decls.flatMap fun d => if d.name == f ++ "___boxed" then [] else d.body.callees).count f == 1
  let inline := (m.decls.filter fun d => !d.recursive && !rec_.contains d.name &&
    let most := if once d.name then 480 else 160
    size d.body ≤ most / 2 && (expanded m 6 d.name).any (· ≤ most)).map (·.name)
  let good f := wanted.contains f || inline.contains f || workers.any (·.fn == f)
  { workers, inline, wanted, fuse, guards, plain, share := share good, early := early good, keep := fun K J k x => useful good K J k x,
    decls := (m.decls.filter fun d => calls d (wanted ++ workers.map (·.fn))).map (·.name) }

instance : Inhabited Plan := ⟨{}⟩

mutual
def cellsOf : Pat → Nat
  | .any _ => 0
  | .cell _ ps _ => 1 + cells ps
def cells : List Pat → Nat
  | [] => 0
  | p :: r => cellsOf p + cells r
end

/-- Workers with more cells come first. -/
def insertWorker (w : Worker) : List Worker → List Worker
  | [] => [w]
  | x :: r => if cells x.pats < cells w.pats then w :: x :: r else x :: insertWorker w r

/-- Whether `k` calls `f`, directly or through a function that is copied into it. -/
def calls (m : Module) (P : Plan) (f : String) (k : Code) : Bool :=
  k.callees.any fun g => g == f || (P.inline.contains g && (m.findDecl? g).any (·.body.callees.contains f))

/-- `done` are the workers and functions whose new code is known to fit, and whether that code calls a worker. What
    changes for the loop `f` concerns only the code that calls `f`. A function for which this fails is tried again as one of `plain`. -/
def search (guards : Nat) (m : Module) : Nat → List Worker → List String → (plain : List String := []) → (done : List (String × Bool) := []) → Plan
  | 0, _, _, _, _ => { limit := 0 }
  | rounds + 1, workers, wanted, plain, done => Id.run do
  let P := planOf guards m workers wanted plain
  let without (f : String) (done : List (String × Bool)) := done.filter fun (x, _) =>
    match workers.find? (·.name == x) with
    | some w => !(m.findDecl? w.fn).any (calls m P f ·.body) && !w.tail.any (calls m P f ·.k)
    | none => !(m.findDecl? x).any (calls m P f ·.body)
  -- without the workers of the loop `f`, which is tried again or given up
  let fail (f : String) (workers : List Worker) (done : List (String × Bool)) : Plan :=
    let again := 0 < guards && !plain.contains f
    search guards m rounds workers (if again then wanted else wanted.filter (· != f)) (if again then f :: plain else plain)
      (without f (done.filter (·.1 != f)))
  let miss (f : String) (ps : List Pat) (tail : Option Tail) (done : List (String × Bool)) : Plan := Id.run do
    let some d := m.findDecl? f | return default
    let ps := List.zipWith (fun p t => match p with | .any _ => .any t | p => p) ps (d.params.map (·.ty))
    let own := workers.filter (·.fn == f)
    if own.length ≥ 4 then return fail f (if 0 < guards && !plain.contains f then workers.filter (·.fn != f) else workers) done
    let retTy := tail.map fun t => retTy .obj [] t.k
    let w : Worker := { name := s!"{f}._unpacked{own.length}", fn := f, pats := ps, tail, retTy }
    search guards m rounds (insertWorker w workers) wanted plain (without f done)
  let mut done := done
  for w in workers do
    if done.any (·.1 == w.name) then continue
    match workerDecl P m w with
    | .ok _ => done := (w.name, true) :: done
    | .error .stop =>
      return fail w.fn (workers.filter (·.fn != w.fn)) done
    | .error (.shape f ps t) => return miss f ps t done
  for d in m.decls do
    if P.decls.contains d.name && !done.any (·.1 == d.name) then
      match emit P m.decls fuel (P.start d.name) (d.maxVar + 1) [] (d.params.map fun p => (p.id, .var p.id)) [] [] d.body with
      | .error (.shape f ps t) => return miss f ps t done
      | .ok (body, _) => done := (d.name, body.callees.any fun f => P.workers.any (·.name == f)) :: done
      | _ =>
        if 0 < guards && !plain.contains d.name then return search guards m rounds workers wanted (d.name :: plain) done
        done := (d.name, false) :: done
  -- a function that calls no worker stays as it is: later stages know loops by the numbers of their variables
  let changed := P.decls.filter fun f => done.lookup f == some true
  return { P with decls := changed, workers := if changed.isEmpty then [] else P.workers }

/-! ## Whether a loop saves cells

The later stages reuse many cells in place, so they decide what a loop costs. `gain` runs them on the old and on the new
code and counts the `alloc`s that are left on the paths of one round. Objects are taken to be unshared, which is what a
loop that updates its own state sees. This is an estimate, not a proof: it decides only which plan is used. -/

/-- The fewest and the most fresh cells on the paths that end where we ask; `none` if there is no such path. -/
abbrev Cost := Option (Nat × Nat)

def Cost.or : Cost → Cost → Cost
  | none, b => b
  | a, none => a
  | some (a, b), some (c, d) => some (min a c, max b d)

structure Ends where
  /-- Calls that end a round. -/
  loop : String → Bool
  /-- Whether a path may end with `ret`. -/
  ret  : Bool
  /-- What a call of another function costs. -/
  call : String → Nat × Nat

mutual
def costAlts (E : Ends) (sh : List VarId) (J : List (JoinPointId × Cost)) : List (Alt Code) → Cost
  | [] => none
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => (cost E sh J b).or (costAlts E sh J r)
/-- The branch for an object that is not shared. -/
def costUnshared (E : Ends) (sh : List VarId) (J : List (JoinPointId × Cost)) (dflt : Cost) : List (Alt Code) → Cost
  | [] => dflt
  | .litAlt (.word _ v) b :: r => if v.toNat == 0 then cost E sh J b else costUnshared E sh J dflt r
  | _ :: r => costUnshared E sh J dflt r
def costOpt (E : Ends) (sh : List VarId) (J : List (JoinPointId × Cost)) : Option Code → Cost
  | none => none
  | some d => cost E sh J d
def cost (E : Ends) (sh : List VarId) (J : List (JoinPointId × Cost)) : Code → Cost
  -- the test of `UnpackLoops.small`: operands are taken to be small
  | .letOp _ _ (.band _) _ (.cases _ [.litAlt (.word _ 1) b] (some _)) => cost E sh J b
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => cost E sh J k
  | .alloc _ _ _ _ k => (cost E sh J k).map fun (a, b) => (a + 1, b + 1)
  | .call _ _ f _ k =>
    if E.loop f then some (0, 0) else (cost E sh J k).map fun (a, b) => (a + (E.call f).1, b + (E.call f).2)
  | .cases x as d => if sh.contains x then costUnshared E sh J (costOpt E sh J d) as else (costAlts E sh J as).or (costOpt E sh J d)
  -- a jump back to a join point is a round too
  | .jp i ps b k =>
    cost E sh ((i, cost E (flagParams sh ps (flags (some i) k) ++ sh) ((i, if E.ret then none else some (0, 0)) :: J) b) :: J) k
  | .guard _ a b => (cost E sh J a).or (cost E sh J b)
  | .jmp i _ => (J.lookup i).join
  | .ret _ => if E.ret then some (0, 0) else none
  | .unreachable => none
end

/-- What one call of a function costs. A recursive function counts as free, before and after. -/
def callCost (m : Module) : Nat → String → Nat × Nat
  | 0, _ => (0, 0)
  | n + 1, f => match m.findDecl? f with
    | some d => if d.recursive then (0, 0) else (cost ⟨fun _ => false, true, callCost m n⟩ (flags none d.body).flatten [] d.body).getD (0, 0)
    | none => (0, 0)

/-- What one round of `f` costs; `loop` are the calls that start the next round. -/
def roundCost (m : Module) (loop : String → Bool) (f : String) : Cost :=
  (m.findDecl? f).bind fun d => cost ⟨loop, false, callCost m 4⟩ (flags none d.body).flatten [] d.body

/-- The workers of one loop that `seen` leads to. -/
def reach (ws : List Worker) (m : Module) : Nat → List String → List String
  | 0, seen => seen
  | n + 1, seen =>
    let more := ws.filter fun w => !seen.contains w.name && seen.any fun f =>
      (m.findDecl? f).any (·.body.callees.contains w.name)
    if more.isEmpty then seen else reach ws m n (more.map (·.name) ++ seen)

/-- Whether, by the fewest and the most cells on the paths of a round, the new code of the loop `f` costs no more than the
    old code, and whether the sum of the two is smaller in every worker that can run more than once. Single paths between the
    two are not compared. `old` and `new` are the modules after the later stages, `m` is the new module
    before them. -/
def gain (old new m : Module) (P : Plan) (f : String) : Bool :=
  let oldRound := roundCost old (· == f) f
  let own := P.workers.filter (·.fn == f)
  let again (w : Worker) : Bool := own.any fun v =>
    (m.findDecl? v.name).any (·.body.callees.contains w.name) && (reach own m own.length [w.name]).contains v.name
  let closedCost (fn : String) : Cost :=
    (new.findDecl? fn).bind fun d =>
      if d.body.callees.any (fun g => own.any (·.name == g)) then none
      else cost ⟨fun _ => false, true, callCost new 4⟩ (flags none d.body).flatten [] d.body
  let rounds := own.map fun w =>
    (roundCost new (fun g => own.any (·.name == g)) w.name, closedCost w.name, again w)
  -- the first round, if it runs in the old loop
  let first (a b : Nat) : Bool := match roundCost new (fun g => g == f || own.any (·.name == g)) f with
    | some (c, d) => c ≤ a && d ≤ b
    | none => true
  match oldRound with
  | none => false
  | some (a, b) => rounds.any (·.2.2) && first a b && rounds.all fun
    | (some (c, d), _, again) => c ≤ a && d ≤ b && (!again || c + d < a + b)
    | (none, some (c, d), true) => c ≤ a && d ≤ b && c + d < a + b
    | (none, _, again) => !again

/-! ## Whether a loop keeps its constant stack

The lowering writes `musttail` before a self call whose result is returned at once. It does so too if only code without an
LLVM instruction stands between, such as a literal, so a call that is not of the first form may or may not need stack. The
later stages can remove all code after a call, in the old function and not in the new one, so we look at what they leave. -/

mutual
def endsAlts : List (Alt Code) → List (String × Bool)
  | [] => []
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => ends b ++ endsAlts r
def endsOpt : Option Code → List (String × Bool)
  | none => []
  | some d => ends d
/-- Every call, with whether its result is returned at once. -/
def ends : Code → List (String × Bool)
  | .call x _ f _ (.ret y) => [(f, x == y)]
  | .call _ _ f _ k => (f, false) :: ends k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => ends k
  | .cases _ as d => endsAlts as ++ endsOpt d
  | .jp _ _ a b | .guard _ a b => ends a ++ ends b
  | .jmp .. | .ret _ | .unreachable => []
end

/-- The functions of `new` that may need stack for a round where those of `old` needed none: `new` changes or adds them, and
    one of their calls leads back to them and is not a self call whose result is returned at once. An address that is taken
    counts as such a call. A cycle without these functions is in `old` too, call for call: on a cycle through several
    functions each has such a call, so all of them are as before. `old` and `new` are the modules after the later stages. -/
def losesStack (old new : Module) : List String :=
  let all := new.decls.map fun d => (d, ends d.body ++ (ThreadRules.takenAddrs d.body).map (·, false))
  let edges := (all.flatMap fun (d, cs) => cs.map fun c => (d.name, c.1)).eraseDups
  (all.filter fun (d, cs) => !old.decls.contains d &&
    cs.any fun (g, atOnce) => !(g == d.name && atOnce) && (leadsTo edges edges.length [g]).contains d.name).map (·.1.name)

/-- The plan without the workers that nobody reaches. The old code of a loop starts a worker only where no other function
    does: its first round then runs in the old code. -/
def prune (P : Plan) (m : Module) : Plan :=
  let starts (f loop : String) : Bool := (m.findDecl? f).any fun d =>
    P.workers.any fun w => w.fn == loop && d.body.callees.contains w.name
  let decls := P.decls.filter fun f => P.workers.any fun w =>
    starts f w.fn && (w.fn != f || P.decls.all fun g => g == f || !starts g f)
  let seen := reach P.workers m P.workers.length decls
  { P with decls, wanted := [], workers := P.workers.filter fun w => seen.contains w.name }

/-- Searches again without the loops that show no gain or would need more stack; first each of them is tried again as one of `plain`. -/
def settle (guards : Nat) (later : Module → Module) (m : Module) : Nat → List String → (plain : List String := []) → Plan
  | 0, _, _ => {}
  | n + 1, wanted, plain =>
    let P := search guards m 200 [] wanted plain
    if P.workers.isEmpty then P else
    match build P m with
    | none => {}
    | some m' =>
      let P := prune P m'
      match build P m with
      | none => {}
      | some m' =>
        let old := later m
        let new := later m'
        let lost := losesStack old new
        let loops := (P.workers.map (·.fn)).eraseDups
        -- the loops that are at fault themselves; if there are none, those that such a function leads to; then all
        let own := loops.filter fun f => lost.contains f || P.workers.any (fun w => w.fn == f && lost.contains w.name) ||
          !(gain old new m' P f && stackKept { P with workers := P.workers.filter (·.fn == f) } m m')
        let from' := leadsTo (callsOf m') m'.decls.length lost
        let started := loops.filter fun f => P.workers.any fun w => w.fn == f && from'.contains w.name
        if own.isEmpty && lost.isEmpty then P else
          let bad := if !own.isEmpty then own else if !started.isEmpty then started else loops
          let again := if guards == 0 then [] else bad.filter (!P.plain.contains ·)
          if again.isEmpty then settle guards later m n (wanted.filter fun f => !bad.contains f) P.plain
          else settle guards later m n wanted (again ++ P.plain)

/-! ## Functions without a worker

A function that calls no worker gets new code too, if that saves cells: an object that is taken apart again, also by the
caller after a small function is copied, or one that only some paths need. -/

/-- New code of a function may have this many times the instructions of the old code and of what is copied into it. -/
def growth : Nat := 10

/-- What the new code of `d` may have: joins are copied to the jumps, and this is the limit for it. -/
def sizeLimit (m : Module) (P : Plan) (d : Decl) : Nat :=
  let copied := (d.body.callees.filter P.inline.contains).map fun f => (expanded m 6 f).getD 0
  growth * (size d.body + copied.foldl (· + ·) 0)

/-- The cells of a round of `f`, and those of a path that returns. -/
def costs (m : Module) (f : String) : List Cost :=
  match m.findDecl? f with
  | some d =>
    let sh := (flags none d.body).flatten
    [cost ⟨(· == f), false, callCost m 4⟩ sh [] d.body, cost ⟨fun _ => false, true, callCost m 4⟩ sh [] d.body]
  | none => []

/-- Whether no path bound is worse in `new` and one is better. -/
def saves (old new : Module) (f : String) : Bool :=
  let ps := (costs old f).zip (costs new f)
  (ps.all fun
    | (some (a, b), some (c, d)) => c ≤ a && d ≤ b
    | (none, none) => true
    | _ => false) &&
  ps.any fun
    | (some (a, b), some (c, d)) => c + d < a + b
    | _ => false

/-- Adds to `P` the functions of `fs` whose new code shows less cells after the later stages. Each round runs these stages
    once; after the last one the rest of `fs` is given up. -/
def settleSunk (later : Module → Module) (m old : Module) (P : Plan) : Nat → List String → Plan
  | 0, _ => P
  | n + 1, fs =>
    if fs.isEmpty then P else
    let P' := { P with decls := fs ++ P.decls }
    match build P' m with
    | none => P
    | some m' =>
      let new := later m'
      let lost := losesStack old new
      let good := fs.filter fun f => !lost.contains f && saves old new f
      if good.length == fs.length then (if lost.isEmpty && stackKept P' m m' then P' else P)
      else settleSunk later m old P n good

/-- The functions that may gain: their new code is not too large, and has less cells before the later stages. -/
def sunk (m : Module) (P : Plan) : List String :=
  (m.decls.filter fun d => !P.decls.contains d.name &&
    match emit P m.decls fuel (P.start d.name) (d.maxVar + 1) [] (d.params.map fun p => (p.id, .var p.id)) [] [] d.body with
    | .ok (body, _) => size body ≤ sizeLimit m P d &&
        saves m { m with decls := m.decls.map fun e => if e.name == d.name then { d with body } else e } d.name
    | .error _ => false).map (·.name)

/-- `later` are the stages that run on the result. -/
def planWith (guards : Nat) (later : Module → Module) (m : Module) : Plan :=
  let loops := (m.decls.filter fun d => d.body.callees.contains d.name).map (·.name)
  let P := settle guards later m (2 * loops.length + 1) loops
  let P := if P.workers.isEmpty then { planOf guards m [] [] with decls := [] } else P
  let fs := sunk m P
  -- where the tests for small operands are too much code
  let Q := { P with plain := (m.decls.map (·.name)).filter fun f => !fs.contains f && !P.decls.contains f }
  let gs := (sunk m Q).filter Q.plain.contains
  let P := { P with plain := gs ++ P.plain }
  let fs := fs ++ gs
  if fs.isEmpty then P else settleSunk later m (later m) P 4 fs

def plan (later : Module → Module) (m : Module) : Plan := planWith 13 later m

end LeanNative.Analysis.UnpackPlan
