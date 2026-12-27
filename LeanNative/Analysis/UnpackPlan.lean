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
/-- Whether an object `x` that was just built is taken apart again in code we see. -/
def usefulAlts (good : String → Bool) (K : Bool) (J : Joins) : List (Alt Code) → VarId → Bool
  | [], _ => false
  | .ctorAlt _ _ _ b :: r, x | .litAlt _ b :: r, x => useful good K J b x || usefulAlts good K J r x
def usefulOpt (good : String → Bool) (K : Bool) (J : Joins) : Option Code → VarId → Bool
  | none, _ => false
  | some d, x => useful good K J d x
def useful (good : String → Bool) (K : Bool) (J : Joins) : Code → VarId → Bool
  | .letLit _ _ _ k, x | .rcInc _ _ k, x | .rcDec _ _ k, x => useful good K J k x
  | .letOp _ _ op as k, x =>
    (as.contains x && (match op with | .projObj _ | .projScalar .. | .ctorTag | .isShared => true | _ => false)) || useful good K J k x
  | .alloc d _ os _ k, x => (os.contains x && useful good K J k d) || useful good K J k x
  | .reuse _ _ _ _ _ k, x => useful good K J k x
  | .call _ _ f as k, x => (as.contains x && good f) || (as.head? == some x && f == setter) || useful good K J k x
  | .cases y as d, x => x == y || usefulAlts good K J as x || usefulOpt good K J d x
  | .jp i ps b k, x =>
    let J' := (i, ps.map fun p => useful good K J b p.id) :: J
    useful good K J b x || useful good K J' k x
  | .guard _ a b, x => useful good K J a x || useful good K J b x
  | .jmp i as, x => match J.lookup i with
    | some fs => (as.zip fs).any fun (y, f) => y == x && f
    | none => as.contains x
  | .ret y, x => K && x == y
  | .unreachable, _ => false
end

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

/-- A body worth more than a few operations, for which no parameter should stay in pieces. -/
def share (good : String → Bool) (K : Bool) (J : Joins) (ps : List Param) (body : Code) : Bool :=
  3 < size body && ps.all fun p => !useful good K J body p.id

def planOf (m : Module) (workers : List Worker) (wanted : List String) : Plan :=
  let calls (d : Decl) (fs : List String) := d.body.callees.any fs.contains
  let rec_ := (m.decls.filter fun d => d.body.callees.contains d.name).map (·.name)
  let inline := (m.decls.filter fun d => !d.recursive && !rec_.contains d.name && size d.body ≤ 60 &&
    d.body.callees.all fun f => m.decls.all (·.name != f) || rec_.contains f).map (·.name)
  let good f := wanted.contains f || inline.contains f || workers.any (·.fn == f)
  { workers, inline, wanted, fuse, share := share good, keep := fun K J k x => useful good K J k x,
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

def search (m : Module) : Nat → List Worker → List String → Plan
  | 0, _, _ => { limit := 0 }
  | rounds + 1, workers, wanted => Id.run do
  let P := planOf m workers wanted
  let miss (f : String) (ps : List Pat) (tail : Option Tail) : Plan := Id.run do
    let some d := m.findDecl? f | return default
    let ps := List.zipWith (fun p t => match p with | .any _ => .any t | p => p) ps (d.params.map (·.ty))
    let own := workers.filter (·.fn == f)
    if own.length ≥ 4 then return search m rounds workers (wanted.filter (· != f))
    let retTy := tail.map fun t => retTy .obj [] t.k
    let w : Worker := { name := s!"{f}._unpacked{own.length}", fn := f, pats := ps, tail, retTy }
    search m rounds (insertWorker w workers) wanted
  for w in workers do
    match workerDecl P m w with
    | .ok _ => pure ()
    | .error .stop => return search m rounds (workers.filter (·.fn != w.fn)) (wanted.filter (· != w.fn))
    | .error (.shape f ps t) => return miss f ps t
  let mut changed := []
  for d in m.decls do
    if P.decls.contains d.name then
      match emit P m.decls fuel (d.maxVar + 1) [] (d.params.map fun p => (p.id, .var p.id)) [] [] d.body with
      | .error (.shape f ps t) => return miss f ps t
      | .ok (body, _) => if body.callees.any fun f => P.workers.any (·.name == f) then changed := d.name :: changed
      | _ => pure ()
  -- a function that calls no worker stays as it is: later stages know loops by the numbers of their variables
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

/-- Whether the new code of the loop `f` never costs more cells in a round than the old code, and costs fewer in every
    worker that can run more than once. `old` and `new` are the modules after the later stages, `m` is the new module
    before them. -/
def gain (old new m : Module) (P : Plan) (f : String) : Bool :=
  let own := P.workers.filter (·.fn == f)
  let again (w : Worker) : Bool := own.any fun v =>
    (m.findDecl? v.name).any (·.body.callees.contains w.name) && (reach own m own.length [w.name]).contains v.name
  let rounds := own.map fun w => (roundCost new (fun g => own.any (·.name == g)) w.name, again w)
  match roundCost old (· == f) f with
  | none => false
  | some (a, b) => rounds.any (·.2) && rounds.all fun
    | (some (c, d), again) => c ≤ a && d ≤ b && (!again || c + d < a + b)
    | (none, again) => !again

/-- The plan without the workers that nobody reaches. A loop that is entered only by its own old code stays as it is. -/
def prune (P : Plan) (m : Module) : Plan :=
  let decls := P.decls.filter fun f => (m.findDecl? f).any fun d =>
    P.workers.any fun w => w.fn != f && d.body.callees.contains w.name
  let seen := reach P.workers m P.workers.length decls
  { P with decls, wanted := [], workers := P.workers.filter fun w => seen.contains w.name }

/-- Searches again without the loops that show no gain. -/
def settle (later : Module → Module) (m : Module) : Nat → List String → Plan
  | 0, _ => {}
  | n + 1, wanted =>
    let P := search m 200 [] wanted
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
        let bad := (P.workers.map (·.fn)).eraseDups.filter fun f => !gain old new m' P f
        if bad.isEmpty then P else settle later m n (wanted.filter fun f => !bad.contains f)

/-- `later` are the stages that run on the result. -/
def plan (later : Module → Module) (m : Module) : Plan :=
  let loops := (m.decls.filter fun d => d.body.callees.contains d.name).map (·.name)
  settle later m (loops.length + 1) loops

end LeanNative.Analysis.UnpackPlan
