import LeanNative.Transform.UnpackLoops

/-!
# Which loops are unpacked (`LeanNative.Analysis.UnpackPlan`)

An untrusted search. It runs `emit` on the functions of a module, learns from each failure what objects a
recursive function is handed, and widens the shape until the new code of every worker fits its own calls.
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
def size : Code → Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => size k + 1
  | .cases _ as d => sizeAlts as + (match d with | some d => size d | none => 0) + 1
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
def useful (good : String → Bool) (K : Bool) (J : Joins) : Code → VarId → Bool
  | .letLit _ _ _ k, x | .rcInc _ _ k, x | .rcDec _ _ k, x => useful good K J k x
  | .letOp _ _ op as k, x =>
    (as.contains x && (match op with | .projObj _ | .projScalar .. | .ctorTag | .isShared => true | _ => false)) || useful good K J k x
  | .alloc d _ os _ k, x => (os.contains x && useful good K J k d) || useful good K J k x
  | .reuse _ _ _ _ _ k, x => useful good K J k x
  | .call _ _ f as k, x => (as.contains x && good f) || (as.head? == some x && (f == setter || f == deleter)) || useful good K J k x
  | .cases y as d, x => x == y || usefulAlts good K J as x || (match d with | some d => useful good K J d x | none => false)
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
/-- No jump, and no call of a function of the module. -/
def plain : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => plain k
  | .call .. | .jp .. | .jmp .. | .guard .. | .unreachable => false
  | .cases _ as d => plainAlts as && (match d with | some d => plain d | none => true)
  | .ret _ => true
end

mutual
/-- The type of what `k` returns, if the binding of that variable is seen. -/
def retTy (own : LNIRType) (tys : List (VarId × LNIRType)) : Code → LNIRType
  | .letLit x t _ k | .letOp x t _ _ k | .call x t _ _ k => retTy own ((x, t) :: tys) k
  | .alloc x _ _ _ k | .reuse x _ _ _ _ k => retTy own ((x, .obj) :: tys) k
  | .rcInc _ _ k | .rcDec _ _ k | .jp _ _ _ k | .guard _ _ k => retTy own tys k
  | .cases _ as d => match as with
    | .ctorAlt _ _ _ b :: _ | .litAlt _ b :: _ => retTy own tys b
    | [] => match d with | some d => retTy own tys d | none => own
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
    let ws := (workers ++ [w]).mergeSort fun a b => cells a.pats ≥ cells b.pats
    search m rounds ws wanted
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

def plan (m : Module) : Plan :=
  search m 200 [] ((m.decls.filter fun d => d.body.callees.contains d.name).map (·.name))

end LeanNative.Analysis.UnpackPlan
