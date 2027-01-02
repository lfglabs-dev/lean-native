import Std.Data.TreeMap
import Std.Data.TreeSet
import LeanNative.Transform.UnpackLoops

/-!
# Which loops are unpacked (`LeanNative.Analysis.UnpackPlan`)

An untrusted search. It runs `emit` on the functions of a module, learns from each failure what objects a
recursive function is handed, and widens the shape until the new code of every worker fits its own calls. A loop for
which the new code shows no saved cell stays as it is.

What is asked of the whole module is computed once (`Facts`, `After`), one walk per function and level of calls. What is
asked while `emit` runs walks the code that is left, and `emit` stops after `Plan.limit` names, so for one function the
work is at most quadratic in that number.

The maps are trees, not hash maps: `unpackLoops_sipRound` evaluates `plan` in the kernel, which can not compute a hash.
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

abbrev Vars := Std.TreeSet VarId

/-- What is known of a join point: whether taking each parameter apart is of use. -/
abbrev Joins := Std.TreeMap JoinPointId (List Bool)

def joinsOf (J : List (JoinPointId × List Bool)) : Joins := J.foldr (fun (i, fs) m => m.insert i fs) {}

mutual
def takenAlts (good : String → Bool) (K : Bool) (J : Joins) (r : Vars) : List (Alt Code) → Vars
  | [] => r
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => takenAlts good K J (taken good K J r b) as
def takenOpt (good : String → Bool) (K : Bool) (J : Joins) (r : Vars) : Option Code → Vars
  | none => r
  | some d => taken good K J r d
/-- `r` and the objects that are taken apart again in code we see. -/
def taken (good : String → Bool) (K : Bool) (J : Joins) (r : Vars) : Code → Vars
  | .letLit _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .reuse _ _ _ _ _ k => taken good K J r k
  | .letOp _ _ op as k =>
    let r := taken good K J r k
    match op with | .projObj _ | .projScalar .. | .ctorTag | .isShared => r.insertMany as | _ => r
  | .alloc d _ os _ k => let r := taken good K J r k; if r.contains d then r.insertMany os else r
  | .call _ _ f as k =>
    let r := taken good K J r k
    if good f then r.insertMany as else if f == setter then r.insertMany (as.take 1) else r
  | .cases y as d => (takenOpt good K J (takenAlts good K J r as) d).insert y
  | .jp i ps b k =>
    let r := taken good K J r b
    taken good K (J.insert i (ps.map fun p => r.contains p.id)) r k
  | .guard _ a b => taken good K J (taken good K J r a) b
  | .jmp i as => match J[i]? with
    | some fs => r.insertMany (((as.zip fs).filter (·.2)).map (·.1))
    | none => r.insertMany as
  | .ret y => if K then r.insert y else r
  | .unreachable => r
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
def useful (good : String → Bool) (K : Bool) (J : Joins) (k : Code) (x : VarId) : Bool := drops x k || (taken good K J {} k).contains x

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
  if plain k && size k ≤ 40 && useful (fun _ => false) false {} k x then
    let xs := env.filter fun y => y != x && k.usesVar y
    if xs.length ≤ 4 then some xs else none
  else none

/-- The arguments of every jump to a join point, and the variables that say whether an object is shared. -/
structure Flags where
  jumps  : Std.TreeMap JoinPointId (List (List VarId)) := {}
  shared : Vars := {}

mutual
def flagsAlts (F : Flags) : List (Alt Code) → Flags
  | [] => F
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => flagsAlts (flags F b) r
def flagsOpt (F : Flags) : Option Code → Flags
  | none => F
  | some d => flags F d
/-- `F` with what this code adds. -/
def flags (F : Flags) : Code → Flags
  | .letOp x _ op _ k => flags (if op == .isShared then { F with shared := F.shared.insert x } else F) k
  | .letLit _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => flags F k
  | .cases _ as d => flagsOpt (flagsAlts F as) d
  | .jp _ _ b k | .guard _ b k => flags (flags F b) k
  | .jmp i as => { F with jumps := F.jumps.insert i (as :: F.jumps.getD i []) }
  | .ret _ | .unreachable => F
end

/-- `sh` with the parameters that every jump gives such a variable. -/
def flagParams (F : Flags) (sh : Vars) (i : JoinPointId) (ps : List Param) : Vars :=
  match F.jumps.getD i [] with
  | [] => sh
  | jumps => sh.insertMany ((ps.zipIdx.filter fun (_, n) => jumps.all fun as => as[n]?.any sh.contains).map (·.1.id))

/-- What a path to a jump knows: virtual objects, literals, and variables that say whether an object is shared. -/
structure Known where
  /-- The objects that were virtual at the start, as long as no call builds them. -/
  start : VarId → Bool
  virt  : Vars := {}
  lits  : Vars := {}
  rc    : Vars := {}

def Known.none (N : Known) : Known := { N with start := fun _ => false, virt := {} }

mutual
def handedAlts (good : String → Bool) (F : Thunk Flags) (i : JoinPointId) (N : Known) : List (Alt Code) → List (List Bool)
  | [] => []
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => handed good F i N b ++ handedAlts good F i N r
/-- Without the branch for a shared object. -/
def handedOwn (good : String → Bool) (F : Thunk Flags) (i : JoinPointId) (N : Known) : List (Alt Code) → List (List Bool)
  | [] => []
  | .ctorAlt _ _ _ b :: r => handed good F i N b ++ handedOwn good F i N r
  | .litAlt (.word _ v) b :: r => (if v.toNat == 0 then handed good F i N b else []) ++ handedOwn good F i N r
  | .litAlt _ b :: r => handed good F i N b ++ handedOwn good F i N r
def handedOpt (good : String → Bool) (F : Thunk Flags) (i : JoinPointId) (N : Known) : Option Code → List (List Bool)
  | none => []
  | some d => handed good F i N d
/-- For every jump to `i`: which arguments are virtual objects or literals there. A call that stays builds every object.
    A jump from a branch for a shared object does not count: what is built there is a copy, and such paths are rare. -/
def handed (good : String → Bool) (F : Thunk Flags) (i : JoinPointId) (N : Known) : Code → List (List Bool)
  | .letLit x _ _ k => handed good F i { N with lits := N.lits.insert x } k
  | .alloc x _ _ _ k => handed good F i { N with virt := N.virt.insert x } k
  | .letOp x _ op _ k => handed good F i (if op == .isShared then { N with rc := N.rc.insert x } else N) k
  | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => handed good F i N k
  | .call x _ f _ k =>
    if good f then handed good F i { N.none with virt := Std.TreeSet.ofList [x] } k
    else if f == setter then handed good F i N k else handed good F i N.none k
  | .cases x as d =>
    if N.rc.contains x then
      let own := handedOwn good F i N as
      if own.isEmpty then handedOpt good F i N d else own
    else handedAlts good F i N as ++ handedOpt good F i N d
  | .jp j ps b k => handed good F i { N.none with rc := if N.rc.isEmpty then N.rc else flagParams F.get N.rc j ps } b ++ (if i == j then [] else handed good F i N k)
  | .guard _ a b => handed good F i N a ++ handed good F i N b
  | .jmp j as => if i == j then [as.map fun a => N.start a || N.virt.contains a || N.lits.contains a] else []
  | .ret _ | .unreachable => []
end

/-- A body worth more than a few operations, and no jump hands it a virtual object or a literal that it takes apart. -/
def share (good : String → Bool) (K : Bool) (J : Joins) (virt : VarId → Bool) (i : JoinPointId) (ps : List Param)
    (body k : Code) : Bool :=
  3 < size body &&
    let r := taken good K J {} body
    let want := ps.map fun p => r.contains p.id
    !want.contains true || (handed good (.mk fun _ => flags {} k) i { start := virt } k).all fun as => (want.zip as).all fun (a, b) => !(a && b)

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

/-! ## What the planner asks of the module -/

/-- What is known of the functions of a module. If two have one name, the first counts, as for `Module.findDecl?`. -/
structure Facts where
  decls    : Std.TreeMap String Decl := {}
  callees  : Std.TreeMap String (List String) := {}
  /-- The instructions of a function with those of what it calls, over six levels; `none` if that does not end there. -/
  expanded : Std.TreeMap String (Option Nat) := {}
  /-- The functions that may be copied to their calls. -/
  inline   : List String := []
  copied   : Std.TreeSet String := {}
  /-- The functions that call themselves. -/
  loops    : List String := []

/-- One more level of `Facts.expanded`. `T` has the numbers of the level before, and `other` is that of a function outside
    the module. Every function is looked at once, however many paths lead to it: a walk from call to call would visit
    `w ^ 5` of them where six functions call the next one `w` times each. -/
def expand (m : Module) (callees : Std.TreeMap String (List String)) (T : Std.TreeMap String (Option Nat)) (other : Option Nat) :
    Std.TreeMap String (Option Nat) :=
  m.decls.foldl (init := {}) fun T' d =>
    let cs := callees.getD d.name []
    T'.insertIfNew d.name <| if d.recursive || cs.contains d.name then some 0 else
      cs.foldl (fun a g => do return (← a) + (← T.getD g other)) (some (size d.body))

def factsOf (m : Module) : Facts :=
  let decls := m.decls.foldl (fun t d => t.insertIfNew d.name d) {}
  let callees := m.decls.foldl (fun t d => t.insertIfNew d.name d.body.callees) {}
  let first := expand m callees {} none
  let expanded := (List.range 5).foldl (fun T _ => expand m callees T (some 0)) first
  let count := m.decls.foldl (init := ({} : Std.TreeMap String Nat)) fun t d =>
    (callees.getD d.name []).foldl (fun t f => t.insert f (t.getD f 0 + 1)) t
  let once (f : String) := count.getD f 0 == (callees.getD (f ++ "___boxed") []).count f + 1
  let self (f : String) := (callees.getD f []).contains f
  let inline := (m.decls.filter fun d => !d.recursive && !self d.name &&
    let most := if once d.name then 480 else 160
    size d.body ≤ most / 2 && (expanded.getD d.name (some 0)).any (· ≤ most)).map (·.name)
  { decls, callees, expanded, inline, copied := .ofList inline, loops := (m.decls.filter (self ·.name)).map (·.name) }

def planOf (F : Facts) (guards : Nat) (m : Module) (workers : List Worker) (wanted : List String) (plain : List String := []) : Plan :=
  let loops : Std.TreeSet String := .ofList (wanted ++ workers.map (·.fn))
  let good f := loops.contains f || F.copied.contains f
  { workers, inline := F.inline, wanted, fuse, guards, plain, share := fun K J => share good K (joinsOf J), early := early good,
    keep := fun K J k x => useful good K (joinsOf J) k x,
    decls := (m.decls.filter fun d => (F.callees.getD d.name []).any loops.contains).map (·.name) }

/-- New code of a function or a worker may have this many times the instructions of the old code and of what is copied into it. -/
def growth : Nat := 10

/-- What new code made from `codes` may have: joins are copied to the jumps, and this is the limit for it. -/
def sizeLimit (F : Facts) (codes : List Code) : Nat :=
  let copied (c : Code) := (c.callees.filter F.copied.contains).map fun f => (F.expanded.getD f none).getD 0
  growth * (codes.map fun c => size c + (copied c).foldl (· + ·) 0).foldl (· + ·) 0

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
def calls (F : Facts) (f : String) (k : List String) : Bool :=
  k.any fun g => g == f || (F.copied.contains g && (F.callees.getD g []).contains f)

/-- `done` are the workers and functions whose new code is known to fit, and whether that code calls a worker. What
    changes for the loop `f` concerns only the code that calls `f`. A function for which this fails, or whose new code is too
    large, is tried again as one of `plain`. Every round adds a worker, or puts a function into `plain`, or gives up a loop. -/
def searchIn (F : Facts) (guards : Nat) (m : Module) :
    Nat → List Worker → List String → (plain : List String := []) → (done : List (String × Bool) := []) → Plan
  | 0, _, _, _, _ => { limit := 0 }
  | rounds + 1, workers, wanted, plain, done => Id.run do
  let P := planOf F guards m workers wanted plain
  let without (f : String) (done : List (String × Bool)) := done.filter fun (x, _) =>
    match workers.find? (·.name == x) with
    | some w => !calls F f (F.callees.getD w.fn []) && !w.tail.any (calls F f ·.k.callees)
    | none => !calls F f (F.callees.getD x [])
  -- without the workers of the loop `f`, which is tried again or given up
  let fail (f : String) (workers : List Worker) (done : List (String × Bool)) : Plan :=
    let again := 0 < guards && !plain.contains f
    searchIn F guards m rounds workers (if again then wanted else wanted.filter (· != f)) (if again then f :: plain else plain)
      (without f (done.filter (·.1 != f)))
  let miss (f : String) (ps : List Pat) (tail : Option Tail) (done : List (String × Bool)) : Plan := Id.run do
    let some d := F.decls[f]? | return default
    let ps := List.zipWith (fun p t => match p with | .any _ => .any t | p => p) ps (d.params.map (·.ty))
    let own := workers.filter (·.fn == f)
    if own.length ≥ 4 then return fail f (if 0 < guards && !plain.contains f then workers.filter (·.fn != f) else workers) done
    let retTy := tail.map fun t => retTy .obj [] t.k
    let w : Worker := { name := s!"{f}._unpacked{own.length}", fn := f, pats := ps, tail, retTy }
    searchIn F guards m rounds (insertWorker w workers) wanted plain (without f done)
  let mut done := done
  for w in workers do
    if done.any (·.1 == w.name) then continue
    let limit := sizeLimit F (((F.decls[w.fn]?).map (·.body)).toList ++ (w.tail.map (·.k)).toList)
    match workerDecl P m w with
    | .ok d =>
      if limit < size d.body then return fail w.fn (workers.filter (·.fn != w.fn)) done
      done := (w.name, true) :: done
    | .error .stop => return fail w.fn (workers.filter (·.fn != w.fn)) done
    | .error (.shape f ps t) => return miss f ps t done
  let changed : Std.TreeSet String := .ofList P.decls
  let known : Std.TreeSet String := .ofList (done.map (·.1))
  for d in m.decls do
    if changed.contains d.name && !known.contains d.name then
      let stop := 0 < guards && !plain.contains d.name
      match emit P m.decls fuel (P.start d.name) (d.maxVar + 1) [] (d.params.map fun p => (p.id, .var p.id)) [] [] d.body with
      | .error (.shape f ps t) => return miss f ps t done
      | .ok (body, _) =>
        let fits := size body ≤ sizeLimit F [d.body]
        if !fits && stop then return searchIn F guards m rounds workers wanted (d.name :: plain) done
        done := (d.name, fits && body.callees.any fun f => P.workers.any (·.name == f)) :: done
      | _ =>
        if stop then return searchIn F guards m rounds workers wanted (d.name :: plain) done
        done := (d.name, false) :: done
  -- a function that calls no worker stays as it is: later stages know loops by the numbers of their variables
  let calling : Std.TreeSet String := .ofList ((done.filter (·.2)).map (·.1))
  let changed := P.decls.filter calling.contains
  return { P with decls := changed, workers := if changed.isEmpty then [] else P.workers }

def search (guards : Nat) (m : Module) (rounds : Nat) (workers : List Worker) (wanted : List String) (plain : List String := []) : Plan :=
  searchIn (factsOf m) guards m rounds workers wanted plain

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
  flags : Flags

/-- The variable of the second test that `UnpackLoops.wordOp` makes: whether the words `a` and `b` are small enough for the
    result to be small. The code for the other case jumps to `n`. -/
def boundTest (n : JoinPointId) (a b : VarId) : Code → List VarId
  | .letLit l _ (.word .i64 _) <| .letLit l' _ (.word .i64 _) <| .letOp u _ (.ult .i64) us <| .letOp u' _ (.ult .i64) us' k =>
    match k with
    | .letOp t _ (.band .i1) ts <| .cases c [.litAlt (.word .i1 one) _] (some (.jmp j [])) =>
      if us == [a, l] && us' == [b, l'] && ts == [u, u'] && c == t && one == 1 && j == n then [t] else []
    | _ => []
  | _ => []

/-- The variables of the tests of `UnpackLoops.small`, if `k` after the join point `n` begins as the code of that function:
    both operands are tested, both tests are joined, and where they hold the words of the same operands are read. -/
def smallTests (n : JoinPointId) : Code → List VarId
  | .call s _ f [a] <| .call s' _ f' [b] k =>
    match k with
    | .letOp t _ (.band .i8) ts <| .cases c [.litAlt (.word .i8 one) k] (some (.jmp j [])) =>
      match k with
      | .call w _ g [a'] <| .call w' _ g' [b'] k =>
        if f == scalarSym && f' == scalarSym && g == wordSym && g' == wordSym && ts == [s, s'] && s != s' && c == t && one == 1 &&
          j == n && a' == a && b' == b then t :: boundTest n w w' k else []
      | _ => []
    | _ => []
  | _ => []

mutual
def costAlts (E : Ends) (sh : Vars) (T : List VarId) (J : Std.TreeMap JoinPointId Cost) : List (Alt Code) → Cost
  | [] => none
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => (cost E sh T J b).or (costAlts E sh T J r)
/-- The branch for an object that is not shared. -/
def costUnshared (E : Ends) (sh : Vars) (J : Std.TreeMap JoinPointId Cost) (dflt : Cost) : List (Alt Code) → Cost
  | [] => dflt
  | .litAlt (.word _ v) b :: r => if v.toNat == 0 then cost E sh [] J b else costUnshared E sh J dflt r
  | _ :: r => costUnshared E sh J dflt r
def costOpt (E : Ends) (sh : Vars) (J : Std.TreeMap JoinPointId Cost) : Option Code → Cost
  | none => none
  | some d => cost E sh [] J d
/-- `T` are the next tests of `UnpackLoops.small` on this path. Operands are taken to be small there, and nowhere else. -/
def cost (E : Ends) (sh : Vars) (T : List VarId) (J : Std.TreeMap JoinPointId Cost) : Code → Cost
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => cost E sh T J k
  | .alloc _ _ _ _ k => (cost E sh T J k).map fun (a, b) => (a + 1, b + 1)
  | .call _ _ f _ k =>
    if E.loop f then some (0, 0) else (cost E sh T J k).map fun (a, b) => (a + (E.call f).1, b + (E.call f).2)
  | .cases x as d =>
    match T with
    | t :: T => if x == t then costAlts E sh T J as else (costAlts E sh [] J as).or (costOpt E sh J d)
    | [] => if sh.contains x then costUnshared E sh J (costOpt E sh J d) as else (costAlts E sh [] J as).or (costOpt E sh J d)
  -- a jump back to a join point is a round too
  | .jp i ps b k =>
    let once := cost E (flagParams E.flags sh i ps) [] (J.insert i (if E.ret then none else some (0, 0))) b
    cost E sh (if ps.isEmpty then smallTests i k else []) (J.insert i once) k
  | .guard _ a b => (cost E sh [] J a).or (cost E sh [] J b)
  | .jmp i _ => (J[i]?).join
  | .ret _ => if E.ret then some (0, 0) else none
  | .unreachable => none
end

/-- What a round of `body` costs, where the calls `loop` start the next one, or what a path costs that returns. -/
def bodyCost (calls : Std.TreeMap String (Nat × Nat)) (F : Flags) (loop : String → Bool) (ret : Bool) (body : Code) : Cost :=
  cost ⟨loop, ret, (calls.getD · (0, 0)), F⟩ F.shared [] {} body

/-- What one call of each function costs, over four levels of calls. A recursive function counts as free, before and after. -/
def callCosts (m : Module) : Std.TreeMap String (Nat × Nat) :=
  let ds := (m.decls.filter (!·.recursive)).map fun d => (d, flags {} d.body)
  (List.range 4).foldl (init := {}) fun T _ =>
    ds.foldl (init := {}) fun T' (d, F) => T'.insertIfNew d.name ((bodyCost T F (fun _ => false) true d.body).getD (0, 0))

/-- The loops inside a function: the join points that their own body jumps to. `J` has the join points in whose body we are, by
    the number that `n` counts; `seen` are the numbers of those with such a jump. -/
structure Rounds where
  n    : Nat := 0
  seen : Std.TreeSet Nat := {}

mutual
def roundsAlts (J : Std.TreeMap JoinPointId Nat) (R : Rounds) : List (Alt Code) → Rounds
  | [] => R
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => roundsAlts J (rounds J R b) r
def roundsOpt (J : Std.TreeMap JoinPointId Nat) (R : Rounds) : Option Code → Rounds
  | none => R
  | some d => rounds J R d
def rounds (J : Std.TreeMap JoinPointId Nat) (R : Rounds) : Code → Rounds
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => rounds J R k
  | .cases _ as d => roundsOpt J (roundsAlts J R as) d
  | .jp i _ b k => rounds (J.erase i) (rounds (J.insert i R.n) { R with n := R.n + 1 } b) k
  | .guard _ a b => rounds J (rounds J R a) b
  | .jmp i _ => match J[i]? with
    | some n => { R with seen := R.seen.insert n }
    | none => R
  | .ret _ | .unreachable => R
end

def loopsIn (c : Code) : Nat := (rounds {} {} c).seen.size

/-- A module after the later stages. -/
structure After where
  mod   : Module
  decls : Std.TreeMap String Decl
  calls : Std.TreeMap String (Nat × Nat)

def after (m : Module) : After := ⟨m, m.decls.foldl (fun t d => t.insertIfNew d.name d) {}, callCosts m⟩

/-- What one round of `f` costs; `loop` are the calls that start the next round. -/
def roundCost (m : After) (loop : String → Bool) (f : String) : Cost :=
  (m.decls[f]?).bind fun d => bodyCost m.calls (flags {} d.body) loop false d.body

def Cost.atMost : Cost → Cost → Bool
  | some (c, d), some (a, b) => c ≤ a && d ≤ b
  | none, none => true
  | _, _ => false

/-- Whether the sum of the two bounds is smaller. -/
def Cost.less : Cost → Cost → Bool
  | some (c, d), some (a, b) => c + d < a + b
  | _, _ => false

/-- The workers among `ws` that `from'` leads to, over workers only. -/
def reach (ws : List Worker) (next : Next) (from' : List String) : Std.TreeSet String :=
  let names : Std.TreeSet String := .ofList (ws.map (·.name))
  let inside : Next := ws.foldl (fun t w => t.insert w.name ((next.getD w.name []).filter names.contains)) {}
  .ofList (leadsToIn inside ws.length ((from'.flatMap (next.getD · [])).filter names.contains))

/-- Whether, by the fewest and the most cells on the paths of a round, the new code of the loop `f` costs no more than the
    old code, and whether the sum of the two is smaller in every worker that can run more than once. The least values are
    compared, and the greatest values, not the cost of one path in the old and in the new code. `next` are the calls of the new
    module before the later stages. -/
def gain (old new : After) (next : Next) (P : Plan) (f : String) : Bool :=
  let oldRound := roundCost old (· == f) f
  let own := P.workers.filter (·.fn == f)
  let isOwn (g : String) := own.any (·.name == g)
  let again (w : Worker) : Bool := (reach own next [w.name]).contains w.name
  let closedCost (fn : String) : Cost :=
    (new.decls[fn]?).bind fun d =>
      if d.body.callees.any isOwn then none else bodyCost new.calls (flags {} d.body) (fun _ => false) true d.body
  let rounds := own.map fun w => (roundCost new isOwn w.name, closedCost w.name, again w)
  -- the first round, if it runs in the old loop
  let first : Bool := match roundCost new (fun g => g == f || isOwn g) f with
    | none => true
    | c => c.atMost oldRound
  oldRound.isSome && rounds.any (·.2.2) && first && rounds.all fun
    | (none, closed, again) => !again || (closed.atMost oldRound && closed.less oldRound)
    | (c, _, again) => c.atMost oldRound && (!again || c.less oldRound)

/-- The functions that lose a loop inside them, apart from those that `P` splits. Such a loop runs in constant stack, and where
    `RangeSpec` made it, its numbers are words. That is worth more than a cell outside the rounds, so a plan may take it away
    only where the rounds themselves make fewer cells. -/
def losesLoop (old new : After) (P : Plan) : List String :=
  let split : Std.TreeSet String := .ofList (P.workers.map (·.fn))
  (old.mod.decls.filter fun d => !split.contains d.name && match new.decls[d.name]? with
    | some d' => d != d' && loopsIn d'.body < loopsIn d.body &&
      let (a, b) := (roundCost old (· == d.name) d.name, roundCost new (· == d.name) d.name)
      !(b.atMost a && b.less a)
    | none => false).map (·.name)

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

/-- Goes on with a walk in depth. `open'` are the names that are not done, each with the names that it still has to look at. Returns what
    is seen, and the names that are done with the last one first. A step takes a name from a list or ends a name, so as many steps are enough as
    there are names and edges, twice the names. -/
def walk (next : Next) : Nat → List (String × List String) → Std.TreeSet String → List String → Std.TreeSet String × List String
  | 0, _, seen, done => (seen, done)
  | _ + 1, [], seen, done => (seen, done)
  | n + 1, (f, []) :: open', seen, done => walk next n open' seen (f :: done)
  | n + 1, (f, g :: gs) :: open', seen, done =>
    if seen.contains g then walk next n ((f, gs) :: open') seen done
    else walk next n ((g, next.getD g []) :: (f, gs) :: open') (seen.insert g) done

/-- For each of `fs` one name for all that it leads to and that lead to it (Kosaraju: the names as a walk ends them, last first, then a walk
    against the edges from each). Not `Lean.SCC.scc`, which the kernel can not evaluate. -/
def components (next : Next) (fs : List String) : Std.TreeMap String String :=
  let edges := fs.flatMap fun f => (next.getD f []).map (f, ·)
  let back := nextOf (edges.map fun (f, g) => (g, f))
  let fuel := 2 * fs.length + edges.length + 2
  let from' (next : Next) (f : String) (seen : Std.TreeSet String) (done : List String) :=
    if seen.contains f then (seen, done) else walk next fuel [(f, next.getD f [])] (seen.insert f) done
  let order := (fs.foldl (fun (seen, done) f => from' next f seen done) (({} : Std.TreeSet String), [])).2
  (order.foldl (fun (seen, t) f =>
    let (seen, fs) := from' back f seen []
    (seen, fs.foldl (·.insert · f) t)) (({} : Std.TreeSet String), ({} : Std.TreeMap String String))).2

/-- The functions of `new` that may need stack for a round where those of `old` needed none: `new` changes or adds them, and
    one of their calls leads back to them and is not a self call whose result is returned at once. An address that is taken
    counts as such a call. A cycle without these functions is in `old` too, call for call: on a cycle through several
    functions each has such a call, so all of them are as before. `old` and `new` are the modules after the later stages. -/
def losesStack (old new : Module) : List String :=
  let before : Std.TreeMap String Decl := old.decls.foldl (fun t d => t.insertIfNew d.name d) {}
  let all := new.decls.map fun d => (d, ends d.body ++ (ThreadRules.takenAddrs d.body).map (·, false))
  let next : Next := all.foldl (fun t (d, cs) => t.insert d.name (cs.map (·.1) ++ t.getD d.name [])) {}
  let names := Std.TreeSet.ofList (new.decls.map (·.name))
  -- two functions lead to each other if they are in one component
  let comp := components (next.map fun _ gs => gs.filter names.contains) names.toList
  (all.filter fun (d, cs) => before[d.name]? != some d &&
    cs.any fun (g, atOnce) => if g == d.name then !atOnce else comp[g]?.isSome && comp[g]? == comp[d.name]?).map (·.1.name)

/-- The plan without the workers that nobody reaches. The old code of a loop starts a worker only where no other function
    does: its first round then runs in the old code. -/
def prune (P : Plan) (next : Next) : Plan :=
  let loop : Std.TreeMap String String := P.workers.foldl (fun t w => t.insert w.name w.fn) {}
  let starts := P.decls.map fun f => (f, ((next.getD f []).filterMap (loop[·]?)).eraseDups)
  let count : Std.TreeMap String Nat := starts.foldl (fun t (_, ls) => ls.foldl (fun t l => t.insert l (t.getD l 0 + 1)) t) {}
  let decls := (starts.filter fun (f, ls) => ls.any fun l => l != f || count.getD l 0 == 1).map (·.1)
  let seen := reach P.workers next decls
  { P with decls, wanted := [], workers := P.workers.filter fun w => seen.contains w.name }

/-- What `plan` computes once: the module `m`, and what the later stages make of it. -/
structure Given where
  later : Module → Module
  m     : Module
  facts : Facts
  old   : Thunk After
  /-- Whether the inliner takes `m`. -/
  taken : Thunk Bool

/-- Searches again without the loops that show no gain or would need more stack; first each of them is tried again as one of
    `plain`. Every round runs the later stages once on the whole module, so their number is bounded; after the last one no loop is
    unpacked. -/
def settle (G : Given) (guards : Nat) : Nat → List String → (plain : List String := []) → Plan
  | 0, _, _ => {}
  | n + 1, wanted, plain =>
    let P := searchIn G.facts guards G.m 200 [] wanted plain
    if P.workers.isEmpty then P else
    match build P G.m with
    | none => {}
    | some m' =>
      let P := prune P (nextOf (callsOf m'))
      match build P G.m with
      | none => {}
      | some m' =>
        let old := G.old.get
        let new := after (G.later m')
        let next := nextOf (callsOf m')
        let inliner := !G.taken.get || LeanNative.Transform.InlineGuard.inlineForwardOK m'
        let lost := losesStack old.mod new.mod
        let loops := (P.workers.map (·.fn)).eraseDups
        -- the loops that are at fault themselves; if there are none, those that such a function leads to; then all
        let own := loops.filter fun f => lost.contains f || !inliner || P.workers.any (fun w => w.fn == f &&
          (lost.contains w.name || !onlySelfCycle next w.name)) || !gain old new next P f
        let lost := lost ++ losesLoop old new P
        let from' := leadsToIn next m'.decls.length lost
        let started := loops.filter fun f => P.workers.any fun w => w.fn == f && from'.contains w.name
        if own.isEmpty && lost.isEmpty then P else
          let bad := if !own.isEmpty then own else if !started.isEmpty then started else loops
          let again := if guards == 0 then [] else bad.filter (!P.plain.contains ·)
          if again.isEmpty then settle G guards n (wanted.filter fun f => !bad.contains f) P.plain
          else settle G guards n wanted (again ++ P.plain)

/-! ## Functions without a worker

A function that calls no worker gets new code too, if that saves cells: an object that is taken apart again, also by the
caller after a small function is copied, or one that only some paths need. -/

/-- The cells of a round of `f`, and those of a path that returns, in the code `body`. -/
def costsOf (calls : Std.TreeMap String (Nat × Nat)) (f : String) (body : Code) : List Cost :=
  let F := flags {} body
  [bodyCost calls F (· == f) false body, bodyCost calls F (fun _ => false) true body]

def costs (m : After) (f : String) : List Cost := ((m.decls[f]?).map fun d => costsOf m.calls f d.body).getD []

/-- Whether no path bound is worse in `new` and one is better. -/
def saves (old new : List Cost) : Bool :=
  let ps := new.zip old
  (ps.all fun (c, a) => c.atMost a) && ps.any fun (c, a) => c.less a

/-- Adds to `P` the functions of `fs` whose new code shows less cells after the later stages. Each round runs these stages
    once; after the last one the rest of `fs` is given up. -/
def settleSunk (G : Given) (P : Plan) : Nat → List String → Plan
  | 0, _ => P
  | n + 1, fs =>
    if fs.isEmpty then P else
    let P' := { P with decls := fs ++ P.decls }
    match build P' G.m with
    | none => P
    | some m' =>
      let old := G.old.get
      let new := after (G.later m')
      let lost := losesStack old.mod new.mod ++ losesLoop old new P'
      let good := fs.filter fun f => !lost.contains f && saves (costs old f) (costs new f)
      if good.length < fs.length then settleSunk G P n good
      else if lost.isEmpty then (if stackKept P' G.m m' then P' else P)
      else
        -- another function loses something; those of `fs` that it leads to are at fault
        let from' := leadsToIn (nextOf (callsOf m')) m'.decls.length lost
        settleSunk G P n (fs.filter (!from'.contains ·))

/-- The functions of `ds` that may gain: their new code is not too large, and has less cells before the later stages. `calls` is
    what a call costs in the old code. A function whose old code makes no cell has nothing to gain and is not looked at. -/
def sunk (F : Facts) (calls : Std.TreeMap String (Nat × Nat)) (m : Module) (P : Plan) (ds : List Decl) : List String :=
  (ds.filter fun d =>
    let old := costsOf calls d.name d.body
    old.any (fun c => c.any fun (_, b) => b != 0) &&
    match emit P m.decls fuel (P.start d.name) (d.maxVar + 1) [] (d.params.map fun p => (p.id, .var p.id)) [] [] d.body with
    | .ok (body, _) => size body ≤ sizeLimit F [d.body] && saves old (costsOf calls d.name body)
    | .error _ => false).map (·.name)

/-- `later` are the stages that run on the result. -/
def plan (later : Module → Module) (m : Module) : Plan :=
  let guards := 13
  let F := factsOf m
  let G : Given := { later, m, facts := F, old := .mk fun _ => after (later m), taken := .mk fun _ => LeanNative.Transform.InlineGuard.inlineForwardOK m }
  let P := settle G guards (min 12 (2 * F.loops.length + 1)) F.loops
  let P := if P.workers.isEmpty then { planOf F guards m [] [] with decls := [] } else P
  let calls := callCosts m
  let split : Std.TreeSet String := .ofList P.decls
  let ds := m.decls.filter (!split.contains ·.name)
  let fs := sunk F calls m P ds
  -- where the tests for small operands are too much code
  let found : Std.TreeSet String := .ofList fs
  let rest := ds.filter (!found.contains ·.name)
  let gs := sunk F calls m { P with plain := rest.map (·.name) } rest
  let P := { P with plain := gs ++ P.plain }
  settleSunk G P 4 (fs ++ gs)

end LeanNative.Analysis.UnpackPlan
