import LeanNative.IR.LNIR0

/-!
# One join for each constructor (`LeanNative.Transform.JoinCases`)

Lean's loops return `ForInStep.yield s` or `ForInStep.done s` from the body and take it apart behind a join:

    jp j x := cases x { done => A | yield => B };  ... y := ctor yield [s]; jmp j y

`foldCasesCode` cannot decide this `cases`, because a join parameter has no known constructor. If every
jump to `j` passes a cell made on its own path, the constructor is known at the jump, and `j` splits:

    jp j x := A;  jp j' x := B;  ... y := ctor yield [s]; jmp j' y

No alternative is copied, since each belongs to one join. Now the body of the join starts with the reads of
the cell, so `JoinSink` moves them to the jumps and `UnboxScalarTuple` removes the cell.

A join that only jumps on hides the constructor from the test. Its jumps go to the end directly (`forward`):

    jp i p := jmp j p;  ... jmp i y     ==>     ... jmp j y

`plan` makes the new body and notes what it did to each join. `check` compares both bodies and decides, so the plan
needs no proof (`Proofs/Passes/JoinCasesProofs.lean`).
-/

namespace LeanNative.Transform.JoinCases
open LeanNative.IR LeanNative.IR.LNIR0

/-- The constructor of the cell made last on this path, and of its copies. -/
abbrev Tags := List (VarId × Nat)

def Tags.erase (T : Tags) (x : VarId) : Tags := T.filter (·.1 != x)
def Tags.set (T : Tags) (x : VarId) (t : Nat) : Tags := (x, t) :: T.erase x
def Tags.get? (T : Tags) (x : VarId) : Option Nat := (T.find? (·.1 == x)).map Prod.snd

/-- `d := op args`: a copy has the constructor of the original. -/
def Tags.op (T : Tags) (d : VarId) : PrimOp → List VarId → Tags
  | .copy, [x] => match T.get? x with | some t => T.set d t | none => T.erase d
  | _, _ => T.erase d

mutual
/-- What each jump to `j` passes at position `i`, added to `acc`. `none` when one of them is not known. -/
def jumpTags (j : JoinPointId) (i : Nat) (T : Tags) (acc : List Nat) : Code → Option (List Nat)
  | .letLit d _ _ k => jumpTags j i (T.erase d) acc k
  | .letOp d _ op args k => jumpTags j i (T.op d op args) acc k
  | .alloc d t _ _ k => jumpTags j i [(d, t)] acc k
  | .reuse d _ t _ _ k => jumpTags j i [(d, t)] acc k
  | .rcInc _ _ k => jumpTags j i T acc k
  | .rcDec _ _ k => jumpTags j i T acc k
  | .call _ _ _ _ k => jumpTags j i [] acc k
  | .cases _ as df => do optTags j i T (← altTags j i T acc as) df
  | .jp _ _ b k => do jumpTags j i T (← jumpTags j i [] acc b) k
  | .jmp j' args =>
    if j' != j then some acc else do
      let t ← T.get? (← args[i]?)
      return if acc.contains t then acc else t :: acc
  | .guard _ f r => do jumpTags j i T (← jumpTags j i T acc f) r
  | .ret _ | .unreachable => some acc
def altTags (j : JoinPointId) (i : Nat) (T : Tags) (acc : List Nat) : List (Alt Code) → Option (List Nat)
  | [] => some acc
  | .litAlt _ b :: as => do altTags j i T (← jumpTags j i T acc b) as
  | .ctorAlt _ os ss b :: as => do
    altTags j i T (← jumpTags j i (if os.isEmpty && ss.isEmpty then T else []) acc b) as
def optTags (j : JoinPointId) (i : Nat) (T : Tags) (acc : List Nat) : Option Code → Option (List Nat)
  | none => some acc
  | some b => jumpTags j i T acc b
end

mutual
/-- Send each jump to `j` to the join of the constructor it passes. -/
def redirect (j : JoinPointId) (i : Nat) (to : List (Nat × JoinPointId)) (T : Tags) : Code → Code
  | .letLit d t l k => .letLit d t l (redirect j i to (T.erase d) k)
  | .letOp d t op args k => .letOp d t op args (redirect j i to (T.op d op args) k)
  | .alloc d t os ss k => .alloc d t os ss (redirect j i to [(d, t)] k)
  | .reuse d s t os ss k => .reuse d s t os ss (redirect j i to [(d, t)] k)
  | .rcInc x n k => .rcInc x n (redirect j i to T k)
  | .rcDec x n k => .rcDec x n (redirect j i to T k)
  | .call d t f args k => .call d t f args (redirect j i to [] k)
  | .cases x as df => .cases x (redirectAlts j i to T as) (redirectOpt j i to T df)
  | .jp j' ps b k => .jp j' ps (redirect j i to [] b) (redirect j i to T k)
  | .jmp j' args =>
    if j' != j then .jmp j' args else
      match args[i]?.bind T.get? |>.bind (fun t => to.find? (·.1 == t)) with
      | some (_, j2) => .jmp j2 args
      | none => .jmp j' args
  | .guard c f r => .guard c (redirect j i to T f) (redirect j i to T r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def redirectAlts (j : JoinPointId) (i : Nat) (to : List (Nat × JoinPointId)) (T : Tags) :
    List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (redirect j i to T b) :: redirectAlts j i to T as
  | .ctorAlt t os ss b :: as =>
    .ctorAlt t os ss (redirect j i to (if os.isEmpty && ss.isEmpty then T else []) b) :: redirectAlts j i to T as
def redirectOpt (j : JoinPointId) (i : Nat) (to : List (Nat × JoinPointId)) (T : Tags) : Option Code → Option Code
  | none => none
  | some b => some (redirect j i to T b)
end

/-- The alternative of constructor `t`, if it binds no fields. -/
def altOf (t : Nat) : List (Alt Code) → Option Code
  | [] => none
  | .ctorAlt t' os ss b :: as => if t' == t then (if os.isEmpty && ss.isEmpty then some b else none) else altOf t as
  | .litAlt .. :: _ => none

/-! ## New names for the parameters -/

/-- The variables with another name in the new code. -/
abbrev Ren := List (VarId × VarId)

def ren (σ : Ren) (x : VarId) : VarId := ((σ.find? (·.1 == x)).map Prod.snd).getD x

mutual
/-- Give the variables that `c` reads their new names. -/
def rename (σ : Ren) : Code → Code
  | .letLit d t l k => .letLit d t l (rename σ k)
  | .letOp d t op args k => .letOp d t op (args.map (ren σ)) (rename σ k)
  | .alloc d t os ss k => .alloc d t (os.map (ren σ)) (ss.map fun (x, s) => (ren σ x, s)) (rename σ k)
  | .reuse d s t os ss k => .reuse d (ren σ s) t (os.map (ren σ)) (ss.map fun (x, s) => (ren σ x, s)) (rename σ k)
  | .rcInc x n k => .rcInc (ren σ x) n (rename σ k)
  | .rcDec x n k => .rcDec (ren σ x) n (rename σ k)
  | .call d t f args k => .call d t f (args.map (ren σ)) (rename σ k)
  | .cases x as df => .cases (ren σ x) (renameAlts σ as) (renameOpt σ df)
  | .jp j ps b k => .jp j ps (rename σ b) (rename σ k)
  | .jmp j args => .jmp j (args.map (ren σ))
  | .guard c f r => .guard (c.renameVars (ren σ)) (rename σ f) (rename σ r)
  | .ret x => .ret (ren σ x)
  | .unreachable => .unreachable
def renameAlts (σ : Ren) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (rename σ b) :: renameAlts σ as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (rename σ b) :: renameAlts σ as
def renameOpt (σ : Ren) : Option Code → Option Code
  | none => none
  | some b => some (rename σ b)
end

/-- `qs` are the new names of `ps`. -/
def addRen : List Param → List Param → Ren → Ren
  | p :: ps, q :: qs, σ => addRen ps qs ((p.id, q.id) :: σ)
  | _, _, σ => σ

/-! ## The plan -/

/-- What became of a join: one for each constructor of parameter `i`, or its jumps go on with the arguments `is`. -/
inductive Hint where
  | split (i : Nat) (to : List (Nat × JoinPointId))
  | fwd (is : List Nat)

/-- The joins for the constructors `ts`, with parameters from `nv` upwards. -/
def joins (ps : List Param) (as : List (Alt Code)) (nv : Nat) : List (Nat × JoinPointId) → Option (Code → Code)
  | [] => some id
  | (t, j) :: rest => do
    let b ← altOf t as
    let inner ← joins ps as (nv + ps.length) rest
    let qs := ps.zipIdx.map fun (p, n) => { p with id := nv + n }
    return fun k => .jp j qs (rename (addRen ps qs []) b) (inner k)

/-- One join: split it if its body is a `cases` on a parameter and all jumps pass a known constructor. The first of
    the new joins keeps the name `j`. -/
def split? (j : JoinPointId) (ps : List Param) (b k : Code) (nv nj : Nat) :
    Option (Code × Nat × List (Nat × JoinPointId)) := do
  let .cases x as none := b | none
  let i ← ps.findIdx? (·.id == x)
  let ts ← jumpTags j i [] [] k
  guard (!ts.isEmpty)
  let to := ts.zipIdx.map fun (t, n) => (t, if n == 0 then j else nj + n - 1)
  let wrap ← joins ps as nv to
  return (wrap (redirect j i to [] k), i, to)

mutual
/-- `code` binds the join `i`. -/
def binds (i : JoinPointId) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => binds i k
  | .cases _ as df => bindsAlts i as || bindsOpt i df
  | .jp j _ b k => j == i || binds i b || binds i k
  | .guard _ f r => binds i f || binds i r
  | .jmp .. | .ret _ | .unreachable => false
def bindsAlts (i : JoinPointId) : List (Alt Code) → Bool
  | [] => false
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => binds i b || bindsAlts i as
def bindsOpt (i : JoinPointId) : Option Code → Bool
  | none => false
  | some b => binds i b
end

/-- The arguments for `i` of a jump `jmp j xs`, where `jp j ps := jmp i ys` and `is` are the places of `ys` in `ps`. -/
def pick (is : List Nat) (xs : List VarId) : Option (List VarId) := is.mapM (xs[·]?)

mutual
/-- Send the jumps to `j` on to `i`. -/
def forward (j i : JoinPointId) (is : List Nat) : Code → Code
  | .letLit d t l k => .letLit d t l (forward j i is k)
  | .letOp d t op args k => .letOp d t op args (forward j i is k)
  | .alloc d t os ss k => .alloc d t os ss (forward j i is k)
  | .reuse d s t os ss k => .reuse d s t os ss (forward j i is k)
  | .rcInc x n k => .rcInc x n (forward j i is k)
  | .rcDec x n k => .rcDec x n (forward j i is k)
  | .call d t f args k => .call d t f args (forward j i is k)
  | .cases x as df => .cases x (forwardAlts j i is as) (forwardOpt j i is df)
  | .jp j' ps b k => .jp j' ps (forward j i is b) (forward j i is k)
  | .jmp j' args =>
    if j' != j then .jmp j' args else
      match pick is args with
      | some args' => .jmp i args'
      | none => .jmp j' args
  | .guard c f r => .guard c (forward j i is f) (forward j i is r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def forwardAlts (j i : JoinPointId) (is : List Nat) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (forward j i is b) :: forwardAlts j i is as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (forward j i is b) :: forwardAlts j i is as
def forwardOpt (j i : JoinPointId) (is : List Nat) : Option Code → Option Code
  | none => none
  | some b => some (forward j i is b)
end

/-- `forward`, if the body of `j` is a jump that passes parameters of `j`. The join goes away: its own jump
    passes no known constructor and would keep `i` whole. `jumpTags` gives `some []` only without a jump to `j`. -/
def forward? (j : JoinPointId) (ps : List Param) (b k : Code) : Option (Code × List Nat) := do
  let .jmp i ys := b | none
  guard (i != j && !binds i k && !binds j k && ps.length == (ps.map (·.id)).eraseDups.length)
  let is ← ys.mapM fun y => ps.findIdx? (·.id == y)
  let k' := forward j i is k
  guard (jumpTags j 0 [] [] k' == some [])
  return (k', is)

/-- The next unused names, and what became of the joins. -/
abbrev PlanM := StateM (Nat × Nat × List (JoinPointId × Hint))

mutual
def plan : Code → PlanM Code
  | .letLit d t l k => return .letLit d t l (← plan k)
  | .letOp d t op args k => return .letOp d t op args (← plan k)
  | .alloc d t os ss k => return .alloc d t os ss (← plan k)
  | .reuse d s t os ss k => return .reuse d s t os ss (← plan k)
  | .rcInc x n k => return .rcInc x n (← plan k)
  | .rcDec x n k => return .rcDec x n (← plan k)
  | .call d t f args k => return .call d t f args (← plan k)
  | .cases x as df => return .cases x (← planAlts as) (← planOpt df)
  | .jp j ps b k => do
    let b ← plan b
    let k ← plan k
    let (nv, nj, H) ← get
    if let some (c, i, to) := split? j ps b k nv nj then
      set (nv + to.length * ps.length, nj + to.length, (j, Hint.split i to) :: H)
      return c
    if let some (c, is) := forward? j ps b k then
      set (nv, nj, (j, Hint.fwd is) :: H)
      return c
    return .jp j ps b k
  | .jmp j args => return .jmp j args
  | .guard c f r => return .guard c (← plan f) (← plan r)
  | .ret x => return .ret x
  | .unreachable => return .unreachable
def planAlts : List (Alt Code) → PlanM (List (Alt Code))
  | [] => return []
  | .litAlt l b :: as => return .litAlt l (← plan b) :: (← planAlts as)
  | .ctorAlt t os ss b :: as => return .ctorAlt t os ss (← plan b) :: (← planAlts as)
def planOpt : Option Code → PlanM (Option Code)
  | none => return none
  | some b => return some (← plan b)
end

/-! ## The check -/

/-- Where the jumps to an old join go. The first two keep the names and targets that hold where the join is made. -/
inductive Target where
  | same (j : JoinPointId) (σ : Ren) (J : List (JoinPointId × Target))
  | split (i : Nat) (to : List (Nat × JoinPointId)) (σ : Ren) (J : List (JoinPointId × Target))
  | fwd (is : List Nat) (t : Target)

abbrev Joins := List (JoinPointId × Target)

def Joins.get? (J : Joins) (j : JoinPointId) : Option Target := (J.find? (·.1 == j)).map Prod.snd

/-- The new joins that the jumps can reach. -/
def Target.names : Target → List JoinPointId
  | .same j _ _ => [j]
  | .split _ to _ _ => to.map Prod.snd
  | .fwd _ t => t.names

def Joins.free (J : Joins) (j : JoinPointId) : Bool := J.all fun e => !e.2.names.contains j

/-- The jump with the old arguments `args` is the new jump `jmp j' args'`. -/
def jumpOk (σ : Ren) (T : Tags) (args : List VarId) (j' : JoinPointId) (args' : List VarId) : Target → Bool
  | .same j _ _ => j' == j && args' == args.map (ren σ)
  | .split i to _ _ =>
    (match args[i]?.bind T.get? with | some t => to.contains (t, j') | none => false) && args' == args.map (ren σ)
  | .fwd is t => match pick is args with | some xs => jumpOk σ T xs j' args' t | none => false

/-- `d` may be bound: it is an old name, and no renamed one. -/
def bindOk (nv : Nat) (σ : Ren) (d : VarId) : Bool := decide (d < nv) && σ.all (·.1 != d)

/-- `new` has the names from `old`. -/
def readOk (nv : Nat) (σ : Ren) (old new : List VarId) : Bool := old.all (· < nv) && new == old.map (ren σ)

/-- New parameters `qs` for `ps`: other names than all before. -/
def paramsOk (nv : Nat) : List Param → List Param → Ren → Bool
  | [], [], _ => true
  | p :: ps, q :: qs, σ => decide (nv ≤ q.id) && σ.all (·.2 != q.id) && paramsOk nv ps qs ((p.id, q.id) :: σ)
  | _, _, _ => false

def altsOk (nv : Nat) (σ : Ren) (T : Tags) (ok : Tags → Code → Code → Bool) : List (Alt Code) → List (Alt Code) → Bool
  | [], [] => true
  | .litAlt l b :: as, .litAlt l' b' :: as' => decide (l = l') && ok T b b' && altsOk nv σ T ok as as'
  | .ctorAlt t os ss b :: as, .ctorAlt t' os' ss' b' :: as' =>
    t == t' && os == os' && decide (ss = ss') && os.all (bindOk nv σ) && ss.all (bindOk nv σ ·.1) &&
      ok (if os.isEmpty && ss.isEmpty then T else []) b b' && altsOk nv σ T ok as as'
  | _, _ => false

def optOk (ok : Code → Code → Bool) : Option Code → Option Code → Bool
  | none, none => true
  | some b, some b' => ok b b'
  | _, _ => false

/-- The new joins for `jp j ps (cases _ as)`, one for each of the constructors `todo`. `J` holds outside of `j`. -/
def splitOk (nv : Nat) (σ : Ren) (J J' : Joins) (ps : List Param) (as : List (Alt Code)) (ok : Ren → Code → Code → Bool)
    (last : List (Nat × JoinPointId) → Code → Bool) : List (Nat × JoinPointId) → List (Nat × JoinPointId) → Code → Bool
  | [], made, new => last made new
  | (t, j2) :: todo, made, .jp j' qs b' k' =>
    j' == j2 && J.free j2 && J'.free j2 && made.all (·.2 != j2) && paramsOk nv ps qs σ &&
      (match altOf t as with | some b => ok (addRen ps qs σ) b b' | none => false) &&
      splitOk nv σ J J' ps as ok last todo ((t, j2) :: made) k'
  | _, _, _ => false

/-- The new body does what the old one does. `nv`: the first new variable. `H`: the hints. `T`: known constructors of
    old variables. -/
def check (nv : Nat) (H : List (JoinPointId × Hint)) : Nat → Ren → Tags → Joins → Code → Code → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, σ, T, J, .jp j ps b k, new =>
    ps.all (·.id < nv) &&
    match (H.find? (·.1 == j)).map Prod.snd with
    | none =>
      match new with
      | .jp j' ps' b' k' =>
        let J' := (j, .same j σ J) :: J
        j == j' && decide (ps = ps') && ps.all (bindOk nv σ ·.id) && J.free j && check nv H n σ [] J' b b' && check nv H n σ T J' k k'
      | _ => false
    | some (.fwd is) =>
      match b with
      | .jmp i ys =>
        i != j && pick is (ps.map (·.id)) == some ys && decide (ps.map (·.id)).Nodup &&
          (match J.get? i with | some t => check nv H n σ T ((j, .fwd is t) :: J) k new | none => false)
      | _ => false
    | some (.split i to) =>
      match b with
      | .cases x as none =>
        let J0 := J.filter (·.1 != j)
        (ps[i]?).map (·.id) == some x && decide (ps.map (·.id)).Nodup &&
          splitOk nv σ J J0 ps as (fun σ' => check nv H n σ' [] J0)
            (fun made => check nv H n σ T ((j, .split i made σ J0) :: J) k) to [] new
      | _ => false
  | n + 1, σ, T, J, .letLit d t l k, .letLit d' t' l' k' =>
    d == d' && decide (t = t') && decide (l = l') && bindOk nv σ d && check nv H n σ (T.erase d) J k k'
  | n + 1, σ, T, J, .letOp d t op xs k, .letOp d' t' op' xs' k' =>
    d == d' && decide (t = t') && decide (op = op') && bindOk nv σ d && readOk nv σ xs xs' && check nv H n σ (T.op d op xs) J k k'
  | n + 1, σ, _, J, .alloc d t os ss k, .alloc d' t' os' ss' k' =>
    d == d' && t == t' && bindOk nv σ d && readOk nv σ os os' && readOk nv σ (ss.map Prod.fst) (ss'.map Prod.fst) &&
      decide (ss.map Prod.snd = ss'.map Prod.snd) && check nv H n σ [(d, t)] J k k'
  | n + 1, σ, _, J, .reuse d s t os ss k, .reuse d' s' t' os' ss' k' =>
    d == d' && t == t' && bindOk nv σ d && readOk nv σ [s] [s'] && readOk nv σ os os' &&
      readOk nv σ (ss.map Prod.fst) (ss'.map Prod.fst) && decide (ss.map Prod.snd = ss'.map Prod.snd) && check nv H n σ [(d, t)] J k k'
  | n + 1, σ, T, J, .rcInc x m k, .rcInc x' m' k' | n + 1, σ, T, J, .rcDec x m k, .rcDec x' m' k' =>
    m == m' && readOk nv σ [x] [x'] && check nv H n σ T J k k'
  | n + 1, σ, _, J, .call d t f xs k, .call d' t' f' xs' k' =>
    d == d' && decide (t = t') && f == f' && bindOk nv σ d && readOk nv σ xs xs' && check nv H n σ [] J k k'
  | n + 1, σ, T, J, .cases x as df, .cases x' as' df' =>
    readOk nv σ [x] [x'] && altsOk nv σ T (fun T' => check nv H n σ T' J) as as' && optOk (check nv H n σ T J) df df'
  | _ + 1, σ, T, J, .jmp j xs, .jmp j' xs' =>
    xs.all (· < nv) && match J.get? j with | some t => jumpOk σ T xs j' xs' t | none => false
  | n + 1, σ, T, J, .guard c f r, .guard c' f' r' =>
    c.readVars.all (· < nv) && decide (c' = c.renameVars (ren σ)) && check nv H n σ T J f f' && check nv H n σ T J r r'
  | _ + 1, σ, _, _, .ret x, .ret x' => readOk nv σ [x] [x']
  | _ + 1, _, _, _, .unreachable, .unreachable => true
  | _, _, _, _, _, _ => false

/-- Longer than any path through the code of a declaration. -/
def fuel : Nat := 1000000

def checkDecl (H : List (JoinPointId × Hint)) (d d' : Decl) : Bool :=
  d'.name == d.name && decide (d'.params = d.params) && check (d.maxVar + 1) H fuel [] [] [] d.body d'.body

/-- Plan, then check. A declaration where nothing changes stays as it is. -/
def runDecl (d : Decl) : Decl × List (JoinPointId × Hint) :=
  let (body, _, _, H) := (plan d.body).run (d.maxVar + 1, d.body.maxJp + 1, [])
  let d' := { d with body }
  if !H.isEmpty && checkDecl H d d' then (d', H) else (d, [])

/-- The check covers the unchanged declarations too, so that nothing has to be known about `Decl.maxVar`. -/
def runChecked (m : Module) : Module :=
  if m.decls.all fun d => let r := runDecl d; checkDecl r.2 d r.1 then { m with decls := m.decls.map (runDecl · |>.1) } else m

def idle (m : Module) : Bool := m.decls.all fun d => ((plan d.body).run (d.maxVar + 1, d.body.maxJp + 1, [])).2.2.2.isEmpty

/-- A module where nothing changes needs no check. -/
def runModule (m : Module) : Module := if idle m then m else runChecked m

end LeanNative.Transform.JoinCases
