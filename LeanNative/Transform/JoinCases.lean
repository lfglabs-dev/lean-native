import LeanNative.Transform.InlineCases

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
-/

namespace LeanNative.Transform.JoinCases
open LeanNative.IR LeanNative.IR.LNIR0

/-- The constructors of the cells made on this path. -/
abbrev Tags := List (VarId × Nat)

def Tags.erase (T : Tags) (x : VarId) : Tags := T.filter (·.1 != x)
def Tags.set (T : Tags) (x : VarId) (t : Nat) : Tags := (x, t) :: T.erase x
def Tags.get? (T : Tags) (x : VarId) : Option Nat := (T.find? (·.1 == x)).map Prod.snd

/-- These calls write a field and leave the constructor alone. -/
def keepsTags (f : String) : Bool :=
  f.startsWith "lean_native_rt_ctor_set" && f != "lean_native_rt_ctor_set_tag"

mutual
/-- What each jump to `j` passes at position `i`, added to `acc`. `none` when one of them is not known. -/
def jumpTags (j : JoinPointId) (i : Nat) (T : Tags) (acc : List Nat) : Code → Option (List Nat)
  | .letLit d _ _ k => jumpTags j i (T.erase d) acc k
  | .letOp d _ op args k =>
    let T' := match op, args.map T.get? with
      | .copy, [some t] => T.set d t
      | _, _ => T.erase d
    jumpTags j i T' acc k
  | .alloc d t _ _ k | .reuse d _ t _ _ k => jumpTags j i (T.set d t) acc k
  | .rcInc _ _ k => jumpTags j i T acc k
  | .rcDec x _ k => jumpTags j i (T.erase x) acc k
  | .call d _ f _ k => jumpTags j i (if keepsTags f then T.erase d else []) acc k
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
  | .letOp d t op args k =>
    let T' := match op, args.map T.get? with
      | .copy, [some t] => T.set d t
      | _, _ => T.erase d
    .letOp d t op args (redirect j i to T' k)
  | .alloc d t os ss k => .alloc d t os ss (redirect j i to (T.set d t) k)
  | .reuse d s t os ss k => .reuse d s t os ss (redirect j i to (T.set d t) k)
  | .rcInc x n k => .rcInc x n (redirect j i to T k)
  | .rcDec x n k => .rcDec x n (redirect j i to (T.erase x) k)
  | .call d t f args k => .call d t f args (redirect j i to (if keepsTags f then T.erase d else []) k)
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

/-- The joins for the constructors `ts`: the first keeps the name `j`, the others take `nj`, `nj+1`, … and
    new parameters from `nv` upwards. -/
def joins (ps : List Param) (as : List (Alt Code)) (nv : Nat) : List (Nat × JoinPointId) → Bool → Option (Code → Code)
  | [], _ => some id
  | (t, j) :: rest, first => do
    let b ← altOf t as
    let inner ← joins ps as (nv + if first then 0 else ps.length) rest false
    if first then return fun k => .jp j ps b (inner k)
    let qs := ps.zipIdx.map fun (p, n) => { p with id := nv + n }
    return fun k => .jp j qs (InlineCases.bindCopies ((ps.zip qs).map fun (p, q) => (p.id, p.ty, q.id)) b) (inner k)

/-- One join: split it if its body is a `cases` on a parameter and all jumps pass a known constructor. -/
def split? (j : JoinPointId) (ps : List Param) (b k : Code) (nv nj : Nat) : Option Code := do
  let .cases x as none := b | none
  let i ← ps.findIdx? (·.id == x)
  let ts ← jumpTags j i [] [] k
  guard (!ts.isEmpty)
  let to := ts.zipIdx.map fun (t, n) => (t, if n == 0 then j else nj + n - 1)
  let wrap ← joins ps as nv to true
  return wrap (redirect j i to [] k)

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
def forward? (j : JoinPointId) (ps : List Param) (b k : Code) : Option Code := do
  let .jmp i ys := b | none
  guard (i != j && !binds i k && !binds j k && ps.length == (ps.map (·.id)).eraseDups.length)
  let is ← ys.mapM fun y => ps.findIdx? (·.id == y)
  let k' := forward j i is k
  guard (jumpTags j 0 [] [] k' == some [])
  return k'

/- `nv` and `nj` are the next unused names. -/
mutual
def code (nv nj : Nat) : Code → Code × Nat × Nat
  | .letLit d t l k => let r := code nv nj k; (.letLit d t l r.1, r.2)
  | .letOp d t op args k => let r := code nv nj k; (.letOp d t op args r.1, r.2)
  | .alloc d t os ss k => let r := code nv nj k; (.alloc d t os ss r.1, r.2)
  | .reuse d s t os ss k => let r := code nv nj k; (.reuse d s t os ss r.1, r.2)
  | .rcInc x n k => let r := code nv nj k; (.rcInc x n r.1, r.2)
  | .rcDec x n k => let r := code nv nj k; (.rcDec x n r.1, r.2)
  | .call d t f args k => let r := code nv nj k; (.call d t f args r.1, r.2)
  | .cases x as df =>
    let r := codeAlts nv nj as
    let q := codeOpt r.2.1 r.2.2 df
    (.cases x r.1 q.1, q.2)
  | .jp j ps b k =>
    let r := code nv nj b
    let q := code r.2.1 r.2.2 k
    match split? j ps r.1 q.1 q.2.1 q.2.2 with
    | some c => (c, max q.2.1 (c.maxVar + 1), max q.2.2 (c.maxJp + 1))
    | none => ((forward? j ps r.1 q.1).getD (.jp j ps r.1 q.1), q.2)
  | .jmp j args => (.jmp j args, nv, nj)
  | .guard c f r =>
    let a := code nv nj f
    let b := code a.2.1 a.2.2 r
    (.guard c a.1 b.1, b.2)
  | .ret x => (.ret x, nv, nj)
  | .unreachable => (.unreachable, nv, nj)
def codeAlts (nv nj : Nat) : List (Alt Code) → List (Alt Code) × Nat × Nat
  | [] => ([], nv, nj)
  | .litAlt l b :: as =>
    let r := code nv nj b
    let q := codeAlts r.2.1 r.2.2 as
    (.litAlt l r.1 :: q.1, q.2)
  | .ctorAlt t os ss b :: as =>
    let r := code nv nj b
    let q := codeAlts r.2.1 r.2.2 as
    (.ctorAlt t os ss r.1 :: q.1, q.2)
def codeOpt (nv nj : Nat) : Option Code → Option Code × Nat × Nat
  | none => (none, nv, nj)
  | some b => let r := code nv nj b; (some r.1, r.2)
end

def runDecl (d : Decl) : Decl := { d with body := (code (d.maxVar + 1) (d.body.maxJp + 1) d.body).1 }
def runModule (m : Module) : Module := { m with decls := m.decls.map runDecl }

end LeanNative.Transform.JoinCases
