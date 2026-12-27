import LeanNative.IR.LNIR0

/-! Jump past a test whose result is known.
A join may start with a `cases` on one of its parameters, and a jump may pass an object that was just
built there. Then the constructor is known, and the jump can go to the code of that alternative.

`outline` gives each alternative of such a join a join of its own, so that a jump can reach it.
`thread` changes the jumps. Neither copies code, and neither changes the heap at any point, so there
is no question of what a runtime call may see. -/
namespace LeanNative.Transform.ThreadCase
open LeanNative.IR LeanNative.IR.LNIR0

/-- One scan looks at a fixed number of things, so that the pass stays linear. -/
def reach : Nat := 32

/-! ### A join for each alternative -/

mutual
/-- Every jump goes to a join below `n`, and never from the body of a join to the join itself.
`S` has the bits of the joins around the code. -/
def inScope (n S : Nat) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k
  | .rcDec _ _ k | .call _ _ _ _ k => inScope n S k
  | .cases _ as df => inScopeAlts n S as && inScopeOpt n S df
  | .jp j _ b k => j < n && inScope n (S ||| 1 <<< j) b && inScope n S k
  | .jmp j _ => j < n && !S.testBit j
  | .guard _ f r => inScope n S f && inScope n S r
  | .ret _ | .unreachable => true
def inScopeAlts (n S : Nat) : List (Alt Code) → Bool
  | [] => true
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => inScope n S b && inScopeAlts n S as
def inScopeOpt (n S : Nat) : Option Code → Bool
  | none => true
  | some b => inScope n S b
end

def ids (ps : List Param) : List VarId := ps.map Param.id

/-- An alternative that is only a jump can be reached already. -/
def Direct : Code → Bool
  | .jmp .. => true
  | _ => false

/-- The alternatives as jumps to the joins `j, j+1, …`. A constructor alternative that binds names
stays as it is. -/
def altJumps (j : JoinPointId) (args : List VarId) : List (Alt Code) → List (Alt Code)
  | .ctorAlt t [] [] b :: as => .ctorAlt t [] [] (if Direct b then b else .jmp j args) :: altJumps (j+1) args as
  | a :: as => a :: altJumps (j+1) args as
  | [] => []

/-- The joins `j, j+1, …` for the alternatives, around `k`. -/
def altJoins (j : JoinPointId) (ps : List Param) (k : Code) : List (Alt Code) → Code
  | .ctorAlt _ [] [] b :: as => if Direct b then altJoins (j+1) ps k as else .jp j ps b (altJoins (j+1) ps k as)
  | _ :: as => altJoins (j+1) ps k as
  | [] => k

/-- A jump looks at the first `reach` alternatives only, so a longer test stays as it is. -/
def splits (sel : VarId → Bool) (ps : List Param) (x : VarId) (as : List (Alt Code)) : Bool :=
  sel x && (ps.drop reach).isEmpty && (as.drop reach).isEmpty && (ids ps).Nodup && (ids ps).contains x && as.any fun
    | .ctorAlt _ [] [] b => !Direct b
    | _ => false

/- `n` is the next unused join. -/
mutual
def outline (sel : VarId → Bool) (n : Nat) : Code → Code × Nat
  | .letLit d t l k => let r := outline sel n k; (.letLit d t l r.1, r.2)
  | .letOp d t op args k => let r := outline sel n k; (.letOp d t op args r.1, r.2)
  | .alloc d tag os ss k => let r := outline sel n k; (.alloc d tag os ss r.1, r.2)
  | .reuse d slot tag os ss k => let r := outline sel n k; (.reuse d slot tag os ss r.1, r.2)
  | .rcInc x c k => let r := outline sel n k; (.rcInc x c r.1, r.2)
  | .rcDec x c k => let r := outline sel n k; (.rcDec x c r.1, r.2)
  | .call d t f args k => let r := outline sel n k; (.call d t f args r.1, r.2)
  | .cases x as df =>
    let r := outlineAlts sel n as
    let q := outlineOpt sel r.2 df
    (.cases x r.1 q.1, q.2)
  | .jp j ps b k =>
    let r := outline sel n b
    let q := outline sel r.2 k
    match r.1 with
    | .cases x as df =>
      if splits sel ps x as then
        (altJoins q.2 ps (.jp j ps (.cases x (altJumps q.2 (ids ps) as) df) q.1) as, q.2 + as.length)
      else (.jp j ps r.1 q.1, q.2)
    | _ => (.jp j ps r.1 q.1, q.2)
  | .guard c f r =>
    let a := outline sel n f
    let b := outline sel a.2 r
    (.guard c a.1 b.1, b.2)
  | .jmp j args => (.jmp j args, n)
  | .ret x => (.ret x, n)
  | .unreachable => (.unreachable, n)
def outlineAlts (sel : VarId → Bool) (n : Nat) : List (Alt Code) → List (Alt Code) × Nat
  | [] => ([], n)
  | .litAlt l b :: as =>
    let r := outline sel n b
    let q := outlineAlts sel r.2 as
    (.litAlt l r.1 :: q.1, q.2)
  | .ctorAlt t os ss b :: as =>
    let r := outline sel n b
    let q := outlineAlts sel r.2 as
    (.ctorAlt t os ss r.1 :: q.1, q.2)
def outlineOpt (sel : VarId → Bool) (n : Nat) : Option Code → Option Code × Nat
  | none => (none, n)
  | some b => let r := outline sel n b; (some r.1, r.2)
end

/-! ### Jumps to the known alternative -/

/-- What is known of the object that a name holds. -/
structure Fact where
  name : VarId
  /-- The declaration built the object itself, so a later object cannot have its address. -/
  own : Bool
  tag : Nat
  /-- Names that hold the first object fields. -/
  objs : List VarId

abbrev Known := List Fact

def Known.erase (K : Known) (x : VarId) : Known :=
  K.filter fun f => f.name != x && !f.objs.contains x

def Known.get? (K : Known) (x : VarId) : Option Fact := K.find? (·.name == x)

def Known.add (K : Known) (f : Fact) : Known :=
  let K := (K.erase f.name).take reach
  if f.objs.contains f.name then K else f :: K

/-- What `d := op args` tells about `d`. -/
def Known.bind (K : Known) (d : VarId) (op : PrimOp) (args : List VarId) : Known :=
  let src := match op, args with
    | .copy, [x] => some x
    | .projObj i, [x] => (K.get? x).bind (·.objs[i]?)
    | _, _ => none
  match src.bind K.get? with
  | some f => K.add { f with name := d }
  | none => K.erase d

/-- Where a join leads that does nothing but test one parameter and jump. -/
structure Way where
  join : JoinPointId
  params : List VarId
  /-- The tested parameter. `none` when the join only jumps. -/
  test : Option VarId
  exits : List (Nat × JoinPointId × List VarId)

def exitOf (j : JoinPointId) (t : Nat) : Code → Option (Nat × JoinPointId × List VarId)
  | .jmp i args => if i != j then some (t, i, args) else none
  | _ => none

/-- The exits of the first alternatives. It ends before the first one that it cannot describe, so
an earlier alternative never hides behind a later one. -/
def exitsOf (j : JoinPointId) : Nat → List (Alt Code) → List (Nat × JoinPointId × List VarId)
  | w+1, .ctorAlt t [] [] b :: as =>
    match exitOf j t b with
    | some e => e :: exitsOf j w as
    | none => []
  | _, _ => []

def wayOf (j : JoinPointId) (params : List Param) (b : Code) : Option Way :=
  let ps := ids params
  if !((params.drop reach).isEmpty && ps.Nodup) then none
  else match b with
  | .cases x as _ => if ps.contains x then some ⟨j, ps, some x, exitsOf j reach as⟩ else none
  | .jmp .. => (exitOf j 0 b).map fun e => ⟨j, ps, none, [e]⟩
  | _ => none

abbrev Ways := List Way

/-- A new join `j` hides an outer one with this name. -/
def Ways.enter (W : Ways) (j : JoinPointId) (w : Option Way) : Ways :=
  let W := W.filter fun w => w.join != j && w.exits.all (·.2.1 != j)
  match w with
  | some w => w :: W.take reach
  | none => W

def value (ps args : List VarId) (x : VarId) : Option VarId := (ps.zip args).lookup x

/-- The exit that a jump with these arguments takes, if the test is decided. -/
def Way.exit? (w : Way) (K : Known) (args : List VarId) : Option (Nat × JoinPointId × List VarId) :=
  match w.test with
  | none => w.exits.head?
  | some x => (value w.params args x).bind fun y => (K.get? y).bind fun f => w.exits.find? (·.1 == f.tag)

/-- One jump further. -/
def next? (K : Known) (W : Ways) (j : JoinPointId) (args : List VarId) : Option (JoinPointId × List VarId) := do
  let w ← W.find? (·.join == j)
  guard (w.params.length == args.length)
  let z ← w.exit? K args
  return (z.2.1, ← z.2.2.mapM (value w.params args))

def follow (K : Known) (W : Ways) : Nat → JoinPointId → List VarId → Code
  | 0, j, args => .jmp j args
  | n+1, j, args =>
    match next? K W j args with
    | some (i, xs) => follow K W n i xs
    | none => .jmp j args

/- `n` is the number of joins that one jump may pass. -/
mutual
def thread (n : Nat) (K : Known) (W : Ways) : Code → Code
  | .letLit d t l k => .letLit d t l (thread n (K.erase d) W k)
  | .letOp d t op args k => .letOp d t op args (thread n (K.bind d op args) W k)
  | .alloc d tag os ss k => .alloc d tag os ss (thread n (Known.add (K.filter (·.own)) ⟨d, true, tag, os.take reach⟩) W k)
  | .reuse d slot tag os ss k => .reuse d slot tag os ss (thread n [] W k)
  | .rcInc x c k => .rcInc x c (thread n K W k)
  | .rcDec x c k => .rcDec x c (thread n K W k)
  | .call d t f args k => .call d t f args (thread n [] W k)
  | .cases x as df => .cases x (threadAlts n K W x as) (threadOpt n K W df)
  | .jp j ps b k =>
    let b := thread n [] (W.enter j none) b
    .jp j ps b (thread n K (W.enter j (wayOf j ps b)) k)
  | .jmp j args => follow K W n j args
  | .guard c f r => .guard c (thread n K W f) (thread n K W r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def threadAlts (n : Nat) (K : Known) (W : Ways) (x : VarId) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (thread n K W b) :: threadAlts n K W x as
  | .ctorAlt t [] [] b :: as =>
    .ctorAlt t [] [] (thread n (if (K.get? x).isSome then K else K.add ⟨x, false, t, []⟩) W b) :: threadAlts n K W x as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (thread n [] W b) :: threadAlts n K W x as
def threadOpt (n : Nat) (K : Known) (W : Ways) : Option Code → Option Code
  | none => none
  | some b => some (thread n K W b)
end

end LeanNative.Transform.ThreadCase
