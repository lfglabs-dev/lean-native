import Std.Data.HashMap
import Std.Data.HashSet
import LeanNative.Transform.InlineCases
import LeanNative.Transform.FoldScalarInit

/-! EXPERIMENTAL and unproved: a prototype to measure what known allocations are worth.
It walks each path with the objects allocated on it. Such an object stays virtual until something
needs its address; then it is allocated at that place, or never. On the way `isShared`, `cases`,
projections, field writes and reference counts of the object are decided from what is known. A join
is copied to a jump when it has one jump, or when the copy is small and a known argument decides
something in it. -/
namespace LeanNative.Transform.KnownCases
open LeanNative.IR LeanNative.IR.LNIR0

structure Config where
  /-- Part 1: fold `isShared`. -/
  shared : Bool := true
  /-- Part 2: fold `cases` on a known constructor or literal. -/
  cases : Bool := true
  /-- Part 3: copy a join to its jumps. -/
  joins : Bool := true
  /-- Fold writes of object fields into the allocation. Needs a law for `lean_native_rt_ctor_set`,
  which `SetterSpec` does not contain. -/
  objSet : Bool := true
  /-- A tested `isShared x = 0` counts as knowledge about `x`. -/
  tested : Bool := true
  /-- Leave objects at their allocation instead of moving or deleting them. -/
  virtual : Bool := true
  /-- A known literal alone is a reason to copy a join. LLVM threads those jumps too. -/
  litJoins : Bool := true
  /-- A known object alone is a reason to copy a join. -/
  objJoins : Bool := true
  /-- Largest body that is copied to more than one jump. -/
  maxBody : Nat := 128
  /-- Steps that all copies in one declaration may add. -/
  maxGrowth : Nat := 1024
  rounds : Nat := 3
  deriving Repr, Inhabited

structure Obj where
  tag : Nat
  objs : List VarId
  scs : List (VarId × ScalarTy)
  rc : Nat := 1
  deriving Inhabited

abbrev Map := Std.HashMap

mutual
inductive Join where
  | mk (id : JoinPointId) (ps : List Param) (body : Code) (env : Env) (extra : List VarId)
/-- Knowledge at one point of a path. `ren` maps names of the input, everything else is about names of the output. -/
inductive Env where
  | mk (ren : List (VarId × VarId)) (joins : List (JoinPointId × Join))
end
instance : Inhabited Env := ⟨.mk [] []⟩
def Env.ren : Env → List (VarId × VarId) | .mk r _ => r
def Env.joins : Env → List (JoinPointId × Join) | .mk _ j => j
def Env.bind (e : Env) (x y : VarId) : Env := .mk ((x, y) :: e.ren) e.joins
def Env.get (e : Env) (x : VarId) : VarId := (e.ren.lookup x).getD x

/-- Facts about names of the output. -/
structure Facts where
  virt : Map VarId Obj := {}
  uniq : Std.HashSet VarId := {}
  lits : Map VarId Lit := {}
  tags : Map VarId Nat := {}
  flds : Map (VarId × Nat) VarId := {}
  /-- `y := isShared x`. -/
  tests : Map VarId VarId := {}
  /-- Objects that were deleted without an allocation. -/
  gone : Std.HashSet VarId := {}
  /-- Increments that are not written yet. -/
  pend : List (VarId × Nat) := []
  deriving Inhabited

structure St where
  nv : Nat
  nj : Nat
  growth : Nat
  counts : Map JoinPointId Nat
  used : Std.HashSet JoinPointId := {}
  /-- For each kept join what all its jumps agree on. -/
  meets : Map JoinPointId (List (Bool × Option Lit) × Facts) := {}

abbrev M := StateM St
def freshV : M VarId := modifyGet fun s => (s.nv, { s with nv := s.nv + 1 })
def freshJ : M JoinPointId := modifyGet fun s => (s.nj, { s with nj := s.nj + 1 })

partial def jumps (m : Map JoinPointId Nat) : Code → Map JoinPointId Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k
  | .rcDec _ _ k | .call _ _ _ _ k => jumps m k
  | .cases _ as df =>
    let m := as.foldl (fun m a => match a with | .litAlt _ b | .ctorAlt _ _ _ b => jumps m b) m
    match df with | some b => jumps m b | none => m
  | .jp _ _ b k => jumps (jumps m b) k
  | .jmp j _ => m.insert j (m.getD j 0 + 1)
  | .guard _ a b => jumps (jumps m a) b
  | .ret _ | .unreachable => m

/-- Steps left after walking the code with `w` steps; `0` when it is larger. -/
partial def left (w : Nat) (c : Code) : Nat :=
  if w = 0 then 0 else match c with
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k
  | .rcDec _ _ k | .call _ _ _ _ k => left (w-1) k
  | .cases _ as df =>
    let w := as.foldl (fun w a => match a with | .litAlt _ b | .ctorAlt _ _ _ b => left w b) (w-1)
    match df with | some b => left w b | none => w
  | .jp _ _ b k => left (left (w-1) b) k
  | .guard _ a b => left (left (w-1) a) b
  | .jmp .. | .ret _ | .unreachable => w-1

/-- What is known about the argument of a jump. -/
inductive Known where | virtual | object | lit
  deriving BEq

abbrev Wrap := Code → Code

/-- Allocate a virtual object here. -/
partial def real (f : Facts) (x : VarId) : Facts × Wrap :=
  match f.virt[x]? with
  | none => (f, id)
  | some o =>
    let f := { f with virt := f.virt.erase x }
    let (f, w) := o.objs.foldl (fun (f, w) y => let (f, w') := real f y; (f, w ∘ w')) (f, id)
    let uniq := o.objs.foldl (fun u y => u.erase y) f.uniq
    let flds := (o.objs.zipIdx).foldl (fun m (y, i) => m.insert (x, i) y) f.flds
    let f := { f with flds, tags := f.tags.insert x o.tag, uniq := if o.rc = 1 then uniq.insert x else uniq }
    (f, w ∘ .alloc x o.tag o.objs o.scs ∘ (if o.rc = 1 then id else .rcInc x (o.rc - 1)))

def reals (f : Facts) (xs : List VarId) : Facts × Wrap :=
  xs.foldl (fun (f, w) x => let (f, w') := real f x; (f, w ∘ w')) (f, id)

/-- Write the increments that still wait. -/
def flush (f : Facts) : Facts × Wrap :=
  ({ f with pend := [], uniq := f.pend.foldl (fun u p => u.erase p.1) f.uniq },
    fun k => f.pend.foldl (fun k p => .rcInc p.1 p.2 k) k)

def inc (f : Facts) (x : VarId) (n : Nat) : Facts :=
  if n = 0 then f else
  match f.virt[x]? with
  | some o => { f with virt := f.virt.insert x { o with rc := o.rc + n } }
  | none =>
    match f.lits[x]? with
    | some _ => f
    | none => { f with pend := (x, n + (f.pend.lookup x).getD 0) :: f.pend.filter (·.1 != x) }

partial def dec (f : Facts) (x : VarId) (n : Nat) : Facts × Wrap :=
  if n = 0 then (f, id) else
  match f.virt[x]? with
  | some o =>
    if n < o.rc then ({ f with virt := f.virt.insert x { o with rc := o.rc - n } }, id)
    else o.objs.foldl (fun (f, w) y => let (f, w') := dec f y 1; (f, w ∘ w')) ({ f with virt := f.virt.erase x, gone := f.gone.insert x }, id)
  | none =>
    if (f.lits[x]?).isSome then (f, id) else
    let p := (f.pend.lookup x).getD 0
    let c := min p n
    let pend := f.pend.filter (·.1 != x)
    let f := { f with pend := if p = c then pend else (x, p - c) :: pend }
    if c = n then (f, id)
    else
      let (f, w) := flush f
      ({ f with uniq := f.uniq.erase x }, w ∘ .rcDec x (n - c))

/-- Forget what a write to `x` or giving `x` away can change. -/
def forget (f : Facts) (x : VarId) (width : Nat := 64) : Facts :=
  { f with uniq := f.uniq.erase x, tags := f.tags.erase x
           flds := (List.range width).foldl (fun m i => m.erase (x, i)) f.flds }

def scalarAt (o : Obj) (off : Nat) : Option (FoldScalarInit.Slots × (VarId × ScalarTy) × FoldScalarInit.Slots) :=
  if off < 8 * o.objs.length then none else FoldScalarInit.field? (off - 8 * o.objs.length) o.scs

/-- What holds at the definition of a join and still at one more jump to it. -/
def Facts.meet (f g : Facts) : Facts :=
  { lits := f.lits, gone := f.gone
    uniq := f.uniq.filter fun x => g.uniq.contains x && (g.pend.lookup x).isNone
    tags := f.tags.filter fun x t => g.tags[x]? == some t
    flds := f.flds.filter fun x y => g.flds[x]? == some y }

variable (cfg : Config) (own : String → Bool)

mutual
partial def go (e : Env) (f : Facts) : Code → M Code
  | .letLit d t l k => do
    let d' ← freshV
    return .letLit d' t l (← go (e.bind d d') { f with lits := f.lits.insert d' l } k)
  | .letOp d t op args k => do
    let args := args.map e.get
    let emit (f : Facts) (args : List VarId) : M Code := do
      let (f, w) := reals f args
      let d' ← freshV
      let f := match op, args with
        | .projObj i, [x] => { f with flds := f.flds.insert (x, i) d' }
        | .isShared, [x] => { f with tests := f.tests.insert d' x }
        | _, _ => f
      return w (.letOp d' t op args (← go (e.bind d d') f k))
    match op, args with
    | .copy, [x] => go (e.bind d x) f k
    | .projObj i, [x] =>
      match f.virt[x]? with
      | some o => match o.objs[i]? with
        | some y => go (e.bind d y) f k
        | none => emit f args
      | none => match f.flds[(x, i)]? with
        | some y => go (e.bind d y) f k
        | none => emit f args
    | .projScalar off s, [x] =>
      match (f.virt[x]?).bind (scalarAt · off) with
      | some (_, (y, s'), _) => if s == s' && t == .scalar s then go (e.bind d y) f k else emit f args
      | none => emit f args
    | .isShared, [x] =>
      let lit (b : Nat) : M Code := do
        let l : Lit := .word .i8 (BitVec.ofNat 64 b)
        let d' ← freshV
        return .letLit d' t l (← go (e.bind d d') { f with lits := f.lits.insert d' l } k)
      if !cfg.shared then emit f args else
      match f.virt[x]? with
      | some o => lit (if o.rc = 1 then 0 else 1)
      | none =>
        if f.uniq.contains x && (f.pend.lookup x).isNone then lit 0
        else let (f, w) := flush f; return w (← emit f args)
    | _, _ => emit f args
  | .alloc d tag os ss k => do
    let d' ← freshV
    let os := os.map e.get
    let f := { f with virt := f.virt.insert d' { tag, objs := os, scs := ss.map fun p => (e.get p.1, p.2) } }
    if cfg.virtual then go (e.bind d d') f k
    else let (f, w) := real f d'; return w (← go (e.bind d d') f k)
  | .reuse d slot tag os ss k => do
    let d' ← freshV
    let slot := e.get slot
    let os := os.map e.get
    let (f, w) := reals f (slot :: os)
    let (f, w') := flush f
    let f := forget f slot
    let f := { f with uniq := os.foldl (fun u y => u.erase y) f.uniq }
    return w (w' (.reuse d' slot tag os (ss.map fun p => (e.get p.1, p.2)) (← go (e.bind d d') f k)))
  | .rcInc x n k => go e (inc f (e.get x) n) k
  | .rcDec x n k => do
    let (f, w) := dec f (e.get x) n
    return w (← go e f k)
  | .call d t fn args k => do
    let args := args.map e.get
    let unitRes (f : Facts) : M Code := do
      let d' ← freshV
      return .letLit d' .unit .unit (← go (e.bind d d') f k)
    let emit : M Code := do
      let (f, w) := reals f args
      let (f, w') := flush f
      let f := args.foldl forget f
      let d' ← freshV
      return w (w' (.call d' t fn args (← go (e.bind d d') f k)))
    let setter := !own fn && fn.startsWith "lean_native_rt_ctor_set"
    match setter, args with
    | true, [x, t] =>
      match cfg.objSet && fn == "lean_native_rt_ctor_set_tag", f.virt[x]?, f.lits[t]? with
      | true, some o, some (.word .i8 tag) => unitRes { f with virt := f.virt.insert x { o with tag := tag.toNat } }
      | _, _, _ => emit
    | true, [x, i, v] =>
      match f.lits[i]? with
      | some (.word .i32 off) =>
        let off := off.toNat
        if fn == "lean_native_rt_ctor_set" then
          match f.virt[x]? with
          | some o =>
            if cfg.objSet && off < o.objs.length then
              unitRes { f with virt := f.virt.insert x { o with objs := o.objs.set off v } }
            else emit
          | none =>
            -- A write keeps the object unique and changes one field.
            let (f, w) := real f v
            let (f, w') := flush f
            let f := { f with uniq := f.uniq.erase v, flds := f.flds.insert (x, off) v }
            let d' ← freshV
            return w (w' (.call d' t fn args (← go (e.bind d d') f k)))
        else
          match (f.virt[x]?).bind fun o => (scalarAt o off).map (o, ·) with
          | some (o, pre, (_, s), post) =>
            if FoldScalarInit.shim s == some fn then
              unitRes { f with virt := f.virt.insert x { o with scs := pre ++ (v, s) :: post } }
            else emit
          | none =>
            if (f.virt[x]?).isSome || !FoldScalarInit.shims.contains fn then emit else
            let d' ← freshV
            return .call d' t fn args (← go (e.bind d d') f k)
      | _ => emit
    | _, _ => emit
  | .cases x as df => do
    let x := e.get x
    let known : Option Code := if !cfg.cases then none else
      match f.lits[x]? with
      | some l => InlineCases.resolveLitCases l as df
      | none =>
        match (f.virt[x]?).map Obj.tag <|> f.tags[x]? with
        | some tag => pick tag as df
        | none => none
    match known with
    | some b => go e f b
    | none =>
      let (f, w) := real f x
      let (f, w') := flush f
      let test := f.tests[x]?
      let zero : Lit := .word .i8 0
      let as ← as.mapM fun
        | .litAlt l b => do
          let f := { f with lits := f.lits.insert x l }
          let f := match test with
            | some y => if cfg.tested && l.normalized == zero then { f with uniq := f.uniq.insert y } else f
            | none => f
          return .litAlt l (← go e f b)
        | .ctorAlt tag os ss b => do
          let os' ← os.mapM fun _ => freshV
          let ss' ← ss.mapM fun p => return (← freshV, p.2)
          let e := (os.zip os').foldl (fun e p => e.bind p.1 p.2) e
          let e := (ss.zip ss').foldl (fun e p => e.bind p.1.1 p.2.1) e
          return .ctorAlt tag os' ss' (← go e { f with tags := f.tags.insert x tag } b)
      let df ← match df with
        | some b => some <$> go e f b
        | none => pure none
      return w (w' (.cases x as df))
  | .jp j ps b k => do
    let j' ← freshJ
    let ps' ← ps.mapM fun p => return { p with id := (← freshV) }
    -- A kept body must not see a virtual object: each jump passes the ones that are alive here.
    let extra := f.virt.toList.map Prod.fst
    let extra := (extra.filter fun x => mentions x e b).mergeSort
    let here := Join.mk j' ps b e extra
    let k ← go (.mk e.ren ((j, here) :: e.joins)) f k
    if !(← get).used.contains j' then return k
    let (meet, still) := (← get).meets.getD j' ([], {})
    let own := jumps {} b
    let f0 := if own.contains j then { lits := f.lits, gone := f.gone } else
      (ps'.zip meet).foldl (fun f (p, u, l) =>
        let f := if u then { f with uniq := f.uniq.insert p.id } else f
        match l with | some l => { f with lits := f.lits.insert p.id l } | none => f) (f.meet still)
    let e0 := (ps.zip ps').foldl (fun e p => e.bind p.1.id p.2.id) (Env.mk e.ren ((j, here) :: e.joins))
    let b ← go e0 f0 b
    let extraPs : List Param := extra.map fun x => { id := x, ty := .obj }
    return .jp j' (ps' ++ extraPs) b k
  | .jmp j args => do
    let args := args.map e.get
    match e.joins.lookup j with
    | none => return .jmp j args
    | some (.mk j' ps b e0 extra) =>
      let s ← get
      let count := s.counts.getD j 0
      let known := fun (p, a) =>
        let kn := if cfg.objJoins && f.virt.contains a then some Known.virtual
          else if cfg.objJoins && (f.uniq.contains a || f.tags.contains a) then some .object
          else if cfg.litJoins && f.lits.contains a then some .lit else none
        match kn with | some kn => decides 4 kn p [] e0 b | none => false
      let size := cfg.maxBody - left cfg.maxBody b
      let single := count == 1 && !s.used.contains j'
      let copy := cfg.joins && args.length == ps.length && (jumps {} b).getD j 0 == 0 &&
        (single || (size < cfg.maxBody && size ≤ s.growth && (ps.map Param.id |>.zip args).any known))
      if copy then
        if !single then modify fun s => { s with growth := s.growth - size }
        else modify fun s => { s with counts := s.counts.insert j 2 }
        let e1 := (ps.zip args).foldl (fun e p => e.bind p.1.id p.2) e0
        go e1 f b
      else
        let (f, w) := reals f args
        let (f, w1, passed) ← extra.foldlM (init := (f, id, [])) fun (f, w, ys) x => do
          if f.gone.contains x then
            let z ← freshV; return (f, w ∘ .letLit z .obj (.imm 0), z :: ys)
          else let (f, w') := real f x; return (f, w ∘ w', x :: ys)
        let agree := args.map fun a => (f.uniq.contains a && (f.pend.lookup a).isNone && args.count a == 1, f.lits[a]?)
        let (_, w') := flush f
        modify fun s => { s with
          used := s.used.insert j'
          meets := s.meets.insert j' (match s.meets[j']? with
            | none => (agree, f)
            | some (old, g) =>
              ((old.zip agree).map fun (a, b) => (a.1 && b.1, if a.2 == b.2 then a.2 else none), g.meet f)) }
        return w (w1 (w' (.jmp j' (args ++ passed.reverse))))
  | .guard c a b => do
    let c := c.renameVars e.get
    let (f, w) := reals f c.readVars
    let (f, w') := flush f
    return w (w' (.guard c (← go e f a) (← go e f b)))
  | .ret x => do
    let x := e.get x
    let (f, w) := real f x
    let (_, w') := flush f
    return w (w' (.ret x))
  | .unreachable => return .unreachable

/-- The alternative of constructor `tag`. Alternatives that bind fields stay: ingest makes none. -/
partial def pick (tag : Nat) : List (Alt Code) → Option Code → Option Code
  | [], df => df
  | .litAlt .. :: _, _ => none
  | .ctorAlt t os ss b :: as, df => if t == tag then (if os.isEmpty && ss.isEmpty then some b else none) else pick tag as df

/-- The fact about `x` decides something in this code: a test, a field, or that an object is never
allocated. Handing `x` on is not enough, because a copy without a decision only turns a select into a
branch. Follows at most `n` jumps in a row. -/
partial def decides (n : Nat) (kn : Known) (x : VarId) (js : List (JoinPointId × List Param × Code)) (e : Env) :
    Code → Bool
  | .letOp _ _ op args k =>
    (match op with | .projObj _ | .projScalar .. | .isShared => kn != .lit && args.contains x | _ => false) ||
      decides n kn x js e k
  | .rcDec y _ k => (kn == .virtual && y == x) || decides n kn x js e k
  | .letLit _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k => decides n kn x js e k
  | .call _ _ f args k =>
    (kn == .virtual && f.startsWith "lean_native_rt_ctor_set" && args.head? == some x) || decides n kn x js e k
  | .cases y as df => y == x || as.any (fun | .litAlt _ b | .ctorAlt _ _ _ b => decides n kn x js e b) ||
      (match df with | some b => decides n kn x js e b | none => false)
  | .jp j ps b k => decides n kn x js e b || decides n kn x ((j, ps, b) :: js) e k
  | .jmp j args =>
    if n = 0 then false else
    let into (js : List (JoinPointId × List Param × Code)) (e : Env) (ps : List Param) (b : Code) : Bool :=
      (ps.zip args).any fun (p, a) => a == x && decides (n-1) kn p.id js e b
    match js.lookup j with
    | some (ps, b) => into js e ps b
    | none => match e.joins.lookup j with
      | some (.mk _ ps b e' _) => into [] e' ps b
      | none => false
  | .guard _ a b => decides n kn x js e a || decides n kn x js e b
  | .ret _ | .unreachable => false

/-- The code of a join, or of a join it jumps to, names the object `x` of the output. -/
partial def mentions (x : VarId) (e : Env) (c : Code) : Bool :=
  let has := fun y => e.get y == x
  match c with
  | .letLit _ _ _ k => mentions x e k
  | .letOp _ _ _ args k | .call _ _ _ args k => args.any has || mentions x e k
  | .alloc _ _ os _ k => os.any has || mentions x e k
  | .reuse _ s _ os _ k => has s || os.any has || mentions x e k
  | .rcInc y _ k | .rcDec y _ k => has y || mentions x e k
  | .cases y as df => has y || as.any (fun | .litAlt _ b | .ctorAlt _ _ _ b => mentions x e b) ||
      (match df with | some b => mentions x e b | none => false)
  | .jp _ _ b k => mentions x e b || mentions x e k
  | .jmp j args => args.any has || (match e.joins.lookup j with | some (.mk _ _ b e' _) => mentions x e' b | none => false)
  | .guard c a b => c.readVars.any has || mentions x e a || mentions x e b
  | .ret y => has y
  | .unreachable => false
end

def runDecl (own : String → Bool) (d : Decl) : Decl :=
  let round (d : Decl) : Decl :=
    let s : St := { nv := d.maxVar + 1, nj := d.body.maxJp + 1, growth := cfg.maxGrowth, counts := jumps {} d.body }
    { d with body := (go cfg own (.mk [] []) {} d.body |>.run s).1 }
  cfg.rounds.fold (fun _ _ d => round d) d

def runModule (m : Module) : Module :=
  let names : Std.HashSet String := m.decls.foldl (fun s d => s.insert d.name) {}
  { m with decls := m.decls.map (runDecl cfg names.contains) }

end LeanNative.Transform.KnownCases
