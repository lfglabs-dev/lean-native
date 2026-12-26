module

public import Lean
import all Lean.Compiler.IR.CompilerM

/-! # Same messages in the same order

To Lean's compiler every call without an `IO` token is free of effects: it may drop such a call whose result is
unused, merge two of them, or move one into a branch or a constant. `panic`, `a[i]!`, `a.set! i v` and `dbgTrace`
print all the same. Specialised code offers more such chances than stock's code, so a program that stock lets
print a message could print fewer.

`mismatches` compares the compiled code of stock with the specialised code. Both are walked together from `main`:
on every path the calls that can print must be the same calls in the same order, and the functions they call are
compared in turn. Names do not matter for that, so a copy is compared with the function it stands for. The
comparison only rejects: a function that differs is reported, and the caller then makes no copy for it. -/

public section

namespace LeanNative.Driver.SpecEffects
open Lean IR

/-- What a call can do: 0 nothing, 1 act through an `IO` or `ST` token, 2 print although it has no token, 3 print
or return something that depends on whether a value is shared. -/
abbrev Level := Nat

/-- Runtime functions that print. All other functions of the runtime that reach its message printer need a token. -/
def levelOfSymbol (s : String) : Level :=
  if s ∈ ["lean_dbg_trace_if_shared", "lean_is_exclusive_obj"] || s.endsWith "_mark_linear" then 3
  else if s ∈ ["lean_panic_fn", "lean_panic_fn_borrowed", "lean_array_get", "lean_array_get_borrowed", "lean_array_set",
    "lean_string_utf8_get_bang", "lean_dbg_trace", "lean_dbg_sleep", "lean_dbg_stack_trace"] then 2
  else 0

/-- What is known of a function apart from its arguments. -/
structure Facts where
  /-- the most that it, or a closure made in it, can do itself -/
  reach : Level := 0
  /-- the most that a closure made in it can do -/
  made : Level := 0
  /-- whether it calls closures it is given -/
  applies : Bool := false
  /-- whether it can read a value that a call with a token has written -/
  reads : Bool := false
  deriving BEq, Inhabited

def Facts.join (a b : Facts) : Facts :=
  { reach := max a.reach b.reach, made := max a.made b.made, applies := a.applies || b.applies,
    reads := a.reads || b.reads }

/-- The code of one version of the program, with what follows from it. -/
structure Code where
  env : Environment
  decls : NameMap Decl
  facts : Std.HashMap Name Facts := {}
  /-- the most that a closure in a variable (function, index) can do -/
  held : Std.HashMap (Name × Nat) Level := {}
  /-- the most that any closure of the program can do -/
  any : Level := 0
  /-- the most that a closure in memory which calls with a token can write can do -/
  stored : Level := 1
  /-- the functions the program calls whose results hold no closures -/
  data : NameSet := {}
  /-- what the calls of a function count for at least, so that a function that lost a message is found itself and
  not only its callers -/
  atLeast : NameMap Level := {}

def isLocal (env : Environment) (n : Name) : Option Decl := (declMapExt.getState env).find? n

/-- Folds over the assignments of a body, its join points and branches included. -/
partial def foldBody {σ} (f : σ → FnBody → σ) (init : σ) (b : FnBody) : σ :=
  let s := f init b
  match b with
  | .jdecl _ _ v b => foldBody f (foldBody f s v) b
  | .case _ _ _ alts => alts.foldl (fun s a => foldBody f s a.body) s
  | b => if b.isTerminal then s else foldBody f s b.body

/-- Facts of a function that has no code here. -/
def externFacts (env : Environment) (n : Name) (ext : ExternAttrData) : CoreM Facts := do
  let n := match n with | .str p "_boxed" => p | n => n
  let ours := match env.getModuleIdxFor? n with
    | some i => [`Init, `Std, `Lean].contains (env.header.moduleNames[i.toNat]!).getRoot
    | none => false
  let symbols := ext.entries.filterMap fun | .standard _ s => some s | _ => none
  let some info := env.find? n | return { reach := 2, made := 2, applies := true, reads := true }
  let (token, applies) ← Meta.MetaM.run' <| Meta.forallTelescopeReducing info.type fun xs _ => do
    xs.foldlM (init := (false, false)) fun (token, applies) x => do
      let t ← Meta.inferType x
      return (token || t.isAppOf ``ST.Internal.Void,
        applies || (← Meta.whnf t).isForall || t.isAppOf ``Thunk || t.isAppOf ``Task)
  let print := symbols.foldl (fun l s => max l (levelOfSymbol s)) 0
  let reach := if token then max 1 print else if ours then print else 2
  return { reach, applies := applies || !ours, reads := token || !ours }

/-- Whether a type is one of these, which hold no closures. -/
partial def isData (t : Lean.Expr) : MetaM Bool := do
  let t ← Meta.whnf t
  let some head := t.getAppFn.constName? | return false
  if [``List, ``Array, ``Option, ``Prod, ``Except].contains head then t.getAppArgs.allM isData
  else return [``Nat, ``Int, ``Bool, ``Char, ``String, ``Unit, ``PUnit, ``ByteArray, ``UInt8, ``UInt16, ``UInt32, ``UInt64,
    ``USize, ``Float].contains head

/-- Whether the results of a function hold no closures, by its type in the source. -/
def givesData (env : Environment) (n : Name) : CoreM Bool := do
  let some info := env.find? (match n with | .str p "_redArg" => p | n => n) | return false
  Meta.MetaM.run' <| Meta.forallTelescopeReducing info.type fun _ t => isData t

/-- The facts of all functions the program reaches. -/
def collect (env : Environment) : CoreM (Std.HashMap Name Facts) := do
  let mut facts : Std.HashMap Name Facts := {}
  let mut uses : Array (Name × Array (Name × Bool)) := #[]
  let mut todo := (declMapExt.getState env).foldl (fun a n _ => a.push n) (#[] : Array Name)
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if facts.contains n then continue
    if n == ``unsafeBaseIO then facts := facts.insert n { reach := 2, applies := true }; continue
    match (isLocal env n).or (findInterpDecl env n) with
    | none => facts := facts.insert n { reach := 2, made := 2, applies := true, reads := true }
    | some (.extern _ _ _ ext) => facts := facts.insert n (← externFacts env n ext)
    | some (.fdecl _ xs _ body _) =>
      -- the value of an `[init]` constant is set at run time
      let own : Facts := if xs.isEmpty && isIOUnitInitFn env n || (getInitFnNameFor? env n).isSome then { made := 2, reads := true } else {}
      let (own, called) := foldBody (init := (own, (#[] : Array (Name × Bool)))) (b := body) fun (own, called) b =>
        match b with
        | .vdecl _ _ (.fap c _) _ => (own, called.push (c, false))
        | .vdecl _ _ (.pap c _) _ => (own, called.push (c, true))
        | .vdecl _ _ (.ap ..) _ => ({ own with applies := true }, called)
        | _ => (own, called)
      facts := facts.insert n own
      uses := uses.push (n, called)
      todo := called.foldl (fun todo (c, _) => if facts.contains c then todo else todo.push c) todo
  uses := uses.reverse
  let mut changed := true
  while changed do
    changed := false
    for (n, called) in uses do
      let old := facts.getD n {}
      let new := called.foldl (init := old) fun acc (c, closure) =>
        let f := facts.getD c {}
        acc.join (if closure then { f with made := max f.made f.reach } else f)
      if new != old then
        facts := facts.insert n new
        changed := true
  return facts

namespace Code

def factsOf (c : Code) (n : Name) : Facts := c.facts.getD n { reach := 2, made := 2, applies := true, reads := true }

/-- What a closure of level `l` can do with the closures it finds in memory. -/
def viaMemory (c : Code) (l : Level) : Level := if l == 0 then 0 else max l c.stored

def heldIn (c : Code) (f : Name) (ys : Array Arg) : Level :=
  ys.foldl (init := 0) fun l y => match y with
    | .var x => max l (c.held.getD (f, x.idx) 0)
    | .erased => l

/-- What the closures in the value of `e` can do. -/
def valueLevel (c : Code) (f : Name) : IR.Expr → Level
  | .ctor _ ys | .reuse _ _ _ ys => c.heldIn f ys
  | .proj _ x => c.heldIn f #[.var x]
  | .fap g ys => if c.data.contains g then 0 else let k := c.factsOf g; max (max k.made (c.heldIn f ys)) (if k.reads then c.stored else 0)
  | .pap g ys => c.viaMemory (max (c.factsOf g).reach (c.heldIn f ys))
  | .ap g ys => c.viaMemory (c.heldIn f (ys.push (.var g)))
  | _ => 0

/-- What evaluating `e` can do. -/
def callLevel (c : Code) (f : Name) : IR.Expr → Level
  | .fap g ys => let k := c.factsOf g; max (max k.reach ((c.atLeast.find? g).getD 0)) (if k.applies then c.viaMemory (c.heldIn f ys) else 0)
  | .ap g ys => c.viaMemory (c.heldIn f (ys.push (.var g)))
  | _ => 0

/-- What the closures can do that evaluating `e` can write to memory. For a function of the program that is seen in
its own body. -/
def storedBy (c : Code) (f : Name) : IR.Expr → Level
  | .fap g ys | .pap g ys =>
    let k := c.factsOf g
    let body := match c.decls.find? g with | some (.fdecl ..) => true | _ => false
    if body || (k.reach == 0 && !k.applies) then 0 else max k.made (c.heldIn f ys)
  | .ap g ys => if c.heldIn f #[.var g] == 0 then 0 else c.heldIn f ys
  | _ => 0

/-- Lets the closures flow through the program's functions until nothing changes. -/
def flow (c : Code) : Code := Id.run do
  let mut c := c
  let mut changed := true
  let put (c : Code) (key : Name × Nat) (l : Level) : Code × Bool :=
    if l ≤ c.held.getD key 0 then (c, false) else ({ c with held := c.held.insert key l }, true)
  -- functions whose arguments may come from anywhere; those of `main` are strings
  for (n, d) in c.decls do
    if isExport c.env n && n != `main then
      for p in d.params do c := (put c (n, p.x.idx) c.any).1
  while changed do
    changed := false
    for (f, d) in c.decls do
      let .fdecl _ _ _ body _ := d | continue
      let joins := foldBody (init := ({} : Std.HashMap Nat (Array Param))) (b := body) fun m b =>
        match b with | .jdecl j xs _ _ => m.insert j.idx xs | _ => m
      let pass (s : Code × Bool) (g : Name) (ps : Array Param) (ys : Array Arg) : Code × Bool :=
        ps.zipIdx.foldl (init := s) fun (c, ch) (p, i) =>
          if p.ty.isScalar then (c, ch) else
          let (c, new) := put c (g, p.x.idx) (if h : i < ys.size then c.heldIn f #[ys[i]] else c.any)
          (c, ch || new)
      let (c', ch) := foldBody (init := (c, false)) (b := body) fun (c, ch) b =>
        match b with
        | .vdecl x ty e _ =>
          let (c, new) := if ty.isScalar then (c, false) else put c (f, x.idx) (c.valueLevel f e)
          let kept := c.storedBy f e
          let s := if kept ≤ c.stored then (c, ch || new) else ({ c with stored := kept }, true)
          match e with
          | .fap g ys | .pap g ys => match c.decls.find? g with
            | some d => pass s g d.params ys
            | none => s
          | _ => s
        | .set x _ y _ =>
          let (c, new) := put c (f, x.idx) (c.heldIn f #[y])
          (c, ch || new)
        | .jmp j ys => pass (c, ch) f (joins.getD j.idx #[]) ys
        | _ => (c, ch)
      c := c'
      changed := changed || ch
  return c

def ofEnv (env : Environment) (atLeast : NameMap Level := {}) : CoreM Code := do
  let facts ← collect env
  let decls := declMapExt.getState env
  let any := decls.foldl (init := 0) fun l n _ => max l (facts.getD n {}).made
  let decls := decls.foldl (fun m n d => m.insert n d) {}
  let mut data : NameSet := {}
  let mut seen : NameSet := {}
  for (_, d) in decls do
    let .fdecl (body := body) .. := d | continue
    let called := foldBody (init := (#[] : Array Name)) (b := body) fun l b =>
      match b with | .vdecl _ ty (.fap g _) _ => if ty.isScalar then l else l.push g | _ => l
    for g in called do
      if seen.contains g then continue
      seen := seen.insert g
      if ← givesData env g then data := data.insert g
  return flow { env, data, decls, facts, any, atLeast }

/-- The function that does the work: `f` for a function that only calls `f`. -/
partial def target (c : Code) (n : Name) (fuel : Nat := 8) : Name :=
  let rec only (called : Option Name) : FnBody → Option Name
    | .vdecl _ _ (.fap g _) b => if called.isSome then none else only (some g) b
    | .vdecl _ _ (.box ..) b | .vdecl _ _ (.unbox ..) b => only called b
    | .inc _ _ _ _ b | .dec _ _ _ _ b => only called b
    | .ret _ => called
    | _ => none
  match fuel, c.decls.find? n with
  | fuel + 1, some (.fdecl _ _ _ body _) => match only none body with
    | some g => c.target g fuel
    | none => n
  | _, _ => n

/-- Whether a body has a call that can print without a token. -/
def callsPrinting (c : Code) (f : Name) (body : FnBody) : Bool :=
  foldBody (init := false) (b := body) fun found b => found || match b with
    | .vdecl _ _ e _ => c.callLevel f e ≥ 2
    | _ => false

/-- The closure that can print when it is called and that `e` makes, or finds in a constant. -/
def printingClosure (c : Code) : IR.Expr → Option Name
  | .pap g _ => if (c.factsOf g).reach ≥ 2 then some (c.target g) else none
  | .fap g #[] => match c.decls.find? g with
    | some (.fdecl _ #[] _ body _) =>
      if (c.factsOf g).reach < 2 || c.callsPrinting g body then none else
      let made := foldBody (init := []) (b := body) fun l b => match b with
        | .vdecl _ _ (.pap h _) _ => if (c.factsOf h).reach ≥ 2 then c.target h :: l else l
        | _ => l
      match made with | [h] => some h | _ => some g
    | _ => none
  | _ => none

end Code

/-- The calls of a body that can print, with the branches that decide between them. Bodies are numbered, so equal
ones have equal numbers. -/
inductive Node where
  | stop
  /-- One or more calls with a token: among themselves the token keeps their order. -/
  | act (next : Nat)
  /-- A call of a function, or (`none`) of a closure. -/
  | print (called : Option Name) (next : Nat)
  | branch (type : Name) (alts : List (Nat × Nat))
  | unreachable
  deriving BEq, Hashable, Inhabited

structure Nodes where
  nodes : Array Node := #[]
  number : Std.HashMap Node Nat := {}

abbrev NodesM := StateM Nodes

def mkNode (n : Node) : NodesM Nat := modifyGet fun s =>
  match s.number[n]? with
  | some i => (i, s)
  | none => (s.nodes.size, { nodes := s.nodes.push n, number := s.number.insert n s.nodes.size })

/-- A branch, unless all its ways lead to the same calls. -/
def mkBranch (env : Environment) (type : Name) (alts : List (Option Nat × Nat)) : NodesM Nat := do
  let never ← mkNode .unreachable
  let named := alts.filterMap fun (i?, k) => i?.map (·, k)
  let rest := (alts.find? (·.1.isNone)).map (·.2)
  let all := match rest, env.find? type with
    | some k, some (.inductInfo i) => (List.range i.ctors.length).map fun i => (i, (named.lookup i).getD k)
    | some k, _ => named ++ [(named.length + 1000, k)]
    | none, _ => named
  match all.filter (·.2 != never) with
  | [] => return never
  | (i, k) :: alts =>
    if alts.all (·.2 == k) then return k
    -- calls with a token that can each end the function by an error count as one: how many there are can differ
    if alts.map (·.1) == [1] && type == ``EST.Out then
      let stop ← mkNode .stop
      if let .branch ``EST.Out [_, (1, k')] := (← get).nodes[k]! then
        if k' == stop && alts.map (·.2) == [stop] then return k
    mkNode (.branch type (((i, k) :: alts).mergeSort fun a b => a.1 ≤ b.1))

/-- The numbered calls of a body. `acted`: the last call before it had a token. `joins`: the join points of the
function; the state remembers their numbers. -/
partial def calls (c : Code) (f : Name) (joins : Std.HashMap Nat FnBody) (acted : Bool) (body : FnBody) :
    StateT (Std.HashMap (Nat × Bool) Nat) NodesM Nat := match body with
  | .vdecl _ _ e b => do
    let level := if (c.printingClosure e).isSome then 0 else c.callLevel f e
    if level ≥ 2 then
      let called := match e with | .fap g _ => some (c.target g) | _ => none
      mkNode (.print called (← calls c f joins false b))
    else if level == 1 && !acted then mkNode (.act (← calls c f joins true b))
    else calls c f joins acted b
  | .jmp j _ => do
    if let some k := (← get)[(j.idx, acted)]? then return k
    let k ← calls c f joins acted (joins.getD j.idx .unreachable)
    modify (·.insert (j.idx, acted) k)
    return k
  | .case type _ _ alts => do
    let type := (alts.findSome? fun | .ctor i _ => some i.name.getPrefix | _ => none).getD type
    mkBranch c.env type (← alts.toList.mapM fun
      | .ctor i b => return (some i.cidx, ← calls c f joins acted b)
      | .default b => return (none, ← calls c f joins acted b))
  | .ret _ => mkNode .stop
  | .unreachable => mkNode .unreachable
  | b => calls c f joins acted b.body

/-- The numbered calls of a function's body. -/
def callsOf (c : Code) (f : Name) (body : FnBody) : NodesM Nat :=
  let joins := foldBody (init := ({} : Std.HashMap Nat FnBody)) (b := body) fun m b =>
    match b with | .jdecl j _ v _ => m.insert j.idx v | _ => m
  (calls c f joins false body).run' {}

/-- The closures that can print which a body makes, in order. Making one prints nothing, so the place does not
matter, but both versions must make the same ones. -/
def closures (c : Code) (body : FnBody) : List Name :=
  (foldBody (init := []) (b := body) fun l b => match b with
    | .vdecl _ _ e _ => match c.printingClosure e with
      | some g => if l.contains g then l else g :: l
      | none => l
    | _ => l).reverse

/-- The pairs of functions that must match for the bodies `a` and `b` to match, or `none` if these differ. -/
partial def sameCalls (nodes : Array Node) (a b : Nat) :
    StateM (Std.HashSet (Nat × Nat)) (Option (List (Name × Name))) := do
  if (← get).contains (a, b) then return some []
  modify (·.insert (a, b))
  match nodes[a]!, nodes[b]! with
  | .stop, .stop | .unreachable, .unreachable => return some []
  | .act a, .act b => sameCalls nodes a b
  | .print f a, .print g b =>
    if f.isSome != g.isSome then return none
    let some rest ← sameCalls nodes a b | return none
    return some ((f.toList.zip g.toList) ++ rest)
  | .branch s as, .branch t bs =>
    if s != t || as.map (·.1) != bs.map (·.1) then return none
    let mut found := []
    for ((_, a), (_, b)) in as.zip bs do
      let some more ← sameCalls nodes a b | return none
      found := more ++ found
    return some found
  | _, _ => return none

/-- The constants that can print when they are computed, in the order in which that happens. A constant that only
makes a closure does not. -/
def printingConstants (c : Code) : List Name :=
  (declMapExt.getEntries c.env).reverse.filterMap fun
    | .fdecl f #[] _ body _ => if c.callsPrinting f body then some f else none
    | _ => none

/-- The copies that `f` calls: those that can print, or else all. -/
def calledCopies (c : Code) (f : Name) : List Name :=
  let called := match c.decls.find? f with
    | some (.fdecl _ _ _ body _) => foldBody (init := []) (b := body) fun l b => match b with
      | .vdecl _ _ (.fap g _) _ | .vdecl _ _ (.pap g _) _ => if g.components.contains `_at_ then g :: l else l
      | _ => l
    | _ => []
  match called.filter fun g => (c.factsOf g).reach ≥ 2 with
  | [] => called
  | printing => printing

/-- Whether two functions are the same one of the runtime, apart from who owns the arguments. -/
def sameExtern (env : Environment) (f g : Name) : Bool :=
  let symbol (n : Name) := match findInterpDecl env n with
    | some (.extern _ _ _ { entries := [.standard _ s] }) => some (s.replace "_borrowed" "")
    | _ => none
  (symbol f).isSome && symbol f == symbol g

/-- The functions of `new` that can print something else than their counterparts in `stock`, each with the copies it
calls, or `none` if the two cannot be compared: what is printed depends on sharing, or the constants differ. -/
def mismatches (stock new : Environment) : CoreM (Option (List (Name × List Name))) := do
  let s ← Code.ofEnv stock
  -- not for copies, constants and local functions: the same number can mean another one
  let numbered (f : Name) := f.components.any fun
    | .str _ s => s == "_at_" || s.startsWith "_closed_" || s.startsWith "_lam_"
    | _ => false
  let n ← Code.ofEnv new <| s.decls.foldl (init := {}) fun m f _ =>
    if numbered f then m else m.insert f (s.factsOf f).reach
  if s.decls.any fun f _ => (s.factsOf f).reach ≥ 3 then return none
  let (cs, cn) := (printingConstants s, printingConstants n)
  if cs.length != cn.length then return none
  let exported := s.decls.foldl (fun l f _ => if f == `main || isExport stock f then (f, f) :: l else l) []
  let mut todo := exported ++ cs.zip cn
  let mut seen : Std.HashSet (Name × Name) := {}
  let mut nodes : Nodes := {}
  let mut wrong := []
  while !todo.isEmpty do
    let (f, g) :: rest := todo | break
    todo := rest
    if seen.contains (f, g) then continue
    seen := seen.insert (f, g)
    match s.decls.find? f, n.decls.find? g with
    | some (.fdecl _ _ _ a _), some (.fdecl _ _ _ b _) =>
      let (made, made') := (closures s a, closures n b)
      if made.isEmpty && made'.isEmpty && !s.callsPrinting f a && !n.callsPrinting g b then continue
      let (a, nodes₁) := (callsOf s f a).run nodes
      let (b, nodes₂) := (callsOf n g b).run nodes₁
      nodes := nodes₂
      match (sameCalls nodes.nodes a b).run' {} with
      | some more =>
        if made.length == made'.length then todo := made.zip made' ++ more ++ todo else wrong := g :: wrong
      | none => wrong := g :: wrong
    | _, _ => if f != g && !sameExtern new f g then wrong := g :: wrong
  return some (wrong.map fun f => (f, calledCopies n f))

end LeanNative.Driver.SpecEffects
