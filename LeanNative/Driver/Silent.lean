import Lean
import LeanNative.IR.ToolchainOrigin

/-! # Can anybody see when a function of the program is called?

A rewrite that is a theorem keeps all results, but it may call a function at another time, or not at all. That shows if the
call prints, panics, starts a task, runs code that came in as an argument, or does not end. `quiet?` accepts a function only
if everything that it can run is known to do none of this. What it does not know, it refuses.

It follows the code that runs: the definition, and in the toolchain also the `implemented_by` function and the `csimp` replacement
of each constant. A program that says such things itself does not come here (`SourceRewrite.wanted`). The end points are the toolchain's C functions on numbers, strings and arrays. -/

namespace LeanNative.Driver.Silent
open Lean Meta

/-- The types whose C functions compute a value and do nothing else, if their name has no `!`, which marks those that may panic, and
is not one of `stopping`. -/
def pureRoots : List Name := [`Nat, `Int, `UInt8, `UInt16, `UInt32, `UInt64, `USize, `Int8, `Int16, `Int32, `Int64, `ISize,
  `Float, `Float32, `Bool, `Char, `String, `Substring, `ByteArray, `ByteSlice, `FloatArray, `Array, `mixHash, `mixHash32,
  `strictAnd, `strictOr]

/-- C functions that stop the program if an exponent is too big. `Nat.powMod` does if the modulus is 0, `Nat.shiftRight` for a number of
more than 2 ^ 32 bits. The others on the list of `isPureC` stop it only if memory runs out (Lean 4.37.1, read from the calls in its
runtime library). -/
def stopping : List Name := [``Nat.pow, ``Nat.powMod, ``Nat.shiftLeft, ``Nat.shiftRight]

def isPureC (n : Name) : Bool :=
  -- the width of `USize`
  n == ``System.Platform.getNumBits || pureRoots.contains n.getRoot && !stopping.any (·.isPrefixOf n) && !n.components.any fun
    | .str _ s => s.contains '!' || s == "markLinear" || s == "propagateMark"
    | _ => true

/-- Axioms that leave no code. -/
def erased : List Name := [``propext, ``Classical.choice, ``Quot.sound, ``lcProof, ``lcUnreachable, ``lcErased, ``lcAny]

/-- Are all imported modules the toolchain's, with its `Init` among them? The places of the files decide, not the names. Another
program can declare the names used here itself. -/
def onlyToolchain (env : Environment) : IO Bool := do
  return env.header.moduleNames.contains `Init && (← env.header.moduleNames.allM (IR.isToolchainModule ·))

/-- Not declared by the program, if `onlyToolchain`. -/
def toolchain (env : Environment) (n : Name) : Bool := (env.getModuleIdxFor? n).isSome

/-- The next constants whose code runs if `n` runs, or why `n` is refused. -/
def step (env : Environment) (n : Name) : Except String (List Name) := do
  -- functions by `partial_fixpoint`, which need not end
  if (`Lean.Order).isPrefixOf n then throw s!"{n} may not end"
  let info := env.find? n
  -- a type or a statement, such as `x < y`, leaves no code, nor does an instance that is a statement at once
  if let some (.defnInfo c) := info then
    if c.type.getForallBody.isSort || [``LT.mk, ``LE.mk].any c.value.getLambdaBody.getAppFn.isConstOf then return []
  let other := (Compiler.CSimp.ext.getState env).map.find? n |>.map (·.toDeclName) |>.filter (· != n) |>.toList
  if let some (.opaqueInfo _) := info then unless isExtern env n do throw s!"{n} is opaque or partial"
  if isExtern env n then
    if toolchain env n && isPureC n then return other else throw s!"{n} is code outside Lean that may do more than compute"
  if hasInitAttr env n then throw s!"{n} is computed by an initializer"
  if let some m := Compiler.getImplementedBy? env n then
    -- other parts of the toolchain hide loops without end this way, such as `while`
    if toolchain env n && (`WellFounded :: pureRoots).contains m.getRoot then return m :: other
    throw s!"{n} is implemented_by another function"
  match info with
  | some (.defnInfo c) =>
    if c.safety != .safe && !toolchain env n then throw s!"{n} is unsafe or partial"
    return other ++ c.value.getUsedConstants.toList
  | some (.axiomInfo _) => if erased.contains n then return other else throw s!"{n} is an axiom"
  | some _ => return other
  | none => throw s!"{n} is unknown"

/-- Why the code that `roots` can run is not known to be silent. -/
def reach? (env : Environment) (roots : List Name) : Option String := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    match step env n with
    | .ok next => todo := next ++ todo
    | .error why => return some why
  return none

/-- No value of type `type` holds code: no function, no `Thunk`, no `Task`, no instance of a class. A value of a type variable can
hold code, which runs if the program has a proof of what the type is. `seen` are the types looked at so far. -/
def holdsNoCode (type : Expr) (fuel : Nat := 24) : StateT (Std.HashSet Expr) MetaM Bool := do
  let fuel + 1 := fuel | return false
  if ← isProp type then return true
  let type ← whnf type
  if type.isSort || (← get).contains type then return true
  modify (·.insert type)
  let .const c us := type.getAppFn | return false
  if c == ``Task then return false
  if toolchain (← getEnv) c && (pureRoots.contains c || c == ``BitVec) && c != ``Array then return true
  let some (.inductInfo i) := (← getEnv).find? c | return false
  let args := type.getAppArgs
  i.ctors.allM fun k => do
    let t ← instantiateForall (← instantiateTypeLevelParams (← getConstVal k) us) (args.extract 0 i.numParams)
    forallTelescope t fun xs _ => xs.allM fun x => do holdsNoCode (← inferType x) fuel

def isData (type : Expr) : MetaM Bool := (holdsNoCode type).run' {}

/-- Why somebody could see when `e` is computed; `none` if nobody can. `more` are constants that the rewrite moves with it. -/
def still? (more : List Name) (e : Expr) : MetaM (Option String) := do
  for x in (collectFVars {} e).fvarIds do
    unless ← isData (← x.getType) do return some s!"{← x.getUserName} may hold code that comes from the caller"
  return reach? (← getEnv) (e.getUsedConstants.toList ++ more)

/-- The same for the calls of the function `g` for the elements of an array or list. -/
def quiet? (more : List Name) (g : Expr) : MetaM (Option String) := do
  let .forallE _ dom _ _ ← whnf (← inferType g) | return some "not a function"
  unless ← isData dom do return some s!"an element of type {← ppExpr dom} may hold code"
  still? more g

/-! ## What Lean's compiler made of a function

Lean drops an argument that a function does not use, together with the work for it, and computes a term without variables only once.
Both are decided after its own simplifications, so the compiled code is asked and not the definition. -/

open Compiler.LCNF in
/-- The compiled code of a function of the program, before Lean takes out of it what it computes once. -/
def compiled? (n : Name) : CoreM (Option (Decl .pure × Code .pure)) := do
  if toolchain (← getEnv) n then return none
  let some d ← getMonoDecl? n | return none
  let .code c := d.value | return none
  return some (d, c)

open Compiler.LCNF in
/-- Which of its parameters `n` uses. With `through` a parameter does not count if it is only handed to a function that does not use
it; one that a loop only hands to itself is not used either. -/
def used (through : Bool) (n : Name) (fuel : Nat := 64) : StateT (NameMap (Array Bool)) CoreM (Option (Array Bool)) := do
  let fuel + 1 := fuel | return none
  if let some known := (← get).find? n then return known
  let some (d, c) ← compiled? n | return none
  modify (·.insert n (d.params.map fun _ => false))
  let args (as : Array (Arg .pure)) (mask : Array Bool) : List FVarId :=
    as.toList.zipIdx.filterMap fun | (.fvar x, i) => if mask.getD i true then some x else none | _ => none
  let ((), vars) ← (c.forM fun
    | .let l _ => do
      let found ← match l.value with
        | .const g _ as => do
          let mask ← if through then used through g fuel else pure none
          pure (args as (mask.getD #[]))
        | .fvar x as => pure (x :: args as #[])
        | .proj _ _ x => pure [x]
        | _ => pure []
      modify (found ++ ·)
    | .jmp _ as => modify (args as #[] ++ ·)
    | .cases k => modify (k.discr :: ·)
    | .return x => modify (x :: ·)
    | _ => pure () : StateT (List FVarId) (StateT (NameMap (Array Bool)) CoreM) Unit).run []
  let vars := Std.HashSet.ofList vars
  let mask := d.params.map (vars.contains ·.fvarId)
  modify (·.insert n mask)
  return some mask

/-- Do the callers of `f` have to compute the same arguments if they call `new` in its place? `new` is never copied into a caller. `f` can
be, and then only what it uses in the end counts. -/
def sameArguments (f new : Name) : CoreM Bool := do
  let some mask ← (used false new).run' {} | return false
  return (← (used false f).run' {}) == some mask && (← (used true f).run' {}) == some mask

/-! ## What a call costs

This is read from the last form of the compiled code, in which calls that do the same are one already. -/

open Compiler.LCNF in
/-- The parameters that `f` takes and `new` only borrows. -/
def onlyLent (f new : Name) : CoreM (List Nat) := do
  let some old ← getImpureSignature? f | return []
  let some now ← getImpureSignature? new | return []
  return (old.params.zip now.params).toList.zipIdx.filterMap fun ((o, n), i) => if !o.borrow && n.borrow then some i else none

open Compiler.LCNF in
/-- Does Lean know the same of `f` and `new` when it compiles a caller: which arguments they borrow and what they can return? By this it
moves the work for an argument into a branch, and drops a branch with the work that only this one needs. -/
def sameToCallers (f new : Name) : CoreM Bool :=
  [f, f ++ `_redArg].zip [new, new ++ `_redArg] |>.allM fun (f, new) => do
    let some old ← getImpureSignature? f | return (← getImpureSignature? new).isNone
    let some now ← getImpureSignature? new | return false
    let env ← getEnv
    let returns (n : Name) := (UnreachableBranches.getFunctionSummary? env n).getD .top
    return old.params.map (·.borrow) == now.params.map (·.borrow) && returns f == returns new

/-- Functions that take little work with any argument. -/
def small (env : Environment) (n : Name) : Bool :=
  (env.find? n).any (·.isCtor) || [``Array.mkEmpty, ``Array.emptyWithCapacity, ``Array.push, ``Array.size, ``Array.usize, ``ByteArray.size,
    ``Array.uget, ``Array.ugetBorrowed, ``Array.getInternal, ``Array.getInternalBorrowed, ``Array.set].contains n ||
    (toolchain env n && isExtern env n && isPureC n && ![`Array, `String, `Substring, `ByteArray, `FloatArray].contains n.getRoot)

/-- What is counted. The names are the program's and the toolchain's, so they can not meet the other two. -/
inductive Key where
  | function (n : Name)
  /-- all functions that take little work, and memory for a value -/
  | small
  /-- a function that came in as a value -/
  | unknown
  /-- a small one that `isSized`: only for `repeated` and `shallowest` -/
  | sized (n : Name)
deriving BEq, Hashable

instance : ToString Key where
  toString
    | .function n => s!"there would be more calls of {n}"
    | .small => "a call would take more steps"
    | .unknown => "there would be more calls of an argument"
    | .sized n => s!"there would be more calls of {n}"

/-- Steps of a fixed size: on numbers of a fixed width, the size of an array, and reading one element. -/
def isFixed (n : Name) : Bool :=
  let made (start : String) := n.components.any fun | .str _ s => s.startsWith start | _ => false
  [``Array.size, ``Array.usize, ``ByteArray.size, ``Array.uget, ``Array.ugetBorrowed, ``Array.getInternal, ``Array.getInternalBorrowed,
    ``System.Platform.getNumBits].contains n ||
    [`UInt8, `UInt16, `UInt32, `UInt64, `USize, `Int8, `Int16, `Int32, `Int64, `ISize, `Bool, `Char, `mixHash, `mixHash32, `strictAnd,
      `strictOr].contains n.getRoot && !made "ofInt" ||
    [`Float, `Float32].contains n.getRoot && !made "of"

/-- Is `n` a small one that can take long with some arguments: very big numbers, a capacity, something that is shared and has to be copied? A
constructor can be a C function too, such as `Array.mk`. -/
def isSized (env : Environment) (n : Name) : Bool :=
  small env n && (!(env.find? n).any (·.isCtor) || isExtern env n) && !isFixed n

/-- Is this a part of a name that Lean's compiler makes? -/
def isMakers : Name → Bool
  | .str _ s => ["_at_", "_lam", "_elam", "_closed", "_redArg", "_boxed"].any fun start => s.startsWith start
  | _ => false

/-- The declaration of which Lean's compiler made `n`: a version for certain arguments, a function in its body and so on. A declaration can
have such a name too: `syntax` makes up names. It is not the one. -/
def origin (env : Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) => if env.contains n && !n.components.any isMakers then n else origin env p
  | .anonymous => .anonymous

/-- Is `n` a part of the function `root`? Such a part has no name of its own; one that a rewrite made has a name with a number, which no
source has. -/
def isPart (env : Environment) (root n : Name) : Bool :=
  match origin env n with | o@(.num p _) => o == root || root.isPrefixOf p | o => o == root

open Compiler.LCNF in
/-- What the code of `n` calls and reads, in its order. -/
def valuesIn (env : Environment) (n : Name) : List (LetValue .impure) := Id.run do
  let some d := impureExt.getState env |>.find? n | return []
  let .code c := d.value | return []
  return ((c.forM fun | .let l _ => modify (l.value :: ·) | _ => pure () : StateM (List (LetValue .impure)) Unit).run []).2.reverse

open Compiler.LCNF in
@[inherit_doc valuesIn] def values (n : Name) : CoreM (List (LetValue .impure)) := do
  Core.checkSystem "SourceRewrite"
  return valuesIn (← getEnv) n

open Compiler.LCNF in
/-- The functions that `roots` can run and that call each other: what a call of one costs would depend on which is looked at first, so
the count takes each as one step of its own and does not look inside. So also a function that calls itself through a loop of the library,
such as `children.map size`, but not that loop, nor what Lean's compiler makes of one function that calls itself. -/
def tangled (roots : List Name) : CoreM NameSet := do
  let env ← getEnv
  let next (n : Name) := (valuesIn env n).filterMap fun | .fap _ #[] _ => none | .fap g .. | .pap g .. => some g | _ => none
  return (SCC.scc roots next).foldl (init := {}) fun all circle =>
    let names (ns : List Name) := (ns.map (origin env)).eraseDups.length
    let (library, own) := circle.partition fun n => toolchain env (origin env n)
    if names circle < 2 then all else (if names library < 2 then own else circle).foldl .insert all

/-- Is `n` a constant of the source that can hold no function? -/
def isValue (n : Name) : CoreM Bool := do
  match (← getEnv).find? n with | some c => (isData c.type).run' | none => return false

open Compiler.LCNF in
/-- Collect what is computed once for the program and read by `n` or a function that it can call. What a constant of the source reads
belongs to that constant, unless this can hold a function, which is called later. -/
partial def once (n : Name) : StateT (NameSet × List Name) CoreM Unit := do
  if (← get).1.contains n then return
  modify fun (seen, found) => (seen.insert n, found)
  for v in ← values n do
    match v with
    | .fap g #[] _ => unless toolchain (← getEnv) g || (← get).1.contains g do
      modify fun (seen, found) => (seen, found ++ [g])
      if ← isValue g then modify fun (seen, found) => (seen.insert g, found) else once g
    | .fap g _ _ | .pap g _ _ => once g
    | _ => pure ()

open Compiler.LCNF in
/-- Does it take work to compute the constant `n`, or a constant that it reads? A range is no work here, however long: `new` may read
another one than `f`, and a function that still waits for arguments does nothing yet. The parts of `root` are looked into, and each other
function counts as work. -/
partial def takesWork (root n : Name) : StateT NameSet CoreM Bool := do
  if (← get).contains n then return false
  modify (·.insert n)
  let env ← getEnv
  (← values n).anyM fun
    | .fap g #[] _ => if toolchain env g then pure false else takesWork root g
    | .fap g _ _ =>
      if small env g || [``List.range, ``Array.range, ``List.toArray].contains g then pure false
      else if isPart env root g then takesWork root g else pure true
    | .fvar .. => pure true
    | _ => pure false

/-- `BucketLaws.started` and `BucketLaws.listed` in the environment of a program: they start a table, and turn it into a list. No source can
write these names, so a call of them is one that the rule put in the place of the loop over the buckets, and does no more than that. What
a bucket starts with is counted as in a loop, for it is a function that the call gets. -/
def ofTable : List Name := [.num `LeanNative 0 ++ `Driver.BucketLaws.started, .num `LeanNative 0 ++ `Driver.BucketLaws.listed]
def isOfTable (env : Environment) (n : Name) : Bool := ofTable.contains (origin env n)

/-- Is `n` a function with which `LinearSearch` lets a loop start later? No source can write this name. It runs `SearchLaws.skip` with the bound,
the start and the test of the loop, which `LinearSearch.short` has found to take a few steps each, and then the loop has less to do: both together test
at most once more than the loop did alone (`SearchLaws.tests_le`). So it is not counted. -/
def isSkip (n : Name) : Bool := n matches .num (.str _ "_skip") _

/-- The function of which `TreeWalk` made the walk `n`, which does all rounds of a loop over it. No source can write this name. -/
def walked? (env : Environment) (n : Name) : Option Name := match origin env n with | .num (.str g "_walk") _ => some g | _ => none

/-- How often a function calls each other one. -/
abbrev Calls := Std.HashMap Key Nat

structure Counting where
  /-- the function whose calls are counted -/
  root : Name
  /-- what to take of two branches: the most calls, the fewest, or the sum -/
  choose : Nat → Nat → Nat
  known : NameMap Calls := {}
  /-- the functions around the code that is looked at -/
  around : List Name := []
  loops : NameSet := {}
  /-- those that are not looked into -/
  tangled : NameSet := {}
  /-- count each small function by its name -/
  byName : Bool := false

def Calls.plus (a b : Calls) (times : Nat := 1) : Calls := b.fold (init := a) fun a n k => a.insert n (a.getD n 0 + times * k)

open Compiler.LCNF in
mutual
/-- The calls of one call of `n`, with those of the functions of the program that it calls. In a loop a call counts as 1000. -/
partial def callsOf (n : Name) : StateT Counting CoreM Calls := do
  let s ← get
  Core.checkSystem "SourceRewrite"
  -- a walk calls the function that it stands for only on a node without subterms, where this does not call itself: one node
  let env ← getEnv
  let atNode := s.around.any fun g => walked? env g == some (origin env n)
  if let some known := s.known.find? n then unless atNode do return known
  if s.around.contains n then
    set { s with loops := s.loops.insert n }
    return {}
  if isOfTable env n || isSkip (origin env n) then return {}
  if s.tangled.contains n then return {(.function (origin env n), 1)}
  -- a function of the toolchain has no code here
  let itself : Calls := {(if small env n && !s.byName then .small else .function (origin env n), 1)}
  let some d := impureExt.getState env |>.find? n | return itself
  let .code c := d.value | return itself
  set { s with around := n :: s.around }
  let mut calls ← callsIn {} c
  if atNode then
    modify fun t => { t with around := s.around }
    return calls
  if (← get).loops.contains n then calls := Calls.plus {} calls 1000
  unless d.params.isEmpty || isPart env s.root n do calls := calls.plus itself
  modify fun t => { t with around := s.around, known := t.known.insert n calls }
  return calls

/-- `jumps` are the calls behind each join point. -/
partial def callsIn (jumps : FVarIdMap Calls) : Code .impure → StateT Counting CoreM Calls
  | .let l k => do
    let here ← match l.value with
      -- a constant is computed once
      | .fap _ #[] _ => pure {}
      | .fap g _ _ => callsOf g
      -- a function for a loop of the toolchain
      | .pap g _ _ => return Calls.plus (← callsIn jumps k) (← callsOf g) 1000
      | .fvar .. => pure {(.unknown, 1)}
      -- memory for a value
      | .ctor _ args _ => pure (if args.isEmpty then {} else {(.small, 1)})
      | _ => pure {}
    return here.plus (← callsIn jumps k)
  | .jp d k => do callsIn (jumps.insert d.fvarId (← callsIn jumps d.value)) k
  | .jmp x _ => return (jumps.get? x).getD {}
  | .cases c => do
    let choose := (← get).choose
    let all ← c.alts.mapM fun | .ctorAlt _ k _ | .default k => callsIn jumps k
    let keys := all.foldl (init := {}) Calls.plus
    return keys.fold (init := {}) fun calls n _ =>
      let counts := all.toList.map (·.getD n 0)
      calls.insert n (counts.tail.foldl choose (counts.headD 0))
  | .return _ | .unreach _ => return {}
  | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. =>
    callsIn jumps k
end

/-- The names that Lean's compiler gave `n` after that of the declaration. No source here can write them (`wanted`). -/
def madeAs (env : Environment) (n : Name) : List Name := (n.replacePrefix (origin env n) .anonymous).components

/-- Can `n` have code of `f`? A function without a declaration is one that Lean's compiler made: of a `fun`, a constant, or for certain
arguments. It keeps them for the whole program and takes one again where the code is the same, so its name does not tell for which function
it is. Only `_redArg` and `_boxed` are always the code of the declaration itself. -/
def isMade (env : Environment) (f n : Name) : Bool :=
  (Compiler.LCNF.impureExt.getState env |>.find? n).isSome &&
    (isPart env f n || toolchain env (origin env n) || (madeAs env n).any fun s => s != `_redArg && s != `_boxed)

open Compiler.LCNF in
/-- Can the value of the constant `n` hold a function that its code, or a constant that it reads, makes? -/
partial def holds (n : Name) : StateT NameSet CoreM Bool := do
  if (← get).contains n || (← isValue n) then return false
  modify (·.insert n)
  (← values n).anyM fun | .pap .. | .fvar .. => pure true | .fap g .. => holds g | _ => pure false

open Compiler.LCNF in
/-- The calls in the code of `n`, but for constructors, the C functions of the library, and the next round of `n` itself. The two functions of a table do not count. A constant counts
if it can hold a function, which is called later. A call of a stored function has no name. The loops of `List.map` and
`List.filter` reverse at their end the list that they have made: this is no call here, for it takes no more work than the loop. -/
def callSites (n : Name) : CoreM (List (Option Name)) := do
  let env ← getEnv
  let library g := toolchain env (origin env g) && (impureExt.getState env |>.find? g).isNone
  let all ← values n
  let params := ((impureExt.getState env |>.find? n).map (·.params)).getD #[]
  -- a parameter that is another one in each round: the list to go through and the one that is made, which the code for an element can not see
  let ofLoop (x : FVarId) := params.zipIdx.any fun (p, i) => p.fvarId == x &&
    all.any fun | .fap g as _ => g == n && (match as[i]? with | some (.fvar y) => y != x | _ => true) | _ => false
  let atEnd (g : Name) (as : Array (Arg .impure)) := origin env g == ``List.reverse && [``List.mapTR.loop, ``List.filterTR.loop].contains (origin env n) &&
    as.any fun | .fvar x => ofLoop x | _ => false
  all.filterMapM fun
    | .fvar .. => return some none
    | .fap g #[] _ => return if !library g && (← (holds g).run' {}) then some g else none
    | .fap g as _ | .pap g as _ => return if g == n || (env.find? g).any (·.isCtor) || isOfTable env g || isSkip (origin env g) || library g && isExtern env g || atEnd g as then none else some g
    | _ => return none

/-- What a call of `n` can run: the functions of the program, and `.unknown` for a stored function; and with `made` also the functions of
the library that the code calls which Lean's compiler made for `f`. -/
partial def reached (f n : Name) (made := true) : StateT (Std.HashSet (Name × Bool) × Std.HashSet Key) CoreM Unit := do
  let env ← getEnv
  let made := made && isMade env f n
  if (← get).1.contains (n, made) then return
  let name := origin env n
  let named := !toolchain env name && (!made || (madeAs env n).contains `_at_)
  modify fun (seen, found) => (seen.insert (n, made), if named then found.insert (.function name) else found)
  for g in ← callSites n do
    match g with
    | none => modify fun (seen, found) => (seen, found.insert .unknown)
    | some g =>
      if !toolchain env (origin env g) || isMade env f g then reached f g made
      else if made then modify fun (seen, found) => (seen, found.insert (.function (origin env g)))

/-- What two calls in the code of `new` can both run, with that of each function that Lean's compiler made of it. If the two are not in one
function, then somewhere above them two calls in one function lead to them, so only these are compared. A stored function can be any.
Calls that are not the same in `new` can be one in `f`: `new` has the code of a helper where `f` calls it. And the count does not tell if `new` drops other calls of the same function. -/
partial def twice? (f new : Name) : CoreM (Option Key) := do
  let env ← getEnv
  let rec all (seen : List (Name × List (Option Name))) : List Name → CoreM (List (Name × List (Option Name)))
    | [] => return seen
    | n :: todo => do
      if seen.any (·.1 == n) then all seen todo else
      let sites ← callSites n
      all ((n, sites) :: seen) ((sites.filterMap id).filter (isMade env f) ++ todo)
  for (_, sites) in ← all [] [new] do
    let mut before : List (Std.HashSet Key) := []
    for g in sites do
      let one ← match g with
        | none => pure {.unknown}
        | some g => if toolchain env (origin env g) && !isMade env f g then pure {.function (origin env g)} else pure (← (reached f g).run ({}, {})).2.2
      for other in before do
        if let some k := one.toList.find? other.contains then return some k
        if one.contains .unknown && !other.isEmpty || other.contains .unknown && !one.isEmpty then return some .unknown
      before := one :: before
  return none

/-- The functions that can call themselves again, directly or through others, each with a name for its circle. -/
def loopsOf (roots : List Name) : CoreM (NameMap Name) := do
  let env ← getEnv
  let next (n : Name) := (valuesIn env n).filterMap fun | .fap g _ | .pap g _ => some g | _ => none
  return (SCC.scc roots next).foldl (init := {}) fun all circle => match circle with
    | [n] => if (next n).contains n then all.insert n n else all
    | _ => circle.foldl (·.insert · (circle.headD .anonymous)) all

/-- With how many loops around it `n` can make each call, at least. Functions that call each other in a circle are one loop, which `circle` names if
the call of `n` is in it. Nobody knows here what a function that is handed on is for, so its calls count from the place where it is made. -/
partial def shallowest (loops : NameMap Name) (n : Name) (depth : Nat) (circle : Option Name := none) : StateT (NameMap Nat × Std.HashMap Key Nat) CoreM Unit := do
  let own := loops.find? n
  let depth := if own.isSome && own != circle then depth + 1 else depth
  if ((← get).1.find? n).any (· ≤ depth) then return
  let env ← getEnv
  let found (k : Key) (depth : Nat) := modify fun (seen, all) => (seen, all.insert k (min depth (all.getD k depth)))
  modify fun (seen, all) => (seen.insert n depth, all)
  for v in valuesIn env n do
    match v with
    | .fap g _ | .pap g _ =>
      found (if isSized env g then .sized g else .function (origin env g)) depth
      shallowest loops g depth own
    | .fvar .. => found .unknown depth
    | _ => pure ()

/-- Does the code of `n` call `g` in a loop in a loop? Lean can have the first round of a loop apart, so one loop around a call is enough if
there is another call with two. -/
def inBothLoops (n g : Name) : CoreM Bool := do
  let least := (← (shallowest (← loopsOf [n]) n 0).run ({}, {})).2.2.get? (.function g)
  let calls ← (callsOf n).run' { root := n, choose := max, tangled := ← tangled [n] }
  return least.any (· ≥ 1) && calls.getD (.function g) 0 ≥ 1000 * 1000

open Compiler.LCNF in
/-- What the loops that Lean's compiler made of `f` call with nothing that changes from one round of the innermost loop to the next, but for steps of
a fixed size, and with how many loops around it at most. `varies` says which arguments of `n` change, and `around` names the loops around a call of `n`.
A variable changes if it comes from an argument that the next round gets another one for; anything else counts as the same. -/
partial def repeated (loops : NameMap Name) (f n : Name) (varies : List Bool) (around : List Name) :
    StateT (List (Name × List Bool × List Name) × Std.HashMap Key Nat) CoreM Unit := do
  if (← get).1.contains (n, varies, around) then return
  modify fun (seen, found) => ((n, varies, around) :: seen, found)
  let env ← getEnv
  let some d := impureExt.getState env |>.find? n | return
  let .code c := d.value | return
  let (lets, joins, jumps) := ((c.forM fun
    | .let l _ => modify fun (ls, js, ks) => (l :: ls, js, ks)
    | .jp d _ => modify fun (ls, js, ks) => (ls, d :: js, ks)
    | .jmp x as => modify fun (ls, js, ks) => (ls, js, (x, as) :: ks)
    | _ => pure () : StateM (List (LetDecl .impure) × List (FunDecl .impure) × List (FVarId × Array (Arg .impure))) Unit).run ([], [], [])).2
  let nexts := lets.filterMap fun l => match l.value with | .fap h as _ => if h == n then some as else none | _ => none
  let loop := loops.contains n
  let mut all : FVarIdSet := {}
  for (p, i) in d.params.zipIdx do
    let changes := if loop then nexts.any fun (as : Array (Arg .impure)) => match as[i]? with | some (.fvar y) => y != p.fvarId | _ => true
      else varies[i]?.getD false
    if changes then all := all.insert p.fvarId
  let isOne (all : FVarIdSet) (a : Arg .impure) := match a with | .fvar x => all.contains x | _ => false
  let mut size := all.size + 1
  while size != all.size do
    size := all.size
    for l in lets.reverse do
      if anyFVar (all.contains ·) l.value then all := all.insert l.fvarId
    for d in joins do
      for (p, i) in d.params.zipIdx do
        if jumps.any fun (x, as) => x == d.fvarId && as[i]?.any (isOne all) then all := all.insert p.fvarId
  -- a comparison with a number that fits into a word takes one step
  let short (g : Name) (as : Array (Arg .impure)) := [``Nat.decEq, ``Nat.decLt, ``Nat.decLe].contains g && as.any fun
    | .fvar x => lets.any fun l => l.fvarId == x && match l.value with | .lit (.nat k) => k < 2 ^ 63 | .fap ``Array.size _ _ => true | _ => false
    | _ => false
  let around := match loops.find? n with | some circle => if around.contains circle then around else circle :: around | none => around
  let same (k : Key) := unless around.isEmpty || d.params.isEmpty do modify fun (seen, found) => (seen, found.insert k (max around.length (found.getD k 0)))
  for l in lets do
    match l.value with
    | .fap g as _ =>
      if g == n then continue
      -- a constant is computed once, but a function that it holds can be called in this loop
      if as.isEmpty then
        if isMade env f g then repeated loops f g [] around
        continue
      if !as.any (isOne all) && (!small env g || isSized env g) && !short g as then same (if isSized env g then .sized g else .function (origin env g))
      if isMade env f g && !isSkip (origin env g) then repeated loops f g (as.toList.map (isOne all)) around
    -- a function for a loop of the library, which gives it the other arguments; this loop is not the one that `g` can be itself
    | .pap g as _ => if isMade env f g then
      let count := ((impureExt.getState env |>.find? g).map (·.params.size)).getD 0
      repeated loops f g ((List.range count).map (· ≥ as.size)) (if around.contains (.str g "_round") then around else .str g "_round" :: around)
    | .fvar x as => if !all.contains x && !as.any (isOne all) then same .unknown
    | _ => pure ()

/-- Why a call of `new` can take more work than one of `f`. Either `f` reads something that takes work and that Lean computes once for the
program: this can be a part of what a rule moves. A constant of the source that can hold no function is no part of it, but `new` has to read
it too. Or `new` calls something more often, on the longest or the shortest way through the code, or in all branches together. On the
shortest way a loop has no round. But that over the buckets has some, so if it became a table, the functions of the library are not compared
there. Or it calls something twice that `f` may call once, or the same in each round of a loop what `f` may call before it: Lean's
compiler can move a call into a loop, or have it at both places, and the counts hide this if `new` drops others. -/
def moreWork? (f new : Name) : CoreM (Option String) := do
  let after := (← (once new).run ({}, [])).2.2
  for n in (← (once f).run ({}, [])).2.2 do
    unless after.contains n && (← isValue n) do
      if ← (takesWork f n).run' {} then return some s!"{n} is computed once for the whole program"
  let env ← getEnv
  let table := ((← getConstInfoDefn new).value.getUsedConstants).any ofTable.contains
  let tangled ← tangled [f, new]
  let named (k : Key) := match k with | .function n | .sized n => toString n | .small => "a small step" | .unknown => "a stored function"
  for (choose, shortest) in [(max, false), (min, true), ((· + ·), false)] do
    let old ← (callsOf f).run' { root := f, choose, tangled }
    let calls ← (callsOf new).run' { root := f, choose, tangled }
    for (n, k) in calls.toList do
      if shortest && table && (match n with | .small => true | .function g | .sized g => toolchain env g | .unknown => false) then continue
      if k > old.getD n 0 then return some (toString n)
  let loops ← loopsOf [f, new]
  -- what a function of the program that calls itself does may run once, and `new` can have it without the function, for an argument that it knows
  let once := loops.toList.filterMap fun (n, circle) =>
    if toolchain env (origin env n) && Compiler.getInlineAttribute? env (origin env n) != some .inlineIfReduce then none else some circle
  let old := (← (shallowest (loops.filter fun _ circle => !once.contains circle) f 0).run ({}, {})).2.2
  for (k, depth) in (← (repeated loops new new [] []).run ([], {})).2.2.toList do
    -- the loop over the buckets was one more around that over the elements: what it did once per bucket would be done once per element
    unless (old.get? k).any (· ≥ if table then depth + 1 else depth) do return some s!"{named k} could be called in each round of a loop instead of before it"
  if let some k ← twice? f new then return some s!"two places of the new code could share a call of {named k}"
  return none

open Compiler.LCNF in
/-- The code of `n` without its arguments: the steps up to the first test, sorted, for their order costs nothing; and how it ends, for a test with
where the tested value comes from, and each branch. A function that Lean's compiler made for `f` is looked into where it is called; any other is
the same function wherever it is called. A loop of `apart` stands where it is called. `origins` says where the arguments come from, and `around` are the
functions around the code. A literal counts only in a loop, for outside of one Lean puts equal ones together. -/
partial def shapeOf (f n : Name) (origins : Array String) (around : List Name) (inLoop : Bool) : CoreM (Array String × String) := do
  Core.checkSystem "SourceRewrite"
  let env ← getEnv
  if let some i := around.idxOf? n then return (#[], s!"again {i}")
  let some d := impureExt.getState env |>.find? n | return (#[], s!"{n}")
  let .code c := d.value | return (#[], s!"{n}")
  let inLoop := inLoop || (valuesIn env n).any fun | .fap g _ | .pap g _ => g == n | _ => false
  let text (code : Array String × String) := s!"({"; ".intercalate (code.1.qsort (· < ·)).toList}; {code.2})"
  let rec go (steps : Array String) (known : FVarIdMap String) (joins : List FVarId) : Code .impure → CoreM (Array String × String)
    | .let l k => do
      let from_ x := (known.get? x).getD "?"
      if let .fap g as _ := l.value then
        if origin env g matches .num (.str _ "_loop") _ then
          let (more, last) ← shapeOf f g (as.map fun | .fvar x => from_ x | _ => "erased") (n :: around) inLoop
          if k matches .return _ then return (steps ++ more, last)
          return ← go (steps ++ more) (known.insert l.fvarId ((last.dropPrefix "return ").toString)) joins k
      let (step, what) ← match l.value with
        | .fap g as _ | .pap g as _ => do
          let kind := if l.value matches .pap .. then "function " else ""
          let what ← if isMade env f g then text <$> shapeOf f g (as.map fun _ => "argument") (n :: around) (inLoop || kind != "") else pure s!"{g} {as.size}"
          pure (some (kind ++ what), if isMade env f g then "made" else what)
        | .fvar _ as => pure (some s!"stored {as.size}", "stored")
        | .ctor i as _ => pure (some s!"make {i.name} {as.size}", s!"{i.name}")
        | .lit v => pure (if inLoop then some s!"literal {hash v}" else none, "literal")
        | .oproj i x _ | .uproj i x _ | .sproj i _ x _ => pure (some s!"field {i} of {from_ x}", s!"field {i} of {from_ x}")
        | .erased => pure (none, "erased")
        | _ => pure (some "memory", "memory")
      go (steps ++ step.toArray) (known.insert l.fvarId what) joins k
    | .jp d k => do
      let code ← go #[] (d.params.foldl (fun m p => m.insert p.fvarId "joined") known) joins d.value
      go (steps.push s!"join {text code}") known (d.fvarId :: joins) k
    | .cases c => do
      let alts ← c.alts.mapM fun
        | .ctorAlt i k _ => return s!"{i.name} {text (← go #[] known joins k)}"
        | .default k => return s!"else {text (← go #[] known joins k)}"
      return (steps, s!"test {c.typeName} {(known.get? c.discr).getD "?"} {alts}")
    | .jmp x _ => return (steps, s!"jump {(joins.idxOf? x).getD 0}")
    | .return x => return (steps, s!"return {(known.get? x).getD "?"}")
    | .unreach _ => return (steps, "never")
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. => go (steps.push "set") known joins k
    | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. => go steps known joins k
  let (steps, last) ← go #[] ((d.params.zip origins).foldl (fun m (p, g) => m.insert p.fvarId g) {}) [] c
  return (steps.qsort (· < ·), last)

/-- Does the code of `f` stay the same if each loop that becomes a walk is a function of its own, as in `apart`? Else Lean uses something at the
loop that it could not know in the walk, such as the outcome of a test around it or a number, and can leave out work there, or do it only in one
branch. So the two have to do the same steps between the same tests. The names of the new functions are parts of `f`. -/
def sameApart (f apart : Name) : CoreM Bool := do
  let shape (n : Name) := shapeOf f n ((List.range 100).toArray.map fun i => s!"argument {i}") [] false
  let (old, new) := (← shape f, ← shape apart)
  return old == new

open Compiler.LCNF in
/-- What the function `n` does with a tree made by the constructor `c`: its code, if the first thing that it looks at is which one that is. -/
partial def armOf (c : Name) : Code .impure → Option (Code .impure)
  | .cases k => k.alts.findSome? (fun | .ctorAlt i k _ => if i.name == c then some k else none | _ => none) <|>
      k.alts.findSome? fun | .default k => some k | _ => none
  | _ => none

/-- Why the walk `walk` can take more work than the loop `loop` that it stands for. Both are functions of the same arguments with nothing else in
them, and Lean knows the same about these. The function `pass` that the loop calls in each round and the walk are compared for each constructor of the
tree alone, so that work that goes away for one of them hides none for another. All calls are counted by name, on the longest way and in all branches
together. The walk may start 10 loops of `Nat.fold` at a node, for the data there, and each of these compares and counts down once per round. The two
come to the same nodes. Without `always`, `pass` is compared only if Lean made a copy of it for a function that it gets. -/
def longer? (loop walk : Name) (ctors : List Name) (always : Bool) : CoreM (Option String) := do
  let env ← getEnv
  let some base := walked? env walk | return some "it is no walk"
  let tangled ← tangled [loop, walk]
  let calls (n : Name) := (valuesIn env n).filterMap fun | .fap g .. | .pap g .. => some g | _ => none
  -- the functions of the loop that call themselves and are `pass`
  let rec from_ (seen : List Name) : Nat → List Name → List Name
    | fuel + 1, n :: todo => if seen.contains n then from_ seen fuel todo else from_ (n :: seen) fuel (calls n ++ todo)
    | _, _ => seen
  let [pass] := (from_ [] 10000 [loop]).filter fun n => origin env n == base && (calls n).contains n | return some "its rounds are not calls of one function"
  if !always && !(madeAs env pass).contains `_at_ then return none
  let code (n : Name) := (Compiler.LCNF.impureExt.getState env |>.find? n).bind fun d => match d.value with | .code c => some c | _ => none
  let isLoop (k : Key) := match k with | .function g => [``Nat.fold, `Nat.foldTR.loop].contains (privateToUserName g) | _ => false
  for c in ctors do
    let some old := (code pass).bind (armOf c) | return some "a round looks at something else first"
    let some new := (code walk).bind (armOf c) | return some "it looks at something else first"
    for choose in [max, (· + ·)] do
      -- the calls of the function itself are for other nodes
      let count (n : Name) (k : Compiler.LCNF.Code .impure) := (callsIn {} k).run' { root := loop, choose, tangled, byName := true, around := [n] }
      let (old, new) := (← count pass old, ← count walk new)
      let loops := (new.toList.filter (isLoop ·.1)).foldl (fun n (k, m) => n + (m - old.getD k 0)) 0
      if loops > 10 then return some "it would have too many loops at a node"
      for (k, n) in new.toList do
        let more := match k with | .function g => if [``Nat.sub, ``Nat.decEq].contains g then 1000 * (loops + 1) else 0 | .small => 10 * 1000 | _ => 0
        -- each round calls `pass` once
        unless isLoop k || n ≤ 1000 * old.getD k 0 + more do return some s!"in the walk {k}"
  return none

end LeanNative.Driver.Silent
