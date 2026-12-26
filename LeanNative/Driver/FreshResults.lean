import Lean
import Lean.Compiler.LCNF
import LeanNative.Driver.BuildExe

/-! # Functions whose result is taken apart at once (`LeanNative/Driver/FreshResults.lean`)

A function `g` that returns an `Except`, a pair or a state allocates an object; its caller `c` takes the object apart and
frees it. If the compiler has the body of `g` in the place of the call, it sees the constructor and the `match` together
and neither is left.

The program is not compiled again. Lean elaborates and compiles the file as it stands, and all of that code stays. Then, for
each such `g` and `c`, one definition is added as if it stood at the end of the file:
* `g._fresh.<hash>` is the definition of `g`, with Lean's `@[inline]`: the mark is on the new name only;
* `c._fresh.<hash>` is the definition of `c` with `g._fresh.<hash>` in the place of `g`.
Lean's kernel checks the theorem `c = c._fresh.<hash>`, and Lean's compiler compiles the new definitions alone. Then the body
of `c`, as Lean's compiler keeps it, becomes a call of the new function (`callOf`), and both the C text and the module for our
backend are made from that. Callers, symbols, signatures, initializers and every other function stay. A caller into which Lean
had already put the code of `c` keeps that code.

What the theorem does not say is checked here, and a check that fails leaves stock's code:
* `plain`: no attribute of this file changes the code of a constant that the definition reaches or of a function made for it;
* `sameCode`: compiled again under another name, the definition gives the code that stock has for it now. So nothing that was
  there for a while only (an option, an attribute, a compiler pass) made that code;
* `sayAlike`: a message (`panic!`, `dbgTrace`) comes from the same code as before;
* `rework`: with the new definitions there, the C text and the module have every old function unchanged.

The theorem says nothing about termination: `f = fun n => f n` holds too. The new body of `c` calls `c` where the old one does,
because `extend` changes nothing but the names of the `g`, and each `g` has no loop. It says nothing about the address of an
object either, and Lean promises nothing there. -/

namespace LeanNative.Driver.FreshResults
open Lean Compiler LCNF

/-- The most operations by which a program may grow for one function: each call but one, whose copy replaces the function,
    adds its body with the bodies that are put into it. -/
def maxGrowth : Nat := 200

/-- What the code of one function does, as far as it matters here. -/
structure Facts where
  /-- calls of functions and closures made: the function, the result, and whether it is only a closure -/
  calls : Array (Name × FVarId × Bool) := #[]
  /-- whether a closure is applied -/
  applies : Bool := false
  /-- values that are another one too: the one, the other -/
  same : Array (FVarId × FVarId) := #[]
  returned : Array FVarId := #[]
  /-- objects made here with fields -/
  made : Std.HashSet FVarId := {}
  /-- objects of which the tag or a field is read -/
  opened : Std.HashSet FVarId := {}
  size : Nat := 0
  deriving Inhabited

/-- Reads the code of a function. -/
def factsOf (c : Code .impure) : Facts := Id.run do
  let mut f : Facts := {}
  let mut joins : Std.HashMap FVarId (Array FVarId) := {}
  let mut todo := #[c]
  while h : 0 < todo.size do
    let c := todo[todo.size - 1]
    todo := todo.pop
    match c with
    | .let d k =>
      todo := todo.push k
      f := { f with size := f.size + 1 }
      let x := d.fvarId
      match d.value with
      | .fap g .. => f := { f with calls := f.calls.push (g, x, false) }
      | .pap g .. => f := { f with calls := f.calls.push (g, x, true) }
      | .fvar .. => f := { f with applies := true }
      | .ctor i .. | .reuse _ i .. => if i.size + i.usize + i.ssize > 0 then f := { f with made := f.made.insert x }
      | .oproj _ y _ | .uproj _ y _ | .sproj _ _ y _ => f := { f with opened := f.opened.insert y }
      | .box _ y _ | .unbox y _ => f := { f with same := f.same.push (y, x) }
      | .reset .. | .isShared .. | .lit _ | .erased => pure ()
    | .jp d k =>
      joins := joins.insert d.fvarId (d.params.map (·.fvarId))
      todo := (todo.push d.value).push k
    | .jmp j args =>
      -- the join point was met before: its declaration is around the jump
      for a in args, p in joins.getD j #[] do
        if let .fvar y := a then f := { f with same := f.same.push (y, p) }
    | .cases cs =>
      f := { f with opened := f.opened.insert cs.discr, size := f.size + 1 }
      todo := todo ++ cs.alts.map (·.getCode)
    | .return x => f := { f with returned := f.returned.push x }
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. | .inc (k := k) .. | .dec (k := k) ..
    | .del (k := k) .. => todo := todo.push k
    | .unreach .. => pure ()
  return f

/-- The declaration of a file or of the library for which the compiler made the function `n`. -/
def source? (env : Environment) : Name → Option ConstantInfo
  | .anonymous => none
  | n@(.str p _) | n@(.num p _) => env.find? n <|> source? env p

/-- Functions in C of Lean's library that compute and cannot write a message, by namespace or by name. `Nat.pow` and
    `Nat.shiftLeft` are not here: they end the program if the exponent is too big. -/
def computes (n : Name) : Bool :=
  let scalars := [`Nat, `Int, `UInt8, `UInt16, `UInt32, `UInt64, `USize, `Int8, `Int16, `Int32, `Int64, `ISize, `Float,
    `Float32, `Bool, `Char]
  let others := [`mixHash, `strictAnd, `strictOr, `Array.mkEmpty, `Array.push, `Array.getInternalBorrowed, `Array.toList, `Array.mk,
    `Array.size, `Array.getInternal, `Array.emptyWithCapacity, `Array.set, `Array.ugetBorrowed, `Array.swap, `Array.replicate,
    `Array.swapIfInBounds, `Array.pop, `Array.uget, `Array.usize, `Array.uset, `ByteArray.mk, `ByteArray.emptyWithCapacity,
    `ByteArray.push, `ByteArray.data, `ByteArray.size, `ByteArray.copySlice, `ByteArray.get, `ByteArray.set, `ByteArray.hash,
    `ByteArray.usize, `ByteArray.decEq, `ByteArray.uget, `ByteArray.uset, `ByteArray.beq, `FloatArray.data, `FloatArray.push,
    `FloatArray.size, `FloatArray.mk, `FloatArray.set, `FloatArray.usize, `FloatArray.get, `FloatArray.uset, `FloatArray.uget,
    `FloatArray.emptyWithCapacity, `String.hash, `String.toByteArray, `String.decEq, `String.utf8ByteSize, `String.ofByteArray,
    `String.ofList, `String.push, `String.mk, `String.getUtf8Byte, `String.getUTF8Byte, `String.append, `String.extract,
    `String.get, `String.next, `String.get', `String.next', `String.length, `String.decidableLT, `String.Pos.Raw.get,
    `String.Pos.Raw.next, `String.Pos.Raw.get', `String.Pos.Raw.next', `String.Pos.Raw.extract, `String.Pos.Raw.atEnd,
    `String.Pos.next, `Lean.Name.beq, `System.Platform.getNumBits]
  if n == ``Nat.pow || n == ``Nat.shiftLeft || n == ``Nat.powMod then false
  else scalars.contains n.getPrefix || others.contains n

/-- A function with a parameter for the state of the world. Its calls are kept, and in their order. -/
private def ordered (env : Environment) (n : Name) : Bool :=
  (getSigCore? env impureSigExt n).any fun s => s.params.any (·.type.isVoid)

/-- Whether a call of the constant `n` of Lean's library is known not to write a message: its definition reaches, down to the
    functions in C, only what `computes`, or what is `ordered`. `known` are names for which this holds; the result has more. -/
def quiet (env : Environment) (n : Name) (known : NameSet := {}) : Bool × NameSet := Id.run do
  let mut seen := known
  let mut todo := #[n]
  while h : 0 < todo.size do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if computes n || ordered env n then continue
    if isExtern env n then return (false, known)
    if let some m := getImplementedBy? env n then todo := todo.push m; continue
    -- the value of such a function is not what runs
    if env.contains (mkUnsafeRecName n) then todo := todo.push (mkUnsafeRecName n); continue
    match env.find? n with
    | none => return (false, known)
    | some (.thmInfo _) => pure ()
    | some (.axiomInfo _) => unless [``propext, ``Quot.sound, ``Classical.choice, ``lcProof].contains n do return (false, known)
    | some info => if let some v := info.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
  return (true, seen)

/-- Whether an argument of `info` can hold a function: its type has one, or a delayed value, or a name for another type. -/
private def takesFunctions (env : Environment) (info : ConstantInfo) : Bool := Id.run do
  let mut t := info.type
  while true do
    match t with
    | .forallE _ d b bi =>
      if bi.isInstImplicit || (d.find? fun e => e.isForall || e.isConstOf ``Thunk).isSome then return true
      if let .const c _ := d.getAppFn then
        if !env.isProjectionFn c && env.find? c matches some (.defnInfo _) then return true
      t := b
    | _ => break
  return false

/-- The functions that `facts` has, and the others that they call, of which it is not known that they write no message. If a
    closure of one is made anywhere, it can be the one that is applied anywhere. -/
def loudOf (env : Environment) (names : Array Name) (facts : Std.HashMap Name Facts) : NameSet := Id.run do
  let mut known : NameSet := {}
  let mut loud : NameSet := {}
  let mut takers : NameSet := {}
  for n in names do
    for (g, _) in facts[n]!.calls do
      unless facts.contains g || loud.contains g || takers.contains g do
        let some info := source? env g | loud := loud.insert g
        let (b, seen) := quiet env info.name known
        known := seen
        if !b then loud := loud.insert g else if takesFunctions env info then takers := takers.insert g
  let mut closures := false
  let mut more := true
  while more do
    more := false
    for n in names do
      let f := facts[n]!
      if !loud.contains n && (f.calls.any (fun (g, _, pap) => loud.contains g && (pap || !ordered env g)) ||
          (closures && f.applies)) then
        loud := loud.insert n
        more := true
      if !closures && f.calls.any fun (g, _, pap) => pap && loud.contains g then
        closures := true
        loud := takers.foldl (·.insert ·) loud
        more := true
  return loud

/-- `n` and every function that its code reaches. -/
def below (facts : Std.HashMap Name Facts) (n : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[n]
  while h : 0 < todo.size do
    let m := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    todo := todo ++ (facts[m]?.getD {}).calls.map (·.1)
  return seen

/-- The functions of the program that end without a loop, as far as calls of the program itself go. -/
def loopFree (names : Array Name) (facts : Std.HashMap Name Facts) : NameSet := Id.run do
  let mut free : NameSet := {}
  let mut more := true
  while more do
    more := false
    for n in names do
      if !free.contains n && facts[n]!.calls.all fun (g, _) => !facts.contains g || free.contains g then
        free := free.insert n
        more := true
  return free

/-- The definition of which `n` is the code: Lean compiles the body of `f` as `f._redArg` if not every argument is needed. -/
private def owner : Name → Name
  | .str f "_redArg" => f
  | f => f

private def read (env : Environment) : Array Name × Std.HashMap Name Facts :=
  let facts := (impureExt.getState env).foldl (init := {}) fun m n (d : Decl .impure) =>
    match d.value with | .code c => m.insert n (factsOf c) | _ => m
  (facts.keysArray.qsort Name.quickLt, facts)


/-! ## What is chosen -/

/-- An attribute that says how Lean compiles or prints the constant `n`, or how the initializer treats it, given in this file. -/
def marked (env : Environment) (n : Name) : Option String :=
  if (implementedByAttr.ext.getState env).2.contains n then some "implemented_by"
  else if (externAttr.ext.getState env).2.contains n then some "extern"
  else if (exportAttr.ext.getState env).2.contains n then some "export"
  else if (regularInitAttr.ext.getState env).2.contains n || (builtinInitAttr.ext.getState env).2.contains n then some "init"
  else if (CSimp.ext.getState env).map.map₂.contains n then some "csimp"
  else if (specializeAttr.ext.getState env).2.contains n then some "specialize"
  else if (nospecializeAttr.ext.getState env).contains n || (weakSpecializeAttr.ext.getState env).contains n then some "nospecialize"
  else if (neverExtractAttr.ext.getState env).contains n then some "never_extract"
  else if (inlineAttrs.ext.getState env).contains n then some "inline"
  else none

/-- Whether the program brings code that the compiler would run. -/
def extendsCompiler (env : Environment) : Bool :=
  let names (m : LCNF.PassManager) := #[m.basePasses, m.monoPasses, m.monoPassesNoLambda, m.impurePasses].map (·.map (·.name))
  let count (m : SMap Name LCNF.Simp.ConstantFold.Folder) : Nat := m.fold (fun n _ _ => n + 1) 0
  let (passes, manager) := LCNF.passManagerExt.getState env
  let (folders, all) := LCNF.Simp.ConstantFold.folderExt.getState env
  !passes.isEmpty || names manager != names LCNF.builtinPassManager || !folders.isEmpty ||
    count all != count LCNF.Simp.ConstantFold.builtinFolders

/-- An attribute of this file on a constant that the definition of `n` reaches. One for inlining or specializing is not meant:
    it acts in the new definition as in the old one. -/
def plain (env : Environment) (n : Name) : Except String Unit := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[n]
  while h : 0 < todo.size do
    let m := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some what := marked env m then
      if ["implemented_by", "extern", "init", "csimp"].contains what then return .error s!"{m} has {what}"
    -- what the library reaches is in the library; an entry of this file on one of its constants was looked for above
    if (env.getModuleIdxFor? m).isSome then continue
    if let some info := env.find? m then todo := todo ++ info.getUsedConstantsAsSet.toArray
  return .ok ()

/-- What was chosen, and what was not although its result is made there and taken apart by a caller, with the reason. -/
structure Choice where
  /-- functions whose result is made there -/
  inlined : Array Name := #[]
  /-- functions that use one of these, callees first -/
  users : Array Name := #[]
  kept : Array (Name × String) := #[]
  deriving Inhabited

/-- The constants in the definition of `d`, also in the parts that Lean keeps for it as definitions of their own (`d._f`). -/
private def mentions (env : Environment) (d : DefinitionVal) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[d.value]
  while h : 0 < todo.size do
    let e := todo[todo.size - 1]
    todo := todo.pop
    for c in e.getUsedConstants do
      if seen.contains c then continue
      seen := seen.insert c
      if d.name.isPrefixOf c && c != d.name then
        if let some v := (env.find? c).bind (·.value?) then todo := todo.push v
  return seen

/-- Chooses by the code that stock has for the program of `env`. -/
def find (env : Environment) : Choice := Id.run do
  let (names, facts) := read env
  let mut fresh : NameSet := {}
  let mut opened : NameSet := {}
  let mut more := true
  -- a result that comes from such a function, or goes on to a caller, counts as made here, or as taken apart
  while more do
    more := false
    for n in names do
      let f := facts[n]!
      let mut results := Std.HashSet.ofArray f.returned
      for (x, y) in f.same.reverse do
        if results.contains y then results := results.insert x
      if !fresh.contains (owner n) && (f.made.any results.contains ||
          f.calls.any fun (g, y, pap) => !pap && results.contains y && fresh.contains (owner g)) then
        fresh := fresh.insert (owner n)
        more := true
      for (g, y, pap) in f.calls do
        if facts.contains g && !pap && !opened.contains (owner g) &&
            (f.opened.contains y || (results.contains y && opened.contains (owner n))) then
          opened := opened.insert (owner g)
          more := true
  let candidates := names.filter fun n => (env.find? n).isSome && fresh.contains n && opened.contains n
  if candidates.isEmpty then return {}
  let loud := loudOf env names facts
  let free := loopFree names facts
  let mut calls : NameMap Nat := {}
  for c in names do
    for (g, _) in facts[c]!.calls do
      unless owner g == owner c do calls := calls.insert (owner g) ((calls.find? (owner g)).getD 0 + 1)
  let definition (n : Name) (user := false) : Except String DefinitionVal := do
    let some (.defnInfo d) := env.find? n | throw "not a definition"
    unless d.safety matches .safe do throw "not a safe definition"
    unless d.levelParams.isEmpty do throw "several universes"
    -- a constant is computed once, when the program starts
    unless d.type.isForall || (facts[n]?.any fun _ => (getSigCore? env impureSigExt n).any (!·.params.isEmpty)) do throw "no parameter"
    -- whether others inline a function says nothing about its own code
    if let some what := marked env n then unless user && what == "inline" do throw s!"it has {what}"
    plain env n
    return d
  let mut choice : Choice := {}
  let mut weights : NameMap Nat := {}
  let mut chosen : NameSet := {}
  for n in (declOrderExt.getState env).1.reverse do
    let some f := facts[n]? | continue
    let weight := f.calls.foldl (init := f.size) fun w (g, _) => w + (weights.find? (owner g)).getD 0
    weights := weights.erase (owner n)
    if owner n != n then weights := weights.insert (owner n) weight; continue
    let mut why := none
    if candidates.contains n then
      let sites := (calls.find? n).getD 0
      match definition n with
      | .error e => why := some e
      | .ok _ =>
        -- one object is little beside a loop, and Lean may leave a loop general in a body that it puts elsewhere
        if loud.contains n then why := some "can write a message"
        else if !free.contains n then why := some "has a loop"
        else if weight * (sites - 1) > maxGrowth then why := some s!"{sites} calls of {weight} operations"
        else
          choice := { choice with inlined := choice.inlined.push n }
          chosen := chosen.insert n
          weights := weights.insert n weight
          continue
    if let some reason := why then choice := { choice with kept := choice.kept.push (n, reason) }
    let some (.defnInfo d) := env.find? n | continue
    unless (mentions env d).any chosen.contains do continue
    match definition n (user := true) with
      | .error e => choice := { choice with kept := choice.kept.push (n, e) }
      | .ok _ => choice := { choice with users := choice.users.push n }
  return choice

/-! ## The new definitions -/

/-- The value of `n` as its source has it, and a proof that `n` is equal to it: the equation of `n` if it is recursive. -/
private def valueOf (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless ← Meta.isRecursiveDefinition d.name do return (d.value, ← Meta.mkEqRefl (mkConst d.name))
  let some eqn ← Meta.getUnfoldEqnFor? d.name (nonRec := true) | throwError "no equation"
  Meta.forallTelescope (← getConstInfo eqn).type fun xs statement => do
    let some (_, lhs, rhs) := statement.eq? | throwError "no equation"
    unless lhs == mkAppN (mkConst d.name) xs do throwError "no equation"
    let mut proof := mkAppN (mkConst eqn) xs
    for x in xs.reverse do proof ← Meta.mkFunExt (← Meta.mkLambdaFVars #[x] proof)
    return (← Meta.mkLambdaFVars xs rhs, proof)

/-- From a proof of `n = value` one of `n = value'`, where `value'` has the new function for each of `helpers`: it rewrites with
    the theorems about these, one after the other, so the kernel has nothing to unfold. -/
private def rewritten (n type value proof : Expr) (helpers : Array (Name × Name)) : MetaM Expr := do
  let level ← Meta.getLevel type
  let mut (value, proof) := (value, proof)
  for (g, h) in helpers do
    if (value.find? (·.isConstOf g)).isNone then continue
    let of ← Meta.inferType (mkConst g)
    let f ← Meta.withLocalDeclD `g of fun x =>
      Meta.mkLambdaFVars #[x] (value.replace fun e => if e.isConstOf g then some x else none)
    let next := value.replace fun e => if e.isConstOf g then some (mkConst h) else none
    let step := mkAppN (mkConst ``congrArg [← Meta.getLevel of, level]) #[of, type, mkConst g, mkConst h, f, mkConst (h ++ `eq)]
    proof := mkAppN (mkConst ``Eq.trans [level]) #[type, n, value, next, proof, step]
    value := next
  return proof

/-- Whether the new function `name` writes the messages of `n`, and none when the program starts. `old` has the code of before.
    Functions with the same code do; where the code differs, neither function may reach one that can write a message. -/
private def sayAlike (old : NameSet) (n name : Name) : CoreM Unit := do
  let env ← getEnv
  let (names, facts) := read env
  let loud := loudOf env names facts
  let below := below facts
  for (a, b) in ← BuildExe.differing n name do
    if let some m := (below a).toList.find? loud.contains <|> (below b).toList.find? loud.contains then
      throwError "{m} can write a message"
  let constant (n : Name) := (getSigCore? env impureSigExt n).any (·.params.isEmpty)
  let made := (below name).toList.filter fun m => !old.contains m && facts.contains m && constant m
  if let some m := made.find? loud.contains then throwError "{m} can write a message when the program starts"
  -- a new constant is made after the old ones
  unless made.isEmpty do
    if !(regularInitAttr.ext.getState env).2.isEmpty || !(builtinInitAttr.ext.getState env).2.isEmpty ||
        names.any (fun m => old.contains m && constant m && (below m).contains n) then
      throwError "it runs before {made[0]!} is made"

private def codeNames (env : Environment) : NameSet := (impureExt.getState env).foldl (fun s n _ => s.insert n) {}

/-- Adds the definition `name` with the type of `d` and compiles it. Every function made for it is new and has no attribute;
    `inline` marks `name` itself. `entry` has it compiled as the
    entry of a program, which owns its parameters. -/
private def define (d : DefinitionVal) (name : Name) (value : Expr) (inline := false) (entry := false) : CoreM Unit := do
  let before ← getEnv
  if before.contains name || (marked before name).isSome then throwError "the name {name} is taken"
  addDecl (.defnDecl { d with name, value, all := [name] })
  if inline then setEnv (← ofExcept (setInlineAttribute (← getEnv) name .inline))
  if entry then setEnv (← ofExcept (exportAttr.setParam (← getEnv) name name))
  LCNF.main #[name] {}
  -- the mark was for the code only: the new function has no symbol of its own choice
  if entry then modifyEnv (exportAttr.ext.setState · (exportAttr.ext.getState before))
  let env ← getEnv
  let old := codeNames before
  let new := (codeNames env).toList.filter (!old.contains ·)
  unless new.contains name do throwError "no code"
  for n in new do
    if let some what := marked env n then
      unless n == name && inline && what == "inline" do throwError "{n} has {what}"

/-- `act` with messages, heartbeats and options of its own. An error, a message or a text on the standard streams (a panic of
    the compiler is no exception) is the reason why nothing of it stays. -/
def alone (act : CoreM Unit) : CoreM (Option String) := do
  let env ← getEnv
  let ended ← (IO.FS.withIsolatedStreams (act.toIO { fileName := "", fileMap := "".toFileMap } { env })).toBaseIO
  match ended with
  | .error e => return some s!"{e}"
  | .ok (text, _, s) =>
    unless text.isEmpty do return some s!"the compiler wrote {text.trimAscii}"
    if s.messages.hasErrors then return some "a message of the compiler"
    setEnv s.env
    return none

/-- What was added to the program. -/
structure Added where
  /-- a function of the program and the new one that stands for it -/
  helpers : Array (Name × Name) := #[]
  /-- the functions whose body becomes a call of the new one -/
  replaced : Array (Name × Name) := #[]
  kept : Array (Name × String) := #[]
  deriving Inhabited

/-- Adds the definitions for `choice`, each with its theorem, and compiles them. `mutate` changes the new values (tests only). -/
def extend (choice : Choice) (hash : String) (mutate : Expr → Expr := id) : CoreM Added := do
  let mut added : Added := { kept := choice.kept }
  let order := (declOrderExt.getState (← getEnv)).1.reverse.filter fun n => choice.inlined.contains n || choice.users.contains n
  for n in order do
    let helpers := added.helpers
    let inline := choice.inlined.contains n
    let user ← IO.mkRef false
    let why ← alone do
      let .defnInfo d ← getConstInfo n | throwError "not a definition"
      let (value, proof) ← (valueOf d).run'
      -- the code of this definition as it is, compared with stock's, and forgotten
      let env ← getEnv
      let copy := n ++ .mkSimple "_same" ++ .mkSimple hash
      -- a function that calls itself last owns its parameters, and Lean does not see that the new one belongs to that loop
      let owns := (getSigCore? env impureSigExt n).any (·.params.all fun p => !p.borrow || !ImpureType.Lean.Expr.isPossibleRef p.type)
      let entry := n == `main || (owns && (← Meta.isRecursiveDefinition n))
      define d copy value (entry := entry)
      unless ← BuildExe.sameCode n copy do throwError "compiled again, it has other code"
      setEnv env
      let new := value.replace fun
        | .const m us => (helpers.find? (·.1 == m)).map fun h => .const h.2 us
        | _ => none
      user.set (new != value)
      let name := n ++ .mkSimple "_fresh" ++ .mkSimple hash
      define d name (mutate new) (inline := inline) (entry := entry && !inline)
      sayAlike (codeNames env) n name
      let statement ← (Meta.mkEq (mkConst n) (mkConst name)).run'
      let theorem_ (value : Expr) := addDecl (.thmDecl { name := name ++ `eq, levelParams := [], type := statement, value })
      -- a type in the definition can depend on what is replaced, and then only the values are equal
      let env ← getEnv
      try theorem_ (← (rewritten (mkConst n) d.type value proof helpers).run')
      catch _ =>
        -- the name is there even if the kernel has refused
        setEnv env
        theorem_ proof
      if let some a := (← collectAxioms (name ++ `eq)).find? fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a then
        throwError "the equation rests on {a}"
    if let some why := why then added := { added with kept := added.kept.push (n, why) }
    else
      let pair := (n, n ++ .mkSimple "_fresh" ++ .mkSimple hash)
      added := { added with helpers := added.helpers.push pair, replaced := if ← user.get then added.replaced.push pair else added.replaced }
  return added

/-! ## The module for our backend -/

open LeanNative.IR (LNIR0.Module LNIR0.Decl LCNFIngest.mangleDeclName)

/-- What the build has of the program: the module, the functions left to C with the reasons, and the C text. -/
abbrev Program := LNIR0.Module × List (String × String) × String

/-- Gives `n` a call of `h` as its body; the answer is whether that can be done.
    If the two own the same parameters, the body of `h` is put in the place of the call at once: so a loop by recursion stays one.
    Lean decides from the code whether a function owns a parameter, so `h` can differ from `n` there. Then the call stays, `n`
    makes a reference that `h` consumes or drops one that `h` does not, and `h` must not come back to `n`. -/
def callOf (n h : Name) : CoreM Bool := do
  let some d ← getLocalImpureDecl? n | return false
  let some e ← getLocalImpureDecl? h | return false
  unless d.type == e.type && d.params.map (·.type) == e.params.map (·.type) do return false
  let set (params : Array (Param .impure)) (code : Code .impure) := do
    modifyEnv (impureExt.modifyState · (·.insert n { d with params, value := .code code }))
    -- C has the initializer of a constant before its use, so `n` goes behind the constants of `h`. Only the place of a constant
    -- says when it is made, and `n` is none.
    modifyEnv (declOrderExt.modifyState · fun (names, set) => (n :: names.erase n, set))
    return true
  let .code body := e.value | return false
  if d.params.map (·.borrow) == e.params.map (·.borrow) then return ← set e.params body
  let env ← getEnv
  if (below (read env).2 h).contains n then return false
  let r := { fvarId := ← mkFreshFVarId, binderName := `r, type := d.type, value := .fap h (d.params.map (.fvar ·.fvarId)) }
  let mut (before, after) := (#[], #[])
  for p in d.params, q in e.params do
    if p.borrow != q.borrow && ImpureType.Lean.Expr.isPossibleRef p.type then
      if p.borrow then before := before.push p else after := after.push p
  let code := after.foldr (init := .return r.fvarId) fun p k => .dec p.fvarId 1 (!ImpureType.Lean.Expr.isDefiniteRef p.type) false none k
  set d.params (before.foldr (init := .let r code) fun p k => .inc p.fvarId 1 (!ImpureType.Lean.Expr.isDefiniteRef p.type) false k)

/-- The same for the body of `n`, if Lean has compiled it as `n._redArg`: `n` calls it with some of its arguments, and `h` calls
    its own with the same ones. -/
def callsOf (n h : Name) : CoreM (Array (Name × Name)) := do
  let red (n : Name) := Name.str n "_redArg"
  let both := (← BuildExe.differing n h).contains (red n, red h)
  let mut done := #[]
  if ← callOf n h then done := done.push (n, h)
  if both then if ← callOf (red n) (red h) then done := done.push (red n, red h)
  return done

/-- What the receipt says: the functions with a new body, each with the new function, and those without one and why. -/
structure Report where
  replaced : Array (String × String) := #[]
  kept : Array (String × String) := #[]
  deriving Inhabited

/-- The program of the environment, ingested as `old`, with a new body for the functions that pay. An error is the reason why
    it stays as it is, and the environment is what it was. `ingest` gives the module of the environment. -/
def rework (hash : String) (old : Program) (ingest : CoreM (LNIR0.Module × List (String × String))) :
    CoreM (Program × Except String Report) := do
  let env ← getEnv
  let (module, fallbacks, stockC) := old
  let state ← get
  let act : CoreM (Except String (Program × Report)) := do
    if env.header.isModule then return .error "a file of the module system"
    unless env.header.moduleNames.all fun n => [`Init, `Std].contains n.getRoot do return .error "imports"
    if extendsCompiler env then return .error "the program extends the compiler"
    let choice := find env
    let kept := choice.kept.map fun (n, why) => (toString n, why)
    if choice.inlined.isEmpty then return .ok (old, { kept })
    let added ← extend choice hash
    let kept := added.kept.map fun (n, why) => (toString n, why)
    if added.replaced.isEmpty then return .ok (old, { kept })
    -- the functions of the program are what they were, as text for C and as declarations
    let names := (impureExt.getState env).toArray.map (·.1)
    unless (← emitCForDecls env.mainModule names) == stockC do return .error "the C text of an old function differs"
    let mut report : Report := { kept }
    for (n, helper) in added.replaced do
      let done ← callsOf n helper
      if done.isEmpty then report := { report with kept := report.kept.push (toString n, "the new function has another signature") }
      report := { report with replaced := report.replaced ++ done.map fun (n, h) => (LCNFIngest.mangleDeclName "" n, LCNFIngest.mangleDeclName "" h) }
    if report.replaced.isEmpty then return .ok (old, report)
    let changed (f : String) := report.replaced.any (·.1 == f)
    let (new, reasons) ← ingest
    for d in module.decls do
      unless changed d.name || (new.decls.find? (·.name == d.name)).any (·.exactEq d) do return .error s!"{d.name} differs"
    unless fallbacks.all fun r => changed r.1 || reasons.contains r do return .error "a fallback differs"
    return .ok ((new, reasons, ← emitC env.mainModule), report)
  let result ← tryCatchRuntimeEx act fun e => return .error (← e.toMessageData.toString)
  set state
  match result with
  | .ok (new, report) => return (new, .ok report)
  | .error why => return (old, .error why)

/-! ## The receipt -/

abbrev offFlag := "--no-fresh-results"

abbrev Outcome := Except String Report

/-- The field `fresh_results` of the receipt. -/
def fields : Outcome → List (String × Json)
  | .error why => [("path", "ordinary"), ("reason", why)]
  | .ok r => [("path", if r.replaced.isEmpty then "ordinary" else "helpers"),
      ("replaced", .arr (r.replaced.map fun (f, h) => .mkObj [("decl", f), ("helper", h)])),
      ("kept", .arr (r.kept.map fun (f, why) => .mkObj [("name", f), ("reason", why)]))]

/-- Changes whenever the conditions do. -/
def policyVersion := "1"

/-- The policy digest of the stage-4 receipt. Without a new body the build is that of `--no-fresh-results`, and so is the digest. -/
def policyDigest (policy : String) : Option Outcome → String
  | some (.ok r) => if r.replaced.isEmpty then policy else ArtifactCache.blake3Str s!"{policy}\nfresh_results={policyVersion}"
  | _ => policy

end LeanNative.Driver.FreshResults
