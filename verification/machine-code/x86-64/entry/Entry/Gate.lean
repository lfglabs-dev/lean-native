import Lean
import Entry.Name
import Entry.Term

/-!
# Which functions of a program get an entry

`build-exe` hands over the module of the program as an `.olean` file and the names of functions on `Array UInt32`. A function `f`
is accepted if the kernel accepts a theorem `f = Entry.emit c g`, where `c` is the condition and `g` the body that the search has read off
the definition of `f` (`Term.lean`). Any chain of `filter` and `map` over the whole array has this form. Names are not
looked at. How the proof is found does not matter: the search may fail, but it cannot make the kernel accept anything.

The definitions of the program are read from the file as data and given to the kernel again, on top of the toolchain's modules and
`Entry.Term`. Nothing of the program is run here, and no theorem of the program is believed. The initializers that run are those of the
toolchain's modules that the program imports.
-/

namespace Entry.Gate

open Lean Meta

/-- The function of the program and its proof. -/
structure Accepted where
  plan : Plan
  statement : String
  axioms : List Name

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Adds the definition or theorem `n` of `source` and, before it, those that it uses. The kernel checks each. A name that `start` has
too is refused: it would be read as the other function. -/
def addAgain (source : Name → Option ConstantInfo) (start : Environment) (n : Name) : (depth : Nat := 256) → CoreM Unit
  | 0 => throwError "{n}: too many definitions deep"
  | depth + 1 => do
    let some c := source n | unless (← getEnv).contains n do throwError "{n} is not in the program"
    if start.contains n then throwError "{n} has the name of another function"
    if (← getEnv).contains n then return
    let decl ← match c with
      | .defnInfo d => if d.safety == .safe then pure (Declaration.defnDecl d) else throwError "{n} is unsafe or partial"
      | .thmInfo t => pure (.thmDecl t)
      | _ => throwError "{n} is not a definition"
    for u in c.type.getUsedConstants ++ (c.value? (allowOpaque := true)).elim #[] (·.getUsedConstants) do addAgain source start u depth
    add decl
where add (decl : Declaration) : CoreM Unit := do
  setEnv (← ofExceptKernelException ((← getEnv).addDeclCore (Core.getMaxHeartbeats {}).toUSize defaultMaxRecDepth.toUSize decl none))

/-! ## The search

Each function reads one kind of expression and gives the term with a proof of the relation of `Term.lean`. An expression with an unknown head
is unfolded by one definition and read again. -/

/-- The largest term. A definition that uses its argument twice, again and again, would not end. -/
def largest : Nat := 400

def size {n : Nat} : {k : Kind} → Term n k → Nat
  | _, .x | _, .lit _ | _, .bool _ => 1
  | _, .bin _ a b | _, .cmp _ a b | _, .and a b | _, .or a b => size a + size b + 1
  | _, .ite c a b => size c + size a + size b + 1
  | _, .not a => size a + 1

def quote {n : Nat} : {k : Kind} → Term n k → Expr
  | _, .x => mkApp (mkConst ``Term.x) (mkRawNatLit n)
  | _, .lit v => mkApp2 (mkConst ``Term.lit) (mkRawNatLit n) (mkRawNatLit v)
  | _, .bin op a b => mkApp4 (mkConst ``Term.bin) (mkRawNatLit n) (mkConst (match op with
      | .add => ``Op.add | .sub => ``Op.sub | .mul => ``Op.mul | .div => ``Op.div | .mod => ``Op.mod
      | .and => ``Op.and | .or => ``Op.or | .xor => ``Op.xor | .shl => ``Op.shl | .shr => ``Op.shr)) (quote a) (quote b)
  | _, .ite c a b => mkApp4 (mkConst ``Term.ite) (mkRawNatLit n) (quote c) (quote a) (quote b)
  | _, .bool b => mkApp2 (mkConst ``Term.bool) (mkRawNatLit n) (toExpr b)
  | _, .cmp op a b => mkApp4 (mkConst ``Term.cmp) (mkRawNatLit n)
      (mkConst (match op with | .eq => ``Cmp.eq | .ne => ``Cmp.ne | .lt => ``Cmp.lt | .le => ``Cmp.le)) (quote a) (quote b)
  | _, .and a b => mkApp3 (mkConst ``Term.and) (mkRawNatLit n) (quote a) (quote b)
  | _, .or a b => mkApp3 (mkConst ``Term.or) (mkRawNatLit n) (quote a) (quote b)
  | _, .not a => mkApp2 (mkConst ``Term.not) (mkRawNatLit n) (quote a)

/-- The element: its type `α` of words of `n` bits, and the variable. -/
structure Elem (n : Nat) where
  type : Name
  x : Expr
  own : Name → Bool

/-- A term and the proof that an expression means it. -/
abbrev Read (n : Nat) (k : Kind) := Term n k × Expr

/-- One of the relations of `Term.lean`, for the element. -/
def relation {n : Nat} {k : Kind} (el : Elem n) (r : Name) (e : Expr) (t : Term n k) : MetaM Expr := do
  let v ← mkAppM ``Word.bits #[el.x]
  if r == ``Is then mkAppOptM r #[none, none, none, v, e, quote t] else mkAppM r #[v, e, quote t]

/-- The term `t` for `e`, by a lemma and proofs of its hypotheses. -/
def by_ {n : Nat} {k : Kind} (el : Elem n) (r : Name) (e : Expr) (t : Term n k) (lemma : Name) (hs : Array Expr) : MetaM (Read n k) := do
  if size t > largest then throwError "a term that is too large"
  let goal ← relation el r e t
  let thm ← mkConstWithFreshMVarLevels lemma
  let (xs, bis, type) ← forallMetaTelescope (← inferType thm)
  unless ← withReducibleAndInstances (isDefEq type goal) do throwError "an operation of the program's own"
  let mut rest := hs.toList
  for (x, bi) in xs.zip bis do
    if bi.isExplicit then
      let h :: hs := rest | throwError "{lemma}: a hypothesis is missing"
      unless ← isDefEq x h do throwError "{lemma}: a wrong hypothesis"
      rest := hs
    else if bi.isInstImplicit then unless ← x.mvarId!.isAssigned do x.mvarId!.assign (← synthInstance (← inferType x))
  let proof ← instantiateMVars (mkAppN thm xs)
  if proof.hasExprMVar then throwError "{lemma}: an open hypothesis"
  return (t, ← mkExpectedTypeHint proof goal)

/-- One step towards the head of an expression. -/
def step (e : Expr) : MetaM Expr := do
  if (← isMatcherApp e) then if let some e' ← delta? e then return e'.headBeta
  let e' ← whnfCore e
  if e' != e then return e'
  let some e' ← delta? e | throwError "no definition"
  let e' := e'.headBeta
  whnfCore e'

/-- What a reason calls an expression. -/
def called (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => if n.isInternalDetail then "an expression" else toString n
  | _ => "an expression"

/-- The value of a closed expression of type `Nat`. -/
def number? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  match ← observing? (whnfD e) with
  | some (.lit (.natVal k)) => return some k
  | some (.const ``Nat.zero _) => return some 0
  | _ => return none

/-- Reads `e` by `known`; else unfolds it once and reads again. The reason names what was not known. -/
partial def reading {n : Nat} {k : Kind} (el : Elem n) (r : Name) (known : Expr → MetaM (Option (Read n k))) (e : Expr) : MetaM (Read n k) :=
  withIncRecDepth do
  let e := (← instantiateMVars e).consumeMData.headBeta
  if let some a ← known e then return a
  let env ← getEnv
  -- behind an operation of a class, or a definition of the program, is the operation that matters
  let through ← match e.getAppFn with
    | .const n _ => pure (el.own n || env.isProjectionFn n || (← isInstanceReducible n) || [``bne, ``Ne, ``GT.gt, ``GE.ge].contains n)
    | _ => pure true
  let why := s!"uses {called e}"
  let e' ← try step e catch _ => throwError why
  let (t, p) ← try reading el r known e' catch x => 
    if through && (← x.toMessageData.toString) != "uses an expression" then throw x else throwError why
  return (t, ← mkExpectedTypeHint p (← relation el r e t))

/-- The operations of a type of words. -/
def operations : List (Name × Op × String) := [(``HAdd.hAdd, .add, "is_add"), (``HSub.hSub, .sub, "is_sub"), (``HMul.hMul, .mul, "is_mul"),
  (``HDiv.hDiv, .div, "is_div"), (``HMod.hMod, .mod, "is_mod"), (``HAnd.hAnd, .and, "is_and"), (``HOr.hOr, .or, "is_or"),
  (``HXor.hXor, .xor, "is_xor"), (``HShiftLeft.hShiftLeft, .shl, "is_shl"), (``HShiftRight.hShiftRight, .shr, "is_shr")]

/-- `known` of an operation: nothing if the operation is the program's own, for that is unfolded. -/
def ownOr {α : Type} (a : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  try return some (← a) catch x =>
    if (← x.toMessageData.toString) == "an operation of the program's own" then s.restore; return none
    throw x

/-- Reads a branch of `dite`, a function of the proof of `p`. The term does not depend on it. -/
def branch {n : Nat} {k : Kind} (read : Expr → MetaM (Read n k)) (p a : Expr) : MetaM (Read n k) :=
  withLocalDeclD `h p fun h => do
    let (t, q) ← read (mkApp a h)
    return (t, ← mkLambdaFVars #[h] q)

mutual

partial def word {n : Nat} (el : Elem n) : Expr → MetaM (Read n .word) := reading el ``Is fun e => do
  let lemma (s : String) : Name := `Entry ++ el.type ++ .mkSimple s
  if e == el.x then return ← by_ el ``Is e .x ``is_x #[el.x]
  if let some k ← number? (mkApp (mkConst (el.type ++ `toNat)) e) then
    return ← by_ el ``Is e (.lit k) (lemma "is_lit") #[mkRawNatLit k, ← mkEqRefl (mkApp (mkConst (el.type ++ `toBitVec)) e)]
  match e.getAppFnArgs with
  | (f, #[a]) =>
    if f != el.type ++ `ofNat then return none
    let (a, ha) ← nat el a
    by_ el ``Is e a (lemma "of_nat") #[ha]
  | (``ite, #[_, p, _, a, b]) =>
    let (c, hc) ← prop el p; let (a, ha) ← word el a; let (b, hb) ← word el b
    by_ el ``Is e (.ite c a b) ``is_ite #[hc, ha, hb]
  | (``dite, #[_, p, _, a, b]) =>
    let (c, hc) ← prop el p; let (a, ha) ← branch (word el) p a; let (b, hb) ← branch (word el) (mkNot p) b
    by_ el ``Is e (.ite c a b) ``is_dite #[hc, ha, hb]
  | (``cond, #[_, c, a, b]) =>
    let (c, hc) ← test el c; let (a, ha) ← word el a; let (b, hb) ← word el b
    by_ el ``Is e (.ite c a b) ``is_cond #[hc, ha, hb]
  | (``Eq.ndrec_symm, #[_, _, _, a, _, h]) => let (a, ha) ← word el a; by_ el ``Is e a ``is_symm #[h, ha]
  | (``Bool.rec, #[_, b, a, c]) => return some (← word el (← mkAppM ``cond #[c, a, b]))
  | (``Complement.complement, #[_, _, a]) =>
    let (a, ha) ← word el a
    ownOr (by_ el ``Is e (.bin .xor a (.lit (2 ^ n - 1))) (lemma "is_not") #[ha])
  | (f, #[_, _, _, _, a, b]) =>
    let some (_, op, l) := operations.find? (·.1 == f) | return none
    let (a, ha) ← word el a; let (b, hb) ← word el b
    ownOr (by_ el ``Is e (.bin op a b) (lemma l) #[ha, hb])
  | _ => return none

/-- Natural numbers that are smaller than `2^n` in every step. -/
partial def nat {n : Nat} (el : Elem n) : Expr → MetaM (Read n .word) := reading el ``IsNat fun e => do
  if let some k ← number? e then
    unless k < 2 ^ n do throwError "uses the number {k}"
    let (t, p) ← by_ el ``IsNat (mkRawNatLit k) (.lit k) ``nat_const #[← mkEqRefl (mkRawNatLit k)]
    return (t, ← mkExpectedTypeHint p (← relation el ``IsNat e t))
  match e.getAppFnArgs with
  | (f, #[a]) =>
    if f != el.type ++ `toNat then return none
    let (a, ha) ← word el a
    by_ el ``IsNat e a (`Entry ++ el.type ++ `nat_word) #[ha]
  | (f, #[_, _, _, _, a, b]) =>
    let some (op, l) := [(``HDiv.hDiv, Op.div, ``nat_div), (``HMod.hMod, .mod, ``nat_mod), (``HAnd.hAnd, .and, ``nat_and)].lookup f | return none
    let (a, ha) ← nat el a; let (b, hb) ← nat el b
    ownOr (by_ el ``IsNat e (.bin op a b) l #[ha, hb])
  | _ => return none

partial def test {n : Nat} (el : Elem n) : Expr → MetaM (Read n .cond) := reading el ``Holds fun e => do
  let is (t : Term n .cond) := by_ el ``Holds e t
  match e.getAppFnArgs with
  | (``true, #[]) => is (.bool true) ``holds_bool #[toExpr true]
  | (``false, #[]) => is (.bool false) ``holds_bool #[toExpr false]
  | (``and, #[a, b]) => let (a, ha) ← test el a; let (b, hb) ← test el b; is (.and a b) ``holds_and #[ha, hb]
  | (``or, #[a, b]) => let (a, ha) ← test el a; let (b, hb) ← test el b; is (.or a b) ``holds_or #[ha, hb]
  | (``not, #[a]) => let (a, ha) ← test el a; is (.not a) ``holds_not #[ha]
  | (``decide, #[p, _]) => let (p, hp) ← prop el p; is p ``holds_decide #[hp]
  | (``ite, #[_, p, _, a, b]) =>
    let (c, hc) ← prop el p; let (a, ha) ← test el a; let (b, hb) ← test el b
    is (.or (.and c a) (.and (.not c) b)) ``holds_ite #[hc, ha, hb]
  | (``dite, #[_, p, _, a, b]) =>
    let (c, hc) ← prop el p; let (a, ha) ← branch (test el) p a; let (b, hb) ← branch (test el) (mkNot p) b
    is (.or (.and c a) (.and (.not c) b)) ``holds_dite #[hc, ha, hb]
  | (``Eq.ndrec_symm, #[_, _, _, a, _, h]) => let (a, ha) ← test el a; is a ``holds_symm #[h, ha]
  | (``Bool.rec, #[_, b, a, c]) => return some (← test el (← mkAppM ``cond #[c, a, b]))
  | (``cond, #[_, c, a, b]) =>
    let (c, hc) ← test el c; let (a, ha) ← test el a; let (b, hb) ← test el b
    is (.or (.and c a) (.and (.not c) b)) ``holds_cond #[hc, ha, hb]
  | (``BEq.beq, #[.const ``Bool _, _, a, b]) =>
    let (a, ha) ← test el a; let (b, hb) ← test el b
    ownOr (is (.or (.and a b) (.and (.not a) (.not b))) ``holds_beq #[ha, hb])
  | (``bne, #[.const ``Bool _, _, a, b]) =>
    let (a, ha) ← test el a; let (b, hb) ← test el b
    ownOr (is (.or (.and a (.not b)) (.and (.not a) b)) ``holds_bne #[ha, hb])
  | _ => return none

partial def prop {n : Nat} (el : Elem n) : Expr → MetaM (Read n .cond) := reading el ``Says fun e => do
  let is (t : Term n .cond) := by_ el ``Says e t
  let words (type : Expr) (op : Cmp) (a b : Expr) (l l' : Name) : MetaM (Option (Read n .cond)) := do
    if type.isConstOf el.type then
      let (a, ha) ← word el a; let (b, hb) ← word el b
      ownOr (is (.cmp op a b) l #[ha, hb])
    else if type.isConstOf ``Nat then
      let (a, ha) ← nat el a; let (b, hb) ← nat el b
      ownOr (is (.cmp op a b) l' #[ha, hb])
    else return none
  match e.getAppFnArgs with
  | (``True, #[]) => is (.bool true) ``says_true #[]
  | (``False, #[]) => is (.bool false) ``says_false #[]
  | (``And, #[a, b]) => let (a, ha) ← prop el a; let (b, hb) ← prop el b; is (.and a b) ``says_and #[ha, hb]
  | (``Or, #[a, b]) => let (a, ha) ← prop el a; let (b, hb) ← prop el b; is (.or a b) ``says_or #[ha, hb]
  | (``Not, #[a]) => let (a, ha) ← prop el a; is (.not a) ``says_not #[ha]
  | (``Eq, #[type, a, b]) =>
    let type ← whnfR type
    if type.isConstOf ``Bool then
      let (a, ha) ← test el a
      if b.isConstOf ``true then return ← is a ``says_holds #[ha]
      let (b, hb) ← test el b
      is (.or (.and a b) (.and (.not a) (.not b))) ``says_eq #[ha, hb]
    else words type .eq a b ``says_word_eq ``says_nat_eq
  | (``LT.lt, #[type, _, a, b]) => words (← whnfR type) .lt a b (`Entry ++ el.type ++ `says_lt) ``says_nat_lt
  | (``LE.le, #[type, _, a, b]) => words (← whnfR type) .le a b (`Entry ++ el.type ++ `says_le) ``says_nat_le
  | (``Dvd.dvd, #[.const ``Nat _, _, a, b]) =>
    let (a, ha) ← nat el a; let (b, hb) ← nat el b
    ownOr (is (.cmp .eq (.bin .mod b a) (.lit 0)) ``says_nat_dvd #[ha, hb])
  | _ => return none

end

/-- The condition, the body, and a proof of `e = emit c g xs`. -/
abbrev Chain (n : Nat) := Term n .cond × Term n .word × Expr

/-- Reads a chain of loops over `xs`. -/
partial def chain (n : Nat) (type : Name) (own : Name → Bool) (xs e : Expr) : MetaM (Chain n) := withIncRecDepth do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let goal (c : Term n .cond) (g : Term n .word) : MetaM Expr := do mkEq e (← mkAppM ``emit #[quote c, quote g, xs])
  let finish (c : Term n .cond) (g : Term n .word) (p : Expr) : MetaM (Chain n) := do
    if size c + size g > largest then throwError "a term that is too large"
    return (c, g, ← mkExpectedTypeHint p (← goal c g))
  let elem {α : Type} (read : Elem n → MetaM α) : MetaM α := withLocalDeclD `x (mkConst type) fun x => read { type, x, own }
  let named {α : Type} (what : String) (a : MetaM α) : MetaM α := try a catch x => throwError "{what} that {x.toMessageData}"
  if e == xs then return ← finish (.bool true) .x (← mkAppM ``emit_self #[xs])
  match e.getAppFnArgs with
  | (``Array.filter, #[.const α _, p, ys, start, stop]) =>
    unless α == type do throwError "a filter of other elements"
    unless ← withReducibleAndInstances (isDefEq start (mkNatLit 0) <&&> isDefEq stop (← mkAppM ``Array.size #[ys])) do
      throwError "a filter of a part of the array"
    let (c, g, hy) ← chain n type own xs ys
    let (d, hp) ← named "a filter with a test" <| elem fun el => do
      let (d, h) ← test el (mkApp p el.x)
      return (d, ← mkLambdaFVars #[el.x] (← mkExpectedTypeHint h (← relation el ``Holds (mkApp p el.x) d)))
    finish (.and c (d.after g)) g (← mkAppOptM ``emit_filter #[none, none, none, none, none, p, quote c, quote d, quote g, hy, hp])
  | (``Array.map, #[.const α _, .const β _, f, ys]) =>
    unless α == type && β == type do throwError "a map to other elements"
    let (c, g, hy) ← chain n type own xs ys
    let (h, hf) ← named "a map with a body" <| elem fun el => do
      let (t, h) ← word el (mkApp f el.x)
      return (t, ← mkLambdaFVars #[el.x] (← mkExpectedTypeHint h (← relation el ``Is (mkApp f el.x) t)))
    finish c (h.after g) (← mkAppOptM ``emit_map #[none, none, none, none, none, f, quote c, quote g, quote h, hy, hf])
  | _ =>
    let why := "not a chain of filters and maps of the whole array"
    let mine := match e.getAppFn with
      | .const n _ => own n
      | _ => false
    let e' ← try step e catch _ => throwError why
    let (c, g, p) ← try chain n type own xs e' catch x => if mine || !e.getAppFn.isConst then throw x else throwError why
    finish c g p

/-- A proof of `f = emit c g`, and the plan. -/
def equation (own : Name → Bool) (f : Name) : MetaM (Expr × Expr × String × Plan) :=
  withLocalDeclD `xs (mkApp (mkConst ``Array [0]) (mkConst ``UInt32)) fun xs => do
    let (c, g, p) ← chain 32 ``UInt32 own xs (mkApp (mkConst f) xs)
    let some plan := emitPlan? c g | throwError "no code for sixteen words at a time"
    let some again := planOf? plan.name | throwError "no name for the plan"
    unless again.name == plan.name do throwError "no name for the plan"
    let side ← mkAppOptM ``emit #[mkConst ``UInt32, none, none, quote c, quote g]
    return (← mkEq (mkConst f) side, ← mkFunExt (← mkLambdaFVars #[xs] p), s!"{f} = Entry.emit ({repr c}) ({repr g})", plan)

/-- Decides about one function. An error is the reason for the receipt. -/
def accept (program : NameMap ConstantInfo) (f : Name) : CoreM (Except String Accepted) := do
  let start ← getEnv
  try
    addAgain program.find? start f
    let before ← getEnv
    let (type, proof, statement, plan) ← (equation (fun n => program.contains n && !start.contains n) f).run'
    -- the lemmas that the search has made are checked again too
    let made ← getEnv
    setEnv before
    for u in proof.getUsedConstants do
      addAgain (fun n => if before.contains n then none else made.find? n) before u
    let name := `Entry.Gate.equation
    addAgain.add (.thmDecl { name, levelParams := [], type, value := proof })
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do return .error s!"the proof uses {axioms.toList}"
    return .ok { plan, statement, axioms := axioms.toList }
  catch e => return .error (← e.toMessageData.toString)
  finally setEnv start

/-- Decides about functions of the module in the file `main`. `sysroot` is the toolchain, `terms` the compiled `Entry.Term`. -/
unsafe def acceptAll (sysroot terms main : System.FilePath) (fs : List Name) : IO (List (Except String Accepted)) := do
  searchPathRef.set [sysroot / "lib" / "lean"]
  let (module, _) ← readModuleData main
  let program : NameMap ConstantInfo := module.constants.foldl (fun m c => m.insert c.name c) {}
  let arts : NameMap ImportArtifacts := NameMap.insert {} `Entry.Term (.ofArrays #[#[terms]])
  for i in module.imports do
    unless ← (sysroot / "lib" / "lean" / (System.mkFilePath (i.module.components.map toString))).addExtension "olean" |>.pathExists do
      throw (.userError s!"{i.module} is not a module of the toolchain")
  enableInitializersExecution
  let env ← importModules (arts := arts) (loadExts := true) (module.imports.push { module := `Entry.Term }) {}
  let (answers, _) ← (fs.mapM (accept program)).toIO { fileName := "", fileMap := "".toFileMap, maxHeartbeats := Core.getMaxHeartbeats {} } { env }
  return answers

end Entry.Gate
