import Lean
import Entry.Name
import Entry.Join

/-!
# Which functions of a program get an entry

`build-exe` hands over the module of the program as an `.olean` file and the names of functions on arrays of words. A function `f`
is accepted if the kernel accepts a theorem `f = Entry.emit c g`, where `c` is the condition and `g` the body that the search has read off
the definition of `f` (`Term.lean`), `f = Entry.total g i` (`Total.lean`), `f = Entry.joined op g i` (`Join.lean`), or, where the words are smaller
or of several types, `f xs = Entry.emit c g xs` as numbers for all `xs` (`Entry.Sends`, `Wide.lean`). Any chain of `filter` and `map` over the whole array has the
first or last form, and a `foldl` or a `for` loop after it that only adds has the second, one that
only keeps a minimum, a maximum, or the `xor`, `and` or `or` of words the third. Names are not looked at. How the proof is found does not matter: the search may fail, but it cannot make the kernel accept anything.

The definitions of the program are read from the file as data and given to the kernel again, on top of the toolchain's modules and
`Entry.Join`. Nothing of the program is run here, and no theorem of the program is believed. The initializers that run are those of the
toolchain's modules that the program imports.
-/

namespace Entry.Gate

open Lean Meta

/-- The function of the program and its proof. `word?`: the bits of the result, if that is a word. -/
structure Accepted where
  plan : Plan
  word? : Option Nat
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

def quoteOp (op : Op) : Expr := mkConst (match op with
  | .add => ``Op.add | .sub => ``Op.sub | .mul => ``Op.mul | .div => ``Op.div | .mod => ``Op.mod
  | .and => ``Op.and | .or => ``Op.or | .xor => ``Op.xor | .shl => ``Op.shl | .shr => ``Op.shr)

def quoteJoin (op : Join) : Expr := mkConst (match op with
  | .xor => ``Join.xor | .and => ``Join.and | .or => ``Join.or | .min => ``Join.min | .max => ``Join.max)

def quote {n : Nat} : {k : Kind} → Term n k → Expr
  | _, .x => mkApp (mkConst ``Term.x) (mkRawNatLit n)
  | _, .lit v => mkApp2 (mkConst ``Term.lit) (mkRawNatLit n) (mkRawNatLit v)
  | _, .bin op a b => mkApp4 (mkConst ``Term.bin) (mkRawNatLit n) (quoteOp op) (quote a) (quote b)
  | _, .ite c a b => mkApp4 (mkConst ``Term.ite) (mkRawNatLit n) (quote c) (quote a) (quote b)
  | _, .bool b => mkApp2 (mkConst ``Term.bool) (mkRawNatLit n) (toExpr b)
  | _, .cmp op a b => mkApp4 (mkConst ``Term.cmp) (mkRawNatLit n)
      (mkConst (match op with | .eq => ``Cmp.eq | .ne => ``Cmp.ne | .lt => ``Cmp.lt | .le => ``Cmp.le)) (quote a) (quote b)
  | _, .and a b => mkApp3 (mkConst ``Term.and) (mkRawNatLit n) (quote a) (quote b)
  | _, .or a b => mkApp3 (mkConst ``Term.or) (mkRawNatLit n) (quote a) (quote b)
  | _, .not a => mkApp2 (mkConst ``Term.not) (mkRawNatLit n) (quote a)

def widthOf (type : Name) : Option Nat := [(``UInt8, 8), (``UInt16, 16), (``UInt32, 32), (``UInt64, 64)].lookup type

/-- The element, and the type `type` of the words of `n` bits that are read. In a chain the value is that of the variable `x`; in a sum it
is that of `x : elem` with zeros above, `sum` is the variable of the loop, and there may be words of several sizes. With `wide` there may be
too, and every term has `n` bits, also for a smaller `type`. -/
structure Elem (n : Nat) where
  type : Name
  x : Expr
  own : Name → Bool
  elem : Name := type
  sum : Option Expr := none
  wide : Bool := false
  op : Option Join := none

/-- A term and the proof that an expression means it. -/
abbrev Read (n : Nat) (k : Kind) := Term n k × Expr

/-- One of the relations of `Term.lean`, for the element. -/
def relation {n : Nat} {k : Kind} (el : Elem n) (r : Name) (e : Expr) (t : Term n k) (shape : Expr := quote t) :
    MetaM Expr := do
  let v ← mkAppM ``Word.bits #[el.x]
  let v ← if el.sum.isSome || el.wide then mkAppM ``BitVec.setWidth #[mkRawNatLit n, v] else pure v
  if let (true, some a) := (r == ``Adds || r == ``Yields, el.sum) then mkAppOptM r #[mkConst el.type, none, none, v, e, a, shape] else
  if let (true, some a, some op) := (r == ``Joins || r == ``Goes_on, el.sum, el.op) then
    mkAppOptM r #[mkConst el.type, none, none, quoteJoin op, v, e, a, shape] else
  if r == ``Wide then mkAppOptM r #[mkConst el.type, none, none, none, v, e, shape] else
  if r == ``Is then mkAppOptM r #[mkConst el.type, none, none, v, e, shape] else mkAppM r #[v, e, shape]

/-- `goal` by a lemma and proofs of its hypotheses. -/
def prove (lemma : Name) (goal : Expr) (hs : Array Expr) (exact : Bool := true) : MetaM Expr := do
  let thm ← mkConstWithFreshMVarLevels lemma
  let (xs, bis, type) ← forallMetaTelescope (← inferType thm)
  unless ← (if exact then withReducibleAndInstances else id) (isDefEq type goal) do throwError "an operation of the program's own"
  let mut rest := hs.toList
  for (x, bi) in xs.zip bis do
    if bi.isExplicit then
      let h :: hs := rest | throwError "{lemma}: a hypothesis is missing"
      unless ← isDefEq x h do throwError "{lemma}: a wrong hypothesis"
      rest := hs
    else if bi.isInstImplicit then unless ← x.mvarId!.isAssigned do x.mvarId!.assign (← synthInstance (← inferType x))
  let proof ← instantiateMVars (mkAppN thm xs)
  if proof.hasExprMVar then throwError "{lemma}: an open hypothesis"
  return proof

/-- The term `t` for `e`, by a lemma and proofs of its hypotheses. `shape`: `t` as the lemma has it, if that is a function that gives `t`. -/
def by_ {n : Nat} {k : Kind} (el : Elem n) (r : Name) (e : Expr) (t : Term n k) (lemma : Name) (hs : Array Expr)
    (exact : Bool := true) (shape : Expr := quote t) : MetaM (Read n k) := do
  if size t > largest then throwError "a term that is too large"
  let goal ← relation el r e t shape
  let proof ← prove lemma goal hs exact
  return (t, ← mkExpectedTypeHint (← mkExpectedTypeHint proof goal) (← relation el r e t))

def le (a b : Nat) : MetaM Expr := mkDecideProof (mkNatLE (mkRawNatLit a) (mkRawNatLit b))

/-- With `wide`, the bits of the words of `type` that are read, and that there are at most `n`. -/
def Elem.fits {n : Nat} (el : Elem n) (type : Name := el.type) : MetaM (Nat × Expr) := do
  let some k := widthOf type | throwError "uses {type}"
  unless k ≤ n do throwError "uses {type}"
  return (k, ← le k n)

/-- The element for words of another size. -/
def Elem.at_ {n : Nat} (el : Elem n) (type : Name) (k : Nat) : MetaM (Elem k) := do
  let some low := widthOf el.elem | throwError "uses other elements"
  unless el.sum.isSome && low ≤ k do throwError "uses {type}"
  return { el with type }

/-- What was read as words of `k` bits is widened. -/
def widened {n k : Nat} {j : Kind} (el : Elem n) (r : Name) (lemma : Name) (e : Expr) (a : Read k j) : MetaM (Read n j) := do
  let some low := widthOf el.elem | throwError "uses other elements"
  unless k ≤ n do throwError "uses words of {k} bits"
  let t := a.1.widen n true
  if size t > largest then throwError "a term that is too large"
  let hs := #[← le low k, ← le k n, ← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 0, mkRawNatLit k]), a.2]
  let p ← if r == ``Is then mkAppM lemma #[hs[0]!, a.2] else mkAppM lemma hs
  return (t, ← mkExpectedTypeHint p (← relation el r e t))

/-- Puts the type of words, or of arrays of them, in the place of other names for it. -/
def plainTypes (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let names := e.getUsedConstants.filter fun n => match env.find? n with
    | some (.defnInfo d) => d.levelParams.isEmpty && d.type == .sort 1
    | _ => false
  let mut plain : NameMap Expr := {}
  for n in names do
    let t ← whnfD (mkConst n)
    if (t.constName?.bind widthOf).isSome then plain := plain.insert n t
    else if let (``Array, #[elem]) := t.getAppFnArgs then
      let elem ← whnfD elem
      if (elem.constName?.bind widthOf).isSome then plain := plain.insert n (mkApp t.appFn! elem)
  if plain.isEmpty then return e
  return e.replace fun
    | .const n [] => plain.find? n
    | _ => none

/-- One step towards the head of an expression. -/
def step (e : Expr) : MetaM Expr := do
  if (← isMatcherApp e) then if let some e' ← delta? e then return ← plainTypes e'.headBeta
  let e' ← whnfCore e
  if e' != e then return e'
  let some e' ← delta? e | throwError "no definition"
  let e' := e'.headBeta
  whnfCore (← plainTypes e')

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
def operations : List (Name × Op × String) := [(``HAdd.hAdd, .add, "add"), (``HSub.hSub, .sub, "sub"), (``HMul.hMul, .mul, "mul"),
  (``HDiv.hDiv, .div, "div"), (``HMod.hMod, .mod, "mod"), (``HAnd.hAnd, .and, "and"), (``HOr.hOr, .or, "or"),
  (``HXor.hXor, .xor, "xor"), (``HShiftLeft.hShiftLeft, .shl, "shl"), (``HShiftRight.hShiftRight, .shr, "shr")]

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

partial def word {n : Nat} (el : Elem n) : Expr → MetaM (Read n .word) := reading el (if el.wide then ``Wide else ``Is) fun e => do
  if el.wide then if let some a ← wideWord el e then return a
  let r := if el.wide then ``Wide else ``Is
  let fits ← if el.wide then pure #[(← el.fits).2] else pure #[]
  -- the lemmas of `Term.lean`, or those of `Wide.lean`
  let is (s : String) : Name := .mkSimple ((if el.wide then "wide_" else "is_") ++ s)
  let lemma (s : String) : Name := `Entry ++ el.type ++ is s
  if e == el.x && !el.wide then return ← by_ el ``Is e .x (if el.sum.isSome then ``is_same else ``is_x) #[el.x]
  if let (false, some k) := (el.wide, ← number? (mkApp (mkConst (el.type ++ `toNat)) e)) then
    return ← by_ el ``Is e (.lit k) (lemma "lit") #[mkRawNatLit k, ← mkEqRefl (mkApp (mkConst (el.type ++ `toBitVec)) e)]
  match e.getAppFnArgs with
  | (f, #[a]) =>
    for (type, k) in [(``UInt8, 8), (``UInt16, 16), (``UInt32, 32)] do
      if !el.wide && f == type ++ .mkSimple s!"to{el.type}" && k < n then
        return ← widened el ``Is (`Entry ++ f ++ `is_wide) e (← word (← el.at_ type k) a)
    if el.wide || f != el.type ++ `ofNat then return none
    let (a, ha) ← nat el a
    by_ el ``Is e a (`Entry ++ el.type ++ `of_nat) #[ha]
  | (``ite, #[_, p, _, a, b]) =>
    let (c, hc) ← prop el p; let (a, ha) ← word el a; let (b, hb) ← word el b
    by_ el r e (.ite c a b) (`Entry ++ is "ite") #[hc, ha, hb]
  | (``dite, #[_, p, _, a, b]) =>
    let (c, hc) ← prop el p; let (a, ha) ← branch (word el) p a; let (b, hb) ← branch (word el) (mkNot p) b
    by_ el r e (.ite c a b) (`Entry ++ is "dite") #[hc, ha, hb]
  | (``cond, #[_, c, a, b]) =>
    let (c, hc) ← test el c; let (a, ha) ← word el a; let (b, hb) ← word el b
    by_ el r e (.ite c a b) (`Entry ++ is "cond") #[hc, ha, hb]
  | (``Eq.ndrec_symm, #[_, _, _, a, _, h]) => let (a, ha) ← word el a; by_ el r e a (`Entry ++ is "symm") #[h, ha]
  | (``Bool.rec, #[_, b, a, c]) => return some (← word el (← mkAppM ``cond #[c, a, b]))
  | (``Complement.complement, #[_, _, a]) =>
    let (a, ha) ← word el a
    let k := (widthOf el.type).getD n
    ownOr (by_ el r e (.bin .xor a (.lit (2 ^ k - 1))) (lemma "not") (fits.push ha))
  | (f, #[_, _, _, _, a, b]) =>
    let some (_, op, l) := operations.find? (·.1 == f) | return none
    let (a, ha) ← word el a; let (b, hb) ← word el b
    if !el.wide then return ← ownOr (by_ el r e (.bin op a b) (lemma l) #[ha, hb])
    let (k, _) ← el.fits
    let shape := mkApp5 (mkConst ``Op.wide) (mkRawNatLit n) (mkRawNatLit k) (quoteOp op) (quote a) (quote b)
    ownOr (by_ el r e (op.wide k a b) (lemma l) (fits ++ #[ha, hb]) (shape := shape))
  | _ => return none

/-- What is different in `word` where all terms have `n` bits. -/
partial def wideWord {n : Nat} (el : Elem n) (e : Expr) : MetaM (Option (Read n .word)) := do
  let (k, fits) ← el.fits
  if e == el.x then return ← by_ el ``Wide e .x ``wide_x #[el.x]
  if let some v ← number? (mkApp (mkConst (el.type ++ `toNat)) e) then
    return ← by_ el ``Wide e (.lit v) ``wide_lit #[mkRawNatLit v, fits, ← mkEqRefl (mkRawNatLit v),
      ← mkEqRefl (mkApp (mkConst (el.type ++ `toBitVec)) e)]
  let (f, #[a]) := e.getAppFnArgs | return none
  let cut (a : Term n .word) := mkApp4 (mkConst ``Term.cut) (mkRawNatLit k) (mkRawNatLit n) (toExpr true) (quote a)
  if f == el.type ++ `ofNat then
    let (a, ha) ← nat el a
    return ← by_ el ``Wide e (a.cut k n true) (`Entry ++ el.type ++ `wide_of_nat) #[fits, ha] (shape := cut a)
  let some j := widthOf f.getPrefix | return none
  unless f == f.getPrefix ++ .mkSimple s!"to{el.type}" && j != k do return none
  let (_, low) ← el.fits f.getPrefix
  let (a, ha) ← word { el with type := f.getPrefix } a
  let lemma := `Entry ++ f.getPrefix ++ .mkSimple s!"wide_to{el.type}"
  if k < j then by_ el ``Wide e (a.cut k n true) lemma #[low, ha] (shape := cut a) else by_ el ``Wide e a lemma #[low, ha]

/-- Natural numbers that are smaller than `2^n` in every step. -/
partial def nat {n : Nat} (el : Elem n) : Expr → MetaM (Read n .word) := reading el ``IsNat fun e => do
  if let some k ← number? e then
    unless k < 2 ^ n do throwError "uses the number {k}"
    let (t, p) ← by_ el ``IsNat (mkRawNatLit k) (.lit k) ``nat_const #[← mkEqRefl (mkRawNatLit k)]
    return (t, ← mkExpectedTypeHint p (← relation el ``IsNat e t))
  match e.getAppFnArgs with
  | (f, #[a]) =>
    if let (true, some _) := (el.wide, widthOf f.getPrefix) then
      if f != f.getPrefix ++ `toNat then return none
      let (_, fits) ← el.fits f.getPrefix
      let (a, ha) ← word { el with type := f.getPrefix } a
      return ← by_ el ``IsNat e a (`Entry ++ f.getPrefix ++ `nat_wide) #[fits, ha]
    if let some k := widthOf f.getPrefix then
      if f == f.getPrefix ++ `toNat && f.getPrefix != el.type then
        let el' ← el.at_ f.getPrefix k
        let (t, h) ← word el' a
        return ← widened el ``IsNat ``nat_widen e (← by_ el' ``IsNat e t (`Entry ++ f.getPrefix ++ `nat_word) #[h])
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
    if let (true, some t) := (el.wide && !type.isConstOf ``Nat, type.constName?) then
      if (widthOf t).isNone then return none
      let el := { el with type := t }
      let (a, ha) ← word el a; let (b, hb) ← word el b
      return ← ownOr (is (.cmp op a b) (`Entry ++ t ++ match op with | .eq => `wide_eq | .lt => `wide_lt | _ => `wide_le) #[(← el.fits).2, ha, hb])
    if type.isConstOf el.type then
      let (a, ha) ← word el a; let (b, hb) ← word el b
      ownOr (is (.cmp op a b) l #[ha, hb])
    else if type.isConstOf ``Nat then
      let (a, ha) ← nat el a; let (b, hb) ← nat el b
      ownOr (is (.cmp op a b) l' #[ha, hb])
    else match type.constName?.bind fun t => (widthOf t).map (t, ·) with
      | some (t, k) => widened el ``Says ``says_widen e (← prop (← el.at_ t k) e)
      | none => return none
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

/-- One step of a `do` block without effects. -/
def inId? (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``Pure.pure, #[m, _, _, a]) => if m.isConstOf ``Id then some a else none
  | (``Bind.bind, #[m, _, _, _, a, f]) => if m.isConstOf ``Id then some (mkApp f a).headBeta else none
  | (``Id.run, #[_, a]) => some a
  | _ => none

mutual

/-- Reads what a round of a `foldl` gives: the sum and something. -/
partial def adds {n : Nat} (el : Elem n) (a : Expr) : Expr → MetaM (Read n .word) := reading el ``Adds fun e => do
  let lemma (s : String) : Name := `Entry ++ el.type ++ .mkSimple s
  let none := fun (e : Expr) => !e.containsFVar a.fvarId!
  if e == a then return ← by_ el ``Adds e (.lit 0) ``adds_same #[]
  if none e then throwError "does not add to its variable"
  match e.getAppFnArgs with
  | (``ite, #[_, p, _, s, t]) =>
    let (c, hc) ← prop el p; let (s, hs) ← adds el a s; let (t, ht) ← adds el a t
    by_ el ``Adds e (.ite c s t) ``adds_ite #[hc, hs, ht]
  | (``dite, #[_, p, _, s, t]) =>
    let (c, hc) ← prop el p; let (s, hs) ← branch (adds el a) p s; let (t, ht) ← branch (adds el a) (mkNot p) t
    by_ el ``Adds e (.ite c s t) ``adds_dite #[hc, hs, ht]
  | (``cond, #[_, c, s, t]) =>
    let (c, hc) ← test el c; let (s, hs) ← adds el a s; let (t, ht) ← adds el a t
    by_ el ``Adds e (.ite c s t) ``adds_cond #[hc, hs, ht]
  | (``Eq.ndrec_symm, #[_, _, _, s, _, h]) => let (s, hs) ← adds el a s; by_ el ``Adds e s ``adds_symm #[h, hs]
  | (``Bool.rec, #[_, t, s, c]) => return some (← adds el a (← mkAppM ``cond #[c, s, t]))
  | (``HAdd.hAdd, #[_, _, _, _, s, t]) =>
    if none t then
      let (s, hs) ← adds el a s; let (t, ht) ← word el t
      ownOr (by_ el ``Adds e (.bin .add s t) (lemma "adds_right") #[hs, ht])
    else if none s then
      let (s, hs) ← word el s; let (t, ht) ← adds el a t
      ownOr (by_ el ``Adds e (.bin .add t s) (lemma "adds_left") #[hs, ht])
    else throwError "uses its variable twice"
  | (``HSub.hSub, #[_, _, _, _, s, t]) =>
    unless none t do throwError "subtracts its variable"
    let (s, hs) ← adds el a s; let (t, ht) ← word el t
    ownOr (by_ el ``Adds e (.bin .sub s t) (lemma "adds_sub") #[hs, ht])
  | _ => return Option.none

/-- Reads what a round of a `for` loop gives. -/
partial def yields {n : Nat} (el : Elem n) (a : Expr) : Expr → MetaM (Read n .word) := reading el ``Yields fun e => do
  match e.getAppFnArgs with
  | (``ForInStep.yield, #[_, s]) => let (s, hs) ← adds el a s; by_ el ``Yields e s ``yields_yield #[hs] false
  | (``ForInStep.done, _) => throwError "may end early"
  | (``ite, #[_, p, _, s, t]) =>
    let (c, hc) ← prop el p; let (s, hs) ← yields el a s; let (t, ht) ← yields el a t
    by_ el ``Yields e (.ite c s t) ``yields_ite #[hc, hs, ht] false
  | (``dite, #[_, p, _, s, t]) =>
    let (c, hc) ← prop el p; let (s, hs) ← branch (yields el a) p s; let (t, ht) ← branch (yields el a) (mkNot p) t
    by_ el ``Yields e (.ite c s t) ``yields_dite #[hc, hs, ht] false
  | (``cond, #[_, c, s, t]) =>
    let (c, hc) ← test el c; let (s, hs) ← yields el a s; let (t, ht) ← yields el a t
    by_ el ``Yields e (.ite c s t) ``yields_cond #[hc, hs, ht] false
  | (``Eq.ndrec_symm, #[_, _, _, s, _, h]) => let (s, hs) ← yields el a s; by_ el ``Yields e s ``yields_symm #[h, hs] false
  | (``Bool.rec, #[_, t, s, c]) => return some (← yields el a (← mkAppM ``cond #[c, s, t]))
  | _ => match inId? e with
    | some e' => return some (← yields el a e')
    | none => return none

end

/-! ### Loops with another operation than `+` -/

/-- The value that a round of a `for` loop goes on with, and a proof of that. -/
partial def value (state : Expr) (e : Expr) : MetaM (Expr × Expr) := withIncRecDepth do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let step_ := mkApp (mkConst ``ForInStep [0]) state
  let goal (e s : Expr) := mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``Id [0]) step_) e (mkApp2 (mkConst ``ForInStep.yield [0]) state s)
  let by_ (s : Expr) (lemma : Name) (hs : Array Expr) : MetaM (Expr × Expr) :=
    return (s, ← mkExpectedTypeHint (← prove lemma (goal e s) hs false) (goal e s))
  let branch (p s : Expr) : MetaM (Expr × Expr) := withLocalDeclD `h p fun h => do
    let (s, hs) ← value state (mkApp s h)
    return (← mkLambdaFVars #[h] s, ← mkLambdaFVars #[h] hs)
  match e.getAppFnArgs with
  | (``ForInStep.yield, #[_, s]) => return (s, ← mkExpectedTypeHint (← mkEqRefl e) (goal e s))
  | (``ForInStep.done, _) => throwError "may end early"
  | (``ite, #[_, p, i, s, t]) =>
    let (s, hs) ← value state s; let (t, ht) ← value state t
    by_ (mkApp5 (mkConst ``ite [1]) state p i s t) ``value_ite #[hs, ht]
  | (``dite, #[_, p, i, s, t]) =>
    let (s, hs) ← branch p s; let (t, ht) ← branch (mkNot p) t
    by_ (mkApp5 (mkConst ``dite [1]) state p i s t) ``value_dite #[hs, ht]
  | (``cond, #[_, c, s, t]) =>
    let (s, hs) ← value state s; let (t, ht) ← value state t
    by_ (mkApp4 (mkConst ``cond [1]) state c s t) ``value_cond #[hs, ht]
  | (``Eq.ndrec_symm, #[_, _, _, s, _, h]) => let (s, hs) ← value state s; by_ s ``value_symm #[h, hs]
  | (``Bool.rec, #[_, t, s, c]) => value state (← mkAppM ``cond #[c, s, t])
  | _ =>
    let e' ← match inId? e with
      | some e' => pure e'
      | none => try step e catch _ => throwError "uses {called e}"
    let (s, p) ← value state e'
    return (s, ← mkExpectedTypeHint p (goal e s))

/-- Why `if s < 9 && p x then 9 else s` is refused. It has a proof, and an entry where `s` stays below 9 is faster than LLVM's code. But where `s`
is soon 9, LLVM's code needs five instructions for an element: less than an entry without AVX-512, and with it for few elements. -/
def settles : String := "compares its variable with a constant: LLVM's code may skip the elements after that"

/-- Reads what a round gives, for the operation `op`: the variable and something. -/
partial def joins {n : Nat} (op : Join) (el : Elem n) (a : Expr) : Expr → MetaM (Read n .word) := reading el ``Joins fun e => do
  let lemma (s : String) : Name := `Entry ++ el.type ++ .mkSimple s!"{op.text}_{s}"
  let none := fun (e : Expr) => !e.containsFVar a.fvarId!
  let unit := mkApp2 (mkConst ``Term.lit) (mkRawNatLit n) (mkApp2 (mkConst ``Join.unit) (mkRawNatLit n) (quoteJoin op))
  let same : Term n .word := .lit (op.unit n)
  if e == a then return ← by_ el ``Joins e same ``joins_same #[] (shape := unit)
  if none e then throwError "does not keep its variable"
  -- the same value with a simpler test, by a lemma from there to here
  let through (l : Name) (e' : Expr) : MetaM (Option (Read n .word)) := do
    let (t, h) ← joins op el a e'
    by_ el ``Joins e t l #[h] false
  let chosen (type p s t : Expr) (i : Option Expr := Option.none) : MetaM Expr := mkAppOptM ``ite #[type, p, i, s, t]
  match e.getAppFnArgs with
  | (``ite, #[type, p, i, s, t]) =>
    if none p then
      let (c, hc) ← prop el p; let (s, hs) ← joins op el a s; let (t, ht) ← joins op el a t
      return ← by_ el ``Joins e (.ite c s t) ``joins_ite #[hc, hs, ht]
    let twice {α : Type} : MetaM α := throwError "asks for its variable"
    match p.getAppFnArgs with
    | (``GT.gt, #[β, l, x, y]) => through ``joins_gt (← chosen type (← mkAppOptM ``LT.lt #[β, l, y, x]) s t i)
    | (``GE.ge, #[β, l, x, y]) => through ``joins_ge (← chosen type (← mkAppOptM ``LE.le #[β, l, y, x]) s t i)
    | (f, #[_, _, x, y]) =>
      let some r := [(``LT.lt, "lt"), (``LE.le, "le")].lookup f | twice
      unless op == .min || op == .max do twice
      let (first, other) ← if x == a && none y then pure (true, y) else if y == a && none x then pure (false, x) else twice
      -- once the variable has passed the number, LLVM's code goes over the other elements without a look at them
      unless other.containsFVar el.x.fvarId! do throwError settles
      let (t, h) ← word el other
      try by_ el ``Joins e t (lemma s!"{r}_{if first then "right" else "left"}") #[h] catch _ => twice
    | (``Not, #[q]) => through ``joins_not (← chosen type q t s)
    | (``And, #[q, q']) =>
      unless t == a do twice
      if none q then
        let (c, hc) ← prop el q; let (g, hg) ← joins op el a (← chosen type q' s t)
        by_ el ``Joins e (.ite c g same) ``joins_and #[hc, hg] false (shape := mkApp4 (mkConst ``Term.ite) (mkRawNatLit n) (quote c) (quote g) unit)
      else
        unless none q' do twice
        let (c, hc) ← prop el q'; let (g, hg) ← joins op el a (← chosen type q s t)
        by_ el ``Joins e (.ite c g same) ``joins_and' #[hc, hg] false (shape := mkApp4 (mkConst ``Term.ite) (mkRawNatLit n) (quote c) (quote g) unit)
    | (``Eq, #[_, c, .const ``true _]) =>
      match c.getAppFnArgs with
      | (``decide, #[q, j]) => through ``joins_decide (← chosen type q s t j)
      | (``not, #[b]) => through ``joins_bnot (← chosen type (← mkEq b (mkConst ``true)) t s)
      | (``and, #[b, d]) => through ``joins_band (← chosen type (mkAnd (← mkEq b (mkConst ``true)) (← mkEq d (mkConst ``true))) s t)
      | _ => twice
    | _ => twice
  | (``dite, #[type, p, i, s, t]) =>
    if none p then
      let (c, hc) ← prop el p; let (s, hs) ← branch (joins op el a) p s; let (t, ht) ← branch (joins op el a) (mkNot p) t
      return ← by_ el ``Joins e (.ite c s t) ``joins_dite #[hc, hs, ht]
    let (.lam _ _ s _, .lam _ _ t _) := (s, t) | throwError "asks for its variable"
    if s.hasLooseBVars || t.hasLooseBVars then throwError "asks for its variable"
    through ``joins_plain (← chosen type p s t i)
  | (``cond, #[type, c, s, t]) => through ``joins_cond (← chosen type (← mkEq c (mkConst ``true)) s t)
  | (``Eq.ndrec_symm, #[_, _, _, s, _, h]) => let (s, hs) ← joins op el a s; by_ el ``Joins e s ``joins_symm #[h, hs]
  | (``Bool.rec, #[_, t, s, c]) => return some (← joins op el a (← mkAppM ``cond #[c, s, t]))
  | (f, args) =>
    let some (s, t) := (match op, f, args with
      | .xor, ``HXor.hXor, #[_, _, _, _, s, t] | .and, ``HAnd.hAnd, #[_, _, _, _, s, t] | .or, ``HOr.hOr, #[_, _, _, _, s, t]
      | .min, ``Min.min, #[_, _, s, t] | .max, ``Max.max, #[_, _, s, t] => some (s, t)
      | _, _, _ => Option.none) | return Option.none
    let (side, s, t) ← if none t then pure ("right", s, t) else if none s then pure ("left", t, s) else throwError "uses its variable twice"
    let (t, ht) ← word el t
    if s == a then return ← ownOr (by_ el ``Joins e t (lemma s!"alone_{side}") #[ht])
    let (s, hs) ← joins op el a s
    ownOr (by_ el ``Joins e (op.term s t) (lemma side) (if side == "right" then #[hs, ht] else #[ht, hs])
      (shape := mkApp4 (mkConst ``Join.term) (mkRawNatLit n) (quoteJoin op) (quote s) (quote t)))

/-- Whether `e` is this type of words, also under another name. -/
def isType (e : Expr) (type : Name) : MetaM Bool := return (← whnfD e).isConstOf type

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
  | (``Array.filter, #[α, p, ys, start, stop]) =>
    unless ← isType α type do throwError "a filter of other elements"
    unless ← withReducibleAndInstances (isDefEq start (mkNatLit 0) <&&> isDefEq stop (← mkAppM ``Array.size #[ys])) do
      throwError "a filter of a part of the array"
    let (c, g, hy) ← chain n type own xs ys
    let (d, hp) ← named "a filter with a test" <| elem fun el => do
      let (d, h) ← test el (mkApp p el.x)
      return (d, ← mkLambdaFVars #[el.x] (← mkExpectedTypeHint h (← relation el ``Holds (mkApp p el.x) d)))
    finish (.and c (d.after g)) g (← mkAppOptM ``emit_filter #[none, none, none, none, none, p, quote c, quote d, quote g, hy, hp])
  | (``Array.map, #[α, β, f, ys]) =>
    unless ← isType α type <&&> isType β type do throwError "a map to other elements"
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

/-- Reads a chain of loops over `xs`, with words of several types: the condition, the body, and a proof of `Sends xs e c g`. -/
partial def sending (own : Name → Bool) (xs e : Expr) : MetaM (Chain 32) := withIncRecDepth do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let finish (c : Term 32 .cond) (g : Term 32 .word) (p : Expr) : MetaM (Chain 32) := do
    if size c + size g > largest then throwError "a term that is too large"
    return (c, g, ← mkExpectedTypeHint p (← mkAppM ``Sends #[xs, e, quote c, quote g]))
  let words (α : Expr) (what : String) : MetaM Name := do
    let .const t _ ← whnfD α | throwError what
    unless (widthOf t).any (· ≤ 32) do throwError what
    return t
  let elem {k : Kind} (type to : Name) (what : String) (read : Elem 32 → MetaM (Read 32 k × Expr)) : MetaM (Read 32 k) :=
    withLocalDeclD `x (mkConst type) fun x => do
      let ((t, h), goal) ← try read { type := to, x, own, elem := type, wide := true } catch x => throwError "{what} that {x.toMessageData}"
      return (t, ← mkLambdaFVars #[x] (← mkExpectedTypeHint h goal))
  if e == xs then return ← finish (.bool true) .x (← mkAppM ``sends_self #[xs])
  match e.getAppFnArgs with
  | (``Array.filter, #[α, p, ys, start, stop]) =>
    let type ← words α "a filter of other elements"
    unless ← withReducibleAndInstances (isDefEq start (mkNatLit 0) <&&> isDefEq stop (← mkAppM ``Array.size #[ys])) do
      throwError "a filter of a part of the array"
    let (c, g, hy) ← sending own xs ys
    let (d, hp) ← elem type type "a filter with a test" fun el => do
      let (d, h) ← test el (mkApp p el.x)
      return ((d, h), ← relation el ``Holds (mkApp p el.x) d)
    finish (.and c (d.after g)) g (← mkAppM ``sends_filter #[hy, hp])
  | (``Array.map, #[α, β, f, ys]) =>
    let type ← words α "a map of other elements"
    let to ← words β "a map to other elements"
    let (c, g, hy) ← sending own xs ys
    let (h, hf) ← elem type to "a map with a body" fun el => do
      let (t, h) ← word el (mkApp f el.x)
      return ((t, h), ← relation el ``Wide (mkApp f el.x) t)
    finish c (h.after g) (← mkAppM ``sends_map #[hy, hf])
  | _ =>
    let why := "not a chain of filters and maps of the whole array"
    let mine := match e.getAppFn with
      | .const n _ => own n
      | _ => false
    let e' ← try step e catch _ => throwError why
    let (c, g, p) ← try sending own xs e' catch x => if mine || !e.getAppFn.isConst then throw x else throwError why
    finish c g p

/-- Reads a loop that adds, over a chain over `xs`: the body, the number at the start, and a proof of `e = total g i xs`; with `op`, a loop
that does only `op`, and a proof of `e = joined op g i xs`. `type` is the type of
the elements, of `n` bits, and `sum` that of the result, of `m` bits. The elements of the chain may have another type. -/
partial def summing (n m : Nat) (type sum : Name) (own : Name → Bool) (op : Option Join) (xs e : Expr) : MetaM (Term m .word × Nat × Expr) := withIncRecDepth do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let goal (e ys : Expr) (g : Term m .word) (i : Nat) : MetaM Expr := do
    return mkApp3 (mkConst ``Eq [1]) (mkConst sum) e (← match op with
      | none => mkAppOptM ``total #[none, mkConst sum, none, none, none, none, quote g, mkRawNatLit i, ys]
      | some op => mkAppOptM ``joined #[none, mkConst sum, none, none, none, none, quoteJoin op, quote g, mkRawNatLit i, ys])
  let or_ (sum other : Name) : Name := if op.isNone then sum else other
  -- the loop over `ys`, and then the chain before it
  let after (ys : Expr) (g : Term m .word) (i : Nat) (p : Expr) : MetaM (Term m .word × Nat × Expr) := do
    let p ← mkExpectedTypeHint p (← goal e ys g i)
    if ys == xs then return (g, i, p)
    let done {k : Nat} (c : Term k .cond) (h : Term k .word) (lemma : Name) (hs : Array Expr) : MetaM (Term m .word × Nat × Expr) := do
      let t : Term m .word := .ite (c.widen m true) (g.after (h.widen m true)) (.lit (op.elim 0 (·.unit m)))
      if size t > largest then throwError "a term that is too large"
      return (t, i, ← mkExpectedTypeHint (← mkAppM lemma (hs.push p)) (← goal e xs t i))
    let same : MetaM (Term m .word × Nat × Expr) := do
      let (c, h, hy) ← chain n type own xs ys
      done c h (or_ ``total_emit ``joined_emit) #[← le n m, ← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 0, mkRawNatLit n]), hy]
    unless 32 ≤ m do return ← same
    try same catch _ =>
      let (``Array, #[elem]) := (← whnfD (← inferType ys)).getAppFnArgs | throwError "a loop over something else than the array"
      let some k := (← whnfD elem).constName?.bind widthOf | throwError "a loop over other elements"
      let (c, h, hy) ← sending own xs ys
      done c h (or_ ``total_sends ``joined_sends) #[← le n 32, ← le k 32, ← le 32 m, hy]
  let start (i : Expr) : MetaM (Nat × Expr) := do
    let some k ← number? (mkApp (mkConst (sum ++ `toNat)) i) | throwError "a loop whose first value is not a constant"
    let v ← mkAppOptM ``Word.bits #[mkConst sum, none, none, i]
    return (k, ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq v (← mkAppM ``BitVec.ofNat #[mkRawNatLit m, mkRawNatLit k])))
  let words (α : Expr) : MetaM Name := do
    let .const t _ ← whnfD α | throwError "a loop over other elements"
    let some k := widthOf t | throwError "a loop over other elements"
    unless k ≤ m && k ≤ 32 do throwError "a loop over other elements"
    return t
  let round (type : Name) (once : Bool) (f : Expr) (sumFirst : Bool) : MetaM (Term m .word × Expr) :=
    withLocalDeclD `a (mkConst sum) fun a => withLocalDeclD `x (mkConst type) fun x => do
      let el : Elem m := { type := sum, x, own, elem := type, sum := some a, op }
      let vs := if sumFirst then #[a, x] else #[x, a]
      let e := mkAppN f vs
      let r := if once then or_ ``Adds ``Joins else or_ ``Yields ``Goes_on
      let read : MetaM (Read m .word) := match op, once with
        | none, true => adds el a e
        | none, false => yields el a e
        | some op, true => joins op el a e
        | some op, false => do
          let (s, hs) ← value (mkConst sum) e
          let (g, h) ← joins op el a s
          by_ el r e g ``goes_on #[hs, h] false
      let (g, h) ← try read catch x => throwError "a loop that {x.toMessageData}"
      return (g, ← mkLambdaFVars vs (← mkExpectedTypeHint h (← relation el r e g)))
  let whole (ys start stop : Expr) : MetaM Unit := do
    unless ← withReducibleAndInstances (isDefEq start (mkNatLit 0) <&&> isDefEq stop (← mkAppM ``Array.size #[ys])) do
      throwError "a loop over a part of the array"
  let finished (l l' : Name) (type : Name) (hs : Array Expr) : MetaM Expr :=
    let types := #[some (mkConst type), some (mkConst sum), none, none, none, none]
    mkAppOptM (or_ l l') ((op.elim types fun op => types.push (quoteJoin op)) ++ hs.map some)
  -- the number of elements that a chain leaves
  let count (k : Expr) : MetaM (Term m .word × Nat × Expr) := do
    let mut k := k.consumeMData.headBeta
    for _ in List.range 64 do
      unless [``Array.size, ``Array.countP].contains k.getAppFn.constName do k ← try step k catch _ => throwError "not a loop over the whole array"
    let bits (e : Expr) (ys : Expr) : MetaM Expr := do
      let v ← mkAppOptM ``Word.bits #[mkConst sum, none, none, e]
      mkExpectedTypeHint (← mkEqRefl v) (← mkEq v (← mkAppM ``BitVec.ofNat #[mkRawNatLit m, ys]))
    let (ys, p) ← match k.getAppFnArgs with
      | (``Array.size, #[_, ys]) => pure (ys, ← mkAppM ``size_total #[← bits e k])
      | (``Array.countP, #[_, p, ys]) =>
        pure (← mkAppOptM ``Array.filter #[none, p, ys, mkNatLit 0, ← mkAppM ``Array.size #[ys]], ← mkAppM ``count_total #[← bits e k])
      | _ => throwError "not a loop over the whole array"
    let (g, i, p) ← after ys (.lit 1) 0 p
    if g.simp == .lit 1 then throwError "a number of elements that is known"
    return (g, i, p)
  if let (none, true, #[k]) := (op, [sum ++ `ofNat, `Nat ++ .mkSimple s!"to{sum}"].contains e.getAppFn.constName, e.getAppArgs) then
    return ← count k
  match e.getAppFnArgs with
  | (``Array.foldl, #[α, β, f, i, ys, from_, to]) =>
    let type ← words α
    unless ← isType β sum do throwError "a loop over other elements"
    whole ys from_ to
    let (k, hi) ← start i
    let (g, hf) ← round type true f true
    after ys g k (← finished ``total_foldl ``joined_foldl type #[f, quote g, ys, i, mkRawNatLit k, hi, hf])
  | (``ForIn.forIn, #[.const ``Id _, ρ, α, _, β, ys, i, f]) =>
    let type ← words α
    unless ← isDefEq ρ (mkApp (mkConst ``Array [0]) (mkConst type)) do throwError "a loop over something else than the array"
    unless ← isType β sum do throwError "a loop with more than one variable"
    let (k, hi) ← start i
    let (g, hf) ← round type false f false
    after ys g k (← finished ``total_forIn ``joined_forIn type #[f, quote g, ys, i, mkRawNatLit k, hi, hf])
  | (``Array.sum, #[α, _, _, ys]) =>
    if op.isSome then throwError "a sum"
    unless ← isType α sum do throwError "a sum of other elements"
    after ys .x 0 (← mkAppOptM (`Entry ++ sum ++ `total_sum) #[ys])
  | _ =>
    if let some e' := inId? e then
      let (g, i, p) ← summing n m type sum own op xs e'
      return (g, i, ← mkExpectedTypeHint p (← goal e xs g i))
    let why := "not a loop over the whole array that adds"
    let mine := match e.getAppFn with
      | .const n _ => own n
      | _ => false
    let e' ← try step e catch _ => throwError why
    let (g, i, p) ← try summing n m type sum own op xs e' catch x => if mine || !e.getAppFn.isConst then throw x else throwError why
    return (g, i, ← mkExpectedTypeHint p (← goal e xs g i))

/-- Whether `g` seems to have the same value for all elements of `n` bits. LLVM's code is then without a loop, and an entry has one. This only chooses
what is refused: with too few samples a good entry is lost, and nothing else. -/
def constant {m : Nat} (n : Nat) (g : Term m .word) : Bool :=
  let near := ((List.range (n + 1)).map (2 ^ ·) ++ g.lits).flatMap fun v => [v - 1, v, v + 1]
  let far := (List.range 300).map (· * 2654435761 % 4294967311)
  match (near ++ far).map fun v => g.den (.ofNat m (v % 2 ^ n)) with
  | [] => true
  | v :: vs => vs.all (· == v)

/-- The plan that the search of `Name.lean` finds, if its name gives it back. -/
def searched (find : Unit → Option Plan) : Except String Plan := do
  let some plan := find () | throw "no code for several words at a time"
  let some again := planOf? plan.name | throw "no name for the plan"
  unless again.name == plan.name do throw "no name for the plan"
  return plan

/-- A proof of `f = emit c g` or `f = total g i`, and the plan. `search`: only a test takes another, because the interpreter is slow at the search. -/
def equation (own : Name → Bool) (f : Name) (search : (Unit → Option Plan) → Except String Plan := searched) : MetaM (Expr × Expr × Accepted) := do
  -- the environment does not know which of the program's names are abbreviations
  let .forallE _ array result _ ← whnfD (← inferType (mkConst f)) | throwError "not a function"
  let (``Array, #[elem]) := (← whnfD array).getAppFnArgs | throwError "not a function on an array of words"
  let .const type _ ← whnfD elem | throwError "not a function on an array of words"
  let some n := widthOf type | throwError "not a function on an array of words"
  let result ← whnfD result
  unless n ≤ 32 do throwError "elements that are not in the array itself"
  withLocalDeclD `xs (mkApp (mkConst ``Array [0]) (mkConst type)) fun xs => do
    let fxs := mkApp (mkConst f) xs
    let named (type p : Expr) (text : String) (word? : Option Nat) (find : Unit → Option Plan) : MetaM (Expr × Expr × Accepted) := do
      let plan ← match search find with
        | .ok plan => pure plan
        | .error x => throwError x
      return (type, p, { plan, word?, statement := text, axioms := [] })
    let equal (side p : Expr) := return (← mkEq (mkConst f) side, ← mkFunExt (← mkLambdaFVars #[xs] p))
    if let .const sum _ := result then
      let some m := widthOf sum | throwError "no sum of words"
      unless n ≤ m do throwError "a sum with fewer bits than the elements"
      -- a loop is read as a sum first; the reason why it is not one is kept
      let (op, g, i, p) ← try pure (none, ← summing n m type sum own none xs fxs) catch x =>
        let mut why := x
        let mut read := none
        for op in [Join.xor, .and, .or, .min, .max] do
          if read.isNone then
            try read := some (some op, ← summing n m type sum own (some op) xs fxs)
            catch y => if (← y.toMessageData.toString) == "a loop that " ++ settles then why := y
        let some a := read | throw why
        pure a
      if constant n g then throwError "a loop whose body does not depend on the element"
      if let some op := op then
        let (type, p) ← equal (← mkAppOptM ``joined #[mkConst type, mkConst sum, none, none, none, none, quoteJoin op, quote g, mkRawNatLit i]) p
        return ← named type p s!"{f} = Entry.joined {repr op} ({repr g}) {i}" m fun _ => joinPlan? n op g i
      let (type, p) ← equal (← mkAppOptM ``total #[mkConst type, mkConst sum, none, none, none, none, quote g, mkRawNatLit i]) p
      return ← named type p s!"{f} = Entry.total ({repr g}) {i}" m fun _ => foldPlan? n g i
    let (``Array, #[to]) := result.getAppFnArgs | throwError "no words and no word"
    let same ← isType to type
    -- the entry for the same numbers as `UInt32` (`sends_correct`)
    let numbers (c : Term 32 .cond) (g : Term 32 .word) (p : Expr) : MetaM (Expr × Expr × Accepted) := do
      if c.simp == .bool false then throwError "a filter that keeps nothing"
      named (← mkForallFVars #[xs] (← mkAppM ``Sends #[xs, fxs, quote c, quote g])) (← mkLambdaFVars #[xs] p)
        s!"∀ xs, Entry.Sends xs ({f} xs) ({repr c}) ({repr g})" none fun _ => emitPlan? c g
    if h : n = 32 then
      if same then
        let read ← try Except.ok <$> chain n type own xs fxs catch x => pure (.error x)
        match read with
        | .ok (c, g, p) =>
          if c.simp == .bool false then throwError "a filter that keeps nothing"
          let (type, p) ← equal (← mkAppOptM ``emit #[mkConst type, none, none, quote c, quote g]) p
          return ← named type p s!"{f} = Entry.emit ({repr c}) ({repr g})" none fun _ => emitPlan? (h ▸ c) (h ▸ g)
        | .error x =>
          let (c, g, p) ← try sending own xs fxs catch _ => throw x
          return ← numbers c g p
    let (c, g, p) ← sending own xs fxs
    numbers c g p

/-- Decides about one function. An error is the reason for the receipt. -/
def accept (program : NameMap ConstantInfo) (f : Name) : CoreM (Except String Accepted) := do
  let start ← getEnv
  try
    addAgain program.find? start f
    let before ← getEnv
    let (type, proof, a) ← (equation (fun n => program.contains n && !start.contains n) f).run'
    -- the lemmas that the search has made are checked again too
    let made ← getEnv
    setEnv before
    for u in proof.getUsedConstants do
      addAgain (fun n => if before.contains n then none else made.find? n) before u
    let name := `Entry.Gate.equation
    addAgain.add (.thmDecl { name, levelParams := [], type, value := proof })
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do return .error s!"the proof uses {axioms.toList}"
    return .ok { a with axioms := axioms.toList }
  catch e => return .error (← e.toMessageData.toString)
  finally setEnv start

/-- Decides about functions of the module in the file `main`. `sysroot` is the toolchain, `terms` the folder with
the compiled `Entry.Term`, `Entry.Total`, `Entry.Wide` and `Entry.Join`. -/
unsafe def acceptAll (sysroot terms main : System.FilePath) (fs : List Name) : IO (List (Except String Accepted)) := do
  searchPathRef.set [sysroot / "lib" / "lean"]
  let (module, _) ← readModuleData main
  let program : NameMap ConstantInfo := module.constants.foldl (fun m c => m.insert c.name c) {}
  let arts : NameMap ImportArtifacts := [`Term, `Total, `Wide, `Join].foldl (init := {}) fun m n =>
    m.insert (`Entry ++ n) (.ofArrays #[#[(terms / n.toString).addExtension "olean"]])
  for i in module.imports do
    unless ← (sysroot / "lib" / "lean" / (System.mkFilePath (i.module.components.map toString))).addExtension "olean" |>.pathExists do
      throw (.userError s!"{i.module} is not a module of the toolchain")
  enableInitializersExecution
  let env ← importModules (arts := arts) (loadExts := true) (module.imports.push { module := `Entry.Join }) {}
  -- the limits of depth and time hold for each function: one that reaches them does not take the others with it
  let decide (f : Name) := withCurrHeartbeats (tryCatchRuntimeEx (accept program f) fun e => return .error (← e.toMessageData.toString))
  let (answers, _) ← (fs.mapM decide).toIO { fileName := "", fileMap := "".toFileMap, maxHeartbeats := Core.getMaxHeartbeats {} } { env }
  return answers

end Entry.Gate
