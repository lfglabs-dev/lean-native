import LeanNative.Dataflow.Extract
import LeanNative.Transform.ParCheck
import LeanNative.Driver.ParHeads
import Lean.Meta.Match.MatcherInfo
import Lean.Meta.WHNF
import Lean.Compiler.LCNF.Main
import Lean.Compiler.InlineAttrs

/-! # P1 rule 2 and P2: the plan of a source definition

Sums (`parTerm?`): `markPar_sound` is in `Proofs/Par/Recognise`.

Other reductions over the numbers below a word (`sumTerm?`: `+`, `|||`, `^^^`, `max`) as the folds below: `Nat.fold`, `foldl` over `List.range` or
`for` is read into the syntax `U`, written back and compared by the kernel. `U.split` then finds the term.

Folds over a byte array (`foldTerm?`) in three steps.
1. `ByteArray.foldl` over the whole parameter is the only use of the parameter. Step, seed and result are read
   into the syntax `S`, unfolding matchers, `let` and the source's own functions on the way.
2. `Fold.source` writes the definition back from what was read, with constants of the prelude only, and the
   kernel compares it with the source by definitional equality. So nothing rests on step 1.
3. `Fold.ok` derives the joining law from the step (`Transform/ParFold`) or refuses.
Equal definitions can still differ in effects, so the code that stock compiled may only call `quiet` functions.
Names of the program are not looked at. -/

namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Dataflow LeanNative.Dataflow.Extract
open LeanNative.Replace (Exp K lower)

/-- One `u64` parameter and a `u64` result. -/
def wordFn (d : Decl) : Bool :=
  match d.params, d.retTy with
  | [p], .scalar .i64 => p.ty == .scalar .i64
  | _, _ => false

/-- The loop term of a source definition, if the recogniser knows it. -/
def parTerm? (d : Decl) (src : Lean.Expr) : Option Exp :=
  if wordFn d then
    match extractNormalized src 0 with
    | some (.fusedMapReduce _ z .square .u64Add) => if z = 0 then some sqE else none
    | _ => none
  else none

/-- What production writes in place of the ingested declaration. -/
def markPar (d : Decl) (src : Lean.Expr) : Option (Exp × Decl) :=
  (parTerm? d src).map fun e => (e, { lower d.name (seqK e) with recursive := true })

/-! ## Folds over a byte array -/

open Lean (Expr Name mkApp mkApp3 mkApp4 mkApp6 mkConst mkNatLit MetaM CoreM)

def W.name : W → Name | .w8 => ``UInt8 | .w32 => ``UInt32 | .w64 => ``UInt64
def W.type (w : W) : Expr := mkConst w.name
def W.ofType? : Expr → Option W
  | .const n _ => [W.w8, .w32, .w64].find? (·.name == n)
  | _ => none

/-- The operator, its class and the class function on the word types. -/
def WOp.names : WOp → Name × Name × Name × Name
  | .add => (``HAdd.hAdd, ``instHAdd, ``Add.add, `Add)
  | .sub => (``HSub.hSub, ``instHSub, ``Sub.sub, `Sub)
  | .mul => (``HMul.hMul, ``instHMul, ``Mul.mul, `Mul)
  | .div => (``HDiv.hDiv, ``instHDiv, ``Div.div, `Div)
  | .mod => (``HMod.hMod, ``instHMod, ``Mod.mod, `Mod)
  | .and => (``HAnd.hAnd, ``instHAndOfAndOp, ``AndOp.and, `AndOp)
  | .or => (``HOr.hOr, ``instHOrOfOrOp, ``OrOp.or, `OrOp)
  | .xor => (``HXor.hXor, ``instHXorOfXorOp, ``XorOp.xor, `XorOp)
  | .shl => (``HShiftLeft.hShiftLeft, ``instHShiftLeftOfShiftLeft, ``ShiftLeft.shiftLeft, `ShiftLeft)
  | .shr => (``HShiftRight.hShiftRight, ``instHShiftRightOfShiftRight, ``ShiftRight.shiftRight, `ShiftRight)

def WOp.fn : WOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .mod => "mod"
  | .and => "land" | .or => "lor" | .xor => "xor" | .shl => "shiftLeft" | .shr => "shiftRight"

def allOps : List WOp := [.add, .sub, .mul, .div, .mod, .and, .or, .xor, .shl, .shr]

/-- `UInt32.add` and the like. -/
def WOp.const (w : W) (op : WOp) : Name := .str w.name op.fn

/-- The conversion between two widths. -/
def castName (a b : W) : Name :=
  .str a.name (match b with | .w8 => "toUInt8" | .w32 => "toUInt32" | .w64 => "toUInt64")

/-- The Lean term of `S`, with prelude constants only. -/
def S.term (ws : List W) (comp : Nat → Expr) (x : Expr) : S → Expr
  | .comp i => comp i
  | .byte => x
  | .lit w n => mkApp (mkConst (.str w.name "ofNat")) (mkNatLit n)
  | .bin w op a b => Lean.mkApp2 (mkConst (op.const w)) (a.term ws comp x) (b.term ws comp x)
  | .cast w a => mkApp (mkConst (castName (a.width ws) w)) (a.term ws comp x)

/-- `W₀ × (W₁ × ..)`. -/
def stateType : List W → Expr
  | [] => mkConst ``Unit
  | [w] => w.type
  | w :: ws => mkApp (mkApp (mkConst ``Prod [0, 0]) w.type) (stateType ws)

def tupleOf : List (W × Expr) → Expr
  | [] => mkConst ``Unit.unit
  | [(_, e)] => e
  | (w, e) :: es => mkApp4 (mkConst ``Prod.mk [0, 0]) w.type (stateType (es.map (·.1))) e (tupleOf es)

/-- Component `i` of `s`. -/
def projOf : List W → Expr → Nat → Expr
  | [], s, _ | [_], s, _ => s
  | w :: ws, s, 0 => mkApp3 (mkConst ``Prod.fst [0, 0]) w.type (stateType ws) s
  | w :: ws, s, i + 1 => projOf ws (mkApp3 (mkConst ``Prod.snd [0, 0]) w.type (stateType ws) s) i

/-- The definition that a `Fold` stands for. -/
def Fold.source (F : Fold) : Expr :=
  let ws := F.widths
  let ty := stateType ws
  let bytes := mkConst ``ByteArray
  let step := Expr.lam `s ty (.lam `x (mkConst ``UInt8)
    (tupleOf (ws.zip (F.steps.map (S.term ws (projOf ws (.bvar 1)) (.bvar 0))))) .default) .default
  let seed := tupleOf (ws.zip ((ws.zip F.seeds).map fun (w, n) => (S.lit w n).term ws (fun _ => .bvar 0) (.bvar 0)))
  let fold := Lean.mkAppN (mkConst ``ByteArray.foldl [0]) #[ty, step, seed, .bvar 0, mkNatLit 0, mkApp (mkConst ``ByteArray.size) (.bvar 0)]
  .lam `data bytes (.app (.lam `s ty (F.finish.term ws (projOf ws (.bvar 0)) (.bvar 0)) .default) fold) .default

def stateWidths? : Expr → Option (List W)
  | .app (.app (.const ``Prod _) a) b => do return (← W.ofType? a) :: (← stateWidths? b)
  | t => do return [← W.ofType? t]

/-- How many nodes the readers may still visit. Terms of Lean share equal parts and those of the syntax do not: `let x := x + x`
    forty times is a small definition and a term with 2^40 leaves. All that follows a reader takes time in the size of the term. -/
abbrev ReadM := StateRefT Nat MetaM

/-- For one definition. -/
def readLimit : Nat := 1024

/-- One more node, if there may be one. -/
def node : ReadM Bool := do
  Lean.Core.checkSystem "loop reader"
  let left ← get
  set (left - 1)
  return left != 0

/-- Reads a word term. `known` are the variables of the components and the byte. -/
def readS (known : List (Expr × S)) (e : Expr) : (fuel : Nat := 256) → ReadM (Option S)
  | 0 => return none
  | fuel + 1 => do
  if !(← node) then return none
  let e ← Lean.Meta.whnfCore e
  if let some (_, s) := known.find? (·.1 == e) then return some s
  let go e := readS known e fuel
  if let some w := W.ofType? (← Lean.Meta.whnfR (← Lean.Meta.inferType e)) then
    let f := e.getAppFn
    let args := e.getAppArgs
    if let .const c _ := f then
      for op in allOps do
        let two? := if c == op.names.1 && args.size == 6 then some (args[4]!, args[5]!)
          else if c == op.names.2.2.1 && args.size == 4 then some (args[2]!, args[3]!)
          else if c == op.const w && args.size == 2 then some (args[0]!, args[1]!) else none
        if let some (a, b) := two? then
          let some a ← go a | return none
          let some b ← go b | return none
          return some (.bin w op a b)
      for v in [W.w8, .w32, .w64] do
        if c == castName v w && v != w && args.size == 1 then
          let some a ← go args[0]! | return none
          return some (.cast w a)
      let num? := if c == ``OfNat.ofNat && args.size == 3 then some args[1]!
        else if c == .str w.name "ofNat" && args.size == 1 then some args[0]! else none
      if let some n := num? then
        let some n ← Lean.Meta.getNatValue? n <||> (return (← Lean.Meta.whnf n).rawNatLit?) | return none
        return some (.lit w (n % w.card))
    -- a function or constant of the source
    if let some e' ← Lean.Meta.unfoldDefinition? e then return ← go e'
  return none

/-- The components of a state term. -/
def readTuple : Nat → Expr → MetaM (Option (List Expr))
  | 0, e | 1, e => return some [e]
  | n + 2, e => do
  let mut e ← Lean.Meta.whnfCore e
  if !e.isAppOfArity ``Prod.mk 4 then e ← Lean.Meta.whnf e
  if !e.isAppOfArity ``Prod.mk 4 then return none
  let some rest ← readTuple (n + 1) (e.getArg! 3) | return none
  return some (e.getArg! 2 :: rest)

/-- Reads all of them. -/
def readAll (known : List (Expr × S)) (es : List Expr) : ReadM (Option (List S)) := do
  let mut out := []
  for e in es do
    let some s ← readS known e | return none
    out := s :: out
  return some out.reverse

/-- The modulus of the law: that of the last operation of the first component, or the number of words. -/
def modulusOf (ws : List W) : List S → Nat
  | .bin _ .mod _ (.lit _ n) :: _ => n
  | e :: _ => (e.width ws).card
  | [] => 0

/-- Why a definition is not made parallel. -/
inductive NoFold where
  /-- It is not the pattern: nothing is known about it. -/
  | shape
  /-- It is a fold of the pattern, and no joining law was derived from its step. -/
  | join
  deriving BEq, Inhabited

/-- The work that the kernel may do for one comparison, in its own unit; about a second. The usual one needs far less. -/
def kernelWork : USize := 2000000

/-- Lean's kernel accepts `a = b` by reflexivity. `Kernel.isDefEq` has no limit, and a loop with a fixed bound can keep it
    busy for hours; here an answer that takes too long is `false`. The declaration is checked and thrown away. The kernel
    counts on from call to call within one task, so every comparison has its own. -/
def sameByKernel (a b : Expr) : MetaM Bool := do
  let type ← Lean.Meta.inferType a
  let u ← Lean.Meta.getLevel type
  let decl := .thmDecl {
    name := `_lean_native.same, levelParams := (Lean.collectLevelParams {} a).params.toList
    type := mkApp3 (mkConst ``Eq [u]) type a b, value := Lean.mkApp2 (mkConst ``Eq.refl [u]) type a }
  let env := (← Lean.getEnv).toKernelEnv
  let depth := (Lean.maxRecDepth.get (← Lean.getOptions)).toUSize
  let answer := (Task.spawn (prio := .dedicated) fun _ => env.addDeclCore kernelWork depth decl none).get
  return answer matches .ok _

/-- A step that is not in the syntax still makes the definition a fold without a law. -/
instance : Inhabited (Except NoFold Fold) := ⟨.error .shape⟩

def foldTerm? (src : Expr) : MetaM (Except NoFold Fold) := do
  let .lam _ (.const ``ByteArray _) _ _ := src | return .error .shape
  Lean.Meta.lambdaBoundedTelescope src 1 fun xs body => do
    let #[data] := xs | return .error .shape
    let body ← Lean.Meta.zetaReduce body
    let mut body := body
    -- a definition that only calls another one of the source
    for _ in [0:8] do
      if (body.find? (·.isAppOf ``ByteArray.foldl)).isNone then
        let some b ← Lean.Meta.unfoldDefinition? body | break
        body ← Lean.Meta.zetaReduce b
    let some fold := body.find? (·.isAppOfArity ``ByteArray.foldl 6) | return .error .shape
    if fold.hasLooseBVars then return .error .shape
    let #[ty, step, seed, over, start, stop] := fold.getAppArgs | return .error .shape
    if over != data || step.containsFVar data.fvarId! || seed.containsFVar data.fvarId! then return .error .shape
    if !(← Lean.Meta.isDefEq start (mkNatLit 0)) then return .error .shape
    if !(← Lean.Meta.isDefEq stop (mkApp (mkConst ``ByteArray.size) data)) then return .error .shape
    let some ws := stateWidths? (← Lean.instantiateMVars ty) | return .error .shape
    let n := ws.length
    let decls := (ws.zipIdx.map fun (w, i) => (Name.mkSimple s!"s{i}", fun _ => pure w.type)).toArray
    Lean.Meta.withLocalDeclsD decls fun ss => Lean.Meta.withLocalDeclD `x (mkConst ``UInt8) fun x => do
      let state := tupleOf (ws.zip ss.toList)
      let comps := ss.toList.zipIdx.map fun (s, i) => (s, S.comp i)
      -- the result, with the fold replaced by its components
      let out := body.replace fun e => if e == fold then some state else none
      if out.containsFVar data.fvarId! then return .error .shape
      let some finish ← (readS comps out).run' readLimit | return .error .shape
      let some seeds ← readTuple n seed | return .error .shape
      let some seeds ← (readAll [] seeds).run' readLimit | return .error .shape
      let next := (mkApp (mkApp step state) x).headBeta
      let some next ← readTuple n next | return .error .join
      let some steps ← (readAll ((x, .byte) :: comps) next).run' readLimit | return .error .join
      let F : Fold := { widths := ws, steps, seeds := seeds.map (·.val [] 0), m := modulusOf ws steps, finish }
      if finish.width ws == .w8 then return .error .shape
      -- the source is this definition: checked by the kernel
      if !(← sameByKernel src F.source) then return .error .shape
      return if (Plan.fold F).ok then .ok F else .error .join

/-! ## Reductions over the numbers below a word -/

def opW : LeanNative.Replace.Op → WOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod | .and => .and | .or => .or | .xor => .xor

/-- The Lean term of `U` under the variables of the parameter, the index and the accumulator. -/
def U.term : U → Expr
  | .acc => .bvar 0
  | .idx => .bvar 1
  | .n => .bvar 2
  | .lit k => mkApp (mkConst ``UInt64.ofNat) (mkNatLit k)
  | .bin op a b => mkApp (mkApp (mkConst ((opW op).const .w64)) a.term) b.term
  | .shl a k => mkApp (mkApp (mkConst ``UInt64.shiftLeft) a.term) (mkApp (mkConst ``UInt64.ofNat) (mkNatLit k))
  | .shr a k => mkApp (mkApp (mkConst ``UInt64.shiftRight) a.term) (mkApp (mkConst ``UInt64.ofNat) (mkNatLit k))
  | .ite c a b t e => mkApp (mkApp (mkApp (mkApp (Head.ite c).expr a.term) b.term) t.term) e.term

def Turn.term : Turn → Expr
  | .yield u => mkApp Head.yield.expr u.term
  | .ite c a b t e => mkApp (mkApp (mkApp (mkApp (Head.iteTurn c).expr a.term) b.term) t.term) e.term

/-- The definition that a `Loop` stands for. -/
def Loop.source (l : Loop) : Expr :=
  let word := mkConst ``UInt64
  let (head, turn) := match l with
    | .fold u => (Head.fold.expr, u.term)
    | .range u => (Head.range.expr, u.term)
    | .forIn t => (Head.forIn.expr, t.term)
  .lam `n word (mkApp (mkApp head (.lam `i word (.lam `a word turn .default) .default)) (.bvar 0)) .default

/-- The variables of a turn: the parameter and the accumulator are words, the index is a number. -/
structure LoopVars where
  n : Expr
  i : Expr
  acc : Expr

/-- The words that a condition of `if` compares. -/
def readCnd (c : Expr) : MetaM (Option (Cnd × Expr × Expr)) := do
  let c ← Lean.instantiateMVars c
  let args := c.getAppArgs
  let word (t : Expr) := return (← Lean.Meta.whnfR t).isConstOf ``UInt64
  match c.getAppFn, args with
  | .const ``Eq _, #[t, a, b] =>
    if ← word t then return some (.eq, a, b)
    let a ← Lean.Meta.whnfR a
    match a.getAppFn, a.getAppArgs, b.isConstOf ``Bool.true with
    | .const ``BEq.beq _, #[t, _, a, b], true => if ← word t then return some (.beq, a, b) else return none
    | .const ``bne _, #[t, _, a, b], true => if ← word t then return some (.bne, a, b) else return none
    | _, _, _ => return none
  | .const ``Ne _, #[t, a, b] => if ← word t then return some (.ne, a, b) else return none
  | .const ``LT.lt _, #[t, _, a, b] => if ← word t then return some (.lt, a, b) else return none
  | .const ``GT.gt _, #[t, _, a, b] => if ← word t then return some (.lt, b, a) else return none
  | .const ``LE.le _, #[t, _, a, b] => if ← word t then return some (.le, a, b) else return none
  | .const ``GE.ge _, #[t, _, a, b] => if ← word t then return some (.le, b, a) else return none
  | _, _ => return none

/-- Reads a word term. -/
def readU (v : LoopVars) (e : Expr) : (fuel : Nat := 256) → ReadM (Option U)
  | 0 => return none
  | fuel + 1 => do
  if !(← node) then return none
  let e ← Lean.Meta.whnfCore e
  if e == v.n then return some .n
  if e == v.acc then return some .acc
  let go e := readU v e fuel
  let .const c _ := e.getAppFn | return none
  let args := e.getAppArgs
  if (c == ``UInt64.ofNat || c == ``Nat.toUInt64) && args.size == 1 && args[0]! == v.i then return some .idx
  if c == ``ite && args.size == 5 then
    let some (c, a, b) ← readCnd args[1]! | return none
    let some a ← go a | return none
    let some b ← go b | return none
    let some t ← go args[3]! | return none
    let some e ← go args[4]! | return none
    return some (.ite c a b t e)
  for op in allOps do
    let two? := if c == op.names.1 && args.size == 6 then some (args[4]!, args[5]!)
      else if c == op.names.2.2.1 && args.size == 4 then some (args[2]!, args[3]!)
      else if c == op.const .w64 && args.size == 2 then some (args[0]!, args[1]!) else none
    if let some (a, b) := two? then
      let some a ← go a | return none
      let some b ← go b | return none
      return match op, b with
        | .add, _ => some (.bin .add a b) | .sub, _ => some (.bin .sub a b) | .mul, _ => some (.bin .mul a b)
        | .div, _ => some (.bin .div a b) | .mod, _ => some (.bin .mod a b) | .and, _ => some (.bin .and a b)
        | .or, _ => some (.bin .or a b) | .xor, _ => some (.bin .xor a b)
        | .shl, .lit k => some (.shl a k) | .shr, .lit k => some (.shr a k)
        | _, _ => none
  let num? := if c == ``OfNat.ofNat && args.size == 3 then some args[1]!
    else if c == ``UInt64.ofNat && args.size == 1 then some args[0]! else none
  if let some k := num? then
    let some k ← Lean.Meta.getNatValue? k <||> (return (← Lean.Meta.whnf k).rawNatLit?) | return none
    return some (.lit (k % 2 ^ 64))
  -- a function or constant of the source
  if let some e' ← Lean.Meta.unfoldDefinition? e then return ← go e'
  return none

/-- Reads one turn of a `for` loop. -/
def readTurn (v : LoopVars) (e : Expr) : (fuel : Nat := 256) → ReadM (Option Turn)
  | 0 => return none
  | fuel + 1 => do
  if !(← node) then return none
  let e ← Lean.Meta.whnfCore e
  let args := e.getAppArgs
  match e.getAppFn with
  | .const ``Pure.pure _ => if args.size == 4 then readTurn v args[3]! fuel else return none
  | .const ``Bind.bind _ => if args.size == 6 then readTurn v (mkApp args[5]! args[4]!) fuel else return none
  | .const ``ForInStep.yield _ =>
    if args.size != 2 then return none
    let some u ← readU v args[1]! | return none
    return some (.yield u)
  | .const ``ite _ =>
    if args.size != 5 then return none
    let some (c, a, b) ← readCnd args[1]! | return none
    let some a ← readU v a | return none
    let some b ← readU v b | return none
    let some t ← readTurn v args[3]! fuel | return none
    let some e ← readTurn v args[4]! fuel | return none
    return some (.ite c a b t e)
  | _ => return none

/-- The loop of a definition from words to words and its plan. -/
def sumTerm? (src : Expr) : MetaM (Except NoFold (Loop × Plan)) := do
  let .lam _ (.const ``UInt64 _) _ _ := src | return .error .shape
  Lean.Meta.lambdaBoundedTelescope src 1 fun xs body => do
    let #[n] := xs | return .error .shape
    let isLoop (e : Expr) := !e.hasLooseBVars &&
      (e.isAppOfArity ``Nat.fold 4 || e.isAppOfArity ``List.foldl 5 || (e.isAppOf ``ForIn.forIn && e.getAppNumArgs ≥ 4))
    let mut body ← Lean.Meta.zetaReduce body
    -- a definition that only calls another one of the source
    for _ in [0:8] do
      if (body.find? isLoop).isNone then
        let some b ← Lean.Meta.unfoldDefinition? body | break
        body ← Lean.Meta.zetaReduce b
    let some loop := body.find? isLoop | return .error .shape
    let args := loop.getAppArgs
    let word := mkConst ``UInt64
    Lean.Meta.withLocalDeclsDND #[(`i, mkConst ``Nat), (`acc, word)] fun vs => do
      let #[i, acc] := vs | return .error .shape
      let v : LoopVars := { n, i, acc }
      let read : ReadM (Option Loop) := match loop.getAppFn with
        | .const ``Nat.fold _ => do
          Lean.Meta.withLocalDeclD `h (← Lean.Meta.mkLt i args[1]!) fun h => do
            return (← readU v (mkApp3 args[2]! i h acc).headBeta).map .fold
        | .const ``List.foldl _ => return (← readU v (mkApp (mkApp args[2]! acc) i).headBeta).map .range
        | _ => return (← readTurn v (mkApp (mkApp args.back! i) acc).headBeta).map .forIn
      let some l ← read.run' readLimit | return .error .shape
      -- the source is this definition: checked by the kernel
      if !(← sameByKernel src l.source) then return .error .shape
      let some (o, e) := l.term? | return .error .join
      return if (Plan.sum e o).ok then .ok (l, .sum e o) else .error .shape

/-- `sumTerm?` as a whole: the sequential form that production writes in place of the ingested declaration. -/
def markSum (d : Decl) (l : Loop) : Option (Plan × Decl) := do
  let (o, e) ← l.term?
  if wordFn d && (Plan.sum e o).ok then some (.sum e o, { seqDecl d.name (.sum e o) with recursive := true }) else none

/-- What the compiled code of a loop may call: the operations of the syntax and those of the loops over bytes and numbers.
    None of them does anything but give its value. Definitional equality does not see the effect of a function such
    as `dbgTrace`, whose definition is its value and whose code prints, so the calls are looked at. -/
def quiet (n : Name) : Bool :=
  let ws := [W.w8, .w32, .w64]
  [``ByteArray.size, ``ByteArray.uget, ``Nat.decLt, ``USize.ofNat, ``USize.add, ``USize.decEq,
    ``UInt64.toNat, ``UInt64.decEq, ``UInt64.decLt, ``UInt64.decLe, ``UInt64.ofNat, ``Nat.add, ``Nat.sub, ``Nat.decEq,
    ``List.range].contains n ||
    ws.any fun a => allOps.any (WOp.const a · == n) || ws.any (castName a · == n)

/-- Declarations with this type are replaced: one borrowed object and the result's word. -/
def foldFn (d : Decl) (F : Fold) : Bool :=
  match d.params with
  | [p] => p.ty == .obj && p.borrow && d.retTy == (Plan.fold F).ret
  | _ => false

/-- `foldTerm?` as a whole: the sequential form that production writes in place of the ingested declaration. -/
def markFold (d : Decl) (F : Fold) : Option (Plan × Decl) :=
  if foldFn d F && (Plan.fold F).ok then some (.fold F, { seqDecl d.name (.fold F) with recursive := true }) else none

/-! ## The source definition in a fresh environment -/

/-- Matchers of the program unfolded, as the compiler does it before anything else. -/
def noMatchers (user : Lean.Environment) (e : Expr) : Expr :=
  Expr.headBeta <| e.replace fun e => do
    let .const n us := e.getAppFn | none
    guard ((Lean.Meta.Match.Extension.getMatcherInfo? user n).isSome && (user.constants.map₂.contains n))
    let info ← user.find? n
    let v ← info.value?
    some (noMatchersArgs (v.instantiateLevelParams info.levelParams us) e.getAppArgs)
where
  noMatchersArgs (f : Expr) (args : Array Expr) : Expr := f.beta args

/-- Repeats `noMatchers` until none is left. -/
def noMatchersAll (user : Lean.Environment) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => let e' := noMatchers user e; if e' == e then e else noMatchersAll user n e'

/-- `addFresh` adds this value as it is and nothing before it: every constant it uses satisfies `known`. -/
def addedAlone (user : Lean.Environment) (known : Name → Bool) (value : Expr) : Bool :=
  noMatchersAll user 16 value == value && value.getUsedConstants.all known

/-- Adds a definition of the program `user` to the current environment, after the definitions it uses.
    `depth` bounds how long a chain of definitions is followed; a longer one is an error, so not a candidate. -/
def addFresh (user : Lean.Environment) (ci : Lean.DefinitionVal) (depth : Nat := 256) : CoreM Unit := do
  let depth + 1 := depth | throwError "{ci.name}: too many definitions deep"
  let value := noMatchersAll user 16 ci.value
  for c in value.getUsedConstants do
    if !(← Lean.getEnv).contains c then
      let some (.defnInfo dep) := user.find? c | throwError "{c} is not a definition"
      addFresh user dep depth
      if let some k := Lean.Compiler.getInlineAttribute? user c then
        Lean.setEnv (← Lean.ofExcept (Lean.Compiler.setInlineAttribute (← Lean.getEnv) c k))
      Lean.Compiler.LCNF.main #[c] {}
  Lean.addDecl (.defnDecl { ci with value })

end ThreadRules
