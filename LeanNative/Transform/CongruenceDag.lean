import LeanNative.Analysis.AiPcc
import LeanNative.Backend.VeIRValidator
import LeanNative.Transform.CertifiedGate

/-!
# Two-Polarity E-Graph DAG Congruence Checker (`LeanNative.Transform.CongruenceDag`)

Hash-consed, topologically ordered (`arg < nodeId`) expression DAGs over poison-aware
`VeIRWord`s, plus an `O(|E|)` checker for e-graph rewrite traces under Alive2's two
polarities: `eqExact` (`src = tgt`) and `refines` (`src = .poison ∨ tgt = src`).

Algebraic rewrite steps are consolidated into 6 closed, typed operator-family descriptors
(`RightIdOp`, `IdemOp`, `EraseOp`, `AssocConstOp`, `GuardedOp`, `MbaOp`) rather than per-rule
hardcoded constructors. Soundness is proved in `LeanNative.Proofs.Passes.CongruenceDagProofs`.
-/

namespace LeanNative.Transform.CongruenceDag

open LeanNative.Backend.TargetIR
open LeanNative.Backend.VeIRValidator

/-- `src` refines `tgt` iff `src` is poison or both are equal. -/
def wordRefines (src tgt : VeIRWord) : Prop :=
  src = .poison ∨ tgt = src

inductive Polarity where
  | eqExact
  | refines
  deriving DecidableEq, Repr

/-- Polarity of a composite step: exact only if both parts are exact. -/
def Polarity.join : Polarity → Polarity → Polarity
  | .eqExact, q => q
  | .refines, _ => .refines

def Polarity.le (p q : Polarity) : Bool := p.join q == q

def polarityRel : Polarity → VeIRWord → VeIRWord → Prop
  | .eqExact, src, tgt => src = tgt
  | .refines, src, tgt => wordRefines src tgt

/-- Node operators. `var`/`const` are leaves, `freeze` is unary, the rest are binary. `shl` and
`lshr` are LLVM shifts (poison on overshift); `LeanNative.Transform.DagEmbed` encodes LNIR0's
masked shifts as `shl x (y & (width - 1))`. -/
inductive DagOp where
  | var (i : Nat)
  | const (c : BitVec 64)
  | add
  | band
  | bxor
  | shl
  | freeze
  | mul
  | sub
  | bor
  | lshr
  deriving DecidableEq, Repr

def DagOp.arity : DagOp → Nat
  | .var _ | .const _ => 0
  | .freeze => 1
  | .add | .band | .bxor | .shl | .mul | .sub | .bor | .lshr => 2

/-- Poison in an operand yields poison in the result. False for `freeze` (`poison ↦ 0`). -/
def DagOp.isPoisonMonotone : DagOp → Bool
  | .freeze => false
  | .var _ | .const _ | .add | .band | .bxor | .shl | .mul | .sub | .bor | .lshr => true

structure DagNode where
  op : DagOp
  lhs : Nat := 0
  rhs : Nat := 0
  deriving DecidableEq, Repr

/-- Hash-consed nodes at one bit width; node `k`'s operands must have ids `< k`. -/
structure Dag where
  width : IntWidth
  nodes : Array DagNode

def evalBin (w : IntWidth) (f : BitVec 64 → BitVec 64 → BitVec 64) : VeIRWord → VeIRWord → VeIRWord
  | .bits _ a, .bits _ b => .bits w (clampWidth w (f a b))
  | _, _ => .poison

/-- LLVM `shl`: poison when the clamped shift amount reaches the width. -/
def evalShl (w : IntWidth) : VeIRWord → VeIRWord → VeIRWord
  | .bits _ a, .bits _ b =>
    if (clampWidth w b).ult (widthBound64 w) then .bits w (clampWidth w (a <<< clampWidth w b))
    else .poison
  | _, _ => .poison

/-- LLVM `lshr`: poison when the clamped shift amount reaches the width, like `evalShl`. -/
def evalLshr (w : IntWidth) : VeIRWord → VeIRWord → VeIRWord
  | .bits _ a, .bits _ b =>
    if (clampWidth w b).ult (widthBound64 w) then .bits w (clampWidth w (clampWidth w a >>> clampWidth w b))
    else .poison
  | _, _ => .poison

/-- LLVM `freeze` (choosing `0`): `.poison ↦ .bits w 0`, defined words unchanged. -/
def evalFreeze (w : IntWidth) : VeIRWord → VeIRWord
  | .poison => .bits w 0
  | .bits w' b => .bits w' b

def evalOp (env : Nat → VeIRWord) (w : IntWidth) : DagOp → VeIRWord → VeIRWord → VeIRWord
  | .var i, _, _ => evalBin w (fun a _ => a) (env i) (.bits w 0)
  | .const c, _, _ => .bits w (clampWidth w c)
  | .add, x, y => evalBin w (· + ·) x y
  | .band, x, y => evalBin w (· &&& ·) x y
  | .bxor, x, y => evalBin w (· ^^^ ·) x y
  | .shl, x, y => evalShl w x y
  | .freeze, x, _ => evalFreeze w x
  | .mul, x, y => evalBin w (· * ·) x y
  | .sub, x, y => evalBin w (· - ·) x y
  | .bor, x, y => evalBin w (· ||| ·) x y
  | .lshr, x, y => evalLshr w x y

/-- Evaluate nodes `k, k+1, …` in order, each reading earlier values from `vals`. -/
def evalFrom (env : Nat → VeIRWord) (w : IntWidth) (vals : Nat → VeIRWord) (k : Nat) :
    List DagNode → Nat → VeIRWord
  | [] => vals
  | n :: rest =>
    let v := evalOp env w n.op (vals n.lhs) (vals n.rhs)
    evalFrom env w (fun i => if i = k then v else vals i) (k + 1) rest

/-- Value of node `id` (`.poison` for out-of-range ids). -/
def evalDag (env : Nat → VeIRWord) (dag : Dag) : Nat → VeIRWord :=
  evalFrom env dag.width (fun _ => .poison) 0 dag.nodes.toList

/-- Node `a`, provided its operands are topologically earlier (`arg < a`). -/
def nodeAt (dag : Dag) (a : Nat) : Option DagNode :=
  dag.nodes[a]?.filter fun n => (n.op.arity < 1 || n.lhs < a) && (n.op.arity < 2 || n.rhs < a)

def opAt (dag : Dag) (a : Nat) : Option DagOp := (nodeAt dag a).map (·.op)

/-- Contextual guard facts. Each is either discharged structurally by `dischargeCtx` (for every
environment) or assumed by the caller on the concrete environment. `shiftLt` and `bitsLt` only
constrain the node's *defined* value (a poison node satisfies them vacuously). -/
inductive CtxFact where
  | nonPoison (nodeId : Nat)
  /-- The node's defined value is a valid shift amount: `< width`. -/
  | shiftLt (nodeId : Nat)
  /-- The node's defined value is `< bound`. -/
  | bitsLt (nodeId : Nat) (bound : Nat)
  deriving DecidableEq, Repr

def CtxFact.Holds (env : Nat → VeIRWord) (dag : Dag) : CtxFact → Prop
  | .nonPoison n => evalDag env dag n ≠ .poison
  | .shiftLt n => ∀ w b, evalDag env dag n = .bits w b → b.toNat < (widthBound64 dag.width).toNat
  | .bitsLt n u => ∀ w b, evalDag env dag n = .bits w b → b.toNat < u

/-- Single-node KnownBits (`Tnum64`) transfer over DAG operators at width `w`. -/
def dagTnumOp (w : IntWidth) (op : DagOp) (tl tr : LeanNative.Analysis.Tnum64) :
    LeanNative.Analysis.Tnum64 :=
  let wm := maskWidth w
  match op with
  | .const c => .ofConst (clampWidth w c)
  | .band => (tl.and tr).clamp wm
  | .bor => (tl.or tr).clamp wm
  | .bxor => (tl.xor tr).clamp wm
  | .lshr =>
    match tr.isConst? with
    | some k => (tl.lshrConst k.toNat).clamp wm
    | none => .topMask wm
  | .shl =>
    match tr.isConst? with
    | some k => tl.shlConst wm k.toNat
    | none => .topMask wm
  | _ => .topMask wm

def tnumAt (w : IntWidth) (tbl : Array LeanNative.Analysis.Tnum64) (i : Nat) :
    LeanNative.Analysis.Tnum64 :=
  tbl[i]?.getD (.topMask (maskWidth w))

/-- Compute KnownBits (`Tnum64`) across `dag.nodes` in one linear `O(|V|)` bottom-up pass
    (preventing exponential DAG re-traversal on shared diamond cones). -/
def dagTnumFrom (w : IntWidth) (tbl : Array LeanNative.Analysis.Tnum64) :
    List DagNode → Array LeanNative.Analysis.Tnum64
  | [] => tbl
  | n :: rest =>
    let k := tbl.size
    let ok := (n.op.arity < 1 || n.lhs < k) && (n.op.arity < 2 || n.rhs < k)
    let t :=
      if ok then dagTnumOp w n.op (tnumAt w tbl n.lhs) (tnumAt w tbl n.rhs)
      else .topMask (maskWidth w)
    dagTnumFrom w (tbl.push t) rest

def dagTnumTable (dag : Dag) : Array LeanNative.Analysis.Tnum64 :=
  dagTnumFrom dag.width #[] dag.nodes.toList

def dagTnum (dag : Dag) (n : Nat) : LeanNative.Analysis.Tnum64 :=
  tnumAt dag.width (dagTnumTable dag) n

def hasExplicitBandMask (dag : Dag) (tbl : Array LeanNative.Analysis.Tnum64) (n : Nat) : Bool :=
  match nodeAt dag n with
  | some ⟨.band, l, r⟩ =>
    (tnumAt dag.width tbl l).mask == 0#64 || (tnumAt dag.width tbl r).mask == 0#64
  | _ => false

/-- Structural inclusive upper bound on node `n`'s defined value from shared `Tnum64.maxVal`.
    Preserves constant-masked `.band` bounds (including full-width masks such as `x & 0xff` at
    `.i8` and `x & -1` at `.i64`) while returning `none` when unconstrained (`y | 5`, `x + 5`). -/
def bitsUpper (dag : Dag) (n : Nat) : Option Nat :=
  let tbl := dagTnumTable dag
  let t := tnumAt dag.width tbl n
  if (nodeAt dag n).isSome &&
      (t.mask == 0#64 || hasExplicitBandMask dag tbl n ||
       decide (t.maxVal < (maskWidth dag.width).toNat)) then
    some t.maxVal
  else none

/-- Discharge a guard fact from the DAG structure alone; `true` means it holds in every
environment. Undischargeable facts must stay caller assumptions. -/
def dischargeCtx (dag : Dag) : CtxFact → Bool
  | .nonPoison n =>
    match opAt dag n with
    | some (.const _) => true
    | _ => false
  | .shiftLt n =>
    match bitsUpper dag n with
    | some u => decide (u < (widthBound64 dag.width).toNat)
    | none => false
  | .bitsLt n b =>
    match bitsUpper dag n with
    | some u => decide (u < b)
    | none => false

/-- A guard is available if it is assumed in `ctx` or discharged structurally. -/
def ctxHolds (dag : Dag) (ctx : List CtxFact) (c : CtxFact) : Bool :=
  decide (c ∈ ctx) || dischargeCtx dag c

/-- Derived judgment `polarityRel pol (evalDag lhs) (evalDag rhs)`. -/
structure Fact where
  pol : Polarity
  lhs : Nat
  rhs : Nat
  deriving DecidableEq, Repr

/-! ## Parameterized Algebraic Schema Descriptors -/

/-- Right-unit operator family (`x ⊙ unit = x` at `.eqExact`). -/
inductive RightIdOp where
  | add | sub | bor | mul | shl | lshr
  deriving DecidableEq, Repr

def RightIdOp.dagOp : RightIdOp → DagOp
  | .add => .add
  | .sub => .sub
  | .bor => .bor
  | .mul => .mul
  | .shl => .shl
  | .lshr => .lshr

def RightIdOp.unit : RightIdOp → BitVec 64
  | .mul => 1
  | .add | .sub | .bor | .shl | .lshr => 0

/-- Idempotent binary operator family (`x ⊙ x = x` at `.eqExact`). -/
inductive IdemOp where
  | band | bor
  deriving DecidableEq, Repr

def IdemOp.dagOp : IdemOp → DagOp
  | .band => .band
  | .bor => .bor

/-- Self-cancellation / annihilator operator family (requiring `nonPoison` at `.eqExact`). -/
inductive EraseOp where
  | xorSelf
  | subSelf
  | xorCancel
  | bandZeroLhs
  deriving DecidableEq, Repr

/-- Associative constant-reassociation family (`(x ⊙ c₁) ⊙ c₂ = x ⊙ (c₁ ⊙ c₂)` at `.eqExact`). -/
inductive AssocConstOp where
  | add | mul | band | bor | bxor
  deriving DecidableEq, Repr

def AssocConstOp.dagOp : AssocConstOp → DagOp
  | .add => .add
  | .mul => .mul
  | .band => .band
  | .bor => .bor
  | .bxor => .bxor

def AssocConstOp.combine (w : IntWidth) : AssocConstOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add, v1, v2 => clampWidth w v1 + clampWidth w v2
  | .mul, v1, v2 => clampWidth w v1 * clampWidth w v2
  | .band, v1, v2 => clampWidth w v1 &&& clampWidth w v2
  | .bor, v1, v2 => clampWidth w v1 ||| clampWidth w v2
  | .bxor, v1, v2 => clampWidth w v1 ^^^ clampWidth w v2

/-- Guarded freeze / shift-mask / low-mask elimination family. -/
inductive GuardedOp where
  | freezeNonPoison
  | shlMaskedNonPoison
  | freezeShift
  | shiftMaskElim
  | bandLowmask (j : Nat)
  deriving DecidableEq, Repr

/-- Mixed Boolean-Arithmetic (MBA) carry and `Tnum64`-disjoint equivalence family. -/
inductive MbaOp where
  /-- `(x | y) + (x & y) = x + y` (or `(x & y) + (x | y) = x + y`). -/
  | orAddAnd
  /-- `(x ^ y) + ((x & y) << 1) = x + y` at widths `≠ .i1` (avoiding `.i1` overshift poison). -/
  | xorAddShlAnd
  /-- `x + y = x | y` when `(dagTnum x).andDisjoint (dagTnum y)`. -/
  | disjointAddOr
  /-- `x | y = x ^ y` when `(dagTnum x).andDisjoint (dagTnum y)`. -/
  | disjointOrXor
  deriving DecidableEq, Repr

/-- True iff `amt` evaluates in every environment to `.bits dag.width 1#64`: either a literal
`const 1` (at `width ≠ .i1`), or `const 1 & const k` whose clamped mask keeps bit `0` and clears
higher bits (`DagEmbed`'s `1 & 63` shift-amount wrapper). -/
def isConstOneShiftAmt (dag : Dag) (amt : Nat) : Bool :=
  match opAt dag amt with
  | some (.const c) => clampWidth dag.width c == 1#64
  | _ =>
    match nodeAt dag amt with
    | some ⟨.band, l, r⟩ =>
      match opAt dag l, opAt dag r with
      | some (.const c1), some (.const c2) =>
        clampWidth dag.width (clampWidth dag.width c1 &&& clampWidth dag.width c2) == 1#64
      | _, _ => false
    | _ => false

inductive DagStep where
  | refl (a : Nat)
  | symm (i : Nat)
  | trans (i j : Nat)
  /-- Nodes `a`, `b` share an operator; facts `i`, `j` relate their operands at `≤ p`. Two
  distinct `freeze`s may pick different values for a poison operand, so merging them needs
  `nonPoison` of the operand. -/
  | cong (p : Polarity) (a b i j : Nat)
  | rightId (op : RightIdOp) (a : Nat)
  | idem (op : IdemOp) (a : Nat)
  | erase (op : EraseOp) (p : Polarity) (a b : Nat)
  | assocConst (op : AssocConstOp) (a b : Nat)
  | guarded (op : GuardedOp) (a b : Nat)
  | mba (op : MbaOp) (a b : Nat)
  deriving DecidableEq, Repr

def factAt (facts : Array Fact) (i a b : Nat) (p : Polarity) : Bool :=
  match facts[i]? with
  | some f => f.lhs == a && f.rhs == b && f.pol.le p
  | none => false

namespace DagStep

@[match_pattern] abbrev add_zero (a : Nat) : DagStep := .rightId .add a
@[match_pattern] abbrev sub_zero (a : Nat) : DagStep := .rightId .sub a
@[match_pattern] abbrev or_zero (a : Nat) : DagStep := .rightId .bor a
@[match_pattern] abbrev mul_one (a : Nat) : DagStep := .rightId .mul a
@[match_pattern] abbrev shl_zero (a : Nat) : DagStep := .rightId .shl a
@[match_pattern] abbrev lshr_zero (a : Nat) : DagStep := .rightId .lshr a
@[match_pattern] abbrev band_idem (a : Nat) : DagStep := .idem .band a
@[match_pattern] abbrev or_idem (a : Nat) : DagStep := .idem .bor a
@[match_pattern] abbrev xor_self (p : Polarity) (a b : Nat) : DagStep := .erase .xorSelf p a b
@[match_pattern] abbrev sub_self (p : Polarity) (a b : Nat) : DagStep := .erase .subSelf p a b
@[match_pattern] abbrev xor_cancel (p : Polarity) (a : Nat) : DagStep := .erase .xorCancel p a 0
@[match_pattern] abbrev band_zero_lhs (a b : Nat) : DagStep := .erase .bandZeroLhs .eqExact a b
@[match_pattern] abbrev add_assoc_const (a b : Nat) : DagStep := .assocConst .add a b
@[match_pattern] abbrev freeze_nonPoison (a : Nat) : DagStep := .guarded .freezeNonPoison a 0
@[match_pattern] abbrev shl_masked_nonPoison (a : Nat) : DagStep := .guarded .shlMaskedNonPoison a 0
@[match_pattern] abbrev freeze_shift (a : Nat) : DagStep := .guarded .freezeShift a 0
@[match_pattern] abbrev shift_mask_elim (a b : Nat) : DagStep := .guarded .shiftMaskElim a b
@[match_pattern] abbrev band_lowmask (a j : Nat) : DagStep := .guarded (.bandLowmask j) a 0

end DagStep

/-- Check one step against earlier `facts` in `O(1)` lookups; `none` rejects it. -/
def checkDagStep (dag : Dag) (ctx : List CtxFact) (facts : Array Fact) : DagStep → Option Fact
  | .refl a => some ⟨.eqExact, a, a⟩
  | .symm i => do
    let some ⟨.eqExact, a, b⟩ := facts[i]? | none
    some ⟨.eqExact, b, a⟩
  | .trans i j => do
    let some f := facts[i]? | none
    let some g := facts[j]? | none
    if f.rhs = g.lhs then some ⟨f.pol.join g.pol, f.lhs, g.rhs⟩ else none
  | .cong p a b i j => do
    let some na := nodeAt dag a | none
    let some nb := nodeAt dag b | none
    if na.op = nb.op ∧ (p = .eqExact ∨ na.op.isPoisonMonotone) ∧
        (na.op.isPoisonMonotone ∨ a = b ∨ .nonPoison na.lhs ∈ ctx) ∧
        (na.op.arity < 1 ∨ factAt facts i na.lhs nb.lhs p) ∧
        (na.op.arity < 2 ∨ factAt facts j na.rhs nb.rhs p) then some ⟨p, a, b⟩ else none
  | .rightId rop a => do
    let some ⟨op, x, z⟩ := nodeAt dag a | none
    if op = rop.dagOp ∧ opAt dag z = some (.const rop.unit) then some ⟨.eqExact, a, x⟩ else none
  | .idem iop a => do
    let some ⟨op, x, y⟩ := nodeAt dag a | none
    if op = iop.dagOp ∧ x = y then some ⟨.eqExact, a, x⟩ else none
  | .erase eop p a b =>
    match eop with
    | .xorSelf => do
      let some ⟨.bxor, x, y⟩ := nodeAt dag a | none
      if x = y ∧ opAt dag b = some (.const 0) ∧ (p = .refines ∨ .nonPoison x ∈ ctx) then
        some ⟨p, a, b⟩ else none
    | .subSelf => do
      let some ⟨.sub, x, y⟩ := nodeAt dag a | none
      if x = y ∧ opAt dag b = some (.const 0) ∧ (p = .refines ∨ .nonPoison x ∈ ctx) then
        some ⟨p, a, b⟩ else none
    | .xorCancel => do
      let some ⟨.bxor, s, y⟩ := nodeAt dag a | none
      let some ⟨.bxor, x, y'⟩ := nodeAt dag s | none
      if y' = y ∧ (p = .refines ∨ .nonPoison y ∈ ctx) then some ⟨p, a, x⟩ else none
    | .bandZeroLhs => do
      let some ⟨.band, x, y⟩ := nodeAt dag a | none
      if p = .eqExact ∧ opAt dag x = some (.const 0) ∧ opAt dag b = some (.const 0) ∧
          ctxHolds dag ctx (.nonPoison y) then
        some ⟨.eqExact, a, b⟩ else none
  | .assocConst aop a b => do
    let some ⟨op1, s, c2⟩ := nodeAt dag a | none
    let some ⟨op2, x, c1⟩ := nodeAt dag s | none
    let some (.const v1) := opAt dag c1 | none
    let some (.const v2) := opAt dag c2 | none
    let some ⟨op3, x', k⟩ := nodeAt dag b | none
    if op1 = aop.dagOp ∧ op2 = aop.dagOp ∧ op3 = aop.dagOp ∧ x' = x ∧
        opAt dag k = some (.const (aop.combine dag.width v1 v2)) then
      some ⟨.eqExact, a, b⟩ else none
  | .guarded gop a b =>
    match gop with
    | .freezeNonPoison => do
      let some ⟨.freeze, x, _⟩ := nodeAt dag a | none
      if .nonPoison x ∈ ctx then some ⟨.eqExact, a, x⟩ else none
    | .shlMaskedNonPoison => do
      let some ⟨.freeze, s, _⟩ := nodeAt dag a | none
      let some ⟨.shl, x, m⟩ := nodeAt dag s | none
      let some ⟨.band, y, k⟩ := nodeAt dag m | none
      let some (.const c) := opAt dag k | none
      if (clampWidth dag.width c).ult (widthBound64 dag.width) ∧ .nonPoison x ∈ ctx ∧
          .nonPoison y ∈ ctx then some ⟨.eqExact, a, s⟩ else none
    | .freezeShift => do
      let some ⟨.freeze, s, _⟩ := nodeAt dag a | none
      let some ⟨op, x, y⟩ := nodeAt dag s | none
      if (op = .shl ∨ op = .lshr) ∧ ctxHolds dag ctx (.nonPoison x) ∧
          ctxHolds dag ctx (.nonPoison y) ∧ ctxHolds dag ctx (.shiftLt y) then
        some ⟨.eqExact, a, s⟩ else none
    | .shiftMaskElim => do
      let some ⟨op, x, m⟩ := nodeAt dag a | none
      let some ⟨op', x', y'⟩ := nodeAt dag b | none
      let some ⟨.band, y, k⟩ := nodeAt dag m | none
      let some (.const c) := opAt dag k | none
      if (op = .shl ∨ op = .lshr) ∧ op' = op ∧ x' = x ∧ y' = y ∧
          (clampWidth dag.width c).toNat + 1 = (widthBound64 dag.width).toNat ∧
          ctxHolds dag ctx (.shiftLt y) then some ⟨.eqExact, a, b⟩ else none
    | .bandLowmask j => do
      let some ⟨.band, y, k⟩ := nodeAt dag a | none
      let some (.const c) := opAt dag k | none
      if j ≤ 64 then
        if (clampWidth dag.width c).toNat + 1 = 2 ^ j ∧ ctxHolds dag ctx (.bitsLt y (2 ^ j)) then
          some ⟨.eqExact, a, y⟩ else none
      else none
  | .mba mop a b =>
    match mop with
    | .orAddAnd => do
      let some ⟨.add, l, r⟩ := nodeAt dag a | none
      let some ⟨.bor, x1, y1⟩ := nodeAt dag l | none
      let some ⟨.band, x2, y2⟩ := nodeAt dag r | none
      let some ⟨.add, x3, y3⟩ := nodeAt dag b | none
      if x1 = x2 ∧ y1 = y2 ∧ x3 = x1 ∧ y3 = y1 then some ⟨.eqExact, a, b⟩ else none
    | .xorAddShlAnd => do
      let some ⟨.add, l, r⟩ := nodeAt dag a | none
      let some ⟨.bxor, x1, y1⟩ := nodeAt dag l | none
      let some ⟨.shl, bandN, amt⟩ := nodeAt dag r | none
      let some ⟨.band, x2, y2⟩ := nodeAt dag bandN | none
      let some ⟨.add, x3, y3⟩ := nodeAt dag b | none
      if dag.width ≠ .i1 ∧ x1 = x2 ∧ y1 = y2 ∧ x3 = x1 ∧ y3 = y1 ∧ isConstOneShiftAmt dag amt then
        some ⟨.eqExact, a, b⟩ else none
    | .disjointAddOr => do
      let some ⟨.add, x, y⟩ := nodeAt dag a | none
      let some ⟨.bor, x', y'⟩ := nodeAt dag b | none
      if x' = x ∧ y' = y ∧ (dagTnum dag x).andDisjoint (dagTnum dag y) then
        some ⟨.eqExact, a, b⟩ else none
    | .disjointOrXor => do
      let some ⟨.bor, x, y⟩ := nodeAt dag a | none
      let some ⟨.bxor, x', y'⟩ := nodeAt dag b | none
      if x' = x ∧ y' = y ∧ (dagTnum dag x).andDisjoint (dagTnum dag y) then
        some ⟨.eqExact, a, b⟩ else none

/-- Run the trace, appending each derived fact. -/
def runTrace (dag : Dag) (ctx : List CtxFact) : Array Fact → List DagStep → Option (Array Fact)
  | facts, [] => some facts
  | facts, s :: rest => (checkDagStep dag ctx facts s).bind fun f => runTrace dag ctx (facts.push f) rest

/-- Accept iff every step checks and the last fact relates `src` to `tgt` at polarity `≤ p`. -/
def checkDagTrace (dag : Dag) (ctx : List CtxFact) (steps : List DagStep) (p : Polarity)
    (src tgt : Nat) : Bool :=
  match runTrace dag ctx #[] steps with
  | some facts => factAt facts (facts.size - 1) src tgt p
  | none => false

/-- Checked producer: candidate root `tgt` for root `src`, witnessed by a bounded trace. -/
def dagRewriteGate (dag : Dag) (ctx : List CtxFact) (p : Polarity) (maxSteps : Nat) :
    CertifiedGate Nat (List DagStep) where
  maxWitnessSize := maxSteps
  witnessSize := List.length
  check src steps tgt := checkDagTrace dag ctx steps p src tgt

end LeanNative.Transform.CongruenceDag
