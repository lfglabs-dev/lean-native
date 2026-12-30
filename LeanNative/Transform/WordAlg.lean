import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Analysis.AiPcc

/-!
# Shared Multi-Width Word Algebra Descriptors (`LeanNative.Transform.WordAlg`)

Single shared source of truth for word-level algebraic operator laws across **both**
`LeanNative.Transform.WordPeephole` (`LNIR0` SSA peepholes) and
`LeanNative.Transform.CongruenceDag` (two-polarity `VeIRWord` e-graph congruence checker),
consolidating `active_algebra_islands: 2 → 1` and eliminating monolithic per-`PrimOp` dispatch:
1. `WOp`: unified 10-operator word-arithmetic/bitwise core (`add`, `sub`, `mul`, `udiv`, `urem`,
   `band`, `bor`, `bxor`, `shl`, `lshr`).
2. Declarative algebraic law tables: `evalConst`, `rightUnit?`, `leftUnit?`, `rightZeroAt?`,
   `leftZeroAt?`, `selfLaw?`, `assocCombineMasked?`, `pow2Strength?`, `leftPow2Strength?`,
   `tnumCover?`, `rightConstKind`, `nonConstKind`, `binDispatch`.
3. `UnaryInv` (`bitNot`, `arithNeg`), `Shape`, and `classify : PrimOp → Shape` (also driving
   `Eligible.WordPeephole.shape`).
4. `validFrobeniusXorshift`: multi-width characteristic-2 Frobenius involution predicate
   `1 ≤ k < s.bits ∧ s.bits ≤ 2 * k` (`(I + S^k)^2 = I` on `s.bits`-bit words).
-/

namespace LeanNative.Transform.WordAlg

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Analysis

/-- Core binary word operators shared across `WordPeephole` and `CongruenceDag`. -/
inductive WOp where
  | add
  | sub
  | mul
  | udiv
  | urem
  | band
  | bor
  | bxor
  | shl
  | lshr
  deriving DecidableEq, Repr, Inhabited

/-- Diagonal `x ⊙ x` simplification law (`copy x` for idempotent ops, `0` for self-inverse ops). -/
inductive SelfLaw where
  | copy
  | zero
  deriving DecidableEq, Repr

/-- `Tnum64` KnownBits absorption/disjointness decision on binary bitwise/shift operators. -/
inductive TnumCover where
  | const (v : BitVec 64)
  | copyLhs
  | copyRhs
  deriving DecidableEq, Repr

/-- Involutive unary word operators (`f (f x) = x`). -/
inductive UnaryInv where
  | bitNot
  | arithNeg
  deriving DecidableEq, Repr

/-- Right-constant structural DAG rewrite family after unit/annihilator/power-of-two checks. -/
inductive RightConstKind where
  | assocAdd
  | cancelAddSub
  | assocAndMask
  | none
  deriving DecidableEq, Repr

/-- Non-constant structural DAG rewrite family (carry-save addition vs characteristic-2 XOR involutions). -/
inductive NonConstKind where
  | carrySaveAdd
  | involutionXor
  | none
  deriving DecidableEq, Repr

/-- Binary law-table evaluation discipline after constant folding and `Tnum64` cover analysis. -/
inductive BinDispatch where
  | tnumOnly
  | tnumAndMaskStruct
  | fullRingTable
  deriving DecidableEq, Repr

/-- Structural classification of `LNIR0.PrimOp` into shared `WordAlg` families. -/
inductive Shape where
  | bin (s : ScalarTy) (wop : WOp)
  | unaryInv (s : ScalarTy) (uop : UnaryInv)
  | ternarySel (s : ScalarTy)
  | eqCmp (s : ScalarTy) (isNe : Bool)
  | other
  deriving DecidableEq, Repr

namespace WOp

/-- Embed `WOp` back into `LNIR0.PrimOp` at scalar width `s`. -/
def primOp (s : ScalarTy) : WOp → PrimOp
  | .add => .add s
  | .sub => .sub s
  | .mul => .mul s
  | .udiv => .udiv s
  | .urem => .urem s
  | .band => .band s
  | .bor => .bor s
  | .bxor => .bxor s
  | .shl => .shl s
  | .lshr => .lshr s

/-- Exact width-clamped constant folder matching `LNIR0` `evalPrimOp` total division/masked-shift semantics. -/
def evalConst (s : ScalarTy) : WOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add, ca, cb => s.clamp (ca + cb)
  | .sub, ca, cb => s.clamp (ca - cb)
  | .mul, ca, cb => s.clamp (ca * cb)
  | .udiv, ca, cb => if cb == 0#64 then 0#64 else s.clamp (ca / cb)
  | .urem, ca, cb => if cb == 0#64 then ca else s.clamp (ca % cb)
  | .band, ca, cb => s.clamp (ca &&& cb)
  | .bor, ca, cb => s.clamp (ca ||| cb)
  | .bxor, ca, cb => s.clamp (ca ^^^ cb)
  | .shl, ca, cb => s.clamp (ca <<< (cb &&& s.shiftMask64))
  | .lshr, ca, cb => s.clamp (ca >>> (cb &&& s.shiftMask64))

/-- Right identity element `u` satisfying `x ⊙ u = x` (shared by `WordPeephole` and `CongruenceDag.rightId`). -/
def rightUnit? : WOp → Option (BitVec 64)
  | .add | .sub | .bor | .bxor | .shl | .lshr => some 0#64
  | .mul | .udiv => some 1#64
  | .urem | .band => none

/-- Left identity element `u` satisfying `u ⊙ x = x`. -/
def leftUnit? : WOp → Option (BitVec 64)
  | .add | .bor | .bxor => some 0#64
  | .mul => some 1#64
  | .sub | .udiv | .urem | .band | .shl | .lshr => none

/-- Right annihilator / trivial-divisor constant `a` such that `x ⊙ a = 0` (`x * 0 = 0`, `x % 1 = 0`). -/
def rightZeroAt? : WOp → Option (BitVec 64)
  | .mul => some 0#64
  | .urem => some 1#64
  | .add | .sub | .udiv | .band | .bor | .bxor | .shl | .lshr => none

/-- Left annihilator constant `a` such that `a ⊙ x = 0` (`0 * x = 0`). -/
def leftZeroAt? : WOp → Option (BitVec 64)
  | .mul => some 0#64
  | .add | .sub | .udiv | .urem | .band | .bor | .bxor | .shl | .lshr => none

/-- Diagonal law `x ⊙ x` (shared by `WordPeephole` and `CongruenceDag.idem`). -/
def selfLaw? : WOp → Option SelfLaw
  | .band | .bor => some .copy
  | .sub | .bxor => some .zero
  | .add | .mul | .udiv | .urem | .shl | .lshr => none

/-- Associative constant-combination table under bitmask `mask`
(`(x ⊙ c₁) ⊙ c₂ = x ⊙ combine c₁ c₂`, shared by `WordPeephole` and `CongruenceDag.assocConst`). -/
def assocCombineMasked? (mask : BitVec 64) :
    WOp → Option (BitVec 64 → BitVec 64 → BitVec 64)
  | .add => some fun v1 v2 => (v1 &&& mask) + (v2 &&& mask)
  | .mul => some fun v1 v2 => (v1 &&& mask) * (v2 &&& mask)
  | .band => some fun v1 v2 => (v1 &&& mask) &&& (v2 &&& mask)
  | .bor => some fun v1 v2 => (v1 &&& mask) ||| (v2 &&& mask)
  | .bxor => some fun v1 v2 => (v1 &&& mask) ^^^ (v2 &&& mask)
  | .sub | .udiv | .urem | .shl | .lshr => none

/-- Power-of-two strength-reduction table for `x ⊙ 2^k` (`1 ≤ k < s.bits`). -/
def pow2Strength? (s : ScalarTy) (k : Nat) : WOp → Option (PrimOp × BitVec 64)
  | .mul => some (.shl s, BitVec.ofNat 64 k)
  | .udiv => some (.lshr s, BitVec.ofNat 64 k)
  | .urem => some (.band s, s.clamp ((1#64 <<< BitVec.ofNat 64 k) - 1#64))
  | .add | .sub | .band | .bor | .bxor | .shl | .lshr => none

/-- Commutative left power-of-two strength-reduction table for `2^k ⊙ x` (`1 ≤ k < s.bits`). -/
def leftPow2Strength? (s : ScalarTy) (k : Nat) : WOp → Option (PrimOp × BitVec 64)
  | .mul => some (.shl s, BitVec.ofNat 64 k)
  | .add | .sub | .udiv | .urem | .band | .bor | .bxor | .shl | .lshr => none

/-- Right-constant structural rewrite role of a `WOp`. -/
def rightConstKind : WOp → RightConstKind
  | .add => .assocAdd
  | .sub => .cancelAddSub
  | .band => .assocAndMask
  | .mul | .udiv | .urem | .bor | .bxor | .shl | .lshr => .none

/-- Non-constant structural DAG rewrite role of a `WOp`. -/
def nonConstKind : WOp → NonConstKind
  | .add => .carrySaveAdd
  | .bxor => .involutionXor
  | .sub | .mul | .udiv | .urem | .band | .bor | .shl | .lshr => .none

/-- Binary rewrite dispatch tier after `tnumCover?`. -/
def binDispatch : WOp → BinDispatch
  | .bor | .shl | .lshr => .tnumOnly
  | .band => .tnumAndMaskStruct
  | .add | .sub | .mul | .udiv | .urem | .bxor => .fullRingTable

/-- `Tnum64` KnownBits cover/saturation/unobserved-shift simplification table. -/
def tnumCover? (s : ScalarTy) (ta tb : Tnum64) : WOp → Option TnumCover
  | .band =>
    if ta.andDisjoint tb then some (.const 0#64)
    else if ta.andCovers tb then some .copyLhs
    else if tb.andCovers ta then some .copyRhs
    else none
  | .bor =>
    if ta.orSaturatesPair tb s.mask64 then some (.const s.mask64)
    else if ta.orSubsumed tb then some .copyLhs
    else if tb.orSubsumed ta then some .copyRhs
    else none
  | .shl | .lshr =>
    if tb.unobservedUnderMask s.shiftMask64 then some .copyLhs else none
  | .add | .sub | .mul | .udiv | .urem | .bxor => none

end WOp

namespace UnaryInv

def primOp (s : ScalarTy) : UnaryInv → PrimOp
  | .bitNot => .not s
  | .arithNeg => .neg s

def evalConst (s : ScalarTy) : UnaryInv → BitVec 64 → BitVec 64
  | .bitNot, ca => s.clamp (~~~ca)
  | .arithNeg, ca => s.clamp (-ca)

end UnaryInv

/-- Classify an `LNIR0.PrimOp` into its shared `WordAlg.Shape`. -/
def classify : PrimOp → Shape
  | .add s => .bin s .add
  | .sub s => .bin s .sub
  | .mul s => .bin s .mul
  | .udiv s => .bin s .udiv
  | .urem s => .bin s .urem
  | .band s => .bin s .band
  | .bor s => .bin s .bor
  | .bxor s => .bin s .bxor
  | .shl s => .bin s .shl
  | .lshr s => .bin s .lshr
  | .not s => .unaryInv s .bitNot
  | .neg s => .unaryInv s .arithNeg
  | .select s => .ternarySel s
  | .eq s => .eqCmp s false
  | .ne s => .eqCmp s true
  | _ => .other

/-- True iff `op` belongs to a `WordAlg` rewrite family. -/
def isEligibleOp (op : PrimOp) : Bool :=
  match classify op with
  | .other => false
  | _ => true

/-- Multi-width characteristic-2 Frobenius involution check: for `1 ≤ k < s.bits` with
`s.bits ≤ 2 * k`, `(I + S^k)^2 = I + S^{2k} = I` on `s.bits`-bit words (both `<<<` and `>>>`). -/
def validFrobeniusXorshift (s : ScalarTy) (k : Nat) : Bool :=
  k ≥ 1 && k < s.bits && s.bits ≤ 2 * k

end LeanNative.Transform.WordAlg
