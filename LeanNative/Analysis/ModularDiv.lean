import LeanNative.IR.Types
import LeanNative.Roadmap.Loop.Lang

/-!
# 2-Adic Hensel Multiplicative Inverses, Exact Divisibility & Magic Reciprocals
(`LeanNative.Analysis.ModularDiv`)

Width-parametric computable definitions for strength-reducing constant unsigned division,
remainder, and exact divisibility across `LNIR0` (`ScalarTy`) and `Loop.K` (`IntWidth`):

1. **2-Adic Hensel Newton–Raphson Inverse (`inv2Adic`)**:
   Starting from `x₀ = 1` (exact mod `2¹` for any odd `d`), each step `x ↦ x * (2 - d * x)`
   squares the 2-adic error `1 - d * x`. Nine steps lift `2¹ → 2⁵¹²`, covering every
   `ScalarTy` (`w ≤ 64`) and every `TargetIR.IntWidth` (`w ≤ 512`, including SIMD lane widths).
2. **Trailing-Zero Decomposition (`ctzBounded`, `ctzWidth`)**:
   Splits any `d ≠ 0` into `d = 2^k * d_odd` with `k = ctzWidth d < w` and `d_odd = d >>> k` odd,
   enabling Granlund–Montgomery exact divisibility `x % d == 0 ↔ ror(x, k) * inv2Adic(d_odd) ≤ max / d`.
3. **Two Distinct Production Compiler Consumers**:
   - `LeanNative.Transform.WordPeephole`: rewrites `(x % odd_d) == 0` / `!= 0` in `LNIR0` into
     `(x * oddInv64) ≤ (max / odd_d)` (eliminating hardware `urem`/`udiv`).
   - `LeanNative.Loop.lowerExp` (`LeanNative/Roadmap/Loop/Lower.lean`): applies `optLoopExp` before
     `LLVMFn` emission, rewriting `(e % d) == 0` / `!= 0` across **all** non-zero constants
     `d = 2^k * d_odd` (both odd and even) via rotate-right + 2-adic inverse multiplication.

Pure-kernel soundness theorems and two-sided `FALSE_GOAL` refutations live in
`LeanNative.Proofs.Passes.ModularDivMbaRules`.
-/

namespace LeanNative.Analysis.ModularDiv

open LeanNative.IR
open LeanNative.Backend.TargetIR

/-- One Hensel / Newton–Raphson quadratic lifting step `x ↦ x * (2 - d * x)` in `ℤ / 2^w ℤ`. -/
def newtonStep {w : Nat} (d x : BitVec w) : BitVec w :=
  x * (BitVec.ofNat w 2 - d * x)

/-- `n` iterations of 2-adic Hensel lifting starting from `1` (`1 - d * 1` is even for odd `d`). -/
def inv2AdicIter {w : Nat} (d : BitVec w) : Nat → BitVec w
  | 0 => BitVec.ofNat w 1
  | n + 1 => newtonStep d (inv2AdicIter d n)

/-- 2-adic multiplicative inverse of odd `d` modulo `2^w` for all `w ≤ 512` (`2^9 = 512`). -/
def inv2Adic {w : Nat} (d : BitVec w) : BitVec w :=
  inv2AdicIter d 9

/-- Bounded trailing-zero count of `n` up to `fuel` bits. -/
def ctzBounded : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 == 0 then 1 + ctzBounded fuel (n / 2) else 0

/-- Trailing zero bit count of `d : BitVec w` (`w` when `d = 0`, `< w` when `d ≠ 0`). -/
def ctzWidth {w : Nat} (d : BitVec w) : Nat :=
  if d == 0#w then w else ctzBounded w d.toNat

/-- Whether `d` (after `s.clamp`) is a non-trivial odd constant divisor (`s ≠ .i1`, `d % 2 = 1`, `d ≠ 1`). -/
def isNontrivialOddDiv64 (s : ScalarTy) (d : BitVec 64) : Bool :=
  let cd := s.clamp d
  s != .i1 && cd.toNat % 2 == 1 && cd != 1#64

/-- Clamped 64-bit container encoding of `inv2Adic (w := s.bits)` for odd `s`-word `d`. -/
def oddInv64 (s : ScalarTy) (d : BitVec 64) : BitVec 64 :=
  let dW : BitVec s.bits := BitVec.ofNat s.bits (s.clamp d).toNat
  s.clamp (BitVec.ofNat 64 (inv2Adic dW).toNat)

/-- Clamped 64-bit container encoding of the unsigned divisibility threshold `(2^s.bits - 1) / d`. -/
def oddDivBound64 (s : ScalarTy) (d : BitVec 64) : BitVec 64 :=
  s.clamp (s.mask64 / s.clamp d)

/-- Rotate-right expression in `Loop.Exp w` for `0 ≤ k < w.bits`: identity when `k = 0`,
    `(e >>> k) ||| (e <<< (w.bits - k))` when `0 < k < w.bits`. -/
def loopRotateRight {w : IntWidth} (e : LeanNative.Loop.Exp w) (k : Nat) : LeanNative.Loop.Exp w :=
  if k == 0 || k ≥ w.bits then e
  else
    .bin .or_
      (.bin .lshr e (.lit (BitVec.ofNat w.bits k)))
      (.bin .shl e (.lit (BitVec.ofNat w.bits (w.bits - k))))

/-- Rewrite a `Loop.Exp.cmp` node whose children `a', b'` have already been optimized. -/
def optLoopCmp {w : IntWidth} (op : LeanNative.Loop.CmpOp)
    (a' b' : LeanNative.Loop.Exp w) : LeanNative.Loop.Exp .i1 :=
  match op, a', b' with
  | .eq, .bin .urem x (.lit d), .lit z =>
    if d != 0#w.bits && z == 0#w.bits && 1 < w.bits then
      let k := ctzWidth d
      let dOdd := d >>> k
      let inv := inv2Adic dOdd
      let bnd := BitVec.allOnes w.bits / d
      .cmp .ule (.bin .mul (loopRotateRight x k) (.lit inv)) (.lit bnd)
    else .cmp .eq a' b'
  | .ne, .bin .urem x (.lit d), .lit z =>
    if d != 0#w.bits && z == 0#w.bits && 1 < w.bits then
      let k := ctzWidth d
      let dOdd := d >>> k
      let inv := inv2Adic dOdd
      let bnd := BitVec.allOnes w.bits / d
      .cmp .ult (.lit bnd) (.bin .mul (loopRotateRight x k) (.lit inv))
    else .cmp .ne a' b'
  | _, _, _ => .cmp op a' b'

/-- Strength-reduce constant divisibility tests `(e % d) == 0` and `(e % d) != 0` (`d ≠ 0`) across
    `Loop.Exp` for both odd and even divisors via Granlund–Montgomery rotate-right + 2-adic inverse. -/
def optLoopExp : {w : IntWidth} → LeanNative.Loop.Exp w → LeanNative.Loop.Exp w
  | _, .lit v => .lit v
  | _, .var i => .var i
  | _, .bin op a b => .bin op (optLoopExp a) (optLoopExp b)
  | _, .sel c a b => .sel (optLoopExp c) (optLoopExp a) (optLoopExp b)
  | _, .conv sg w' a => .conv sg w' (optLoopExp a)
  | _, .popcount a => .popcount (optLoopExp a)
  | _, .cmp op a b => optLoopCmp op (optLoopExp a) (optLoopExp b)

end LeanNative.Analysis.ModularDiv
