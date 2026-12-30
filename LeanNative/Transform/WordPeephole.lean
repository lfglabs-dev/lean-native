import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Analysis.AiPcc
import LeanNative.Analysis.ModularDiv
import LeanNative.Transform.WordAlg

/-!
# Pass 4: Word Peepholes (`LeanNative.Transform.WordPeephole`)

Deterministic verified default pass #4:
1. Constant folding on scalar `.word` literals.
2. Algebraic, bitwise, and strength-reduction identities across `.i1`, `.i8`, `.i16`, `.i32`, `.i64`, `.usize`:
   - `x + 0 → copy x`, `0 + x → copy x`
   - `(x + c) - c → copy x`, `(x + c1) + c2 → x + clamp (c1 + c2)`
   - `(x &&& m1) &&& m2 → x &&& clamp (m1 &&& m2)`
   - `x - 0 → copy x`, `x - x → 0`
   - `x * 1 → copy x`, `1 * x → copy x`, `x * 0 → 0`, `0 * x → 0`
   - `x / 1 → copy x`, `x % 1 → 0`
   - Power-of-2 strength reduction (`k ∈ [1, width - 1]`):
     `x * 2^k → x <<< k`, `x / 2^k → x >>> k`, `x % 2^k → x &&& (2^k - 1)`
   - `x &&& 0 → 0`, `x &&& mask → copy x`, `x &&& x → copy x`
   - `x ||| 0 → copy x`, `x ||| mask → mask`, `x ||| x → copy x`
   - `x ^^^ 0 → copy x`, `x ^^^ x → 0`, `(x ^^^ y) ^^^ y → copy x`
   - `x <<< 0 → copy x`, `x >>> 0 → copy x`
   - `~~~(~~~x) → copy x`, `-(-x) → copy x`
   - `select true t e → copy t`, `select false t e → copy e`, `select c x x → copy x`
-/

namespace LeanNative.Transform.WordPeephole

open LeanNative.IR
open LeanNative.IR.LNIR0

/-- Information tracked per SSA scalar `VarId` during word peephole rewriting. -/
inductive WordFact where
  | constWord (ty : ScalarTy) (bits : BitVec 64)
  | xorPair (ty : ScalarTy) (lhs rhs : VarId)
  | orPair (ty : ScalarTy) (lhs rhs : VarId) (t : LeanNative.Analysis.Tnum64)
  | andPair (ty : ScalarTy) (lhs rhs : VarId) (t : LeanNative.Analysis.Tnum64)
  | bitNot (ty : ScalarTy) (src : VarId)
  | arithNeg (ty : ScalarTy) (src : VarId)
  | addConst (ty : ScalarTy) (src : VarId) (c : BitVec 64)
  | andMask (ty : ScalarTy) (src : VarId) (m : BitVec 64)
  | uremOddConst (ty : ScalarTy) (src : VarId) (d : BitVec 64)
  | shlConst (ty : ScalarTy) (src : VarId) (k : Nat) (t : LeanNative.Analysis.Tnum64)
  | lshrConst (ty : ScalarTy) (src : VarId) (k : Nat) (t : LeanNative.Analysis.Tnum64)
  | deltaSwap (ty : ScalarTy) (src : VarId) (k : Nat) (m : BitVec 64)
  | tnum (ty : ScalarTy) (t : LeanNative.Analysis.Tnum64)
  deriving Repr, DecidableEq, Inhabited

abbrev WordEnv := List (VarId × WordFact)

def factSafeForDst (dst : VarId) : WordFact → Bool
  | .constWord _ _ | .tnum _ _ => true
  | .xorPair _ a b | .orPair _ a b _ | .andPair _ a b _ => dst != a && dst != b
  | .bitNot _ s => dst != s
  | .arithNeg _ s | .addConst _ s _ | .andMask _ s _ | .uremOddConst _ s _
  | .shlConst _ s _ _ | .lshrConst _ s _ _ | .deltaSwap _ s _ _ => dst != s

def eraseFact (wenv : WordEnv) (x : VarId) : WordEnv :=
  wenv.filter fun (id, f) => id != x && factSafeForDst x f

def bindFact (wenv : WordEnv) (x : VarId) (f : WordFact) : WordEnv :=
  let w1 := eraseFact wenv x
  if factSafeForDst x f then (x, f) :: w1 else w1

def lookupFact? (wenv : WordEnv) (x : VarId) : Option WordFact :=
  (wenv.find? (·.1 == x)).map Prod.snd

/-- Base KnownBits (`Tnum64`) without traversing unary complement edges. -/
def lookupBaseTnum (wenv : WordEnv) (x : VarId) (s : ScalarTy) : LeanNative.Analysis.Tnum64 :=
  match lookupFact? wenv x with
  | some (.constWord s' bv) =>
    if s == s' then .ofConst (s.clamp bv) else .topMask s.mask64
  | some (.andMask s' _ m) =>
    if s == s' then ((LeanNative.Analysis.Tnum64.topMask s.mask64).and (.ofConst (s.clamp m))).clamp s.mask64
    else .topMask s.mask64
  | some (.orPair s' _ _ t) | some (.andPair s' _ _ t)
  | some (.shlConst s' _ _ t) | some (.lshrConst s' _ _ t) | some (.tnum s' t) =>
    if s == s' then t.clamp s.mask64 else .topMask s.mask64
  | _ => .topMask s.mask64

/-- Derive multi-width KnownBits (`Tnum64`) for variable `x` at scalar width `s`
    (including 1-hop bitwise complement via `Tnum64.notMask`). -/
def lookupTnum (wenv : WordEnv) (x : VarId) (s : ScalarTy) : LeanNative.Analysis.Tnum64 :=
  match lookupFact? wenv x with
  | some (.bitNot s' src) =>
    if s == s' then (lookupBaseTnum wenv src s).notMask s.mask64 else .topMask s.mask64
  | _ => lookupBaseTnum wenv x s

def lookupConst? (wenv : WordEnv) (x : VarId) (s : ScalarTy) : Option (BitVec 64) :=
  (lookupTnum wenv x s).isConst?

def lookupAnyTnum? (wenv : WordEnv) (x : VarId) : Option (ScalarTy × LeanNative.Analysis.Tnum64) := do
  let (_, f) ← wenv.find? (·.1 == x)
  match f with
  | .constWord s bv => some (s, .ofConst (s.clamp bv))
  | .andMask s _ m =>
    some (s, ((LeanNative.Analysis.Tnum64.topMask s.mask64).and (.ofConst (s.clamp m))).clamp s.mask64)
  | .orPair s _ _ t | .andPair s _ _ t | .shlConst s _ _ t | .lshrConst s _ _ t | .tnum s t =>
    some (s, t.clamp s.mask64)
  | _ => none

def lookupAnyConst? (wenv : WordEnv) (x : VarId) : Option (ScalarTy × BitVec 64) := do
  let (s, t) ← lookupAnyTnum? wenv x
  t.isConst?.map fun c => (s, c)

/-- Exact base-2 logarithm `k` (`1 ≤ k < s.bits`) when `c` is an exact power of two `1 <<< k`. -/
def exactPow2Shift? (s : ScalarTy) (c : BitVec 64) : Option Nat :=
  let cc := s.clamp c
  let rec search : Nat → Option Nat
    | 0 => none
    | k + 1 =>
      if k ≥ 1 && k < s.bits && cc == (1#64 <<< BitVec.ofNat 64 k) then some k
      else search k
  search s.bits

/-- Width-safe disjoint shifted mask check for `deltaSwap k m` at scalar width `s`:
`1 ≤ k < s.bits`, every set bit `j` of `mc = s.clamp m` satisfies `j + k < s.bits`
(`(s.clamp (mc <<< k)) >>> k == mc`), and `mc &&& (mc <<< k) == 0#64`. -/
def validDeltaSwapMask (s : ScalarTy) (k : Nat) (m : BitVec 64) : Bool :=
  let mc := s.clamp m
  k ≥ 1 && k < s.bits && ((s.clamp (mc <<< k)) >>> k) == mc && (mc &&& (mc <<< k)) == 0#64

/-- Match Harley–Seal Carry-Save Addition `(x ^^^ y) + ((x &&& y) <<< 1)` (or commuted operand orders)
at width `s ≠ .i1`, returning `(x, y)` so `.add s [a, b]` folds to `.add s [x, y]`. -/
def matchCsaTwoAdd? (wenv : WordEnv) (s : ScalarTy) (xorVar shlVar : VarId) : Option (VarId × VarId) :=
  if s == .i1 then none
  else
    match lookupFact? wenv xorVar, lookupFact? wenv shlVar with
    | some (.xorPair sx x y), some (.shlConst ss z 1 _) =>
      if s == sx && s == ss then
        match lookupFact? wenv z with
        | some (.andPair sa u v _) =>
          if s == sa && ((u == x && v == y) || (u == y && v == x)) then some (x, y)
          else none
        | _ => none
      else none
    | _, _ => none

def matchCsaAdd? (wenv : WordEnv) (s : ScalarTy) (a b : VarId) : Option (VarId × VarId) :=
  match matchCsaTwoAdd? wenv s a b with
  | some p => some p
  | none => matchCsaTwoAdd? wenv s b a

/-- Recognize `a ^^^ b` as the final XOR `x1 ^^^ ts` of `deltaSwap k m x`:
`x1 = x ^^^ t`, `ts = t <<< k`, `t = d &&& m`, `d = (x >>> k) ^^^ x` (or `x ^^^ (x >>> k)`),
with `validDeltaSwapMask s k m = true`. -/
def matchDeltaSwapStep? (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    Option (VarId × Nat × BitVec 64) :=
  match lookupFact? wenv a, lookupFact? wenv b with
  | some (.xorPair s1 x t), some (.shlConst s2 t' k _) =>
    if s == s1 && s == s2 && t == t' then
      match lookupFact? wenv t with
      | some (.andMask s3 d m) =>
        if s == s3 && validDeltaSwapMask s k m then
          match lookupFact? wenv d with
          | some (.xorPair s4 r x') =>
            if s == s4 then
              if x' == x then
                match lookupFact? wenv r with
                | some (.lshrConst s5 x0 k0 _) =>
                  if s == s5 && x0 == x && k0 == k then some (x, k, s.clamp m) else none
                | _ => none
              else if r == x then
                match lookupFact? wenv x' with
                | some (.lshrConst s5 x0 k0 _) =>
                  if s == s5 && x0 == x && k0 == k then some (x, k, s.clamp m) else none
                | _ => none
              else none
            else none
          | _ => none
        else none
      | _ => none
    else none
  | _, _ => none

/-- When `a ^^^ b` completes `deltaSwap k m y` and `y` itself carries `WordFact.deltaSwap s x k m`,
involutive cancellation (`deltaSwap k m (deltaSwap k m x) = x`) folds the result to `copy x`. -/
def matchDeltaSwapCancel? (wenv : WordEnv) (s : ScalarTy) (a b : VarId) : Option VarId := do
  let (y, k, mc) ← matchDeltaSwapStep? wenv s a b
  match ← lookupFact? wenv y with
  | .deltaSwap sy x ky my =>
    if s == sy && k == ky && mc == s.clamp my then some x else none
  | _ => none

/-- Match one half-width Frobenius xorshift `x ⊕ (x ≪ k)` (`isRight = false`) or `x ⊕ (x ≫ k)`
(`isRight = true`) when `WordAlg.validFrobeniusXorshift s k` holds (`2 * k ≥ s.bits`). -/
def matchXorshiftHalf? (wenv : WordEnv) (s : ScalarTy) (x shVar : VarId) :
    Option (VarId × Bool × Nat) :=
  match lookupFact? wenv shVar with
  | some (.shlConst s' x' k _) =>
    if s == s' && x == x' && WordAlg.validFrobeniusXorshift s k then some (x, false, k)
    else none
  | some (.lshrConst s' x' k _) =>
    if s == s' && x == x' && WordAlg.validFrobeniusXorshift s k then some (x, true, k)
    else none
  | _ => none

def matchXorshiftPair? (wenv : WordEnv) (s : ScalarTy) (a b : VarId) :
    Option (VarId × Bool × Nat) :=
  match matchXorshiftHalf? wenv s a b with
  | some r => some r
  | none => matchXorshiftHalf? wenv s b a

/-- Cancel two consecutive identical half-width Frobenius xorshifts `(I + S^k)^2 = I` (`2k ≥ s.bits`)
across any scalar width `s` (`i8`, `i16`, `i32`, `i64`, `usize`), folding to `copy x`. -/
def matchXorshiftCancel? (wenv : WordEnv) (s : ScalarTy) (a b : VarId) : Option VarId := do
  let (y, isRight, k) ← matchXorshiftPair? wenv s a b
  match ← lookupFact? wenv y with
  | .xorPair sy u v =>
    if s == sy then
      let (x, isRight', k') ← matchXorshiftPair? wenv s u v
      if isRight == isRight' && k == k' then some x else none
    else none
  | _ => none

/-- Rewritten instruction step emitted by `rewriteOp`. -/
inductive RewrittenStep where
  | lit (l : Lit)
  | op (newOp : PrimOp) (newArgs : List VarId)
  | litThenFactOp (ty : ScalarTy) (bits : BitVec 64) (newOp : PrimOp) (src : VarId)
  | litThenOp (tmpLit : Lit) (newOp : PrimOp) (argBeforeTmp : VarId)
  | mulOddDivCmp (ty : ScalarTy) (inv bound : BitVec 64) (isNe : Bool) (src : VarId)
  deriving Repr, DecidableEq

/-- Strength-reduce `(x % odd_d) == 0` / `!= 0` (and `0 == (x % odd_d)` / `0 != (x % odd_d)`)
    into 2-adic inverse multiplication `(x * oddInv64) ≤ oddDivBound64`. -/
def rewriteOddDivZeroCmp (wenv : WordEnv) (s : ScalarTy) (isNe : Bool) (a b : VarId) :
    Option RewrittenStep :=
  match lookupFact? wenv a, lookupConst? wenv b s with
  | some (.uremOddConst s' src d), some cb =>
    if s == s' && cb == 0#64 && LeanNative.Analysis.ModularDiv.isNontrivialOddDiv64 s d then
      some (.mulOddDivCmp s (LeanNative.Analysis.ModularDiv.oddInv64 s d)
        (LeanNative.Analysis.ModularDiv.oddDivBound64 s d) isNe src)
    else none
  | _, _ =>
    match lookupConst? wenv a s, lookupFact? wenv b with
    | some ca, some (.uremOddConst s' src d) =>
      if s == s' && ca == 0#64 && LeanNative.Analysis.ModularDiv.isNontrivialOddDiv64 s d then
        some (.mulOddDivCmp s (LeanNative.Analysis.ModularDiv.oddInv64 s d)
          (LeanNative.Analysis.ModularDiv.oddDivBound64 s d) isNe src)
      else none
    | _, _ => none

/-- Right-constant structural rewrites (reassociation, demanded-bits drop, add-sub cancel)
after unit/annihilator/power-of-two table checks in `WordAlg`. -/
def rewriteRightConstStruct (wenv : WordEnv) (s : ScalarTy) (wop : WordAlg.WOp)
    (a b : VarId) (cb : BitVec 64) (fb : RewrittenStep) : RewrittenStep :=
  match wop with
  | .add =>
    match lookupFact? wenv a, wop.assocCombineMasked? s.mask64 with
    | some (.addConst t x c), some comb =>
      if s == t then .litThenFactOp s (s.clamp (comb c cb)) (.add s) x else fb
    | _, _ => fb
  | .sub =>
    match lookupFact? wenv a with
    | some (.addConst t x c) => if s == t && c == cb then .op .copy [x] else fb
    | _ => fb
  | .band =>
    match lookupFact? wenv a, wop.assocCombineMasked? s.mask64 with
    | some (.andMask t x m), some comb =>
      if s == t then .litThenFactOp s (s.clamp (comb m cb)) (.band s) x else fb
    | some (.xorPair t x y), _ =>
      if s == t && (lookupTnum wenv y s).unobservedUnderMask cb then .op (.band s) [x, b]
      else if s == t && (lookupTnum wenv x s).unobservedUnderMask cb then .op (.band s) [y, b]
      else fb
    | some (.orPair t x y _), _ =>
      if s == t && (lookupTnum wenv y s).unobservedUnderMask cb then .op (.band s) [x, b]
      else if s == t && (lookupTnum wenv x s).unobservedUnderMask cb then .op (.band s) [y, b]
      else fb
    | _, _ => fb
  | _ => fb

/-- Multi-hop structural DAG rewrites when neither operand is constant (MBA carry-add, CSA add,
`deltaSwap` involution, Frobenius `xorshift` involution, and 2-hop XOR cancellation). -/
def rewriteNonConstStruct (wenv : WordEnv) (s : ScalarTy) (wop : WordAlg.WOp)
    (a b : VarId) (fb : RewrittenStep) : RewrittenStep :=
  match wop with
  | .add =>
    match lookupFact? wenv a, lookupFact? wenv b with
    | some (.orPair s1 x1 y1 _), some (.andPair s2 x2 y2 _) =>
      if s == s1 && s == s2 && ((x1 == x2 && y1 == y2) || (x1 == y2 && y1 == x2)) then
        .op (.add s) [x1, y1]
      else fb
    | some (.andPair s1 x1 y1 _), some (.orPair s2 x2 y2 _) =>
      if s == s1 && s == s2 && ((x1 == x2 && y1 == y2) || (x1 == y2 && y1 == x2)) then
        .op (.add s) [x1, y1]
      else fb
    | _, _ =>
      match matchCsaAdd? wenv s a b with
      | some (x, y) => .op (.add s) [x, y]
      | none => fb
  | .bxor =>
    match matchDeltaSwapCancel? wenv s a b with
    | some x => .op .copy [x]
    | none =>
      match matchXorshiftCancel? wenv s a b with
      | some x => .op .copy [x]
      | none =>
        match lookupFact? wenv a with
        | some (.xorPair s' x y) =>
          if s == s' && y == b then .op .copy [x]
          else if s == s' && x == b then .op .copy [y]
          else fb
        | _ => fb
  | _ => fb

/-- Table-driven binary word rewrite powered by `WordAlg.WOp` laws (`selfLaw?`, `evalConst`,
`tnumCover?`, `rightZeroAt?`, `rightUnit?`, `pow2Strength?`, `leftZeroAt?`, `leftUnit?`). -/
def rewriteBinCore (wenv : WordEnv) (s : ScalarTy) (wop : WordAlg.WOp)
    (a b : VarId) (fb : RewrittenStep) : RewrittenStep :=
  let ta := lookupTnum wenv a s
  let tb := lookupTnum wenv b s
  match ta.isConst?, tb.isConst? with
  | some ca, some cb => .lit (.word s (wop.evalConst s ca cb))
  | ca?, cb? =>
    match wop.tnumCover? s ta tb with
    | some (.const v) => .lit (.word s v)
    | some .copyLhs => .op .copy [a]
    | some .copyRhs => .op .copy [b]
    | none =>
      match wop with
      | .bor | .shl | .lshr => fb
      | .band =>
        match cb? with
        | some cb => rewriteRightConstStruct wenv s .band a b cb fb
        | none => fb
      | _ =>
        match ca?, cb? with
        | _, some cb =>
          match wop.rightZeroAt? with
          | some z =>
            if cb == z then .lit (.word s 0#64)
            else
              match wop.rightUnit? with
              | some u =>
                if cb == u then .op .copy [a]
                else
                  match wop.pow2Strength? s 0 with
                  | some _ =>
                    match exactPow2Shift? s cb with
                    | some k =>
                      match wop.pow2Strength? s k with
                      | some (sop, litBv) => .litThenOp (.word s litBv) sop a
                      | none => rewriteRightConstStruct wenv s wop a b cb fb
                    | none => rewriteRightConstStruct wenv s wop a b cb fb
                  | none => rewriteRightConstStruct wenv s wop a b cb fb
              | none =>
                match wop.pow2Strength? s 0 with
                | some _ =>
                  match exactPow2Shift? s cb with
                  | some k =>
                    match wop.pow2Strength? s k with
                    | some (sop, litBv) => .litThenOp (.word s litBv) sop a
                    | none => rewriteRightConstStruct wenv s wop a b cb fb
                  | none => rewriteRightConstStruct wenv s wop a b cb fb
                | none => rewriteRightConstStruct wenv s wop a b cb fb
          | none =>
            match wop.rightUnit? with
            | some u =>
              if cb == u then .op .copy [a]
              else
                match wop.pow2Strength? s 0 with
                | some _ =>
                  match exactPow2Shift? s cb with
                  | some k =>
                    match wop.pow2Strength? s k with
                    | some (sop, litBv) => .litThenOp (.word s litBv) sop a
                    | none => rewriteRightConstStruct wenv s wop a b cb fb
                  | none => rewriteRightConstStruct wenv s wop a b cb fb
                | none => rewriteRightConstStruct wenv s wop a b cb fb
            | none => rewriteRightConstStruct wenv s wop a b cb fb
        | some ca, none =>
          match wop.leftZeroAt? with
          | some z =>
            if ca == z then .lit (.word s 0#64)
            else
              match wop.leftUnit? with
              | some u =>
                if ca == u then .op .copy [b]
                else
                  match wop with
                  | .mul =>
                    match exactPow2Shift? s ca with
                    | some k => .litThenOp (.word s (BitVec.ofNat 64 k)) (.shl s) b
                    | none => fb
                  | _ => fb
              | none => fb
          | none =>
            match wop.leftUnit? with
            | some u => if ca == u then .op .copy [b] else fb
            | none => fb
        | none, none => rewriteNonConstStruct wenv s wop a b fb

def rewriteBinAlg (wenv : WordEnv) (s : ScalarTy) (wop : WordAlg.WOp)
    (a b : VarId) (fb : RewrittenStep) : RewrittenStep :=
  match wop.selfLaw? with
  | some .zero => if a == b then .lit (.word s 0#64) else rewriteBinCore wenv s wop a b fb
  | some .copy => if a == b then .op .copy [a] else rewriteBinCore wenv s wop a b fb
  | none => rewriteBinCore wenv s wop a b fb

/-- Table-driven involutive unary word rewrite (`WordAlg.UnaryInv`). -/
def rewriteUnaryInvAlg (wenv : WordEnv) (s : ScalarTy) (uop : WordAlg.UnaryInv)
    (a : VarId) (fb : RewrittenStep) : RewrittenStep :=
  match lookupConst? wenv a s with
  | some ca => .lit (.word s (uop.evalConst s ca))
  | none =>
    match uop, lookupFact? wenv a with
    | .bitNot, some (.bitNot s' x) => if s == s' then .op .copy [x] else fb
    | .arithNeg, some (.arithNeg s' x) => if s == s' then .op .copy [x] else fb
    | _, _ => fb

/-- `Tnum64`-driven `select` peephole. -/
def rewriteSelectAlg (wenv : WordEnv) (c t e : VarId) (fb : RewrittenStep) : RewrittenStep :=
  if t == e then .op .copy [t]
  else
    match lookupAnyTnum? wenv c with
    | some (_, tc) =>
      if tc.minVal > 0 then .op .copy [t]
      else if tc.maxVal == 0 then .op .copy [e]
      else fb
    | none => fb

/-- Pure word-level algebraic & bitwise peephole dispatcher driven by `WordAlg.classify`. -/
def rewriteOp (wenv : WordEnv) (op : PrimOp) (args : List VarId) : RewrittenStep :=
  let fb := RewrittenStep.op op args
  match WordAlg.classify op, args with
  | .bin s wop, [a, b] => rewriteBinAlg wenv s wop a b fb
  | .unaryInv s uop, [a] => rewriteUnaryInvAlg wenv s uop a fb
  | .ternarySel _, [c, t, e] => rewriteSelectAlg wenv c t e fb
  | .eqCmp s isNe, [a, b] => (rewriteOddDivZeroCmp wenv s isNe a b).getD fb
  | _, _ => fb

def opFacts (wenv : WordEnv) (dst : VarId) (op : PrimOp) (args : List VarId) : WordEnv :=
  match op, args with
  | .copy, [src] =>
    if dst == src then wenv
    else
      match lookupFact? wenv src with
      | some f => bindFact wenv dst f
      | none => eraseFact wenv dst
  | .bxor s, [a, b] => bindFact wenv dst (.xorPair s a b)
  | .not s, [a] => bindFact wenv dst (.bitNot s a)
  | .neg s, [a] => bindFact wenv dst (.arithNeg s a)
  | _, _ => eraseFact wenv dst

def wordOpFacts (wenv : WordEnv) (dst : VarId) (op : PrimOp) (args : List VarId) : WordEnv :=
  match op, args with
  | .add s, [a, b] =>
    match lookupConst? wenv b s with
    | some c => bindFact wenv dst (.addConst s a c)
    | none => eraseFact wenv dst
  | .band s, [a, b] =>
    match lookupConst? wenv b s with
    | some m => bindFact wenv dst (.andMask s a m)
    | none =>
      let t := ((lookupTnum wenv a s).and (lookupTnum wenv b s)).clamp s.mask64
      if dst != a && dst != b then bindFact wenv dst (.andPair s a b t)
      else bindFact wenv dst (.tnum s t)
  | .urem s, [a, b] =>
    match lookupConst? wenv b s with
    | some cb =>
      if LeanNative.Analysis.ModularDiv.isNontrivialOddDiv64 s cb then
        bindFact wenv dst (.uremOddConst s a cb)
      else eraseFact wenv dst
    | none => eraseFact wenv dst
  | .bor s, [a, b] =>
    let t := ((lookupTnum wenv a s).or (lookupTnum wenv b s)).clamp s.mask64
    if dst != a && dst != b then bindFact wenv dst (.orPair s a b t)
    else bindFact wenv dst (.tnum s t)
  | .lshr s, [a, b] =>
    match lookupConst? wenv b s with
    | some cb =>
      let k := (cb &&& s.shiftMask64).toNat
      let t := ((lookupTnum wenv a s).lshrConst k).clamp s.mask64
      if dst != a && k ≥ 1 && k < s.bits then bindFact wenv dst (.lshrConst s a k t)
      else bindFact wenv dst (.tnum s t)
    | none => eraseFact wenv dst
  | .shl s, [a, b] =>
    match lookupConst? wenv b s with
    | some cb =>
      let k := (cb &&& s.shiftMask64).toNat
      let t := (lookupTnum wenv a s).shlConst s.mask64 k
      if dst != a && k ≥ 1 && k < s.bits then bindFact wenv dst (.shlConst s a k t)
      else bindFact wenv dst (.tnum s t)
    | none => eraseFact wenv dst
  | .bxor s, [a, b] =>
    match matchDeltaSwapStep? wenv s a b with
    | some (x, k, mc) => bindFact wenv dst (.deltaSwap s x k mc)
    | none => opFacts wenv dst op args
  | _, _ => opFacts wenv dst op args

mutual

def peepholeAlt (wenv : WordEnv) (nextVar : Nat) : Alt Code → Alt Code × Nat
  | .ctorAlt tag ob sb body =>
    let w' := (ob ++ sb.map Prod.fst).foldl eraseFact wenv
    let (b', nv') := peepholeCode w' nextVar body
    (.ctorAlt tag ob sb b', nv')
  | .litAlt l body =>
    let (b', nv') := peepholeCode wenv nextVar body
    (.litAlt l b', nv')

def peepholeAltList (wenv : WordEnv) (nextVar : Nat) : List (Alt Code) → List (Alt Code) × Nat
  | [] => ([], nextVar)
  | a :: rest =>
    let (a', nv1) := peepholeAlt wenv nextVar a
    let (rest', nv2) := peepholeAltList wenv nv1 rest
    (a' :: rest', nv2)

def peepholeOpt (wenv : WordEnv) (nextVar : Nat) : Option Code → Option Code × Nat
  | none => (none, nextVar)
  | some d =>
    let (d', nv') := peepholeCode wenv nextVar d
    (some d', nv')

/-- Traverse `LNIR0.Code` applying word peepholes, allocating fresh temporaries above `nextVar` for strength reduction and reassociation. -/
def peepholeCode (wenv : WordEnv) (nextVar : Nat) : Code → Code × Nat
  | .letLit dst ty lit k =>
    let wenv' :=
      match lit with
      | .word s bv => bindFact wenv dst (.constWord s (s.clamp bv))
      | _ => eraseFact wenv dst
    let (k', nv') := peepholeCode wenv' nextVar k
    (.letLit dst ty lit k', nv')
  | .letOp dst ty op args k =>
    match rewriteOp wenv op args with
    | .lit (.word s bv) =>
      let wenv' := bindFact wenv dst (.constWord s (s.clamp bv))
      let (k', nv') := peepholeCode wenv' nextVar k
      (.letLit dst ty (.word s (s.clamp bv)) k', nv')
    | .lit l =>
      let (k', nv') := peepholeCode (eraseFact wenv dst) nextVar k
      (.letLit dst ty l k', nv')
    | .litThenOp (.word s bv) newOp lhs =>
      let tmp := nextVar
      let wenv1 := bindFact wenv tmp (.constWord s (s.clamp bv))
      let wenv2 := eraseFact wenv1 dst
      let (k', nv') := peepholeCode wenv2 (nextVar + 1) k
      (.letLit tmp (.scalar s) (.word s (s.clamp bv))
        (.letOp dst ty newOp [lhs, tmp] k'), nv')
    | .litThenOp l newOp lhs =>
      let tmp := nextVar
      let (k', nv') := peepholeCode (eraseFact wenv dst) (nextVar + 1) k
      (.letLit tmp ty l (.letOp dst ty newOp [lhs, tmp] k'), nv')
    | .litThenFactOp s bv newOp src =>
      -- The fact's source can differ from both original operands.
      let tmp := max nextVar (src + 1)
      let wenv1 := bindFact wenv tmp (.constWord s (s.clamp bv))
      let wenv2 := wordOpFacts wenv1 dst newOp [src, tmp]
      let (k', nv') := peepholeCode wenv2 (tmp + 1) k
      (.letLit tmp (.scalar s) (.word s (s.clamp bv))
        (.letOp dst ty newOp [src, tmp] k'), nv')
    | .mulOddDivCmp s inv bnd isNe src =>
      let tInv := max nextVar (src + 1)
      let tProd := tInv + 1
      let tBnd := tInv + 2
      let w1 := eraseFact wenv tInv
      let w2 := eraseFact w1 tProd
      let w3 := eraseFact w2 tBnd
      let w4 := eraseFact w3 dst
      let (k', nv') := peepholeCode w4 (tInv + 3) k
      let cmpCode :=
        if isNe then .letOp dst ty (.ult s) [tBnd, tProd] k'
        else .letOp dst ty (.ule s) [tProd, tBnd] k'
      (.letLit tInv (.scalar s) (.word s (s.clamp inv))
        (.letOp tProd (.scalar s) (.mul s) [src, tInv]
          (.letLit tBnd (.scalar s) (.word s (s.clamp bnd)) cmpCode)), nv')
    | .op newOp newArgs =>
      let (k', nv') := peepholeCode (wordOpFacts wenv dst newOp newArgs) nextVar k
      (.letOp dst ty newOp newArgs k', nv')
  | .alloc dst tag objs scs k =>
    let (k', nv') := peepholeCode (eraseFact wenv dst) nextVar k
    (.alloc dst tag objs scs k', nv')
  | .reuse dst slot tag objs scs k =>
    let (k', nv') := peepholeCode (eraseFact (eraseFact wenv slot) dst) nextVar k
    (.reuse dst slot tag objs scs k', nv')
  | .rcInc src n k =>
    let (k', nv') := peepholeCode wenv nextVar k
    (.rcInc src n k', nv')
  | .rcDec src n k =>
    let (k', nv') := peepholeCode (eraseFact wenv src) nextVar k
    (.rcDec src n k', nv')
  | .call dst ty fn args k =>
    let (k', nv') := peepholeCode (eraseFact wenv dst) nextVar k
    (.call dst ty fn args k', nv')
  | .cases scrut alts def? =>
    let (alts', nv1) := peepholeAltList wenv nextVar alts
    let (def', nv2) := peepholeOpt wenv nv1 def?
    (.cases scrut alts' def', nv2)
  | .jp id params body k =>
    let wBody := params.foldl (fun acc p => eraseFact acc p.id) wenv
    let (b', nv1) := peepholeCode wBody nextVar body
    let (k', nv2) := peepholeCode wenv nv1 k
    (.jp id params b' k', nv2)
  | .jmp id args =>
    (.jmp id args, nextVar)
  | .guard cond fast ref =>
    let (f', nv1) := peepholeCode wenv nextVar fast
    let (r', nv2) := peepholeCode wenv nv1 ref
    (.guard cond f' r', nv2)
  | .ret src => (.ret src, nextVar)
  | .unreachable => (.unreachable, nextVar)

end

def runDecl (d : Decl) : Decl :=
  let (body', _) := peepholeCode [] (d.maxVar + 1) d.body
  { d with body := body' }

def runModule (m : Module) : Module :=
  { m with decls := m.decls.map runDecl }

end LeanNative.Transform.WordPeephole
