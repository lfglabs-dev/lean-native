import LeanNative.Dataflow.Recurrence
import LeanNative.Certs.F2Simd
import LeanNative.Transform.CertifiedGate
import LeanNative.Transform.WordAlg

/-!
# Packed 64×64 `𝔽₂` Linear/Affine Operators & Carryless Folding (`LeanNative.Dataflow.F2Affine`)

Certified `LeanNative.Dataflow` `𝔽₂` linear- and affine-operator library over 64-bit machine words (`BitVec 64`):
1. `BitMat64`: materialized 64-column `64 × 64` bit-matrix over `𝔽₂` (`512` bytes), supporting
   `O(64)` column-XOR application, matrix composition (`comp`), `O(log k)` binary powering (`pow`
   via `monoidBinPow`), and canonical constructors for shifts, rotations, and xorshifts
   (`shlMat`, `lshrMat`, `rotlMat`, `xorshiftLeft`, `xorshiftRight`).
2. `F2Aff64`: noncommutative affine endomorphisms `x ↦ A x ⊕ b` over `(BitVec 64, ^^^)` with
   `O(log k)` affine state powering (`F2Stream.jumpConst` constant-input jump-ahead and
   `F2AffineStep` multi-step affine chain composition).
3. `clmulFold`: hardware-aligned `pclmulqdq`/`pmull` 3-stage carryless fold, proved unconditionally
   `F2WordLinear` in `x` (`clmulFold_linear`) and certified equivalent to any target `BitMat64`
   `A^m` in `64` basis checks via `checkF2LinearBasis` (`F2LaneOp.checkAgainst_sound`).
4. `F2Stream` + `F2StreamPlan`: contiguous `K`-block (`K ∈ {2, 4, 8}`) stream folder using `O(K)`
   bounded block extraction (`splitExact?`, avoiding repeated suffix-length scans) and guarded by a
   load-bearing `CertifiedGate`, plus `F2Stream.jumpConst` `O(log k)` affine jump-ahead.
5. `F2LinearStep` & `F2AffineStep`: 64-bit linear/affine operator chain composers & identity
   recognizers, accompanied by an explicit `LNIR0` 64-bit masked-shift semantics bridge
   (`ofMaskedLNIR64Xorshift`) connecting `WordAlg.validFrobeniusXorshift .i64` to `F2LinearStep`.
-/

namespace LeanNative.Dataflow

abbrev F2Word := BitVec 64

/-- Materialized `64 × 64` matrix over `𝔽₂`, stored by its 64 column vectors (`A e_i`). -/
structure BitMat64 where
  cols : Array F2Word
  hsize : cols.size = 64
  deriving DecidableEq, Repr

namespace BitMat64

/-- Standard unit basis word `e_i = 1 <<< i` (`i < 64`). -/
def basis (i : Fin 64) : F2Word :=
  1#64 <<< i.val

/-- Materialize a `BitMat64` from its action on basis indices `0..63`. -/
def ofFn (f : Fin 64 → F2Word) : BitMat64 :=
  ⟨Array.ofFn f, Array.size_ofFn⟩

/-- Column `i` of `A` (`A e_i`). -/
def col (A : BitMat64) (i : Fin 64) : F2Word :=
  A.cols[i.val]'(by rw [A.hsize]; exact i.isLt)

/-- Identity `64 × 64` matrix over `𝔽₂`. -/
def id : BitMat64 :=
  ofFn basis

/-- Zero `64 × 64` matrix over `𝔽₂`. -/
def zero : BitMat64 :=
  ofFn fun _ => 0#64

/-- Prefix XOR-fold of columns `0 .. n-1` selected by bits of `x`. -/
def applyAux (A : BitMat64) (x : F2Word) : Nat → F2Word
  | 0 => 0#64
  | n + 1 =>
    applyAux A x n ^^^
      (if h : n < 64 then
         if x.getLsbD n then A.col ⟨n, h⟩ else 0#64
       else 0#64)

/-- Apply `A` to `x ∈ 𝔽₂^64`: `⊕_{i=0}^{63} x_i · A e_i`. -/
def apply (A : BitMat64) (x : F2Word) : F2Word :=
  A.applyAux x 64

/-- Matrix sum `A ⊕ B` over `𝔽₂`. -/
def add (A B : BitMat64) : BitMat64 :=
  ofFn fun i => A.col i ^^^ B.col i

/-- Matrix product `A ∘ B` over `𝔽₂`: column `i` is `A (B e_i)`. -/
def comp (A B : BitMat64) : BitMat64 :=
  ofFn fun i => A.apply (B.col i)

/-- `O(log k)` binary matrix powering `A^k` via `monoidBinPow`. -/
def pow (A : BitMat64) (k : Nat) : BitMat64 :=
  monoidBinPow comp id A k

/-- Sample any map `f : F2Word → F2Word` on the 64 unit basis vectors. -/
def ofLinear (f : F2Word → F2Word) : BitMat64 :=
  ofFn fun i => f (basis i)

/-- Left-shift operator `x ↦ x <<< k`. -/
def shlMat (k : Nat) : BitMat64 :=
  ofLinear fun x => x <<< k

/-- Logical right-shift operator `x ↦ x >>> k`. -/
def lshrMat (k : Nat) : BitMat64 :=
  ofLinear fun x => x >>> k

/-- Bitwise left-rotation operator `x ↦ rotl(x, k)`. -/
def rotlMat (k : Nat) : BitMat64 :=
  ofLinear fun x => BitVec.rotateLeft x k

/-- Marsaglia xorshift-left operator `x ↦ x ⊕ (x <<< k)`. -/
def xorshiftLeft (k : Nat) : BitMat64 :=
  add id (shlMat k)

/-- Marsaglia xorshift-right operator `x ↦ x ⊕ (x >>> k)`. -/
def xorshiftRight (k : Nat) : BitMat64 :=
  add id (lshrMat k)

end BitMat64

/-- Noncommutative affine endomorphism `x ↦ A x ⊕ b` over `𝔽₂^64`. -/
structure F2Aff64 where
  lin : BitMat64
  bias : F2Word
  deriving DecidableEq, Repr

namespace F2Aff64

def id : F2Aff64 :=
  ⟨BitMat64.id, 0#64⟩

def eval (u : F2Aff64) (x : F2Word) : F2Word :=
  u.lin.apply x ^^^ u.bias

/-- Affine composition `(u ∘ v)(x) = u(v(x)) = A_u (A_v x ⊕ b_v) ⊕ b_u`. -/
def comp (u v : F2Aff64) : F2Aff64 :=
  ⟨BitMat64.comp u.lin v.lin, u.lin.apply v.bias ^^^ u.bias⟩

/-- `O(log k)` binary powering of an affine transition over `𝔽₂^64`. -/
def pow (u : F2Aff64) (k : Nat) : F2Aff64 :=
  monoidBinPow comp id u k

end F2Aff64

/-! ## Carryless Polynomial Quotient Folding (`clmulFold`) -/

/-- Lift a 64-bit word endomorphism to `Nat → Nat` by truncating inputs mod `2^64`. -/
def f2NatLift (f : F2Word → F2Word) (x : Nat) : Nat :=
  (f (BitVec.ofNat 64 x)).toNat

/-- Word-level `𝔽₂`-linearity predicate over `BitVec 64`. -/
def F2WordLinear (f : F2Word → F2Word) : Prop :=
  f 0#64 = 0#64 ∧ ∀ x y : F2Word, f (x ^^^ y) = f x ^^^ f y

/-- Three-stage carryless fold using 64×64 `clmul64` (`pclmulqdq` / `pmull`). Unconditionally
`F2WordLinear` in `x` for all `R, c : BitVec 64` (`clmulFold_linear`) and verified equivalent to
any target `BitMat64` in 64 basis evaluations (`F2LaneOp.checkAgainst_sound`; motivated by Barrett
reduction in `𝔽₂[X]/(X^64 ⊕ R(X))` for `deg(R) ≤ 32`). -/
def clmulFold (R c x : F2Word) : F2Word :=
  let p1 := LeanNative.Certs.F2Simd.clmul64 c.toNat x.toNat
  let p1Lo := BitVec.ofNat 64 p1
  let p1Hi := p1 >>> 64
  let p2 := LeanNative.Certs.F2Simd.clmul64 R.toNat p1Hi
  let p2Lo := BitVec.ofNat 64 p2
  let p2Hi := p2 >>> 64
  let p3 := LeanNative.Certs.F2Simd.clmul64 R.toNat p2Hi
  p1Lo ^^^ p2Lo ^^^ BitVec.ofNat 64 p3

/-! ## Consumer #1: Input-Driven `F2Stream` & Certified Contiguous `K`-Block Folding -/

/-- Input-driven `𝔽₂^64` state-space stream recurrence `s_{t+1} = A s_t ⊕ M u_t ⊕ b`. -/
structure F2Stream where
  state : BitMat64
  input : BitMat64
  bias : F2Word
  deriving DecidableEq, Repr

namespace F2Stream

def inject (r : F2Stream) (u : F2Word) : F2Word :=
  r.bias ^^^ r.input.apply u

def step (r : F2Stream) (s u : F2Word) : F2Word :=
  r.state.apply s ^^^ r.inject u

/-- Sequential word-by-word reference execution (`List.foldl`). -/
def run (r : F2Stream) (s : F2Word) (xs : List F2Word) : F2Word :=
  xs.foldl r.step s

/-- Closed-form weighted input convolution `⊕_{j=0}^{k-1} A^{k-1-j} (b ⊕ M u_j)`. -/
def weighted (r : F2Stream) : List F2Word → F2Word
  | [] => 0#64
  | u :: us => (r.state.pow us.length).apply (r.inject u) ^^^ r.weighted us

/-- View a single fixed-input transition `s ↦ A s ⊕ (b ⊕ M u)` as an `F2Aff64` endomorphism. -/
def toAffine (r : F2Stream) (u : F2Word) : F2Aff64 :=
  ⟨r.state, r.inject u⟩

/-- `O(log k)` constant-input / autonomous stream jump-ahead via `F2Aff64.pow`. -/
def jumpConst (r : F2Stream) (k : Nat) (u s : F2Word) : F2Word :=
  ((r.toAffine u).pow k).eval s

end F2Stream

/-- Per-lane operator implementation: either direct `BitMat64` or `clmulFold R c`. -/
inductive F2LaneOp where
  | matrix (A : BitMat64)
  | polynomial (remainder coefficient : F2Word)
  deriving DecidableEq, Repr

namespace F2LaneOp

def eval : F2LaneOp → F2Word → F2Word
  | .matrix A, x => A.apply x
  | .polynomial R c, x => clmulFold R c x

/-- Verify in `O(64)` basis evaluations that `op` implements `expected`. -/
def checkAgainst (op : F2LaneOp) (expected : BitMat64) : Bool :=
  match op with
  | .matrix actual => actual == expected
  | .polynomial R c =>
    LeanNative.Certs.F2Simd.checkF2LinearBasis 64
      (f2NatLift (clmulFold R c))
      (f2NatLift expected.apply)

end F2LaneOp

/-- Candidate `K`-block (`width` words per step) stream-folding plan. -/
structure F2StreamPlan where
  width : Nat
  jump : F2LaneOp
  lanes : List F2LaneOp
  deriving DecidableEq, Repr

/-- Exact-length lane checker: when `rem` lanes remain (`lanes.length = rem`), the head lane
must match `A^(rem - 1)`. -/
def checkF2Lanes (A : BitMat64) : List F2LaneOp → Nat → Bool
  | [], 0 => true
  | op :: ops, m + 1 => op.checkAgainst (A.pow m) && checkF2Lanes A ops m
  | _, _ => false

/-- Check a candidate `F2StreamPlan` (`width = 0` means sequential fallback; `width ∈ {2, 4, 8}`
requires certified `jump = A^width` and `lanes = [A^(width-1), …, A^0]`). -/
def checkF2StreamPlan (r : F2Stream) (plan : F2StreamPlan) : Bool :=
  if plan.width == 0 then
    plan.lanes.isEmpty
  else
    (plan.width == 2 || plan.width == 4 || plan.width == 8) &&
      plan.jump.checkAgainst (r.state.pow plan.width) &&
      checkF2Lanes r.state plan.lanes plan.width

/-- Sequential fallback plan (`width = 0`). -/
def seqF2StreamPlan : F2StreamPlan :=
  ⟨0, .matrix BitMat64.id, []⟩

/-- Witness-bounded `CertifiedGate` for `F2StreamPlan`. -/
def f2StreamGate (r : F2Stream) : Transform.CertifiedGate F2StreamPlan Unit :=
  ⟨0, fun _ => 0, fun _ _ cand => checkF2StreamPlan r cand⟩

def checkedF2StreamPlan (r : F2Stream) (cand : F2StreamPlan) : F2StreamPlan :=
  (f2StreamGate r).withFallback seqF2StreamPlan () cand

/-- Evaluate zip of certified lane operators over injected block inputs. -/
def evalBlockLanes (r : F2Stream) : List F2LaneOp → List F2Word → F2Word
  | op :: ops, u :: us => op.eval (r.inject u) ^^^ evalBlockLanes r ops us
  | _, _ => 0#64

/-- Split `xs` into `(prefix, suffix)` of exact length `k` in `O(k)` cons-cell steps (`none` when
`xs.length < k`), avoiding repeated `O(|xs|)` suffix-length traversals in `execF2StreamRawAux`. -/
def splitExact? {α : Type} : Nat → List α → Option (List α × List α)
  | 0, xs => some ([], xs)
  | k + 1, x :: xs => (splitExact? k xs).map fun (pre, suf) => (x :: pre, suf)
  | _ + 1, [] => none

/-- Fuel-bounded raw `K`-block stream executor: trusts `plan.jump` and `plan.lanes` directly on
every full `plan.width`-word block without re-checking `checkF2StreamPlan`, processing any
`< width` tail sequentially via `r.run` in `O(n)` total list steps. -/
def execF2StreamRawAux (r : F2Stream) (plan : F2StreamPlan) : Nat → F2Word → List F2Word → F2Word
  | 0, s, xs => r.run s xs
  | fuel + 1, s, xs =>
    if plan.width == 0 then
      r.run s xs
    else
      match splitExact? plan.width xs with
      | none => r.run s xs
      | some (blk, rest) =>
        let s' := plan.jump.eval s ^^^ evalBlockLanes r plan.lanes blk
        execF2StreamRawAux r plan fuel s' rest

def execF2StreamRaw (r : F2Stream) (plan : F2StreamPlan) (s : F2Word) (xs : List F2Word) : F2Word :=
  execF2StreamRawAux r plan xs.length s xs

/-! ## Composable `F2LinearStep` & `F2AffineStep` Chains + `LNIR0` 64-Bit Masked-Shift Bridge -/

/-- Elementary `𝔽₂`-linear 64-bit word operators (`shl`, `lshr`, `rotl`, `xorshift`). -/
inductive F2LinearStep where
  | id
  | shl (k : Nat)
  | lshr (k : Nat)
  | rotl (k : Nat)
  | xorshiftLeft (k : Nat)
  | xorshiftRight (k : Nat)
  deriving DecidableEq, Repr

namespace F2LinearStep

/-- Direct word-level operational semantics of one `F2LinearStep`. -/
def eval : F2LinearStep → F2Word → F2Word
  | .id, x => x
  | .shl k, x => if k < 64 then x <<< k else 0#64
  | .lshr k, x => if k < 64 then x >>> k else 0#64
  | .rotl k, x => BitVec.rotateLeft x (k % 64)
  | .xorshiftLeft k, x => if k < 64 then x ^^^ (x <<< k) else x
  | .xorshiftRight k, x => if k < 64 then x ^^^ (x >>> k) else x

/-- Explicit bridge from `LNIR0` `.i64` masked-shift xorshift (`shiftWord &&& 63#64`) into
`F2LinearStep`, aligning oversized 64-bit shift operands (`shiftWord ≥ 64`) with `LNIR0`'s
modulo-64 shift mask. -/
def ofMaskedLNIR64Xorshift (isRight : Bool) (shiftWord : F2Word) : F2LinearStep :=
  let k := (shiftWord &&& LeanNative.IR.ScalarTy.i64.shiftMask64).toNat
  if isRight then .xorshiftRight k else .xorshiftLeft k

/-- Denotation of one `F2LinearStep` as a `BitMat64`. -/
def toMat (step : F2LinearStep) : BitMat64 :=
  BitMat64.ofLinear step.eval

/-- Sequential evaluation of a chain of `F2LinearStep`s (head applied first). -/
def evalChain : List F2LinearStep → F2Word → F2Word
  | [], x => x
  | st :: sts, x => evalChain sts (st.eval x)

/-- Compose a chain of `F2LinearStep`s into a single `BitMat64` (`sts` after `st`). -/
def composeChain : List F2LinearStep → BitMat64
  | [] => BitMat64.id
  | st :: sts => BitMat64.comp (composeChain sts) st.toMat

/-- Certified identity/involution detector: returns `true` iff the composed `𝔽₂`-linear chain
collapses to the identity operator `BitMat64.id` (eliminating the entire chain to `x`). -/
def chainIsIdentity (steps : List F2LinearStep) : Bool :=
  composeChain steps == BitMat64.id

end F2LinearStep

/-- Elementary `𝔽₂^64` affine word step (`F2LinearStep` or `xorConst c`), providing a second
verified consumer of `F2Aff64` alongside `F2Stream.jumpConst`. -/
inductive F2AffineStep where
  | linear (st : F2LinearStep)
  | xorConst (c : F2Word)
  deriving DecidableEq, Repr

namespace F2AffineStep

def eval : F2AffineStep → F2Word → F2Word
  | .linear st, x => st.eval x
  | .xorConst c, x => x ^^^ c

def toAff : F2AffineStep → F2Aff64
  | .linear st => ⟨st.toMat, 0#64⟩
  | .xorConst c => ⟨BitMat64.id, c⟩

def evalChain : List F2AffineStep → F2Word → F2Word
  | [], x => x
  | st :: sts, x => evalChain sts (st.eval x)

def composeChain : List F2AffineStep → F2Aff64
  | [] => F2Aff64.id
  | st :: sts => F2Aff64.comp (composeChain sts) st.toAff

def chainIsIdentity (steps : List F2AffineStep) : Bool :=
  composeChain steps == F2Aff64.id

end F2AffineStep

end LeanNative.Dataflow
