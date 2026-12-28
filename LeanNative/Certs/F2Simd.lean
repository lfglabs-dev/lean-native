import LeanNative.Semantics.HeapAndPrim

/-!
# F2-Linear & Lane-Basis Wide-SIMD Certificates (`LeanNative.Certs.F2Simd`)

Executable checkers whose soundness (`LeanNative.Proofs.Passes.F2SimdProofs`) reduces wide-SIMD
equivalence to small finite evaluations instead of 256/512-bit bit-blasting:
1. `checkUniformSimdLanes`: a lane-uniform kernel is checked on the `2 ^ w` single-lane inputs.
2. `checkF2LinearBasis`: F2-linear maps are checked on the `inBits` unit vectors `1 <<< k`.
3. Models: `clmulNat` carryless multiply, `pshufb128` / `pshufb256` (`vpshufb`), and split-nibble
   GF(2^8) constant multiply via two 16-byte lookup tables.
4. Scalar references `clmulEvalPrimSpec`, `shufbEvalPrimSpec` and `gf256EvalRef` use
   `evalPrimOp` (`.bxor`, `.shl`, `.lshr`, `.band`, `.sub`, `.eq`) for scalar arithmetic.
   Natural numbers encode lane extraction and packing across scalar word boundaries.
-/

namespace LeanNative.Certs.F2Simd

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

/-- All-ones mask of a `w`-bit lane. -/
def laneMask (w : Nat) : Nat := (1 <<< w) - 1

/-- Lane `i` of the packed vector `vec` with `w`-bit lanes. -/
def getLane (w vec i : Nat) : Nat := (vec >>> (i * w)) &&& laneMask w

/-- Pack `n` lanes `lane 0, …, lane (n-1)` (lane `0` lowest) by XOR of shifted lanes. -/
def packLanes (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, lane => lane 0 ^^^ (packLanes w n (fun i => lane (i + 1)) <<< w)

/-- Apply the single-lane kernel `f` to each of the `n` lanes of `vec`. -/
def mapLanes (w n : Nat) (f : Nat → Nat) (vec : Nat) : Nat :=
  packLanes w n fun i => f (getLane w vec i)

/-- Apply the binary single-lane kernel `f` lane-wise to `a` and `b`. -/
def zipLanes (w n : Nat) (f : Nat → Nat → Nat) (a b : Nat) : Nat :=
  packLanes w n fun i => f (getLane w a i) (getLane w b i)

/-- Exhaustive check that `f` and `g` agree on every input `< bound`. -/
def checkBoundedUnary (bound : Nat) (f g : Nat → Nat) : Bool :=
  (List.range bound).all fun x => f x == g x

/-- Lane-uniform SIMD check: compare the single-lane kernels on all `2 ^ w` lane values. -/
def checkUniformSimdLanes (w : Nat) (f g : Nat → Nat) : Bool := checkBoundedUnary (2 ^ w) f g

/-- `f` is additive over F2 (`^^^`) on all naturals. -/
def IsF2Linear (f : Nat → Nat) : Prop := f 0 = 0 ∧ ∀ a b, f (a ^^^ b) = f a ^^^ f b

/-- Compare `f` and `g` on the unit vectors `1 <<< k`, `k < inBits`. -/
def checkF2LinearBasis (inBits : Nat) (f g : Nat → Nat) : Bool :=
  (List.range inBits).all fun k => f (1 <<< k) == g (1 <<< k)

/-- Bilinear basis check: `inA * inB` evaluations on pairs of unit vectors. -/
def checkF2BilinearBasis (inA inB : Nat) (f g : Nat → Nat → Nat) : Bool :=
  (List.range inA).all fun i => checkF2LinearBasis inB (f (1 <<< i)) (g (1 <<< i))

/-! ## Carryless multiplication -/

/-- Carryless product of `a` with the low `n` bits of `b` (GMP `Nat.xor` / `Nat.shiftLeft`). -/
def clmulNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => clmulNat n a b ^^^ (if b.testBit n then a <<< n else 0)

/-- 64-bit `pclmulqdq` model. -/
def clmul64 (a b : Nat) : Nat := clmulNat 64 a b

/-- Horner reference: consume `b` from its low bit, shifting the partial product. -/
def clmulHorner : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if b.testBit 0 then a else 0) ^^^ (clmulHorner n a (b >>> 1) <<< 1)

/-! ## `vpshufb` byte shuffles -/

/-- Output byte `i` of `vpshufb`: zero if control bit 7 is set, else a byte of the same 128-bit lane. -/
def shufbByte (data ctrl i : Nat) : Nat :=
  let c := getLane 8 ctrl i
  if c &&& 0x80 = 0 then getLane 8 data (i / 16 * 16 + (c &&& 0x0F)) else 0

/-- SSSE3 128-bit `pshufb`. -/
def pshufb128 (data ctrl : Nat) : Nat := packLanes 8 16 (shufbByte data ctrl)

/-- AVX2 256-bit `vpshufb` (two independent 128-bit half-lanes). -/
def pshufb256 (data ctrl : Nat) : Nat := packLanes 8 32 (shufbByte data ctrl)

/-! ## GF(2^8) -/

/-- Multiply by `x` modulo the AES polynomial `0x11b`. -/
def xtime (a : Nat) : Nat := if a &&& 0x80 = 0 then a <<< 1 else (a <<< 1) ^^^ 0x11b

/-- Russian-peasant GF(2^8) product over the low `n` bits of `b`. -/
def gfMulAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if b.testBit 0 then a else 0) ^^^ gfMulAux n (xtime a) (b >>> 1)

/-- Polynomial GF(2^8) multiply `c • x` modulo `0x11b`. -/
def gfMul (c x : Nat) : Nat := gfMulAux 8 x c

/-- Split-nibble lookup of one byte: `loTbl[byte & 0xF] ^ hiTbl[byte >> 4]` (16-byte tables). -/
def splitNibbleByte (loTbl hiTbl byte : Nat) : Nat :=
  getLane 8 loTbl (byte &&& 0x0F) ^^^ getLane 8 hiTbl ((byte >>> 4) &&& 0x0F)

/-- Split-nibble GF(2^8) SIMD constant multiply over `numBytes` bytes (two `pshufb` lookups). -/
def gf256SplitNibbleSimd (numBytes loTbl hiTbl x : Nat) : Nat :=
  mapLanes 8 numBytes (splitNibbleByte loTbl hiTbl) x

/-- Split-nibble tables for `0x03 • x`: `gfLo3[i] = 3 • i`, `gfHi3[i] = 3 • (i << 4)`. -/
def gfLo3 : Nat := 0x111217141d1e1b18090a0f0c05060300
def gfHi3 : Nat := 0x0b3b6b5bcbfbab9b90a0f0c050603000

/-- Split-nibble tables for `0x09 • x` (AES `InvMixColumns`). -/
def gfLo9 : Nat := 0x777e656c535a41483f362d241b120900
def gfHi9 : Nat := 0x31a10a9a47d77cecdd4de676ab3b9000

/-! ## Concrete 256-bit schedule -/

/-- `vpshufb` control swapping the two 64-bit halves of each 128-bit lane. -/
def swapCtrl : Nat := packLanes 8 32 fun i => (i % 16 + 8) % 16

/-- Mask selecting the low 64-bit half of both 128-bit lanes. -/
def halfMask : Nat := (1 <<< 64) - 1 + (((1 <<< 64) - 1) <<< 128)

/-- Shift/mask reference for the half swap (a `vpshufd`-style schedule, no table lookup). -/
def swapRef (d : Nat) : Nat := ((d &&& halfMask) <<< 64) ^^^ ((d >>> 64) &&& halfMask)

/-! ## Validated byte-shuffle kernels

A legal control byte is an index `0..15` inside its 128-bit lane or has bit 7 set (zero-mask);
any other control is rejected before a byte moves. -/

/-- One control byte is a zero-mask (`bit 7`) or selects a byte of its own 16-byte lane. -/
def validShufByte (c : Nat) : Bool := c &&& 0x80 != 0 || (c &&& 0x0F) = c

/-- Every byte lane of a `numBytes`-byte control is a legal shuffle index. -/
def checkShuffleCtrl (numBytes ctrl : Nat) : Bool :=
  (List.range numBytes).all fun i => validShufByte (getLane 8 ctrl i)

/-- `pshufb128` after the control check. `none` when any lane is out of range. -/
def pshufb128Checked (data ctrl : Nat) : Option Nat :=
  if checkShuffleCtrl 16 ctrl then some (pshufb128 data ctrl) else none

/-- `pshufb256` after the control check. -/
def pshufb256Checked (data ctrl : Nat) : Option Nat :=
  if checkShuffleCtrl 32 ctrl then some (pshufb256 data ctrl) else none

/-- Reverse the 16 bytes of one 128-bit lane (`i` maps to `15 - i`).
Each entry is masked to a byte: `packLanes` does not mask, and `15 - i` for `i > 15`
would otherwise spill into the next lane. -/
def byteRevCtrl128 : Nat := packLanes 8 16 fun i => (15 - i) &&& 0xFF

/-- Reverse the bytes inside each 128-bit half of a 256-bit vector.
`vpshufb` indexes a byte of the current 16-byte lane, so every control byte is `15 - (i % 16)`. -/
def byteRevCtrl256 : Nat := packLanes 8 32 fun i => (15 - i % 16) &&& 0xFF

/-- Concrete 128-bit byte-reverse kernel. -/
def byteRev128 (data : Nat) : Nat := pshufb128 data byteRevCtrl128

/-- Concrete 256-bit per-lane byte-reverse kernel. -/
def byteRev256 (data : Nat) : Nat := pshufb256 data byteRevCtrl256

/-- Scalar reference: byte `i` of a lane comes from byte `15 - (i % 16)` of the same lane. -/
def byteRevRef (numLanes data : Nat) : Nat :=
  packLanes 8 (16 * numLanes) fun i =>
    getLane 8 data (i / 16 * 16 + (15 - i % 16))

/-- Broadcast byte `0` of each 128-bit lane across that lane (a `pshufb` splat). -/
def byteBroadcastCtrl128 : Nat := packLanes 8 16 fun _ => 0

/-- Broadcast byte `0` of each 128-bit half across that half.
Every control byte is `0`; `shufbByte` adds the 16-byte lane base. -/
def byteBroadcastCtrl256 : Nat := packLanes 8 32 fun _ => 0

def byteBroadcast128 (data : Nat) : Nat := pshufb128 data byteBroadcastCtrl128

def byteBroadcast256 (data : Nat) : Nat := pshufb256 data byteBroadcastCtrl256

/-- Scalar reference: every byte of a lane equals byte `0` of that lane. -/
def byteBroadcastRef (numLanes data : Nat) : Nat :=
  packLanes 8 (16 * numLanes) fun i => getLane 8 data (i / 16 * 16)

/-! ## Lane-wise carryless multiply

`clmul64` is one 64-bit product. The kernels below apply it lane-wise, matching a
`pclmulqdq` lowering that never mixes adjacent lanes, and a CRC-style fold that feeds
the high half of one product into the next lane. -/

/-- 128-bit `pclmulqdq`: one carryless product of the two 64-bit lanes, low half in lane `0`. -/
def clmul128LanePair (a b : Nat) : Nat := clmul64 (getLane 64 a 0) (getLane 64 b 0)

/-- Scalar reference for `clmul128LanePair`: the Horner product of the low lanes. -/
def clmul128LanePairRef (a b : Nat) : Nat :=
  clmulHorner 64 (getLane 64 a 0) (getLane 64 b 0)

/-- 256-bit `vpclmulqdq` on the even quadwords: the 128-bit product of quadword `0` fills
bits `0..127` and that of quadword `2` fills bits `128..255`. No product crosses a lane. -/
def clmul256EvenLanes (a b : Nat) : Nat :=
  (clmul64 (getLane 64 a 0) (getLane 64 b 0) &&& laneMask 128) ^^^
    ((clmul64 (getLane 64 a 2) (getLane 64 b 2) &&& laneMask 128) <<< 128)

/-- Scalar reference: per 128-bit lane, the Horner product of its low quadwords. -/
def clmul256EvenLanesRef (a b : Nat) : Nat :=
  packLanes 128 2 fun i =>
    clmulHorner 64 (getLane 64 (getLane 128 a i) 0) (getLane 64 (getLane 128 b i) 0) &&&
      laneMask 128

/-- One CRC-GF2 fold step: the high 64 bits of `clmul64 lo hi` become the next fold word. -/
def crcGf2FoldStep (lo hi : Nat) : Nat := clmul64 lo hi >>> 64

/-- Scalar reference for the fold step. -/
def crcGf2FoldStepRef (lo hi : Nat) : Nat := clmulHorner 64 lo hi >>> 64

/-- 128-bit fold: fold lane `0` against lane `1`, result in the low 64 bits. -/
def crcGf2Fold128 (a : Nat) : Nat := crcGf2FoldStep (getLane 64 a 0) (getLane 64 a 1)

/-- Scalar reference for `crcGf2Fold128`. -/
def crcGf2Fold128Ref (a : Nat) : Nat := crcGf2FoldStepRef (getLane 64 a 0) (getLane 64 a 1)

/-! ## GF(2^8) split-nibble kernels at 128 and 256 bits -/

/-- 16-byte split-nibble multiply by `0x03`. -/
def gf256SplitNibble128Mul3 (x : Nat) : Nat := gf256SplitNibbleSimd 16 gfLo3 gfHi3 x

/-- 16-byte split-nibble multiply by `0x09`. -/
def gf256SplitNibble128Mul9 (x : Nat) : Nat := gf256SplitNibbleSimd 16 gfLo9 gfHi9 x

/-- 32-byte split-nibble multiply by `0x03` (the 256-bit kernel). -/
def gf256SplitNibble256Mul3 (x : Nat) : Nat := gf256SplitNibbleSimd 32 gfLo3 gfHi3 x

/-- 32-byte split-nibble multiply by `0x09` (the 256-bit kernel). -/
def gf256SplitNibble256Mul9 (x : Nat) : Nat := gf256SplitNibbleSimd 32 gfLo9 gfHi9 x

/-- Arithmetic intermediate for the split-nibble table certificates. -/
def gf256ByteRef (c numBytes x : Nat) : Nat := mapLanes 8 numBytes (gfMul c) x

/-! ## Scalar `evalPrimOp` references

`LNIR0` has no carryless-multiply opcode and no 128-bit word. Each product takes
two scalar inputs and computes both output words. The even-lane schedule reads
quadwords 0 and 2. Shuffle byte indices are relative to their own 128-bit lane. -/

/-- One scalar word, clamped to `ty`. -/
def primWord (ty : ScalarTy) (n : Nat) : Val := .word ty (ty.clamp (BitVec.ofNat 64 n))

/-- `evalPrimOp op` on two words of `ty`. `none` unless the op returns a word. -/
def primBin (op : PrimOp) (ty : ScalarTy) (a b : Nat) : Option Nat :=
  match evalPrimOp op [primWord ty a, primWord ty b] {} with
  | some (.word _ r) => some r.toNat
  | _ => none

/-- `evalPrimOp (.bxor ty) a b`. -/
def primBxor (ty : ScalarTy) (a b : Nat) : Option Nat := primBin (.bxor ty) ty a b

/-- `evalPrimOp (.band ty) a b`. -/
def primBand (ty : ScalarTy) (a b : Nat) : Option Nat := primBin (.band ty) ty a b

/-- `evalPrimOp (.shl ty) a k`. Amounts are masked by `evalPrimOp` with `ty.shiftMask64`. -/
def primShl (ty : ScalarTy) (a k : Nat) : Option Nat := primBin (.shl ty) ty a k

/-- `evalPrimOp (.lshr ty) a k`. -/
def primLshr (ty : ScalarTy) (a k : Nat) : Option Nat := primBin (.lshr ty) ty a k

/-- The i8 shift discards bit 8, leaving just the low byte of the AES
polynomial to XOR in when the original high bit was set. -/
def gf256EvalXtime (x : Nat) : Option Nat := do
  let high ← primBand .i8 x 0x80
  let shifted ← primShl .i8 x 1
  primBxor .i8 shifted (if high = 0 then 0 else 0x1b)

/-- Scalar addition chains for 3 = 2 + 1 and 9 = 8 + 1 in the polynomial basis. -/
def gf256EvalPrimByte (c x : Nat) : Option Nat := do
  let twice ← gf256EvalXtime x
  match c with
  | 3 => primBxor .i8 x twice
  | 9 => primBxor .i8 x (← gf256EvalXtime (← gf256EvalXtime twice))
  | _ => none

/-- Pack scalar results low byte first, propagating failure from any lane. -/
def gf256EvalRef (c numBytes x : Nat) : Option Nat :=
  go numBytes 0
where
  go : Nat → Nat → Option Nat
    | 0, _ => some 0
    | n + 1, i => do
      let byte ← gf256EvalPrimByte c (getLane 8 x i)
      let rest ← go n (i + 1)
      pure (byte ^^^ (rest <<< 8))

/-- `1` when `evalPrimOp (.eq .i64)` holds, `0` otherwise. -/
def primEq1 (a b : Nat) : Option Nat :=
  match evalPrimOp (.eq .i64) [primWord .i64 a, primWord .i64 b] {} with
  | some (.word _ r) => some r.toNat
  | _ => none

/-- `0 - bit` via `evalPrimOp (.sub .i64)`. For `bit ∈ {0,1}` this is `0` or all-ones. -/
def primMaskOfBit (bit : Nat) : Option Nat :=
  match evalPrimOp (.sub .i64) [primWord .i64 0, primWord .i64 bit] {} with
  | some (.word _ r) => some r.toNat
  | _ => none

/-- Low word of a shifted multiplicand. -/
def clmulPlacedLo (src sh : Nat) : Option Nat := primShl .i64 src sh

/-- Shift zero contributes no high bits. Avoid the masked shift by 64. -/
def clmulPlacedHi (src sh : Nat) : Option Nat := do
  let isZero ← primEq1 sh 0
  if isZero = 1 then pure 0 else primLshr .i64 src (64 - sh)

/-- Gate `placed` by bit `b[bitIdx]`, both through `evalPrimOp`. -/
def clmulGate (placed b bitIdx : Nat) : Option Nat := do
  let bitOn ← primBand .i64 (← primLshr .i64 b bitIdx) 1
  let mask ← primMaskOfBit bitOn
  primBand .i64 placed mask

/-- One low-half bit of a 64×64 carryless product. `bit < 64`. `src` is the
multiplicand of this product: lane `0`, or lane `1`/`2`/`3` when the caller indexed it. -/
def clmulEvalStepLo (src b bit acc : Nat) : Option Nat := do
  primBxor .i64 acc (← clmulGate (← clmulPlacedLo src bit) b bit)

/-- High word contribution of multiplier bit `bit`. -/
def clmulEvalStepHi (src b bit acc : Nat) : Option Nat := do
  primBxor .i64 acc (← clmulGate (← clmulPlacedHi src bit) b bit)

/-- Fold the low words for multiplier bits n-1 down to zero. -/
def clmulEvalGoLo (src b : Nat) : Nat → Nat → Option Nat
  | 0, acc => some acc
  | n + 1, acc => do
    clmulEvalGoLo src b n (← clmulEvalStepLo src b n acc)

/-- Fold the corresponding high words in the same order. -/
def clmulEvalGoHi (src b : Nat) : Nat → Nat → Option Nat
  | 0, acc => some acc
  | n + 1, acc => do
    clmulEvalGoHi src b n (← clmulEvalStepHi src b n acc)

/-- Scalar `evalPrimOp` spec of one 64×64 carryless product, packed in 128 bits.
Low half in bits `0..63`, high half in bits `64..127`. -/
def clmulEvalPrimSpec (a b : Nat) : Option Nat := do
  let lo ← clmulEvalGoLo a b 64 0
  let hi ← clmulEvalGoHi a b 64 0
  pure (lo ^^^ (hi <<< 64))

/-- Low 64 bits of `clmulEvalPrimSpec`. -/
def clmulEvalPrimLo (a b : Nat) : Option Nat := clmulEvalGoLo a b 64 0

/-- High 64 bits of `clmulEvalPrimSpec`. -/
def clmulEvalPrimHi (a b : Nat) : Option Nat := clmulEvalGoHi a b 64 0

/-- One `vpshufb` output byte from `evalPrimOp` on output index `i`.

The control byte is lane `i` (`getLane 8 ctrl i`). Bit 7 (`.band 0x80`, `.eq 0`)
zeroes the output. Otherwise the source is lane `16 * (i / 16) + (ctrl &&& 0x0F)`
of `data`: the 128-bit lane that contains `i`, not lane `0` of the wide vector. -/
def shufbEvalPrimByte (data ctrl i : Nat) : Option Nat := do
  let c := getLane 8 ctrl i
  let live ← primEq1 (← primBand .i8 c 0x80) 0
  let idx ← primBand .i8 c 0x0F
  let src := getLane 8 data (i / 16 * 16 + idx)
  primBand .i8 src ((← primMaskOfBit live) % 256)

/-- Scalar `evalPrimOp` spec of a `numBytes`-byte `vpshufb` (`16` or `32`).
With n + 1 bytes left, the next index is numBytes - (n + 1). -/
def shufbEvalPrimSpec (numBytes data ctrl : Nat) : Option Nat :=
  go numBytes
where
  go : Nat → Option Nat
    | 0 => some 0
    | n + 1 => do
      let i := numBytes - (n + 1)
      let b ← shufbEvalPrimByte data ctrl i
      let rest ← go n
      -- `b` is an `.i8` word from `evalPrimOp (.band .i8)`. Placement at byte `i`
      -- is the lane shift; `.shl .i8` cannot express it (its amount is masked to 7).
      pure ((b &&& 0xFF) <<< (8 * i) ^^^ rest)

/-- 128-bit lane-pair product with both output words from input lane `0`.
Lane `1` is not an input of `pclmulqdq` `0x00`; a kernel that multiplies lane `1`
disagrees with this spec. -/
def clmul128EvalRef (a b : Nat) : Option Nat :=
  clmulEvalPrimSpec (getLane 64 a 0) (getLane 64 b 0)

/-- 256-bit even-quadword product: lane `0` fills bits `0..127` and lane `2` fills
bits `128..255`. Lanes `1` and `3` are not multiplied. The high half of each product
is `clmulEvalPrimHi`, so a bridge that keeps only the low 64 bits is not this spec. -/
def clmul256EvalRef (a b : Nat) : Option Nat := do
  let p0 ← clmulEvalPrimSpec (getLane 64 a 0) (getLane 64 b 0)
  let p2 ← clmulEvalPrimSpec (getLane 64 a 2) (getLane 64 b 2)
  pure ((p0 &&& laneMask 128) ^^^ ((p2 &&& laneMask 128) <<< 128))

/-- 128-bit `pshufb` against `shufbEvalPrimSpec` on all 16 byte indices. -/
def pshufb128EvalRef (data ctrl : Nat) : Option Nat := shufbEvalPrimSpec 16 data ctrl

/-- 256-bit `vpshufb` against `shufbEvalPrimSpec` on all 32 byte indices.
Indices `16..31` read the high 128-bit lane (`i / 16 = 1`). -/
def pshufb256EvalRef (data ctrl : Nat) : Option Nat := shufbEvalPrimSpec 32 data ctrl

/-- Byte-reverse at `numLanes` 128-bit lanes, as `shufbEvalPrimSpec` on the reverse control. -/
def byteRevEvalRef (numLanes data : Nat) : Option Nat :=
  shufbEvalPrimSpec (16 * numLanes) data (if numLanes = 1 then byteRevCtrl128 else byteRevCtrl256)

/-- Byte-broadcast at `numLanes` 128-bit lanes, as `shufbEvalPrimSpec` on the zero control.
The source byte of output `i` is lane `16 * (i / 16)`, the first byte of that 128-bit half. -/
def byteBroadcastEvalRef (numLanes data : Nat) : Option Nat :=
  shufbEvalPrimSpec (16 * numLanes) data
    (if numLanes = 1 then byteBroadcastCtrl128 else byteBroadcastCtrl256)

/-! ## Wave 3A: Langdale–Lemire Universal AND-Nibble `vpshufb` / `tbl` Byte Classification -/

/-- Broadcast low byte `b & 0xFF` across `numBytes` packed byte lanes. -/
def repeatByte (numBytes b : Nat) : Nat :=
  packLanes 8 numBytes fun _ => b &&& 0xFF

/-- Duplicate a 128-bit lookup table into both 128-bit halves of a 256-bit AVX2 `vpshufb` table. -/
def dupLut256 (tbl128 : Nat) : Nat :=
  let lo := tbl128 &&& laneMask 128
  lo ^^^ (lo <<< 128)

/-- Single-byte AND-nibble lookup: `loTbl[byte & 0xF] & hiTbl[(byte >> 4) & 0xF]`.
Each of the 8 bitplanes `b ∈ 0..7` tests an independent rectangle `loPred_b(lo) ∧ hiPred_b(hi)`,
and `.testBit` / `!= 0` computes up to 8 simultaneous byte-class predicates (or their union). -/
def andNibbleByte (loTbl hiTbl byte : Nat) : Nat :=
  getLane 8 loTbl (byte &&& 0x0F) &&& getLane 8 hiTbl ((byte >>> 4) &&& 0x0F)

/-- 128-bit (`16`-byte SSSE3 `pshufb` / ARM64 NEON `tbl`) parallel AND-nibble byte classifier. -/
def andNibbleClassify128 (loTbl hiTbl x : Nat) : Nat :=
  pshufb128 loTbl (x &&& repeatByte 16 0x0F) &&&
    pshufb128 hiTbl (mapLanes 8 16 (fun b => (b >>> 4) &&& 0x0F) x)

/-- 256-bit (`32`-byte AVX2 `vpshufb`) parallel AND-nibble byte classifier using `dupLut256`. -/
def andNibbleClassify256 (loTbl hiTbl x : Nat) : Nat :=
  pshufb256 (dupLut256 loTbl) (x &&& repeatByte 32 0x0F) &&&
    pshufb256 (dupLut256 hiTbl) (mapLanes 8 32 (fun b => (b >>> 4) &&& 0x0F) x)

/-- Synthesize one table byte from up to 8 bitplane nibble predicates `pred plane nib`. -/
def synthNibblePlaneByte (pred : Nat → Nat → Bool) (nib : Nat) : Nat :=
  (List.range 8).foldl (fun acc plane => if pred plane nib then acc ||| (1 <<< plane) else acc) 0

/-- Synthesize a 16-byte (128-bit) low- or high-nibble lookup table from 8 bitplane predicates. -/
def synthNibbleTbl128 (pred : Nat → Nat → Bool) : Nat :=
  packLanes 8 16 (synthNibblePlaneByte pred)

/-- Canonical JSON structural + whitespace byte predicate (`' '`, `'\t'`, `'\n'`, `'\r'`,
`'{'`, `'}'`, `'['`, `']'`, `':'`, `','`, `'"'`, `'\\'`), factored across 7 bitplanes (rank ≤ 8):
- Plane 0: `'\t'` (`0x09`), `'\n'` (`0x0A`), `'\r'` (`0x0D`) (`hi = 0x0`, `lo ∈ {0x9, 0xA, 0xD}`)
- Plane 1: `' '` (`0x20`) (`hi = 0x2`, `lo = 0x0`)
- Plane 2: `'"'` (`0x22`) (`hi = 0x2`, `lo = 0x2`)
- Plane 3: `','` (`0x2C`) (`hi = 0x2`, `lo = 0xC`)
- Plane 4: `':'` (`0x3A`) (`hi = 0x3`, `lo = 0xA`)
- Plane 5: `'['` (`0x5B`), `']'` (`0x5D`), `'{'` (`0x7B`), `'}'` (`0x7D`) (`hi ∈ {0x5, 0x7}`, `lo ∈ {0xB, 0xD}`)
- Plane 6: `'\\'` (`0x5C`) (`hi = 0x5`, `lo = 0xC`) -/
def isJsonStructOrWs (byte : Nat) : Bool :=
  let b := byte &&& 0xFF
  b == 0x09 || b == 0x0A || b == 0x0D || b == 0x20 || b == 0x22 || b == 0x2C ||
    b == 0x3A || b == 0x5B || b == 0x5C || b == 0x5D || b == 0x7B || b == 0x7D

def jsonLoPred (plane nib : Nat) : Bool :=
  match plane with
  | 0 => nib == 0x9 || nib == 0xA || nib == 0xD
  | 1 => nib == 0x0
  | 2 => nib == 0x2
  | 3 => nib == 0xC
  | 4 => nib == 0xA
  | 5 => nib == 0xB || nib == 0xD
  | 6 => nib == 0xC
  | _ => false

def jsonHiPred (plane nib : Nat) : Bool :=
  match plane with
  | 0 => nib == 0x0
  | 1 | 2 | 3 => nib == 0x2
  | 4 => nib == 0x3
  | 5 => nib == 0x5 || nib == 0x7
  | 6 => nib == 0x5
  | _ => false

def jsonLoTbl128 : Nat := synthNibbleTbl128 jsonLoPred
def jsonHiTbl128 : Nat := synthNibbleTbl128 jsonHiPred

/-! ## Wave 3B: Symbolic `F_2[x]` Carryless Prefix-XOR, Gray Inverse & `deltaSwap` Bit-Transpose -/

/-- Bit `i` of the cumulative `F_2` prefix-XOR of `x`: `x[0] ^^ x[1] ^^ ... ^^ x[i]`. -/
def prefixXorBit (x : Nat) : Nat → Bool
  | 0 => x.testBit 0
  | i + 1 => prefixXorBit x i ^^ x.testBit (i + 1)

/-- Width-`w` cumulative `F_2` prefix-XOR (`clmul(x, -1)` mod `x^w`, used for SIMD quote masking). -/
def prefixXor : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, x => prefixXor w x ^^^ (if prefixXorBit x w then 1 <<< w else 0)

/-- Width-`w` binary-reflected Gray-code difference `(x ^^^ (x <<< 1)) &&& laneMask w`. -/
def grayDiff (w x : Nat) : Nat :=
  (x ^^^ (x <<< 1)) &&& laneMask w

/-- Hacker's Delight §7-3 parallel bit-pair delta-swap at distance `shift` under bit-mask `mask`. -/
def deltaSwap (shift mask x : Nat) : Nat :=
  let t := ((x >>> shift) ^^^ x) &&& mask
  x ^^^ t ^^^ (t <<< shift)

/-- 3-pass `O(log 8)` SWAR `8×8` bit-matrix transpose over a packed 64-bit word. -/
def transpose8x8 (x : Nat) : Nat :=
  let x1 := deltaSwap 7 0x00AA00AA00AA00AA x
  let x2 := deltaSwap 14 0x0000CCCC0000CCCC x1
  deltaSwap 28 0x00000000F0F0F0F0 x2

/-- Coordinate specification of `8×8` bit-matrix transpose: bit `(r, c)` (`8 * r + c`) moves to `(c, r)` (`8 * c + r`). -/
def transpose8x8Ref (x : Nat) : Nat :=
  (List.range 64).foldl
    (fun acc idx =>
      let r := idx / 8
      let c := idx % 8
      if x.testBit (8 * c + r) then acc ^^^ (1 <<< idx) else acc)
    0

/-! ## Wave 3C: Width-Parametric Harley–Seal `3 → 2` CSA & Borrow-Free SWAR Byte Masks -/

/-- Harley–Seal `3 → 2` Carry-Save Adder sum word `a ⊕ b ⊕ c` at arbitrary bit-vector width `w`. -/
def csaSum {w : Nat} (a b c : BitVec w) : BitVec w :=
  a ^^^ b ^^^ c

/-- Harley–Seal `3 → 2` Carry-Save Adder carry word `(a ∧ b) ∨ ((a ⊕ b) ∧ c)` at arbitrary width `w`. -/
def csaCarry {w : Nat} (a b c : BitVec w) : BitVec w :=
  (a &&& b) ||| ((a ^^^ b) &&& c)

/-- Pure bit-level population count over `BitVec w` (`∑_{i < w} x[i]`). -/
def bvPopcnt {w : Nat} (x : BitVec w) : Nat :=
  (List.range w).foldl (fun acc i => acc + (x.getLsbD i).toNat) 0

/-- 7-bit-per-byte borrow-isolation mask `0x7F7F7F7F7F7F7F7F`. -/
def swarMask7F : BitVec 64 := 0x7F7F7F7F7F7F7F7F#64

/-- Extract byte `k ∈ 0..7` from a 64-bit word. -/
def extractByte64 (x : BitVec 64) (k : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((x >>> (8 * k)).toNat)

/-- Replicate an 8-bit target byte across all 8 lanes of a 64-bit word (`b * 0x0101010101010101`). -/
def repeatByte64 (b : BitVec 8) : BitVec 64 :=
  BitVec.ofNat 64 b.toNat * 0x0101010101010101#64

/-- Borrow-free exact per-lane SWAR zero-byte mask: bit `8*k + 7` is `1` iff byte `k` of `x` is `0x00`,
and all non-MSB bits `8*k + r` (`r < 7`) are `0`, with zero cross-byte borrow interference. -/
def swarZeroByteMask64 (x : BitVec 64) : BitVec 64 :=
  ~~~((((x &&& swarMask7F) + swarMask7F) ||| x) ||| swarMask7F)

/-- Borrow-free exact per-lane SWAR byte-equality mask: bit `8*k + 7` is `1` iff byte `k` equals `target`. -/
def swarEqByteMask64 (x : BitVec 64) (target : BitVec 8) : BitVec 64 :=
  swarZeroByteMask64 (x ^^^ repeatByte64 target)

/-- Naive Mycroft subtraction formula `(x - 0x01..01) & ~x & 0x80..80`: sound for *existence* of a
zero byte, but **unsound as an exact per-lane mask** because a low zero byte borrows across byte
boundaries (`x = 0x0100#64` spuriously sets bit 15). Retained only for two-sided `FALSE_GOAL` refutation. -/
def naiveMycroftZeroByte64 (x : BitVec 64) : BitVec 64 :=
  (x - 0x0101010101010101#64) &&& (~~~x) &&& 0x8080808080808080#64

end LeanNative.Certs.F2Simd
