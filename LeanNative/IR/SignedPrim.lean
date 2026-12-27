import LeanNative.IR.LNIR0

/-!
# Signed fixed-width primitives of the ingest (`LeanNative.IR.SignedPrim`)

`Int8` .. `Int64` and `ISize` are structures over `UInt8` .. `UInt64` and `USize`, and compiled code
holds them as the unsigned word of the same width. Their operations are therefore word instructions
that `LNIR0` already has: no runtime function is called and none is added.

The meaning of each name is given apart from this table, by Lean's own functions
(`LeanNative.Semantics.LCNFSigned`); that the two agree is proved in
`LeanNative.Proofs.Ingest.SignedAgree`.

Not here, because they are not one word instruction: `abs`, `pow`, and everything that takes or gives
a `Nat` or an `Int`. `Bool.toIntN` is left out because the agreement would fail for a byte other than
`0` and `1`.
-/

namespace LeanNative.IR.LCNFIngest

open LeanNative.IR
open LeanNative.IR.LNIR0

/-- Operations of the signed type `pre`, whose values are words of type `s`. A comparison has the
    result type `i1`, which ingest widens to the byte Lean uses for `Bool`. -/
def signedOps (pre : Lean.Name) (s : ScalarTy) : List (Lean.Name × PrimOp × LNIRType) :=
  [ (.str pre "add", .add s, .scalar s)
  , (.str pre "sub", .sub s, .scalar s)
  , (.str pre "mul", .mul s, .scalar s)
  , (.str pre "div", .sdiv s, .scalar s)
  , (.str pre "mod", .srem s, .scalar s)
  , (.str pre "land", .band s, .scalar s)
  , (.str pre "lor", .bor s, .scalar s)
  , (.str pre "xor", .bxor s, .scalar s)
  , (.str pre "shiftLeft", .shl s, .scalar s)
  , (.str pre "shiftRight", .ashr s, .scalar s)
  , (.str pre "neg", .neg s, .scalar s)
  , (.str pre "complement", .not s, .scalar s)
  , (.str pre "decEq", .eq s, .scalar .i1)
  , (.str pre "decLt", .slt s, .scalar .i1)
  , (.str pre "decLe", .sle s, .scalar .i1) ]

/-- Conversions between signed types: sign extension to a wider or equal word, else truncation. -/
def signedConvs : List (Lean.Name × PrimOp × LNIRType) :=
  [ (``Int8.toInt16, .sext .i8 .i16, .scalar .i16)
  , (``Int8.toInt32, .sext .i8 .i32, .scalar .i32)
  , (``Int8.toInt64, .sext .i8 .i64, .scalar .i64)
  , (``Int8.toISize, .sext .i8 .usize, .scalar .usize)
  , (``Int16.toInt8, .trunc .i16 .i8, .scalar .i8)
  , (``Int16.toInt32, .sext .i16 .i32, .scalar .i32)
  , (``Int16.toInt64, .sext .i16 .i64, .scalar .i64)
  , (``Int16.toISize, .sext .i16 .usize, .scalar .usize)
  , (``Int32.toInt8, .trunc .i32 .i8, .scalar .i8)
  , (``Int32.toInt16, .trunc .i32 .i16, .scalar .i16)
  , (``Int32.toInt64, .sext .i32 .i64, .scalar .i64)
  , (``Int32.toISize, .sext .i32 .usize, .scalar .usize)
  , (``Int64.toInt8, .trunc .i64 .i8, .scalar .i8)
  , (``Int64.toInt16, .trunc .i64 .i16, .scalar .i16)
  , (``Int64.toInt32, .trunc .i64 .i32, .scalar .i32)
  , (``Int64.toISize, .sext .i64 .usize, .scalar .usize)
  , (``ISize.toInt8, .trunc .usize .i8, .scalar .i8)
  , (``ISize.toInt16, .trunc .usize .i16, .scalar .i16)
  , (``ISize.toInt32, .trunc .usize .i32, .scalar .i32)
  , (``ISize.toInt64, .sext .usize .i64, .scalar .i64) ]

/-- Every signed primitive with its instruction and result type. -/
def signedPrims : List (Lean.Name × PrimOp × LNIRType) :=
  signedOps ``Int8 .i8 ++ signedOps ``Int16 .i16 ++ signedOps ``Int32 .i32 ++
  signedOps ``Int64 .i64 ++ signedOps ``ISize .usize ++ signedConvs

/-- The instruction of a signed primitive. -/
def matchSignedPrimOp? (fn : Lean.Name) : Option (PrimOp × LNIRType) :=
  signedPrims.lookup fn

end LeanNative.IR.LCNFIngest
