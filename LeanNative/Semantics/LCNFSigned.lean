import LeanNative.Semantics.HeapAndPrim

/-!
# Signed scalar primitives of the impure LCNF semantics (`LeanNative.Semantics.LCNFSigned`)

The signed part of `lcnfScalarFap`. Every entry is Lean's own function of that name: `signed_ops%`
writes the name and the function from one identifier, so the table cannot give a name the meaning of
another function. Nothing here mentions `evalPrimOp`; the agreement with the ingest image is proved in
`LeanNative.Proofs.Ingest.SignedAgree`.

`ISize` follows `USize` in `LCNFPrim`: lean-native targets 64-bit platforms only, so an `ISize.f` entry
is Lean's `Int64.f`.
-/

namespace LeanNative.Semantics.LCNFImpure

open LeanNative.IR
open LeanNative.Semantics

/-- Read a word of type `s` as a value of a type with `s.bits` bits. -/
def rdS {α : Type} (s : ScalarTy) (mk : BitVec s.bits → α) : Val → Option α
  | .word s' b => if s = s' then some (mk (b.setWidth s.bits)) else none
  | _ => none

/-- Write a value of `s.bits` bits as a word of type `s`. -/
def wrS {α : Type} (s : ScalarTy) (bits : α → BitVec s.bits) (x : α) : Val :=
  .word s ((bits x).setWidth 64)

/-- `Bool`/`Decidable` as `uint8_t` `0`/`1`. -/
def wrB (b : Bool) : Val := .word .i8 (b.toUInt8.toBitVec.setWidth 64)

/-- A function of one value, applied to exactly one argument. -/
def sUn {α β : Type} (rd : Val → Option α) (wr : β → Val) (g : α → β) : List Val → Option Val
  | [a] => (rd a).map fun x => wr (g x)
  | _ => none

/-- A function of two values, applied to exactly two arguments. -/
def sBin {α β : Type} (rd : Val → Option α) (wr : β → Val) (g : α → α → β) : List Val → Option Val
  | [a, b] => (rd a).bind fun x => (rd b).map fun y => wr (g x y)
  | _ => none

/-- One scalar primitive of the LCNF semantics: its name and its value on runtime words. -/
abbrev SignedFap := Lean.Name × (List Val → Option Val)

open Lean in
/-- `signed_ops% N T s`: the operations named `N.*`, computed by Lean's functions `T.*` on words `s`. -/
macro "signed_ops%" n:ident t:ident s:term:max : term => do
  let nm (f : Name) := mkIdent (n.getId ++ f)
  let fn (f : Name) := mkIdent (t.getId ++ f)
  let mk ← `($(fn `ofBitVec))
  let bv ← `($(fn `toBitVec))
  let bin (f : Name) : MacroM (TSyntax `term) :=
    `((``$(nm f), sBin (rdS $s $mk) (wrS $s $bv) $(fn f)))
  let un (f : Name) : MacroM (TSyntax `term) :=
    `((``$(nm f), sUn (rdS $s $mk) (wrS $s $bv) $(fn f)))
  let cmp (f : Name) : MacroM (TSyntax `term) :=
    `((``$(nm f), sBin (rdS $s $mk) wrB (fun a b => @decide _ ($(fn f) a b))))
  let ts := (← #[`add, `sub, `mul, `div, `mod, `land, `lor, `xor, `shiftLeft, `shiftRight].mapM bin)
    ++ (← #[`neg, `complement].mapM un) ++ (← #[`decEq, `decLt, `decLe].mapM cmp)
  `(([$ts,*] : List SignedFap))

open Lean in
/-- `signed_conv% N f A B s1 s2`: the conversion named `N`, computed by Lean's function `f : A → B`. -/
macro "signed_conv%" n:ident f:ident a:ident b:ident s1:term:max s2:term:max : term => do
  `(((``$n, sUn (rdS $s1 $(mkIdent (a.getId ++ `ofBitVec))) (wrS $s2 $(mkIdent (b.getId ++ `toBitVec))) $f) :
    SignedFap))

/-- Conversions between signed types. `ISize` is `Int64` on the 64-bit target. -/
def signedConvFaps : List SignedFap :=
  [ signed_conv% Int8.toInt16 Int8.toInt16 Int8 Int16 .i8 .i16
  , signed_conv% Int8.toInt32 Int8.toInt32 Int8 Int32 .i8 .i32
  , signed_conv% Int8.toInt64 Int8.toInt64 Int8 Int64 .i8 .i64
  , signed_conv% Int8.toISize Int8.toInt64 Int8 Int64 .i8 .usize
  , signed_conv% Int16.toInt8 Int16.toInt8 Int16 Int8 .i16 .i8
  , signed_conv% Int16.toInt32 Int16.toInt32 Int16 Int32 .i16 .i32
  , signed_conv% Int16.toInt64 Int16.toInt64 Int16 Int64 .i16 .i64
  , signed_conv% Int16.toISize Int16.toInt64 Int16 Int64 .i16 .usize
  , signed_conv% Int32.toInt8 Int32.toInt8 Int32 Int8 .i32 .i8
  , signed_conv% Int32.toInt16 Int32.toInt16 Int32 Int16 .i32 .i16
  , signed_conv% Int32.toInt64 Int32.toInt64 Int32 Int64 .i32 .i64
  , signed_conv% Int32.toISize Int32.toInt64 Int32 Int64 .i32 .usize
  , signed_conv% Int64.toInt8 Int64.toInt8 Int64 Int8 .i64 .i8
  , signed_conv% Int64.toInt16 Int64.toInt16 Int64 Int16 .i64 .i16
  , signed_conv% Int64.toInt32 Int64.toInt32 Int64 Int32 .i64 .i32
  , signed_conv% Int64.toISize id Int64 Int64 .i64 .usize
  , signed_conv% ISize.toInt8 Int64.toInt8 Int64 Int8 .usize .i8
  , signed_conv% ISize.toInt16 Int64.toInt16 Int64 Int16 .usize .i16
  , signed_conv% ISize.toInt32 Int64.toInt32 Int64 Int32 .usize .i32
  , signed_conv% ISize.toInt64 id Int64 Int64 .usize .i64 ]

def int8Faps : List SignedFap := signed_ops% Int8 Int8 .i8
def int16Faps : List SignedFap := signed_ops% Int16 Int16 .i16
def int32Faps : List SignedFap := signed_ops% Int32 Int32 .i32
def int64Faps : List SignedFap := signed_ops% Int64 Int64 .i64
/-- `ISize` is `Int64` on the 64-bit target. -/
def isizeFaps : List SignedFap := signed_ops% ISize Int64 .usize

/-- Every signed primitive with its meaning. -/
def signedFaps : List SignedFap :=
  int8Faps ++ int16Faps ++ int32Faps ++ int64Faps ++ isizeFaps ++ signedConvFaps

/-- Value of a signed primitive; `none` for any other name and for ill-typed arguments. -/
def lcnfSignedFap (f : Lean.Name) (args : List Val) : Option Val :=
  (signedFaps.lookup f).bind (· args)

/-- `IntN.ofNat` on a small natural number: how a signed literal is written in a closed constant. It is not a
    row of `signedFaps`, because its argument is an object and ingest lowers it as a call; only the value of a
    constant (`LeanNative.IR.ConstFold`) uses it. Each case is Lean's own function. -/
def signedOfNat (f : Lean.Name) : List Val → Option Val
  | [.imm n] =>
    if f == ``Int8.ofNat then some (wrS .i8 Int8.toBitVec (Int8.ofNat n))
    else if f == ``Int16.ofNat then some (wrS .i16 Int16.toBitVec (Int16.ofNat n))
    else if f == ``Int32.ofNat then some (wrS .i32 Int32.toBitVec (Int32.ofNat n))
    else if f == ``Int64.ofNat then some (wrS .i64 Int64.toBitVec (Int64.ofNat n))
    else if f == ``ISize.ofNat then some (wrS .usize Int64.toBitVec (Int64.ofNat n))
    else none
  | _ => none

/-! ## Values at the ends of the range -/

/-- Addition wraps at both ends. -/
theorem lcnfSignedFap_add_wraps :
    lcnfSignedFap ``Int8.add [.word .i8 0x7F#64, .word .i8 1#64] = some (.word .i8 0x80#64) ∧
    lcnfSignedFap ``Int64.add [.word .i64 0x8000000000000000#64, .word .i64 (-1#64)] =
      some (.word .i64 0x7FFFFFFFFFFFFFFF#64) := by
  decide

/-- Division by zero is `0`, the remainder is the dividend, and `minimum / -1` is the minimum. -/
theorem lcnfSignedFap_div_edges :
    lcnfSignedFap ``Int32.div [.word .i32 9#64, .word .i32 0#64] = some (.word .i32 0#64) ∧
    lcnfSignedFap ``Int32.mod [.word .i32 9#64, .word .i32 0#64] = some (.word .i32 9#64) ∧
    lcnfSignedFap ``Int32.div [.word .i32 0x80000000#64, .word .i32 0xFFFFFFFF#64] =
      some (.word .i32 0x80000000#64) ∧
    lcnfSignedFap ``Int32.mod [.word .i32 0x80000000#64, .word .i32 0xFFFFFFFF#64] =
      some (.word .i32 0#64) := by
  decide

/-- Shift counts are taken modulo the width, also when negative: `-1` is `7` on `Int8`. -/
theorem lcnfSignedFap_shift_count :
    lcnfSignedFap ``Int8.shiftLeft [.word .i8 1#64, .word .i8 9#64] = some (.word .i8 2#64) ∧
    lcnfSignedFap ``Int8.shiftRight [.word .i8 0x80#64, .word .i8 0xFF#64] = some (.word .i8 0xFF#64) := by
  decide

/-- `-1 < 0` holds for `Int32`; read as unsigned words it would not. -/
theorem lcnfSignedFap_lt_signed :
    lcnfSignedFap ``Int32.decLt [.word .i32 0xFFFFFFFF#64, .word .i32 0#64] = some (.word .i8 1#64) ∧
    lcnfSignedFap ``Int32.decLt [.word .i32 0xFFFFFFFF#64, .word .i32 0#64] ≠ some (.word .i8 0#64) := by
  decide

end LeanNative.Semantics.LCNFImpure
