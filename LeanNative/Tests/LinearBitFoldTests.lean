import LeanNative.Tests.SourceRewriteTests

/-! # `Driver.LinearBitFold`: which `8n`-step GF(2) byte folds become Slicing-by-8 table folds, and which must stay -/

namespace LeanNative.Tests.LinearBitFold
open Lean LeanNative.Driver SourceRewrite

/-- Bytewise reflected GF(2) polynomial folds across `ByteArray`, `Array UInt8`, `List UInt8`, `Nat.fold`,
    CRC-32C (`0x82f63b78`), IEEE CRC-32 (`0xedb88320`), and caller-supplied polynomial parameters `poly : UInt32`. -/
def forms : String := "
def stepCrc32c (c : UInt32) (b : UInt8) : UInt32 :=
  Nat.fold 8 (fun _ _ c => if c &&& 1 == 1 then (c >>> 1) ^^^ 0x82f63b78 else c >>> 1) (c ^^^ b.toUInt32)

@[noinline] def y1 (a : ByteArray) : UInt32 :=
  ~~~(a.size.fold (fun i h c => stepCrc32c c a[i]) 0xffffffff)

@[noinline] def y2 (a : ByteArray) : UInt32 :=
  a.foldl (fun c b =>
    Nat.fold 8 (fun _ _ x => if (x &&& 1) != 0 then (0xedb88320 : UInt32) ^^^ (x >>> 1) else x >>> 1) (b.toUInt32 ^^^ c))
    0xffffffff

@[noinline] def y3 (a : Array UInt8) (poly : UInt32) : UInt32 :=
  a.foldl (fun c b =>
    Nat.fold 8 (fun _ _ x => if (x &&& 1) == 0 then x >>> 1 else (x >>> 1) ^^^ poly) (c ^^^ b.toUInt32))
    0x12345678

@[noinline] def y4 (l : List UInt8) : UInt32 :=
  l.foldl (fun c b =>
    Nat.fold 8 (fun _ _ x => if 1 == (x &&& 1) then (x >>> 1) ^^^ 0x82f63b78 else x >>> 1) (c ^^^ b.toUInt32))
    0xffffffff

@[noinline] def y5 (a : Array UInt8) (mask : UInt8) : UInt32 :=
  a.size.fold (fun i _ c => stepCrc32c c (a[i] ^^^ mask)) 0
"

/-- Lookalikes that violate GF(2) linearity, 8-bit width, purity, or fixed-cost byte projection contracts. -/
def lookalikes : String := "
-- Non-linear modular addition `+ 0x82f63b78` instead of GF(2) XOR `^^^`:
@[noinline] def n1 (a : ByteArray) : UInt32 :=
  a.size.fold (fun i _ c =>
    Nat.fold 8 (fun _ _ x => if x &&& 1 == 1 then (x >>> 1) + 0x82f63b78 else x >>> 1) (c ^^^ a[i].toUInt32)) 0xffffffff

-- 7-bit inner fold instead of 8-bit byte step:
@[noinline] def n2 (a : ByteArray) : UInt32 :=
  a.size.fold (fun i _ c =>
    Nat.fold 7 (fun _ _ x => if x &&& 1 == 1 then (x >>> 1) ^^^ 0x82f63b78 else x >>> 1) (c ^^^ a[i].toUInt32)) 0xffffffff

-- Round-dependent feedback polynomial `0x82f63b78 + r.toUInt32` (not time-invariant):
@[noinline] def n3 (a : ByteArray) : UInt32 :=
  a.size.fold (fun i _ c =>
    Nat.fold 8 (fun r _ x => if x &&& 1 == 1 then (x >>> 1) ^^^ (0x82f63b78 + r.toUInt32) else x >>> 1) (c ^^^ a[i].toUInt32)) 0xffffffff

-- Observable side effect in byte projection:
@[noinline] def n4 (a : ByteArray) : UInt32 :=
  a.size.fold (fun i _ c =>
    let b := dbgTrace \"crc\" fun _ => a[i]
    Nat.fold 8 (fun _ _ x => if x &&& 1 == 1 then (x >>> 1) ^^^ 0x82f63b78 else x >>> 1) (c ^^^ b.toUInt32)) 0xffffffff

-- Variable-cost user helper inside byte projection:
@[noinline] def heavyByte (k : Nat) (b : UInt8) : UInt8 := k.fold (fun _ _ x => x + b + 1) b
@[noinline] def n5 (a : ByteArray) (k : Nat) : UInt32 :=
  a.size.fold (fun i _ c =>
    let b := heavyByte k a[i]
    Nat.fold 8 (fun _ _ x => if x &&& 1 == 1 then (x >>> 1) ^^^ 0x82f63b78 else x >>> 1) (c ^^^ b.toUInt32)) 0xffffffff

-- User helper hiding non-fixed work inside the bit condition before `isDefEq`:
def sneakMask (k : Nat) (v : UInt32) : UInt32 :=
  let _ := k.fold (fun _ _ acc => acc + 1) 0
  v
@[noinline] def n6 (a : ByteArray) (k : Nat) : UInt32 :=
  a.size.fold (fun i _ c =>
    Nat.fold 8 (fun _ _ x => if sneakMask k (x &&& 1) == 1 then (x >>> 1) ^^^ 0x82f63b78 else x >>> 1) (c ^^^ a[i].toUInt32)) 0xffffffff
"

/-- Evaluate all forms across `< 4096` fallback lengths (`0, 1, 7, 8, 63, 64, 512, 2048, 4095`) and `>= 4096` Slicing-by-8 lengths (`4096, 4097, 4103, 4104, 4111, 8192`)! -/
def runs : String := "
#eval show IO Unit from do
  for len in [0, 1, 7, 8, 63, 64, 512, 2048, 4095, 4096, 4097, 4103, 4104, 4111, 8192] do
    let arr : Array UInt8 := Array.ofFn (n := len) fun i => (i.1 * 29 + 13).toUInt8
    let ba : ByteArray := ByteArray.mk arr
    let lst : List UInt8 := arr.toList
    IO.println s!\"{y1 ba} {y2 ba} {y3 arr 0x04c11db7} {y4 lst} {y5 arr 0x5a}\"
    IO.println s!\"{n1 ba} {n2 ba} {n3 ba} {n5 ba 2} {n6 ba 2}\"
  IO.println s!\"{n4 (ByteArray.mk #[1, 2])}\"
"

def reasons : List (String × String) := [
  ("n1", "bit step is not"),
  ("n3", "round or outer"),
  ("n4", "dbgTrace"),
  ("n5", "fixed-cost scalar"),
  ("n6", "bit step is not")]

run_cmd Elab.Command.liftCoreM do
  let (entries, _, new) ← build (forms ++ lookalikes ++ runs)
  let (_, _, old) ← build (forms ++ lookalikes ++ runs) (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  for i in List.range 5 do
    let some e := entries.find? (text · "function" == s!"y{i + 1}") | throwError "y{i + 1} was not recognized"
    unless installed e && contains (toString e) "linear-bit-fold" do throwError "{e}"
  for e in entries do
    if (text e "function").startsWith "n" && installed e then throwError "{e}"
  for (f, why) in reasons do
    unless entries.any fun e => text e "function" == f && contains (text e "reason") why do
      throwError "{f}: not refused because of '{why}' in {entries}"

/-- Two-sided regression witness (swapped slice-lane order mutant): reversing `sliceWord32Lo` and `sliceWord32Hi`
    violates the 64-bit vs 32-bit shift degree and disagrees with `slowFold32` on 8-byte inputs! -/
def sampleBytes72 : Array UInt8 := Array.ofFn (n := 72) fun i => (i.1 * 37 + 9).toUInt8
def swappedSliceMutant (P : UInt32) (a : Array UInt8) (c0 : UInt32) : UInt32 :=
  let tbl := Gf2FoldLaws.buildTable32 P
  let htsz := Gf2FoldLaws.buildTable32_size P
  let wLo := c0 ^^^ a[0]!.toUInt32 ^^^ (a[1]!.toUInt32 <<< 8) ^^^ (a[2]!.toUInt32 <<< 16) ^^^ (a[3]!.toUInt32 <<< 24)
  let wHi := a[4]!.toUInt32 ^^^ (a[5]!.toUInt32 <<< 8) ^^^ (a[6]!.toUInt32 <<< 16) ^^^ (a[7]!.toUInt32 <<< 24)
  -- Mutant: applies `Hi` (32-step) to `wLo` and `Lo` (64-step) to `wHi`!
  Gf2FoldLaws.sliceWord32Hi tbl htsz wLo ^^^ Gf2FoldLaws.sliceWord32Lo tbl htsz wHi

#guard swappedSliceMutant 0x82f63b78 sampleBytes72 0xffffffff !=
       Gf2FoldLaws.slowFold32 0x82f63b78 8 (fun i hi => sampleBytes72[i]'(Nat.lt_trans hi (by decide))) 0xffffffff
#guard Gf2FoldLaws.fastFold32 0x82f63b78 72 (fun i hi => sampleBytes72[i]'hi) 0xffffffff ==
       Gf2FoldLaws.slowFold32 0x82f63b78 72 (fun i hi => sampleBytes72[i]'hi) 0xffffffff
-- Standard IETF RFC 3720 CRC-32C check value on ASCII "123456789" (`0xe3069283`):
def ascii1to9 : Array UInt8 := #[0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]
#guard ~~~(Gf2FoldLaws.fastFold32 0x82f63b78 9 (fun i hi => ascii1to9[i]'hi) 0xffffffff) == 0xe3069283

end LeanNative.Tests.LinearBitFold
