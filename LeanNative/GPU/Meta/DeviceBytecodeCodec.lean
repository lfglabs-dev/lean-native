/-!
# GPU Device Constant & Bytecode Table Wire Codec (`LeanNative.GPU.Meta.DeviceBytecodeCodec`)

Defines binary wire serializers and decoders for `MGPU0002` `secConsts` (64-byte constant
records), `secBytecodeFns` (16-byte function descriptors), `secBytecodeOps` (16-byte
`FlatOpWire` records), enum tag codecs, and little-endian `UInt32` streams with kernel-proved
universal exact decode roundtrip theorems.
-/

namespace LeanNative.GPU.Meta.DeviceBytecodeCodec

inductive ConstKind where
  | axiomInfo | defnInfo | thmInfo | opaqueInfo | quotInfo | inductInfo | ctorInfo | recInfo
  deriving Repr, DecidableEq, Inhabited, BEq
namespace ConstKind
def toU32 : ConstKind → UInt32
  | .axiomInfo => 0 | .defnInfo => 1 | .thmInfo => 2 | .opaqueInfo => 3
  | .quotInfo => 4 | .inductInfo => 5 | .ctorInfo => 6 | .recInfo => 7
def ofU32 : UInt32 → Except String ConstKind
  | 0 => .ok .axiomInfo | 1 => .ok .defnInfo | 2 => .ok .thmInfo | 3 => .ok .opaqueInfo
  | 4 => .ok .quotInfo | 5 => .ok .inductInfo | 6 => .ok .ctorInfo | 7 => .ok .recInfo
  | k => .error s!"MGPU0002: invalid ConstKind {k}"
end ConstKind

inductive ReducibilityHint where | opaqueHint | abbrevHint | regular (height : UInt32)
  deriving Repr, DecidableEq, Inhabited, BEq
inductive ScalarTy where | i1 | i8 | i16 | i32 | i64 | usize
  deriving Repr, DecidableEq, Inhabited, BEq
namespace ScalarTy
def toU32 : ScalarTy → UInt32
  | .i1 => 0 | .i8 => 1 | .i16 => 2 | .i32 => 3 | .i64 => 4 | .usize => 5
def ofU32 : UInt32 → Except String ScalarTy
  | 0 => .ok .i1 | 1 => .ok .i8 | 2 => .ok .i16 | 3 => .ok .i32 | 4 => .ok .i64 | 5 => .ok .usize
  | k => .error s!"MGPU0002: invalid ScalarTy {k}"
end ScalarTy

inductive LnirTy where | scalar (t : ScalarTy) | obj | unit
  deriving Repr, DecidableEq, Inhabited, BEq
namespace LnirTy
def toU32 : LnirTy → UInt32
  | .scalar t => t.toU32 | .obj => 6 | .unit => 7
def ofU32 : UInt32 → Except String LnirTy
  | 0 => .ok (.scalar .i1) | 1 => .ok (.scalar .i8) | 2 => .ok (.scalar .i16)
  | 3 => .ok (.scalar .i32) | 4 => .ok (.scalar .i64) | 5 => .ok (.scalar .usize)
  | 6 => .ok .obj | 7 => .ok .unit | k => .error s!"MGPU0002: invalid LnirTy {k}"
end LnirTy

inductive TransparencyMode where | reducible | instances | default | all
  deriving Repr, DecidableEq, Inhabited, BEq
namespace TransparencyMode
def toU8 : TransparencyMode → UInt8
  | .reducible => 1 | .instances => 2 | .default => 3 | .all => 4
def ofU8 : UInt8 → Except String TransparencyMode
  | 1 => .ok .reducible | 2 => .ok .instances | 3 => .ok .default | 4 => .ok .all
  | k => .error s!"MGPU0002: invalid TransparencyMode {k}"
end TransparencyMode

structure ConstTableRecord where
  nameId : UInt32
  kind : ConstKind
  numLevelParams : UInt16
  levelParamNamesOff : UInt32
  typeRef : UInt32
  valueRef : UInt32
  reducibility : ReducibilityHint
  numParams : UInt16
  numMotives : UInt16
  numMinors : UInt16
  numIndices : UInt16
  ctorIndex : UInt16
  numFields : UInt16
  recRulesOff : UInt32
  recRulesLen : UInt16
  hasUnsafeAttr : Bool
  deriving Repr, DecidableEq, Inhabited, BEq

structure BytecodeFnRecord where
  arity : UInt16
  numRegs : UInt16
  entryPc : UInt32
  codeLen : UInt32
  nameOff : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq

inductive FlatOpWire where
  | letLitWord (dst : UInt16) (sty : ScalarTy) (ty : LnirTy) (lo32 hi32 : UInt32)
  | letLitImm (dst : UInt16) (ty : LnirTy) (lo32 hi32 : UInt32)
  | letLitUnit (dst : UInt16) (ty : LnirTy)
  | allocObj (dst tag : UInt16) (argsOff : UInt32) (argc : UInt16)
  | callFn (dst : UInt16) (fnIdx argsOff : UInt32) (argc : UInt16)
  | trapWhnf (dst exprReg : UInt16) (mode : TransparencyMode)
  | trapIsDefEq (dst lhsReg rhsReg : UInt16) (mode : TransparencyMode)
  | ret (src : UInt16)
  deriving Repr, DecidableEq, Inhabited, BEq

def packU32LE (v : UInt32) : UInt8 × UInt8 × UInt8 × UInt8 :=
  ((v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8, ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8)
def unpackU32LE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
def encodeU32StreamToBytes : List UInt32 → List UInt8
  | [] => []
  | w :: rest => let (b0, b1, b2, b3) := packU32LE w; b0 :: b1 :: b2 :: b3 :: encodeU32StreamToBytes rest
def decodeBytesToU32Stream : List UInt8 → Except String (List UInt32)
  | [] => .ok []
  | b0 :: b1 :: b2 :: b3 :: rest => do let tl ← decodeBytesToU32Stream rest; .ok (unpackU32LE b0 b1 b2 b3 :: tl)
  | _ => .error "MGPU0002: truncated UInt32 LE stream"

def u32ToU16 (label : String) (w : UInt32) : Except String UInt16 :=
  if w.toNat < 65536 then .ok w.toUInt16 else .error s!"MGPU0002: {label} exceeds UInt16 ({w})"
def packU16Pair (a b : UInt16) : UInt32 := a.toUInt32 ||| (b.toUInt32 <<< 16)
def unpackU16Pair (w : UInt32) : UInt16 × UInt16 := ((w &&& 0xFFFF).toUInt16, (w >>> 16).toUInt16)
def packHeaderWord (opc sub : UInt8) (dst : UInt16) : UInt32 :=
  opc.toUInt32 ||| (sub.toUInt32 <<< 8) ||| (dst.toUInt32 <<< 16)
def unpackHeaderWord (w : UInt32) : UInt8 × UInt8 × UInt16 :=
  ((w &&& 0xFF).toUInt8, ((w >>> 8) &&& 0xFF).toUInt8, (w >>> 16).toUInt16)

def encodeConstRecord (ci : ConstTableRecord) : List UInt32 :=
  let (rk, rh) : UInt32 × UInt32 := match ci.reducibility with
    | .opaqueHint => (0, 0) | .abbrevHint => (1, 0) | .regular h => (2, h)
  let ruleAndFlag := ci.recRulesLen.toUInt32 ||| (if ci.hasUnsafeAttr then 0x80000000 else 0)
  [ci.nameId, ci.kind.toU32, ci.numLevelParams.toUInt32, ci.levelParamNamesOff,
   ci.typeRef, ci.valueRef, rk, rh, ci.numParams.toUInt32, ci.numMotives.toUInt32,
   ci.numMinors.toUInt32, ci.numIndices.toUInt32, ci.ctorIndex.toUInt32, ci.numFields.toUInt32,
   ci.recRulesOff, ruleAndFlag]

def decodeConstRecordStream : List UInt32 → Except String (ConstTableRecord × List UInt32)
  | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 :: w9 :: w10 :: w11 :: w12 :: w13 :: w14 :: w15 :: rest => do
    let kind ← ConstKind.ofU32 w1
    let numLevelParams ← u32ToU16 "numLevelParams" w2
    let reducibility ← match w6 with
      | 0 => if w7 == 0 then .ok .opaqueHint else .error "MGPU0002: bad opaqueHint height"
      | 1 => if w7 == 0 then .ok .abbrevHint else .error "MGPU0002: bad abbrevHint height"
      | 2 => .ok (.regular w7)
      | k => .error s!"MGPU0002: invalid reducibility {k}"
    let numParams ← u32ToU16 "numParams" w8; let numMotives ← u32ToU16 "numMotives" w9
    let numMinors ← u32ToU16 "numMinors" w10; let numIndices ← u32ToU16 "numIndices" w11
    let ctorIndex ← u32ToU16 "ctorIndex" w12; let numFields ← u32ToU16 "numFields" w13
    .ok ({ nameId := w0, kind, numLevelParams, levelParamNamesOff := w3, typeRef := w4, valueRef := w5,
           reducibility, numParams, numMotives, numMinors, numIndices, ctorIndex, numFields,
           recRulesOff := w14, recRulesLen := (w15 &&& 0x7FFFFFFF).toUInt16,
           hasUnsafeAttr := (w15 &&& 0x80000000) != 0 }, rest)
  | _ => .error "MGPU0002: truncated ConstTableRecord"

def encodeConstTable : List ConstTableRecord → List UInt32
  | [] => [] | c :: cs => encodeConstRecord c ++ encodeConstTable cs
def decodeConstTable : Nat → List UInt32 → Except String (List ConstTableRecord × List UInt32)
  | 0, ws => .ok ([], ws)
  | n + 1, ws => do let (c, ws1) ← decodeConstRecordStream ws; let (cs, ws2) ← decodeConstTable n ws1; .ok (c :: cs, ws2)

def encodeBytecodeFn (fn : BytecodeFnRecord) : List UInt32 :=
  [packU16Pair fn.arity fn.numRegs, fn.entryPc, fn.codeLen, fn.nameOff]
def decodeBytecodeFnStream : List UInt32 → Except String (BytecodeFnRecord × List UInt32)
  | w0 :: w1 :: w2 :: w3 :: rest =>
    let (arity, numRegs) := unpackU16Pair w0
    .ok ({ arity, numRegs, entryPc := w1, codeLen := w2, nameOff := w3 }, rest)
  | _ => .error "MGPU0002: truncated BytecodeFnRecord"
def encodeFnTable : List BytecodeFnRecord → List UInt32
  | [] => [] | f :: fs => encodeBytecodeFn f ++ encodeFnTable fs
def decodeFnTable : Nat → List UInt32 → Except String (List BytecodeFnRecord × List UInt32)
  | 0, ws => .ok ([], ws)
  | n + 1, ws => do let (f, ws1) ← decodeBytecodeFnStream ws; let (fs, ws2) ← decodeFnTable n ws1; .ok (f :: fs, ws2)

def encodeFlatOp : FlatOpWire → List UInt32
  | .letLitWord dst sty ty lo hi => [packHeaderWord 0 0 dst, packU16Pair sty.toU32.toUInt16 ty.toU32.toUInt16, lo, hi]
  | .letLitImm dst ty lo hi => [packHeaderWord 0 1 dst, packU16Pair 0 ty.toU32.toUInt16, lo, hi]
  | .letLitUnit dst ty => [packHeaderWord 0 2 dst, packU16Pair 0 ty.toU32.toUInt16, 0, 0]
  | .allocObj dst tag argsOff argc => [packHeaderWord 2 0 dst, packU16Pair tag argc, argsOff, 0]
  | .callFn dst fnIdx argsOff argc => [packHeaderWord 5 0 dst, packU16Pair argc 0, fnIdx, argsOff]
  | .trapWhnf dst exprReg mode => [packHeaderWord 10 mode.toU8 dst, packU16Pair exprReg 0, 0, 0]
  | .trapIsDefEq dst lhs rhs mode => [packHeaderWord 11 mode.toU8 dst, packU16Pair lhs rhs, 0, 0]
  | .ret src => [packHeaderWord 16 0 src, 0, 0, 0]

def decodeFlatOpStream : List UInt32 → Except String (FlatOpWire × List UInt32)
  | hdr :: a01 :: w0 :: w1 :: rest => do
    let (opc, sub, dst) := unpackHeaderWord hdr
    let (a0, a1) := unpackU16Pair a01
    match opc with
    | 0 => do
      let ty ← LnirTy.ofU32 a1.toUInt32
      match sub with
      | 0 => .ok (.letLitWord dst (← ScalarTy.ofU32 a0.toUInt32) ty w0 w1, rest)
      | 1 => .ok (.letLitImm dst ty w0 w1, rest)
      | 2 => .ok (.letLitUnit dst ty, rest)
      | _ => .error s!"MGPU0002: invalid letLit subOp {sub}"
    | 2 => .ok (.allocObj dst a0 w0 a1, rest)
    | 5 => .ok (.callFn dst w0 w1 a0, rest)
    | 10 => .ok (.trapWhnf dst a0 (← TransparencyMode.ofU8 sub), rest)
    | 11 => .ok (.trapIsDefEq dst a0 a1 (← TransparencyMode.ofU8 sub), rest)
    | 16 => .ok (.ret dst, rest)
    | _ => .error s!"MGPU0002: invalid FlatOp opcode {opc}"
  | _ => .error "MGPU0002: truncated FlatOpWire"

def encodeOpStream : List FlatOpWire → List UInt32
  | [] => [] | op :: ops => encodeFlatOp op ++ encodeOpStream ops
def decodeOpStream : Nat → List UInt32 → Except String (List FlatOpWire × List UInt32)
  | 0, ws => .ok ([], ws)
  | n + 1, ws => do let (op, ws1) ← decodeFlatOpStream ws; let (ops, ws2) ← decodeOpStream n ws1; .ok (op :: ops, ws2)

private theorem mask255_elem (k : Nat) (hk : k < 8) : (0xFF#32).getLsbD k = true := by
  match k with
  | 0 => clear hk; decide | 1 => clear hk; decide | 2 => clear hk; decide | 3 => clear hk; decide
  | 4 => clear hk; decide | 5 => clear hk; decide | 6 => clear hk; decide | 7 => clear hk; decide
  | _ + 8 => omega
private theorem maskFF8_elem (k : Nat) (hk : k < 8) : (0xFF#8).getLsbD k = true := by
  match k with
  | 0 => clear hk; decide | 1 => clear hk; decide | 2 => clear hk; decide | 3 => clear hk; decide
  | 4 => clear hk; decide | 5 => clear hk; decide | 6 => clear hk; decide | 7 => clear hk; decide
  | _ + 8 => omega
private theorem bit31_elem (k : Nat) (hk : k < 16) : (0x80000000#32).getLsbD k = false := by
  match k with
  | 0 => clear hk; decide | 1 => clear hk; decide | 2 => clear hk; decide | 3 => clear hk; decide
  | 4 => clear hk; decide | 5 => clear hk; decide | 6 => clear hk; decide | 7 => clear hk; decide
  | 8 => clear hk; decide | 9 => clear hk; decide | 10 => clear hk; decide | 11 => clear hk; decide
  | 12 => clear hk; decide | 13 => clear hk; decide | 14 => clear hk; decide | 15 => clear hk; decide
  | _ + 16 => omega
private theorem maskFFFF_elem (k : Nat) (hk : k < 16) : (0xFFFF#16).getLsbD k = true := by
  match k with
  | 0 => clear hk; decide | 1 => clear hk; decide | 2 => clear hk; decide | 3 => clear hk; decide
  | 4 => clear hk; decide | 5 => clear hk; decide | 6 => clear hk; decide | 7 => clear hk; decide
  | 8 => clear hk; decide | 9 => clear hk; decide | 10 => clear hk; decide | 11 => clear hk; decide
  | 12 => clear hk; decide | 13 => clear hk; decide | 14 => clear hk; decide | 15 => clear hk; decide
  | _ + 16 => omega

private theorem unpackU16Pair_pack (a b : UInt16) : unpackU16Pair (packU16Pair a b) = (a, b) := by
  ext <;> apply UInt16.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have hm : (0xFFFF#16)[i] = true := by simpa [BitVec.getLsbD_eq_getElem, hi] using maskFFFF_elem i hi
    simp [unpackU16Pair, packU16Pair, hi, hm]
  · simp [unpackU16Pair, packU16Pair, hi, (by omega : 16 + i < 32)]

private theorem unpackHeaderWord_pack (opc sub : UInt8) (dst : UInt16) :
    unpackHeaderWord (packHeaderWord opc sub dst) = (opc, sub, dst) := by
  have hm8 : ∀ (k : Nat) (hk : k < 8), (0xFF#8)[k] = true := fun k hk => by simpa [BitVec.getLsbD_eq_getElem, hk] using maskFF8_elem k hk
  have h1 : ((packHeaderWord opc sub dst) &&& 0xFF).toUInt8 = opc := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [packHeaderWord, hi, hm8 i hi]
  have h2 : (((packHeaderWord opc sub dst) >>> 8) &&& 0xFF).toUInt8 = sub := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [packHeaderWord, hi, (by omega : 8 + i < 32), decide_eq_false (by omega : ¬(8 + i < 8)), decide_eq_true (by omega : 8 + i < 16), hm8 i hi]
  have h3 : ((packHeaderWord opc sub dst) >>> 16).toUInt16 = dst := by
    apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [packHeaderWord, hi, (by omega : 16 + i < 32), BitVec.getLsbD_of_ge opc.toBitVec (i := 16 + i) (by omega),
      BitVec.getLsbD_of_ge sub.toBitVec (i := 16 + i - 8) (by omega), decide_eq_false (by omega : ¬(16 + i < 8)), decide_eq_false (by omega : ¬(16 + i < 16))]
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem enumTag_wire_roundtrip_and_invalid_rejected :
    (∀ k : ConstKind, ConstKind.ofU32 k.toU32 = .ok k) ∧ (ConstKind.ofU32 8).isOk = false ∧
    (∀ t : ScalarTy, ScalarTy.ofU32 t.toU32 = .ok t) ∧ (ScalarTy.ofU32 6).isOk = false ∧
    (∀ ty : LnirTy, LnirTy.ofU32 ty.toU32 = .ok ty) ∧ (LnirTy.ofU32 8).isOk = false ∧
    (∀ m : TransparencyMode, TransparencyMode.ofU8 m.toU8 = .ok m) ∧ (TransparencyMode.ofU8 0).isOk = false := by
  refine ⟨fun k => by cases k <;> rfl, rfl, fun t => by cases t <;> rfl, rfl,
    fun ty => by cases ty with | scalar s => cases s <;> rfl | _ => rfl, rfl, fun m => by cases m <;> rfl, rfl⟩

theorem u32Stream_bytes_roundtrip (ws : List UInt32) (b0 b1 : UInt8) :
    decodeBytesToU32Stream (encodeU32StreamToBytes ws) = .ok ws ∧ (decodeBytesToU32Stream [b0, b1]).isOk = false := by
  have hm : ∀ (k : Nat) (hk : k < 8) (hk32 : k < 32), (0xFF#32)[k] = true :=
    fun k hk hk32 => by simpa [BitVec.getLsbD_eq_getElem, hk32] using mask255_elem k hk
  refine ⟨?_, rfl⟩
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw : unpackU32LE (packU32LE w).1 (packU32LE w).2.1 (packU32LE w).2.2.1 (packU32LE w).2.2.2 = w := by
      apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [unpackU32LE, packU32LE, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
        UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, BitVec.getLsbD_or]
      rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32)) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [hi, h, decide_eq_true (by omega : i < 16), decide_eq_true (by omega : i < 24), hm i h hi]
      · simp [hi, h1, h2, decide_eq_false (by omega : ¬(i < 8)), decide_eq_true (by omega : i < 24),
          (by omega : i - 8 < 8), (by omega : i - 8 < 32), (by omega : 8 + (i - 8) = i), hm (i - 8) (by omega) (by omega)]
      · simp [hi, h2, decide_eq_false (by omega : ¬(i < 8)), decide_eq_false (by omega : ¬(i < 16)),
          decide_eq_false (by omega : ¬(i - 8 < 8)), (by omega : i - 16 < 8), (by omega : i - 16 < 32),
          (by omega : 16 + (i - 16) = i), hm (i - 16) (by omega) (by omega)]
      · simp [hi, decide_eq_false (by omega : ¬(i < 8)), decide_eq_false (by omega : ¬(i < 16)),
          decide_eq_false (by omega : ¬(i < 24)), decide_eq_false (by omega : ¬(i - 8 < 8)),
          decide_eq_false (by omega : ¬(i - 16 < 8)), (by omega : i - 24 < 8), (by omega : i - 24 < 32),
          (by omega : 24 + (i - 24) = i), hm (i - 24) (by omega) (by omega)]
    simp [encodeU32StreamToBytes, decodeBytesToU32Stream, ih, hw, bind, Except.bind]

theorem constTable_wire_roundtrip (cs : List ConstTableRecord) (rest : List UInt32) :
    decodeConstTable cs.length (encodeConstTable cs ++ rest) = .ok (cs, rest) := by
  have hOne : ∀ (c : ConstTableRecord) (r : List UInt32), decodeConstRecordStream (encodeConstRecord c ++ r) = .ok (c, r) := by
    intro c r
    have hK : ConstKind.ofU32 c.kind.toU32 = .ok c.kind := by cases c.kind <;> rfl
    have hU : ∀ (s : String) (x : UInt16), u32ToU16 s x.toUInt32 = .ok x := fun s x => by simp [u32ToU16, UInt16.toNat_lt x]
    have hHi0 : (2147483648 : UInt16) = 0 := rfl; have hLoF : (2147483647 : UInt16) = 0xFFFF := rfl
    have hM16 : c.recRulesLen &&& 0xFFFF = c.recRulesLen := by
      apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, (by simpa [BitVec.getLsbD_eq_getElem, hi] using maskFFFF_elem i hi : (0xFFFF#16)[i] = true)]
    have hZ31 : ((c.recRulesLen.toUInt32 &&& 0x80000000) != 0) = false := by
      have hAZ : c.recRulesLen.toUInt32 &&& 0x80000000 = 0 := by
        apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h16 : i < 16
        · simp [hi, (by simpa [BitVec.getLsbD_eq_getElem, hi] using bit31_elem i h16 : (0x80000000#32)[i] = false)]
        · simp [hi, BitVec.getLsbD_of_ge c.recRulesLen.toBitVec (i := i) (by omega)]
      simp [hAZ]
    have hO31 : (((c.recRulesLen.toUInt32 ||| 0x80000000) &&& 0x80000000) != 0) = true := by
      apply bne_iff_ne.mpr; intro hEq
      have hBit := congrArg (fun x : UInt32 => x.toBitVec.getLsbD 31) hEq; simp at hBit
    rcases c with ⟨nid, k, nlp, lpno, tr, vr, red, np, nm, nmin, nidx, cidx, nf, rro, rrl, hua⟩
    cases red <;> cases hua <;> simp [encodeConstRecord, decodeConstRecordStream, hK, hU, hHi0, hLoF, hM16, hZ31, hO31, bind, Except.bind]
  induction cs generalizing rest with
  | nil => rfl
  | cons c cs ih => simp [encodeConstTable, decodeConstTable, List.append_assoc, hOne, ih, bind, Except.bind]

theorem bytecodeFnTable_wire_roundtrip (fs : List BytecodeFnRecord) (rest : List UInt32) :
    decodeFnTable fs.length (encodeFnTable fs ++ rest) = .ok (fs, rest) := by
  induction fs generalizing rest with
  | nil => rfl
  | cons f fs ih => simp [encodeFnTable, decodeFnTable, encodeBytecodeFn, decodeBytecodeFnStream, unpackU16Pair_pack, ih, bind, Except.bind]

theorem flatOpStream_wire_roundtrip (ops : List FlatOpWire) (rest : List UInt32) :
    decodeOpStream ops.length (encodeOpStream ops ++ rest) = .ok (ops, rest) := by
  have hOne : ∀ (op : FlatOpWire) (r : List UInt32), decodeFlatOpStream (encodeFlatOp op ++ r) = .ok (op, r) := by
    intro op r
    have hS : ∀ s : ScalarTy, ScalarTy.ofU32 (s.toU32 % 65536) = .ok s := fun s => by cases s <;> rfl
    have hL : ∀ ty : LnirTy, LnirTy.ofU32 (ty.toU32 % 65536) = .ok ty :=
      fun ty => by cases ty with | scalar s => cases s <;> rfl | _ => rfl
    have hM : ∀ m : TransparencyMode, TransparencyMode.ofU8 m.toU8 = .ok m := fun m => by cases m <;> rfl
    cases op <;> simp [encodeFlatOp, decodeFlatOpStream, unpackHeaderWord_pack, unpackU16Pair_pack, hS, hL, hM, bind, Except.bind]
  induction ops generalizing rest with
  | nil => rfl
  | cons op ops ih => simp [encodeOpStream, decodeOpStream, List.append_assoc, hOne, ih, bind, Except.bind]

end LeanNative.GPU.Meta.DeviceBytecodeCodec
