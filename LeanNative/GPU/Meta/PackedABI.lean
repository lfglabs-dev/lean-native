/-!
# Opt-in GPU `MetaM` Packed ABI Foundation (`LeanNative.GPU.Meta.PackedABI`)

Defines the compact 32/64/128-bit GPU ABI codecs (`ArenaRef`, `LevelRef`,
`PackedLevel`, `PackedExpr`, `PackedFlatOp`, `MetaTrapOp`, `MgpuABI`) together with
kernel-proved tag round-trips, invalid-tag rejection, 128-bit bitfield isolation,
and 16-byte aligned per-job slab geometry theorems.
-/

namespace LeanNative.GPU.Meta.PackedABI

@[inline] def mixHash64 (a b : UInt64) : UInt64 :=
  (a ^^^ (b + 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9

/-- 32-bit Arena expression reference (`bit 31 = 1` local, `0xFFFFFFFF = none`). -/
structure ArenaRef where
  raw : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable

namespace ArenaRef
def none : ArenaRef := ⟨0xFFFFFFFF⟩
@[inline] def isNone (r : ArenaRef) : Bool := r.raw == 0xFFFFFFFF
@[inline] def isSome (r : ArenaRef) : Bool := r.raw != 0xFFFFFFFF
@[inline] def mkPersistent (idx : Nat) : ArenaRef := ⟨idx.toUInt32 &&& 0x7FFFFFFF⟩
@[inline] def mkLocal (idx : Nat) : ArenaRef := ⟨(idx.toUInt32 &&& 0x7FFFFFFF) ||| 0x80000000⟩
@[inline] def isPersistent (r : ArenaRef) : Bool := r.raw != 0xFFFFFFFF && (r.raw &&& 0x80000000) == 0
@[inline] def isLocal (r : ArenaRef) : Bool := r.raw != 0xFFFFFFFF && (r.raw &&& 0x80000000) != 0
@[inline] def index (r : ArenaRef) : Nat := (r.raw &&& 0x7FFFFFFF).toNat
end ArenaRef

/-- 30-bit Universe Level reference (`0..0x3FFFFFFF`, `0x3FFFFFFF = none`). -/
structure LevelRef where
  raw : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable

namespace LevelRef
def none : LevelRef := ⟨0x3FFFFFFF⟩
@[inline] def isNone (r : LevelRef) : Bool := (r.raw &&& 0x3FFFFFFF) == 0x3FFFFFFF
@[inline] def isSome (r : LevelRef) : Bool := (r.raw &&& 0x3FFFFFFF) != 0x3FFFFFFF
@[inline] def mkPersistent (idx : Nat) : LevelRef := ⟨idx.toUInt32 &&& 0x1FFFFFFF⟩
@[inline] def mkLocal (idx : Nat) : LevelRef := ⟨(idx.toUInt32 &&& 0x1FFFFFFF) ||| 0x20000000⟩
@[inline] def isPersistent (r : LevelRef) : Bool := !r.isNone && (r.raw &&& 0x20000000) == 0
@[inline] def isLocal (r : LevelRef) : Bool := !r.isNone && (r.raw &&& 0x20000000) != 0
@[inline] def index (r : LevelRef) : Nat := (r.raw &&& 0x1FFFFFFF).toNat
end LevelRef

inductive LevelTag where
  | zero | succ | max | imax | param | mvar
  deriving Repr, DecidableEq, Inhabited, BEq

namespace LevelTag
def toUInt64 : LevelTag → UInt64
  | .zero => 0 | .succ => 1 | .max => 2 | .imax => 3 | .param => 4 | .mvar => 5
def ofUInt64? : UInt64 → Option LevelTag
  | 0 => some .zero | 1 => some .succ | 2 => some .max
  | 3 => some .imax | 4 => some .param | 5 => some .mvar | _ => Option.none
end LevelTag

structure PackedLevel where
  word : UInt64
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable

namespace PackedLevel
def pack (tag : LevelTag) (a b : UInt32 := 0) : PackedLevel :=
  ⟨(tag.toUInt64 <<< 60) ||| (((a &&& 0x3FFFFFFF).toUInt64) <<< 30) ||| ((b &&& 0x3FFFFFFF).toUInt64)⟩
def tag? (pl : PackedLevel) : Option LevelTag := LevelTag.ofUInt64? (pl.word >>> 60)
def rawA (pl : PackedLevel) : UInt32 := ((pl.word >>> 30) &&& 0x3FFFFFFF).toUInt32
def rawB (pl : PackedLevel) : UInt32 := (pl.word &&& 0x3FFFFFFF).toUInt32
def refA (pl : PackedLevel) : LevelRef := ⟨pl.rawA⟩
def refB (pl : PackedLevel) : LevelRef := ⟨pl.rawB⟩
end PackedLevel

inductive ExprTag where
  | bvar | fvar | mvar | sort | const | app | lam | forallE | letE | lit | mdata | proj
  deriving Repr, DecidableEq, Inhabited, BEq

namespace ExprTag
def toUInt64 : ExprTag → UInt64
  | .bvar => 0 | .fvar => 1 | .mvar => 2 | .sort => 3 | .const => 4 | .app => 5
  | .lam => 6 | .forallE => 7 | .letE => 8 | .lit => 9 | .mdata => 10 | .proj => 11
def ofUInt64? : UInt64 → Option ExprTag
  | 0 => some .bvar | 1 => some .fvar | 2 => some .mvar | 3 => some .sort
  | 4 => some .const | 5 => some .app | 6 => some .lam | 7 => some .forallE
  | 8 => some .letE | 9 => some .lit | 10 => some .mdata | 11 => some .proj
  | _ => Option.none
end ExprTag

inductive BinderKind where
  | default | implicit | strictImplicit | instImplicit
  deriving Repr, DecidableEq, Inhabited, BEq

namespace BinderKind
def toUInt8 : BinderKind → UInt8
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
def ofUInt8 : UInt8 → BinderKind
  | 1 => .implicit | 2 => .strictImplicit | 3 => .instImplicit | _ => .default
end BinderKind

/-- 128-bit (`lo`, `hi`) packed representation covering all 12 `Lean.Expr` constructors. -/
structure PackedExpr where
  lo : UInt64
  hi : UInt64
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable

namespace PackedExpr
def flagLooseBVar : UInt8 := 1
def flagHasMVar   : UInt8 := 2
def flagHasFVar   : UInt8 := 4
def pack (tag : ExprTag) (subKind : UInt8 := 0) (flags : UInt8 := 0)
    (hash16 : UInt16 := 0) (a b c : UInt32 := 0) : PackedExpr :=
  let lo : UInt64 :=
    (tag.toUInt64 <<< 60) |||
    (((subKind &&& 0xF).toUInt64) <<< 56) |||
    ((flags.toUInt64) <<< 48) |||
    ((hash16.toUInt64) <<< 32) |||
    a.toUInt64
  let hi : UInt64 := (b.toUInt64 <<< 32) ||| c.toUInt64
  { lo, hi }
def tag? (e : PackedExpr) : Option ExprTag := ExprTag.ofUInt64? (e.lo >>> 60)
def subKind (e : PackedExpr) : UInt8 := ((e.lo >>> 56) &&& 0xF).toUInt8
def flags (e : PackedExpr) : UInt8 := ((e.lo >>> 48) &&& 0xFF).toUInt8
def hash16 (e : PackedExpr) : UInt16 := ((e.lo >>> 32) &&& 0xFFFF).toUInt16
def a (e : PackedExpr) : UInt32 := (e.lo &&& 0xFFFFFFFF).toUInt32
def b (e : PackedExpr) : UInt32 := (e.hi >>> 32).toUInt32
def c (e : PackedExpr) : UInt32 := (e.hi &&& 0xFFFFFFFF).toUInt32
def refA (e : PackedExpr) : ArenaRef := ⟨e.a⟩
def refB (e : PackedExpr) : ArenaRef := ⟨e.b⟩
def refC (e : PackedExpr) : ArenaRef := ⟨e.c⟩
def hasLooseBVar (e : PackedExpr) : Bool := (e.flags &&& flagLooseBVar) != 0
def hasMVar (e : PackedExpr) : Bool := (e.flags &&& flagHasMVar) != 0
def hasFVar (e : PackedExpr) : Bool := (e.flags &&& flagHasFVar) != 0
end PackedExpr

inductive MetaTrapOp where
  | metaWhnf | metaInferType | metaIsDefEq | metaSynthInstance (strict : Bool)
  | metaMVarGetType | metaMVarAssign | metaMVarIsAssigned | metaSaveState
  | metaRestoreState | metaMkFreshMVar | exprApp | exprConst | exprMVarId
  deriving Repr, DecidableEq, Inhabited, BEq

namespace MetaTrapOp
def toUInt8 : MetaTrapOp → UInt8
  | .metaWhnf => 0 | .metaInferType => 1 | .metaIsDefEq => 2
  | .metaSynthInstance false => 3 | .metaSynthInstance true => 4
  | .metaMVarGetType => 5 | .metaMVarAssign => 6 | .metaMVarIsAssigned => 7
  | .metaSaveState => 8 | .metaRestoreState => 9 | .metaMkFreshMVar => 10
  | .exprApp => 11 | .exprConst => 12 | .exprMVarId => 13
def ofUInt8? : UInt8 → Option MetaTrapOp
  | 0 => some .metaWhnf | 1 => some .metaInferType | 2 => some .metaIsDefEq
  | 3 => some (.metaSynthInstance false) | 4 => some (.metaSynthInstance true)
  | 5 => some .metaMVarGetType | 6 => some .metaMVarAssign | 7 => some .metaMVarIsAssigned
  | 8 => some .metaSaveState | 9 => some .metaRestoreState | 10 => some .metaMkFreshMVar
  | 11 => some .exprApp | 12 => some .exprConst | 13 => some .exprMVarId | _ => Option.none
end MetaTrapOp

structure PackedFlatOp where
  lo : UInt64 := 0
  hi : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable

namespace PackedFlatOp
def pack (opcode subOp : UInt8) (dst a0 a1 : UInt16) (w0 w1 : UInt32) : PackedFlatOp :=
  let lo : UInt64 := opcode.toUInt64 ||| (subOp.toUInt64 <<< 8) ||| (dst.toUInt64 <<< 16) |||
    (a0.toUInt64 <<< 32) ||| (a1.toUInt64 <<< 48)
  let hi : UInt64 := w0.toUInt64 ||| (w1.toUInt64 <<< 32)
  { lo, hi }
def opcode (p : PackedFlatOp) : UInt8 := (p.lo &&& 0xFF).toUInt8
def subOp (p : PackedFlatOp) : UInt8 := ((p.lo >>> 8) &&& 0xFF).toUInt8
def dst (p : PackedFlatOp) : UInt16 := ((p.lo >>> 16) &&& 0xFFFF).toUInt16
def a0 (p : PackedFlatOp) : UInt16 := ((p.lo >>> 32) &&& 0xFFFF).toUInt16
def a1 (p : PackedFlatOp) : UInt16 := ((p.lo >>> 48) &&& 0xFFFF).toUInt16
def w0 (p : PackedFlatOp) : UInt32 := (p.hi &&& 0xFFFFFFFF).toUInt32
def w1 (p : PackedFlatOp) : UInt32 := (p.hi >>> 32).toUInt32
end PackedFlatOp

namespace MgpuABI
def magic : UInt64 := 0x4D47505530303032
def version : UInt32 := 2
def sectionCount : Nat := 12
def sectionDirOffset : Nat := 128
def sectionEntryBytes : Nat := 16
def payloadStartOffset : Nat := 320
def opTrapMetaM : UInt8 := 14
def jobHeaderBytes : Nat := 128
def exprCap : Nat := 1024
def levelCap : Nat := 256
def extraCap : Nat := 1024
def mvarCap : Nat := 128
def mvarSlotBytes : Nat := 32
def lmvarCap : Nat := 64
def trailCap : Nat := 512
def lctxCap : Nat := 128
def lctxEntryBytes : Nat := 16
def regCap : Nat := 256
def regBytes : Nat := 16
def frameCap : Nat := 32
def frameBytes : Nat := 16
def heapCap : Nat := 256
def heapObjBytes : Nat := 144
def rpcWitnessCap : Nat := 16
def jobOffExprLo : Nat := jobHeaderBytes
def jobOffExprHi : Nat := jobOffExprLo + exprCap * 8
def jobOffLevels : Nat := jobOffExprHi + exprCap * 8
def jobOffExtra : Nat := jobOffLevels + levelCap * 8
def jobOffMVars : Nat := jobOffExtra + extraCap * 4
def jobOffLMVars : Nat := jobOffMVars + mvarCap * mvarSlotBytes
def jobOffTrail : Nat := jobOffLMVars + lmvarCap * 4
def jobOffLCtx : Nat := jobOffTrail + trailCap * 8
def jobOffRegs : Nat := jobOffLCtx + lctxCap * lctxEntryBytes
def jobOffFrames : Nat := jobOffRegs + regCap * regBytes
def jobOffHeap : Nat := jobOffFrames + frameCap * frameBytes
def jobOffRpcWitness : Nat := jobOffHeap + heapCap * heapObjBytes
def jobSlabRawBytes : Nat := jobOffRpcWitness + rpcWitnessCap * 8
def jobSlabBytes : Nat := ((jobSlabRawBytes + 15) / 16) * 16
end MgpuABI

theorem levelTag_roundtrip_and_invalid_rejected :
    (∀ t : LevelTag, LevelTag.ofUInt64? t.toUInt64 = some t) ∧
    LevelTag.ofUInt64? 6 = none ∧
    LevelTag.ofUInt64? 15 = none :=
  ⟨fun t => by cases t <;> rfl, rfl, rfl⟩

theorem exprTag_roundtrip_and_invalid_rejected :
    (∀ t : ExprTag, ExprTag.ofUInt64? t.toUInt64 = some t) ∧
    ExprTag.ofUInt64? 12 = none ∧
    ExprTag.ofUInt64? 15 = none :=
  ⟨fun t => by cases t <;> rfl, rfl, rfl⟩

theorem metaTrapOp_roundtrip_and_invalid_rejected :
    (∀ op : MetaTrapOp, MetaTrapOp.ofUInt8? op.toUInt8 = some op) ∧
    MetaTrapOp.ofUInt8? 14 = none ∧
    MetaTrapOp.ofUInt8? 255 = none :=
  ⟨fun op => by
    cases op with
    | metaSynthInstance b => cases b <;> rfl
    | _ => rfl, rfl, rfl⟩

theorem packedExpr_bitfield_isolation_witness :
    let e := PackedExpr.pack .proj 0xF 0xFF 0xFFFF 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF
    let eAsym := PackedExpr.pack .bvar 0xFF 0xA5 0x39E7 0x12345678 0x9ABCDEF0 0xDEADBEEF
    e.tag? = some .proj ∧ e.subKind = 0xF ∧ e.flags = 0xFF ∧ e.hash16 = 0xFFFF ∧
    e.a = 0xFFFFFFFF ∧ e.b = 0xFFFFFFFF ∧ e.c = 0xFFFFFFFF ∧
    eAsym.tag? = some .bvar ∧ eAsym.subKind = 0xF ∧ eAsym.flags = 0xA5 ∧ eAsym.hash16 = 0x39E7 ∧
    eAsym.a = 0x12345678 ∧ eAsym.b = 0x9ABCDEF0 ∧ eAsym.c = 0xDEADBEEF := by
  decide

theorem packedFlatOp_bitfield_isolation_witness :
    let p := PackedFlatOp.pack 0xFF 0xFF 0xFFFF 0xFFFF 0xFFFF 0xFFFFFFFF 0xFFFFFFFF
    let pAsym := PackedFlatOp.pack MgpuABI.opTrapMetaM 0x04 0x1234 0x5678 0x9ABC 0x13579BDF 0x2468ACE0
    p.opcode = 0xFF ∧ p.subOp = 0xFF ∧ p.dst = 0xFFFF ∧ p.a0 = 0xFFFF ∧ p.a1 = 0xFFFF ∧
    p.w0 = 0xFFFFFFFF ∧ p.w1 = 0xFFFFFFFF ∧
    pAsym.opcode = MgpuABI.opTrapMetaM ∧ pAsym.subOp = 0x04 ∧ pAsym.dst = 0x1234 ∧
    pAsym.a0 = 0x5678 ∧ pAsym.a1 = 0x9ABC ∧ pAsym.w0 = 0x13579BDF ∧ pAsym.w1 = 0x2468ACE0 := by
  decide

theorem mgpuABI_layout_alignment_and_slab_bounds :
    MgpuABI.payloadStartOffset = 320 ∧
    MgpuABI.payloadStartOffset = MgpuABI.sectionDirOffset + MgpuABI.sectionCount * MgpuABI.sectionEntryBytes ∧
    MgpuABI.jobSlabBytes = 74752 ∧ MgpuABI.jobSlabBytes % 16 = 0 ∧
    MgpuABI.jobOffExprLo < MgpuABI.jobOffExprHi ∧ MgpuABI.jobOffHeap < MgpuABI.jobOffRpcWitness ∧
    MgpuABI.jobOffRpcWitness < MgpuABI.jobSlabBytes := by
  decide

end LeanNative.GPU.Meta.PackedABI
