/-!
# GPU Per-Warp Job & Arena Slab ABI (`LeanNative.GPU.Meta.DeviceJobSlabABI`)

Defines the `MGPU0002` fixed 74,752-byte per-warp job & arena slab layout, region
offsets and capacities, arena capacity validation, 128-byte `JobSlabHeader` host-device
marshaling, and kernel-proved non-overlap, alignment, and roundtrip theorems.
-/

namespace LeanNative.GPU.Meta.DeviceJobSlabABI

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
def jobSlabUnpaddedBytes : Nat := jobOffRpcWitness + rpcWitnessCap * 8
def jobSlabBytes : Nat := ((jobSlabUnpaddedBytes + 15) / 16) * 16

inductive SlabRegion where
  | header | exprLo | exprHi | levels | extra | mvars | lmvars | trail | lctx | regs | frames | heap | rpcWitness
  deriving Repr, DecidableEq, Inhabited, BEq

def allRegions : List SlabRegion :=
  [.header, .exprLo, .exprHi, .levels, .extra, .mvars, .lmvars, .trail, .lctx, .regs, .frames, .heap, .rpcWitness]

def regionOffset : SlabRegion → Nat
  | .header => 0 | .exprLo => jobOffExprLo | .exprHi => jobOffExprHi | .levels => jobOffLevels
  | .extra => jobOffExtra | .mvars => jobOffMVars | .lmvars => jobOffLMVars | .trail => jobOffTrail
  | .lctx => jobOffLCtx | .regs => jobOffRegs | .frames => jobOffFrames | .heap => jobOffHeap
  | .rpcWitness => jobOffRpcWitness

def regionElemStride : SlabRegion → Nat
  | .header => jobHeaderBytes | .exprLo => 8 | .exprHi => 8 | .levels => 8 | .extra => 4
  | .mvars => mvarSlotBytes | .lmvars => 4 | .trail => 8 | .lctx => lctxEntryBytes
  | .regs => regBytes | .frames => frameBytes | .heap => heapObjBytes | .rpcWitness => 8

def regionCap : SlabRegion → Nat
  | .header => 1 | .exprLo => exprCap | .exprHi => exprCap | .levels => levelCap | .extra => extraCap
  | .mvars => mvarCap | .lmvars => lmvarCap | .trail => trailCap | .lctx => lctxCap
  | .regs => regCap | .frames => frameCap | .heap => heapCap | .rpcWitness => rpcWitnessCap

def regionBytes (r : SlabRegion) : Nat := regionCap r * regionElemStride r
def jobElementOffset (jobIdx : Nat) (r : SlabRegion) (elemIdx : Nat) : Nat :=
  jobIdx * jobSlabBytes + regionOffset r + elemIdx * regionElemStride r

structure ArenaCapsState where
  exprLo : Array UInt64 := #[]
  exprHi : Array UInt64 := #[]
  exprTop : Nat := 0
  levels : Array UInt64 := #[]
  levelTop : Nat := 0
  extra : Array UInt32 := #[]
  extraTop : Nat := 0
  mvarTop : Nat := 0
  lmvarTop : Nat := 0
  trailTop : Nat := 0
  lctxTop : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq

def arenaCapsOk (a : ArenaCapsState) : Bool :=
  a.exprTop ≤ exprCap && a.exprTop ≤ a.exprLo.size && a.exprTop ≤ a.exprHi.size &&
  a.levelTop ≤ levelCap && a.levelTop ≤ a.levels.size && a.extraTop ≤ extraCap &&
  a.extraTop ≤ a.extra.size && a.mvarTop ≤ mvarCap && a.lmvarTop ≤ lmvarCap &&
  a.trailTop ≤ trailCap && a.lctxTop ≤ lctxCap

def validateArenaCaps (a : ArenaCapsState) : Except String Unit :=
  if a.exprTop > exprCap then .error s!"MGPU0002: exprTop {a.exprTop} > {exprCap}"
  else if a.mvarTop > mvarCap then .error s!"MGPU0002: mvarTop {a.mvarTop} > {mvarCap}"
  else if arenaCapsOk a then .ok ()
  else .error "MGPU0002: arena capacity or array bound exceeded"

inductive VmYieldStatus where
  | running | whnf | isDefEq | discrMatch32 | hostRpc | metaTrap (op : UInt8) | haltOk | haltErr (errOff : UInt32)
  deriving Repr, DecidableEq, Inhabited, BEq

structure JobHeaderWire where
  jobId : UInt32
  status : VmYieldStatus
  retTag : UInt8
  retAux : UInt16
  retBits : UInt64
  rootMVarId : UInt32
  exprTop : UInt32
  levelTop : UInt32
  extraTop : UInt32
  mvarTop : UInt32
  lmvarTop : UInt32
  trailTop : UInt32
  lctxTop : UInt32
  nextFVar : UInt32
  fnIdx : UInt32
  pc : UInt32
  regBase : UInt32
  regsSize : UInt32
  framesSize : UInt32
  objTop : UInt32
  trapResumePc : UInt32
  trapDstReg : UInt16
  trapMetaOp : UInt8
  witnessSize : UInt32
  vmId : UInt32
  trapLhsRaw : UInt32
  trapRhsRaw : UInt32
  trapMode : UInt32
  trapAuxOff : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq

structure WarpOutSummary where
  jobId : UInt32
  succeeded : Bool
  retTag : UInt8
  retBits : UInt64
  rootMVarId : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq

def statusCodeOf : VmYieldStatus → UInt32
  | .running => 0 | .whnf => 1 | .isDefEq => 2 | .discrMatch32 => 3
  | .hostRpc => 4 | .metaTrap _ => 5 | .haltOk => 6 | .haltErr _ => 7

def statusOfWords (code trapMetaOp : UInt8) (errOff : UInt32) : Except String VmYieldStatus :=
  match code with
  | 0 => .ok .running | 1 => .ok .whnf | 2 => .ok .isDefEq | 3 => .ok .discrMatch32
  | 4 => .ok .hostRpc | 5 => .ok (.metaTrap trapMetaOp) | 6 => .ok .haltOk | 7 => .ok (.haltErr errOff)
  | c => .error s!"MGPU0002: invalid job status {c}"

def packRetMeta (tag : UInt8) (aux : UInt16) : UInt32 := tag.toUInt32 ||| (aux.toUInt32 <<< 16)
def unpackRetMeta (w : UInt32) : UInt8 × UInt16 := ((w &&& 0xFF).toUInt8, (w >>> 16).toUInt16)
def packTrapRegOp (dst : UInt16) (op : UInt8) : UInt32 := dst.toUInt32 ||| (op.toUInt32 <<< 16)
def unpackTrapRegOp (w : UInt32) : UInt16 × UInt8 := ((w &&& 0xFFFF).toUInt16, ((w >>> 16) &&& 0xFF).toUInt8)
def packU64Lo (x : UInt64) : UInt32 := (x &&& 0xFFFFFFFF).toUInt32
def packU64Hi (x : UInt64) : UInt32 := (x >>> 32).toUInt32
def unpackU64Pair (lo hi : UInt32) : UInt64 := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
def headerCapsOk (w7 w8 w9 w10 w11 w12 w13 w18 w19 w20 w23 : UInt32) : Bool :=
  w7.toNat ≤ exprCap && w8.toNat ≤ levelCap && w9.toNat ≤ extraCap && w10.toNat ≤ mvarCap &&
  w11.toNat ≤ lmvarCap && w12.toNat ≤ trailCap && w13.toNat ≤ lctxCap &&
  w18.toNat ≤ regCap && w19.toNat ≤ frameCap && w20.toNat ≤ heapCap && w23.toNat ≤ rpcWitnessCap

def encodeJobHeaderWords (h : JobHeaderWire) : List UInt32 :=
  let succeeded : UInt32 := match h.status with | .haltOk => 1 | _ => 0
  let errOff : UInt32 := match h.status with | .haltErr o => o | _ => 0xFFFFFFFF
  let effectiveMop : UInt8 := match h.status with | .metaTrap m => m | _ => h.trapMetaOp
  [h.jobId, statusCodeOf h.status, succeeded, packRetMeta h.retTag h.retAux,
   packU64Lo h.retBits, packU64Hi h.retBits, h.rootMVarId,
   h.exprTop, h.levelTop, h.extraTop, h.mvarTop, h.lmvarTop, h.trailTop, h.lctxTop, h.nextFVar,
   h.fnIdx, h.pc, h.regBase, h.regsSize, h.framesSize, h.objTop,
   h.trapResumePc, packTrapRegOp h.trapDstReg effectiveMop, h.witnessSize, errOff,
   h.vmId, h.trapLhsRaw, h.trapRhsRaw, h.trapMode, h.trapAuxOff, h.trapMetaOp.toUInt32, 0]

def decodeJobHeaderWords : List UInt32 → Except String JobHeaderWire
  | [w0, w1, _w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
     w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, _w31] => do
    if !headerCapsOk w7 w8 w9 w10 w11 w12 w13 w18 w19 w20 w23 then
      throw "MGPU0002: decoded cap overflow"
    if w1.toNat > 7 then throw s!"MGPU0002: invalid status code {w1}"
    let (retTag, retAux) := unpackRetMeta w3
    let (trapDstReg, effMop) := unpackTrapRegOp w22
    let status ← statusOfWords w1.toUInt8 effMop w24
    return {
      jobId := w0, status, retTag, retAux, retBits := unpackU64Pair w4 w5, rootMVarId := w6
      exprTop := w7, levelTop := w8, extraTop := w9, mvarTop := w10, lmvarTop := w11, trailTop := w12, lctxTop := w13
      nextFVar := w14, fnIdx := w15, pc := w16, regBase := w17, regsSize := w18, framesSize := w19, objTop := w20
      trapResumePc := w21, trapDstReg, trapMetaOp := w30.toUInt8, witnessSize := w23, vmId := w25
      trapLhsRaw := w26, trapRhsRaw := w27, trapMode := w28, trapAuxOff := w29
    }
  | _ => .error "MGPU0002: JobSlabHeader must be 32 words (128 bytes)"

def decodeWarpOutSummary (words : List UInt32) : Except String WarpOutSummary := do
  let h ← decodeJobHeaderWords words
  return { jobId := h.jobId, succeeded := h.status == .haltOk, retTag := h.retTag, retBits := h.retBits, rootMVarId := h.rootMVarId }

def validJobHeader (h : JobHeaderWire) : Prop :=
  h.exprTop.toNat ≤ exprCap ∧ h.levelTop.toNat ≤ levelCap ∧ h.extraTop.toNat ≤ extraCap ∧
  h.mvarTop.toNat ≤ mvarCap ∧ h.lmvarTop.toNat ≤ lmvarCap ∧ h.trailTop.toNat ≤ trailCap ∧
  h.lctxTop.toNat ≤ lctxCap ∧ h.regsSize.toNat ≤ regCap ∧ h.framesSize.toNat ≤ frameCap ∧
  h.objTop.toNat ≤ heapCap ∧ h.witnessSize.toNat ≤ rpcWitnessCap

private theorem bv64_mod_pow32 (y : BitVec 64) (k : Nat) (hk : k < 32) :
    (y % 4294967296#64)[k]'(by omega) = y[k]'(by omega) := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_umod, show (4294967296#64).toNat = 2 ^ 32 from rfl,
    Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, ← BitVec.getElem_eq_testBit_toNat]

private theorem maskFFFFFFFF64_elem (k : Nat) (hk : k < 64) :
    (4294967295#64)[k] = decide (k < 32) := by
  rw [BitVec.getElem_eq_testBit_toNat, show (4294967295#64).toNat = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]

private theorem unpackRetMeta_pack (t : UInt8) (a : UInt16) : unpackRetMeta (packRetMeta t a) = (t, a) := by
  have h1 : (packRetMeta t a &&& 0xFF).toUInt8 = t := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hMask : (255#8)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat, show (255#8).toNat = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hi
    simp [packRetMeta, hi, hMask]
  have h2 : (packRetMeta t a >>> 16).toUInt16 = a := by
    apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [packRetMeta, hi, (by omega : 16 + i < 32), BitVec.getLsbD_of_ge t.toBitVec (16 + i) (by omega),
      decide_eq_false (by omega : ¬(16 + i < 16))]
  exact Prod.ext h1 h2

private theorem unpackTrapRegOp_pack (d : UInt16) (o : UInt8) : unpackTrapRegOp (packTrapRegOp d o) = (d, o) := by
  have h1 : (packTrapRegOp d o &&& 0xFFFF).toUInt16 = d := by
    apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hMask : (65535#16)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat, show (65535#16).toNat = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hi
    simp [packTrapRegOp, hi, hMask]
  have h2 : ((packTrapRegOp d o >>> 16) &&& 0xFF).toUInt8 = o := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hMask : (255#8)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat, show (255#8).toNat = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hi
    simp [packTrapRegOp, hi, (by omega : 16 + i < 32), decide_eq_false (by omega : ¬(16 + i < 16)), hMask]
  exact Prod.ext h1 h2

private theorem unpackU64Pair_pack (x : UInt64) :
    unpackU64Pair (packU64Lo x) (packU64Hi x) = x := by
  unfold unpackU64Pair packU64Lo packU64Hi
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (by omega : i < 32 ∨ (32 ≤ i ∧ i < 64)) with h | ⟨h1, h2⟩
  · simp [hi, bv64_mod_pow32 _ i h, maskFFFFFFFF64_elem i hi, h]
  · simp [hi, bv64_mod_pow32 (x.toBitVec >>> 32) (i - 32) (by omega), maskFFFFFFFF64_elem i hi,
      decide_eq_false (by omega : ¬(i < 32)), (by omega : 32 + (i - 32) = i)]

def checkRegionDisjoint (r1 r2 : SlabRegion) : Bool :=
  (r1 == r2) || (regionOffset r1 + regionBytes r1 ≤ regionOffset r2) || (regionOffset r2 + regionBytes r2 ≤ regionOffset r1)
def checkRegionBounds (r : SlabRegion) : Bool :=
  regionOffset r % 16 == 0 && regionOffset r + regionBytes r ≤ jobSlabBytes && allRegions.all (checkRegionDisjoint r)

theorem slabRegions_aligned_ordered_and_disjoint (r1 r2 : SlabRegion) :
    regionOffset r1 % 16 = 0 ∧ regionOffset r1 + regionBytes r1 ≤ jobSlabBytes ∧ jobSlabBytes = 74752 ∧
    jobSlabBytes % 16 = 0 ∧
    (r1 ≠ r2 → regionOffset r1 + regionBytes r1 ≤ regionOffset r2 ∨ regionOffset r2 + regionBytes r2 ≤ regionOffset r1) := by
  have hMem : ∀ r : SlabRegion, r ∈ allRegions := fun r => by cases r <;> simp [allRegions]
  have hAll : allRegions.all checkRegionBounds = true := by decide
  have hOk1 : checkRegionBounds r1 = true := List.all_eq_true.mp hAll r1 (hMem r1)
  simp only [checkRegionBounds, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk1
  refine ⟨hOk1.1.1, hOk1.1.2, rfl, rfl, fun hne => ?_⟩
  have hBeq : (r1 == r2) = false := by cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl
  simpa [checkRegionDisjoint, hBeq] using List.all_eq_true.mp hOk1.2 r2 (hMem r2)

theorem jobElementOffset_within_slab_and_disjoint
    (j1 j2 : Nat) (r1 r2 : SlabRegion) (e1 e2 : Nat)
    (he1 : e1 < regionCap r1) (he2 : e2 < regionCap r2) :
    j1 * jobSlabBytes ≤ jobElementOffset j1 r1 e1 ∧
    jobElementOffset j1 r1 e1 + regionElemStride r1 ≤ (j1 + 1) * jobSlabBytes ∧
    (j1 ≠ j2 ∨ r1 ≠ r2 →
      jobElementOffset j1 r1 e1 + regionElemStride r1 ≤ jobElementOffset j2 r2 e2 ∨
      jobElementOffset j2 r2 e2 + regionElemStride r2 ≤ jobElementOffset j1 r1 e1) := by
  have hb1 : regionOffset r1 + regionBytes r1 ≤ jobSlabBytes := (slabRegions_aligned_ordered_and_disjoint r1 r2).2.1
  have hb2 : regionOffset r2 + regionBytes r2 ≤ jobSlabBytes := (slabRegions_aligned_ordered_and_disjoint r2 r1).2.1
  have heB1 : (e1 + 1) * regionElemStride r1 ≤ regionBytes r1 := Nat.mul_le_mul_right _ he1
  have heB2 : (e2 + 1) * regionElemStride r2 ≤ regionBytes r2 := Nat.mul_le_mul_right _ he2
  unfold jobElementOffset
  have hm1 : e1 * regionElemStride r1 + regionElemStride r1 = (e1 + 1) * regionElemStride r1 := by rw [Nat.add_mul, Nat.one_mul]
  have hm2 : e2 * regionElemStride r2 + regionElemStride r2 = (e2 + 1) * regionElemStride r2 := by rw [Nat.add_mul, Nat.one_mul]
  refine ⟨by omega, by rw [Nat.add_mul, Nat.one_mul]; omega, fun hdiff => ?_⟩
  rcases hdiff with hj | hr
  · rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · left; have hj1 : (j1 + 1) * jobSlabBytes ≤ j2 * jobSlabBytes := Nat.mul_le_mul_right _ hlt; rw [Nat.add_mul, Nat.one_mul] at hj1; omega
    · right; have hj2 : (j2 + 1) * jobSlabBytes ≤ j1 * jobSlabBytes := Nat.mul_le_mul_right _ hgt; rw [Nat.add_mul, Nat.one_mul] at hj2; omega
  · by_cases hjEq : j1 = j2
    · subst hjEq
      rcases (slabRegions_aligned_ordered_and_disjoint r1 r2).2.2.2.2 hr with h12 | h21
      · left; omega
      · right; omega
    · rcases Nat.lt_or_gt_of_ne hjEq with hlt | hgt
      · left; have hj1 : (j1 + 1) * jobSlabBytes ≤ j2 * jobSlabBytes := Nat.mul_le_mul_right _ hlt; rw [Nat.add_mul, Nat.one_mul] at hj1; omega
      · right; have hj2 : (j2 + 1) * jobSlabBytes ≤ j1 * jobSlabBytes := Nat.mul_le_mul_right _ hgt; rw [Nat.add_mul, Nat.one_mul] at hj2; omega

theorem validateArenaCaps_iff_and_overflow_rejected (a : ArenaCapsState) :
    (validateArenaCaps a = .ok () ↔
      a.exprTop ≤ exprCap ∧ a.exprTop ≤ a.exprLo.size ∧ a.exprTop ≤ a.exprHi.size ∧
      a.levelTop ≤ levelCap ∧ a.levelTop ≤ a.levels.size ∧ a.extraTop ≤ extraCap ∧ a.extraTop ≤ a.extra.size ∧
      a.mvarTop ≤ mvarCap ∧ a.lmvarTop ≤ lmvarCap ∧ a.trailTop ≤ trailCap ∧ a.lctxTop ≤ lctxCap) ∧
    (a.exprTop > exprCap ∨ a.mvarTop > mvarCap → (validateArenaCaps a).isOk = false) := by
  refine ⟨⟨fun h => ?_, fun hb => ?_⟩, fun hov => ?_⟩
  · unfold validateArenaCaps at h
    by_cases h1 : a.exprTop > exprCap
    · simp [h1] at h
    · by_cases h2 : a.mvarTop > mvarCap
      · simp [h1, h2] at h
      · by_cases hok : arenaCapsOk a = true
        · simp only [arenaCapsOk, Bool.and_eq_true, decide_eq_true_eq] at hok; omega
        · simp [h1, h2, hok] at h
  · rcases hb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩; unfold validateArenaCaps arenaCapsOk
    simp [show ¬(a.exprTop > exprCap) by omega, show ¬(a.mvarTop > mvarCap) by omega, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · unfold validateArenaCaps; rcases hov with he | hm
    · simp [he, Except.isOk, Except.toBool]
    · by_cases he : a.exprTop > exprCap <;> simp [he, hm, Except.isOk, Except.toBool]

theorem jobHeader_marshal_roundtrip (h : JobHeaderWire) (hv : validJobHeader h) :
    (encodeJobHeaderWords h).length = 32 ∧ decodeJobHeaderWords (encodeJobHeaderWords h) = .ok h := by
  rcases hv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hCaps : headerCapsOk h.exprTop h.levelTop h.extraTop h.mvarTop h.lmvarTop h.trailTop h.lctxTop
      h.regsSize h.framesSize h.objTop h.witnessSize = true := by
    simp [headerCapsOk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have hMop : h.trapMetaOp.toUInt32.toUInt8 = h.trapMetaOp := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  refine ⟨by cases h.status <;> rfl, ?_⟩
  cases hs : h.status <;>
    (simp [encodeJobHeaderWords, decodeJobHeaderWords, hs, statusCodeOf, statusOfWords, hCaps,
      unpackRetMeta_pack, unpackTrapRegOp_pack, unpackU64Pair_pack, hMop, bind, Except.bind, pure, Except.pure]
     clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hCaps hMop
     cases h; subst hs; rfl)

end LeanNative.GPU.Meta.DeviceJobSlabABI
