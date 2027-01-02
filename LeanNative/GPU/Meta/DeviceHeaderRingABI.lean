/-!
# GPU Device Superblock Header & RPC Ring ABI (`LeanNative.GPU.Meta.DeviceHeaderRingABI`)

Defines the `MGPU0002` superblock header parser/validator, 12-section directory stride and
16-byte alignment checks, lock-free RPC ring cursor invariants, and `secRpcRing` slot
read/write helpers with kernel-proved alignment, rejection, and ring-pointer theorems.
-/

namespace LeanNative.GPU.Meta.DeviceHeaderRingABI

def magic : UInt64 := 0x4D47505530303032
def version : UInt32 := 2
def headerBytes : Nat := 128
def sectionCount : Nat := 12
def sectionDirOffset : Nat := 128
def sectionEntryBytes : Nat := 16
def payloadStartOffset : Nat := 320
def offMagic : Nat := 0
def offVersion : Nat := 8
def offFlags : Nat := 12
def offNumJobs : Nat := 16
def offNumWarps : Nat := 20
def offStepBudget : Nat := 24
def offMetaFuel : Nat := 28
def offTotalBytes : Nat := 32
def offSectionCount : Nat := 36
def offNextJobIdx : Nat := 80
def offPendingRpcCount : Nat := 84
def secJobSlabs : Nat := 10
def secRpcRing : Nat := 11
def rpcRingSlotBytes : Nat := 256
def rpcMaxPayloadWords : Nat := 14
def rpcReqOffset : Nat := 32
def rpcRespOffset : Nat := 144

structure SectionDesc where
  offset : UInt32
  byteLen : UInt32
  count : UInt32
  stride : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq

structure SuperblockHeader where
  flags : UInt32
  numJobs : UInt32
  numWarps : UInt32
  stepBudget : UInt32
  metaFuel : UInt32
  totalBytes : UInt32
  nextJobIdx : UInt32
  pendingRpcCount : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq

structure RpcRingSlotData where
  state : UInt32
  jobId : UInt32
  vmId : UInt32
  dstReg : UInt16
  rpcKindCode : UInt16
  reqLen : UInt32
  respLen : UInt32
  symStrAuxOff : UInt32
  reqWords : Array UInt64
  respWords : Array UInt64
  deriving Repr, DecidableEq, Inhabited, BEq

structure RingCursor where
  capacity : Nat
  head : Nat
  tail : Nat
  deriving Repr, DecidableEq, Inhabited, BEq

namespace RingCursor
def valid (c : RingCursor) : Prop := 0 < c.capacity ∧ c.tail ≤ c.head ∧ c.head - c.tail ≤ c.capacity
def pendingCount (c : RingCursor) : Nat := c.head - c.tail
def headSlot (c : RingCursor) : Nat := c.head % c.capacity
def tailSlot (c : RingCursor) : Nat := c.tail % c.capacity
def ringPush (c : RingCursor) : Option RingCursor :=
  if c.head - c.tail < c.capacity then some { c with head := c.head + 1 } else none
def ringPop (c : RingCursor) : Option RingCursor :=
  if c.tail < c.head then some { c with tail := c.tail + 1 } else none
end RingCursor

def expectedStride : Nat → Nat
  | 0 => 8 | 1 => 16 | 2 => 4 | 3 => 64 | 4 => 16 | 5 => 48 * 32
  | 6 => 32 | 7 => 16 | 8 => 16 | 9 => 4 | 10 => 74752 | 11 => 256 | _ => 0

def alignPad16 (len : Nat) : Nat :=
  let r := len % 16
  if r == 0 then 0 else 16 - r

def pushZeros (ba : ByteArray) (n : Nat) : ByteArray :=
  Id.run do
    let mut out := ba
    for _ in [0:n] do
      out := out.push 0
    return out

def pushAlign16 (ba : ByteArray) : ByteArray := pushZeros ba (alignPad16 ba.size)

def pushU16LE (ba : ByteArray) (v : UInt16) : ByteArray :=
  (ba.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8

def pushU32LE (ba : ByteArray) (v : UInt32) : ByteArray :=
  let ba := ba.push (v &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 8) &&& 0xFF).toUInt8
  let ba := ba.push ((v >>> 16) &&& 0xFF).toUInt8
  ba.push ((v >>> 24) &&& 0xFF).toUInt8

def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  pushU32LE (pushU32LE ba (v &&& 0xFFFFFFFF).toUInt32) (v >>> 32).toUInt32

def setU32LE (ba : ByteArray) (off : Nat) (v : UInt32) : Except String ByteArray :=
  if off + 4 ≤ ba.size then
    let ba : ByteArray := ⟨ba.data.setIfInBounds off (v &&& 0xFF).toUInt8⟩
    let ba : ByteArray := ⟨ba.data.setIfInBounds (off + 1) ((v >>> 8) &&& 0xFF).toUInt8⟩
    let ba : ByteArray := ⟨ba.data.setIfInBounds (off + 2) ((v >>> 16) &&& 0xFF).toUInt8⟩
    .ok ⟨ba.data.setIfInBounds (off + 3) ((v >>> 24) &&& 0xFF).toUInt8⟩
  else .error s!"MGPU0002: setU32LE out of bounds at {off} (size={ba.size})"

def setU64LE (ba : ByteArray) (off : Nat) (v : UInt64) : Except String ByteArray := do
  let ba ← setU32LE ba off (v &&& 0xFFFFFFFF).toUInt32
  setU32LE ba (off + 4) (v >>> 32).toUInt32

def getU16LE (ba : ByteArray) (off : Nat) : Except String UInt16 :=
  if _ : off + 2 ≤ ba.size then .ok (ba[off].toUInt16 ||| (ba[off + 1].toUInt16 <<< 8))
  else .error s!"MGPU0002: read u16 out of bounds at {off} (size={ba.size})"

def getU32LE (ba : ByteArray) (off : Nat) : Except String UInt32 :=
  if _ : off + 4 ≤ ba.size then
    .ok (ba[off].toUInt32 ||| (ba[off + 1].toUInt32 <<< 8) |||
      (ba[off + 2].toUInt32 <<< 16) ||| (ba[off + 3].toUInt32 <<< 24))
  else .error s!"MGPU0002: read u32 out of bounds at {off} (size={ba.size})"

def getU64LE (ba : ByteArray) (off : Nat) : Except String UInt64 :=
  if _ : off + 8 ≤ ba.size then do
    let lo ← getU32LE ba off
    let hi ← getU32LE ba (off + 4)
    .ok (lo.toUInt64 ||| (hi.toUInt64 <<< 32))
  else .error s!"MGPU0002: read u64 out of bounds at {off} (size={ba.size})"

def parseHeaderPrefix (raw : ByteArray) : Except String SuperblockHeader := do
  if raw.size < payloadStartOffset then throw s!"MGPU0002: buffer too small ({raw.size})"
  let m ← getU64LE raw offMagic
  if m != magic then throw s!"MGPU0002: bad magic {m}"
  let ver ← getU32LE raw offVersion
  if ver != version then throw s!"MGPU0002: unsupported version {ver}"
  let sc ← getU32LE raw offSectionCount
  if sc.toNat != sectionCount then throw s!"MGPU0002: bad sectionCount {sc}"
  let totalBytes ← getU32LE raw offTotalBytes
  if totalBytes.toNat != raw.size then throw s!"MGPU0002: totalBytes mismatch"
  return {
    flags := ← getU32LE raw offFlags, numJobs := ← getU32LE raw offNumJobs
    numWarps := ← getU32LE raw offNumWarps, stepBudget := ← getU32LE raw offStepBudget
    metaFuel := ← getU32LE raw offMetaFuel, totalBytes := totalBytes
    nextJobIdx := ← getU32LE raw offNextJobIdx, pendingRpcCount := ← getU32LE raw offPendingRpcCount
  }

def parseAndValidateHeader (raw : ByteArray) : Except String (SuperblockHeader × Array SectionDesc) := do
  let hdr ← parseHeaderPrefix raw
  let mut secs : Array SectionDesc := Array.emptyWithCapacity sectionCount
  let mut prevEnd : Nat := payloadStartOffset
  for i in [0:sectionCount] do
    let eOff := sectionDirOffset + i * sectionEntryBytes
    let offset ← getU32LE raw eOff
    let byteLen ← getU32LE raw (eOff + 4)
    let count ← getU32LE raw (eOff + 8)
    let stride ← getU32LE raw (eOff + 12)
    if stride.toNat != expectedStride i then throw s!"MGPU0002: section {i} bad stride {stride}"
    if offset.toNat < payloadStartOffset || offset.toNat % 16 != 0 then
      throw s!"MGPU0002: section {i} misaligned {offset}"
    if byteLen.toNat != count.toNat * stride.toNat then throw s!"MGPU0002: section {i} byteLen mismatch"
    if offset.toNat < prevEnd || offset.toNat + byteLen.toNat > raw.size then
      throw s!"MGPU0002: section {i} overlaps or exceeds buffer"
    prevEnd := offset.toNat + byteLen.toNat
    secs := secs.push { offset, byteLen, count, stride }
  let jobSec := (secs[secJobSlabs]?.getD default)
  let rpcSec := (secs[secRpcRing]?.getD default)
  if jobSec.count != hdr.numJobs || rpcSec.count != hdr.numJobs then
    throw s!"MGPU0002: job/rpc section count mismatch"
  return (hdr, secs)

def buildEmptySuperblock (numWarps stepBudget metaFuel : UInt32) : ByteArray := Id.run do
  let mut hdr := ByteArray.emptyWithCapacity headerBytes
  hdr := pushU64LE hdr magic
  hdr := pushU32LE hdr version
  hdr := pushU32LE hdr 0
  hdr := pushU32LE hdr 0
  hdr := pushU32LE hdr numWarps
  hdr := pushU32LE hdr stepBudget
  hdr := pushU32LE hdr metaFuel
  hdr := pushU32LE hdr payloadStartOffset.toUInt32
  hdr := pushU32LE hdr sectionCount.toUInt32
  hdr := pushZeros hdr (headerBytes - 40)
  for i in [0:sectionCount] do
    hdr := pushU32LE hdr payloadStartOffset.toUInt32
    hdr := pushU32LE hdr 0
    hdr := pushU32LE hdr 0
    hdr := pushU32LE hdr (expectedStride i).toUInt32
  return hdr

def readRpcRingSlot (buf : ByteArray) (slotIdx : Nat) : Except String RpcRingSlotData := do
  let (_, secs) ← parseAndValidateHeader buf
  let rpcSec := (secs[secRpcRing]?.getD default)
  if slotIdx ≥ rpcSec.count.toNat then throw s!"MGPU0002: RPC ring slot {slotIdx} out of bounds"
  let off := rpcSec.offset.toNat + slotIdx * rpcRingSlotBytes
  let state ← getU32LE buf off
  let jobId ← getU32LE buf (off + 4)
  let vmId ← getU32LE buf (off + 8)
  let dstReg ← getU16LE buf (off + 12)
  let rpcKindCode ← getU16LE buf (off + 14)
  let reqLen ← getU32LE buf (off + 16)
  let respLen ← getU32LE buf (off + 20)
  let symStrAuxOff ← getU32LE buf (off + 24)
  if reqLen.toNat > rpcMaxPayloadWords || respLen.toNat > rpcMaxPayloadWords then
    throw s!"MGPU0002: RPC ring slot payload len > {rpcMaxPayloadWords}"
  let mut reqWords : Array UInt64 := Array.emptyWithCapacity reqLen.toNat
  for i in [0:reqLen.toNat] do
    reqWords := reqWords.push (← getU64LE buf (off + rpcReqOffset + i * 8))
  let mut respWords : Array UInt64 := Array.emptyWithCapacity respLen.toNat
  for i in [0:respLen.toNat] do
    respWords := respWords.push (← getU64LE buf (off + rpcRespOffset + i * 8))
  return { state, jobId, vmId, dstReg, rpcKindCode, reqLen, respLen, symStrAuxOff, reqWords, respWords }

def writeRpcRingResponse (buf : ByteArray) (slotIdx : Nat) (state : UInt32)
    (respWords : Array UInt64) : Except String ByteArray := do
  if respWords.size > rpcMaxPayloadWords then
    throw s!"MGPU0002: RPC response len {respWords.size} > {rpcMaxPayloadWords}"
  let (_, secs) ← parseAndValidateHeader buf
  let rpcSec := (secs[secRpcRing]?.getD default)
  if slotIdx ≥ rpcSec.count.toNat then throw s!"MGPU0002: RPC ring slot {slotIdx} out of bounds"
  let off := rpcSec.offset.toNat + slotIdx * rpcRingSlotBytes
  let mut out ← setU32LE buf off state
  out ← setU32LE out (off + 20) respWords.size.toUInt32
  for i in [0:rpcMaxPayloadWords] do
    out ← setU64LE out (off + rpcRespOffset + i * 8) (respWords[i]?.getD 0)
  return out

theorem alignPad16_spec_and_slot_alignment (n base slotIdx : Nat) :
    (n + alignPad16 n) % 16 = 0 ∧ alignPad16 n < 16 ∧
    (n % 16 = 0 → alignPad16 n = 0) ∧
    (base % 16 = 0 → (base + slotIdx * rpcRingSlotBytes) % 16 = 0) := by
  by_cases h : n % 16 = 0
  · simp [alignPad16, rpcRingSlotBytes, h]; intro hb; omega
  · simp [alignPad16, rpcRingSlotBytes, h]; refine ⟨by omega, by omega, fun hb => by omega⟩

theorem rpcRingSlot_req_resp_disjoint_and_bounded (i j : Nat)
    (hi : i < rpcMaxPayloadWords) (hj : j < rpcMaxPayloadWords) :
    rpcReqOffset + i * 8 + 8 ≤ rpcRespOffset ∧ rpcRespOffset + j * 8 + 8 ≤ rpcRingSlotBytes := by
  unfold rpcReqOffset rpcRespOffset rpcRingSlotBytes rpcMaxPayloadWords at *; omega

theorem parseAndValidateHeader_rejects_short_and_bad_header
    (shortRaw badMagicBuf badVerBuf badScBuf : ByteArray)
    (badMagic : UInt64) (badVer badSc : UInt32)
    (hShort : shortRaw.size < payloadStartOffset)
    (hMagicNe : badMagic ≠ magic) (hMagicRead : getU64LE badMagicBuf offMagic = .ok badMagic)
    (hVerNe : badVer ≠ version) (hVerMagic : getU64LE badVerBuf offMagic = .ok magic)
    (hVerRead : getU32LE badVerBuf offVersion = .ok badVer)
    (hScNe : badSc.toNat ≠ sectionCount) (hScMagic : getU64LE badScBuf offMagic = .ok magic)
    (hScVer : getU32LE badScBuf offVersion = .ok version) (hScRead : getU32LE badScBuf offSectionCount = .ok badSc) :
    (parseAndValidateHeader shortRaw).isOk = false ∧
    (parseAndValidateHeader badMagicBuf).isOk = false ∧
    (parseAndValidateHeader badVerBuf).isOk = false ∧
    (parseAndValidateHeader badScBuf).isOk = false := by
  have hBneM : (badMagic != magic) = true := bne_iff_ne.mpr hMagicNe
  have hBneV : (badVer != version) = true := bne_iff_ne.mpr hVerNe
  have hBneS : (badSc.toNat != sectionCount) = true := bne_iff_ne.mpr hScNe
  have hEqM : (magic != magic) = false := by decide
  have hEqV : (version != version) = false := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold parseAndValidateHeader parseHeaderPrefix
    simp only [hShort, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
  · unfold parseAndValidateHeader parseHeaderPrefix
    by_cases hs : badMagicBuf.size < payloadStartOffset
    · simp only [hs, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
    · simp only [hs, ↓reduceIte, hMagicRead, hBneM, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
  · unfold parseAndValidateHeader parseHeaderPrefix
    by_cases hs : badVerBuf.size < payloadStartOffset
    · simp only [hs, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
    · simp only [hs, ↓reduceIte, hVerMagic, hEqM, Bool.false_eq_true, hVerRead, hBneV,
        throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
  · unfold parseAndValidateHeader parseHeaderPrefix
    by_cases hs : badScBuf.size < payloadStartOffset
    · simp only [hs, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
    · simp only [hs, ↓reduceIte, hScMagic, hEqM, Bool.false_eq_true, hScVer, hEqV, hScRead, hBneS,
        throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]

theorem ringCursor_push_pop_invariants (c : RingCursor) (hv : c.valid) :
    (∀ c', c.ringPush = some c' → c'.valid ∧ c'.pendingCount = c.pendingCount + 1 ∧ c.headSlot < c.capacity) ∧
    (∀ c', c.ringPop = some c' → c'.valid ∧ c'.pendingCount + 1 = c.pendingCount ∧ c.tailSlot < c.capacity) ∧
    (c.pendingCount = c.capacity → c.ringPush = none) ∧ (c.pendingCount = 0 → c.ringPop = none) := by
  rcases hv with ⟨hCap, hLe, hBound⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c' hp; unfold RingCursor.ringPush at hp; split at hp
    · cases hp; simp only [RingCursor.valid, RingCursor.pendingCount, RingCursor.headSlot]
      exact ⟨⟨hCap, by omega, by omega⟩, by omega, Nat.mod_lt _ hCap⟩
    · contradiction
  · intro c' hp; unfold RingCursor.ringPop at hp; split at hp
    · cases hp; simp only [RingCursor.valid, RingCursor.pendingCount, RingCursor.tailSlot]
      exact ⟨⟨hCap, by omega, by omega⟩, by omega, Nat.mod_lt _ hCap⟩
    · contradiction
  · intro hFull; simp only [RingCursor.ringPush, RingCursor.pendingCount] at hFull ⊢; split <;> first | omega | rfl
  · intro hEmpty; simp only [RingCursor.ringPop, RingCursor.pendingCount] at hEmpty ⊢; split <;> first | omega | rfl

theorem writeRpcRingResponse_rejects_oversize
    (buf : ByteArray) (slotIdx : Nat) (state : UInt32) (respWords : Array UInt64)
    (hOver : respWords.size > rpcMaxPayloadWords) :
    (writeRpcRingResponse buf slotIdx state respWords).isOk = false := by
  unfold writeRpcRingResponse
  simp only [hOver, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]

end LeanNative.GPU.Meta.DeviceHeaderRingABI
