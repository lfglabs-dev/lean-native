import LeanNative.CUDA.Syntax
import LeanNative.CUDA.Eval

/-!
# Verified PTX 8.0 Warp Hash-Cons Probe & Trail-Unwind Kernels

Implements two PTX 8.0 (`sm_70`, 64-bit addressing) kernels directly in
`LeanNative.CUDA.Syntax` and evaluates/verifies them via `LeanNative.CUDA.evalPTXKernel`:
1. `hashConsProbe32Kernel` (`warp_hashcons_probe_32`): 32-lane 128-bit `(lo, hi)` bucket probe
   with 5-round `shfl.sync.bfly.b32` warp ballot OR-reduction and lowest-hit-lane finder
   (`0xFFFFFFFF` on miss). Only lane 0 (`@%p0`) writes the packed `(firstLane, ballot)` word.
2. `trailUnwindKernel` (`warp_trail_unwind`): parallel warp undo-trail restoration kernel over
   trail entries `[savedTop, curTop)` packed as `(slotIdx : u32, prevVal : u32)` in `u64` words.
-/

namespace LeanNative.CUDA.WarpHashConsTrail

open LeanNative.CUDA

/-- 128-bit `(lo, hi)` key probed by `hashConsProbe32Kernel`. -/
structure Word128 where
  lo : UInt64
  hi : UInt64
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Unpacked warp ballot output: `ballot` hit bitmask and lowest hit lane (`0xFFFFFFFF` on miss). -/
structure HashConsBallotOut where
  ballot    : UInt32
  firstLane : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Pack `(slotIdx, prevVal)` into a 64-bit trail word (`lo32 = slotIdx`, `hi32 = prevVal`). -/
@[inline] def packTrailWord (slotIdx prevVal : UInt32) : UInt64 :=
  slotIdx.toUInt64 ||| (prevVal.toUInt64 <<< 32)

/-- Unpack a 64-bit trail word into `(slotIdx, prevVal)`. -/
@[inline] def unpackTrailWord (w : UInt64) : UInt32 × UInt32 :=
  ((w &&& 0xFFFFFFFF).toUInt32, (w >>> 32).toUInt32)

/-- PTX 8.0 (`sm_70`) 32-lane 128-bit hash-cons bucket probe kernel with 5-round butterfly ballot
    reduction (`xorMask = 16, 8, 4, 2, 1`), `clz.b32` lowest-lane finder, and `@%p0` store guard. -/
def hashConsProbe32Kernel : PTXKernel :=
  { name := "warp_hashcons_probe_32"
    params :=
      [ { ty := .u64, name := "bucket_lo_ptr" },
        { ty := .u64, name := "bucket_hi_ptr" },
        { ty := .u64, name := "needle_lo" },
        { ty := .u64, name := "needle_hi" },
        { ty := .u64, name := "out_ballot_ptr" } ]
    sharedDecls := []
    localBytes := 0
    regDecls :=
      [ { ty := .pred, prefixName := "%p",  count := 5 },
        { ty := .u32,  prefixName := "%r",  count := 11 },
        { ty := .u64,  prefixName := "%rd", count := 16 } ]
    body :=
      [ .instr none (.ldParam .u64 "%rd0" "bucket_lo_ptr"),
        .instr none (.ldParam .u64 "%rd1" "bucket_hi_ptr"),
        .instr none (.ldParam .u64 "%rd2" "needle_lo"),
        .instr none (.ldParam .u64 "%rd3" "needle_hi"),
        .instr none (.ldParam .u64 "%rd4" "out_ballot_ptr"),
        .instr none (.mov .u32 "%r0" (.sreg .tidX)),
        .instr none (.mov .u32 "%r1" (.sreg .ctaidX)),
        .instr none (.mad .lo .u32 "%r2" (.reg "%r1") (.immU64 32#64) (.reg "%r0")),
        .instr none (.mul .wide .u32 "%rd5" (.reg "%r2") (.immU64 8#64)),
        .instr none (.add .none .u64 "%rd6" (.reg "%rd0") (.reg "%rd5")),
        .instr none (.add .none .u64 "%rd7" (.reg "%rd1") (.reg "%rd5")),
        .instr none (.ldGlobal .b64 "%rd8" (.regOffset "%rd6" 0)),
        .instr none (.ldGlobal .b64 "%rd9" (.regOffset "%rd7" 0)),
        .instr none (.setp .eq .u64 "%p1" (.reg "%rd8") (.reg "%rd2")),
        .instr none (.setp .eq .u64 "%p2" (.reg "%rd9") (.reg "%rd3")),
        .instr none (.bitAnd .pred "%p3" (.reg "%p1") (.reg "%p2")),
        .instr none (.shl .b32 "%r3" (.immU64 1#64) (.reg "%r0")),
        .instr none (.selp .b32 "%r4" (.reg "%r3") (.immU64 0#64) "%p3"),
        .instr none (.shflSyncBfly "%r5" (.reg "%r4") (.immU64 16#64) (.immU64 31#64) (.immU64 0xFFFF_FFFF#64)),
        .instr none (.bitOr .b32 "%r4" (.reg "%r4") (.reg "%r5")),
        .instr none (.shflSyncBfly "%r5" (.reg "%r4") (.immU64 8#64) (.immU64 31#64) (.immU64 0xFFFF_FFFF#64)),
        .instr none (.bitOr .b32 "%r4" (.reg "%r4") (.reg "%r5")),
        .instr none (.shflSyncBfly "%r5" (.reg "%r4") (.immU64 4#64) (.immU64 31#64) (.immU64 0xFFFF_FFFF#64)),
        .instr none (.bitOr .b32 "%r4" (.reg "%r4") (.reg "%r5")),
        .instr none (.shflSyncBfly "%r5" (.reg "%r4") (.immU64 2#64) (.immU64 31#64) (.immU64 0xFFFF_FFFF#64)),
        .instr none (.bitOr .b32 "%r4" (.reg "%r4") (.reg "%r5")),
        .instr none (.shflSyncBfly "%r5" (.reg "%r4") (.immU64 1#64) (.immU64 31#64) (.immU64 0xFFFF_FFFF#64)),
        .instr none (.bitOr .b32 "%r4" (.reg "%r4") (.reg "%r5")),
        .instr none (.sub .u32 "%r6" (.immU64 0#64) (.reg "%r4")),
        .instr none (.bitAnd .b32 "%r7" (.reg "%r4") (.reg "%r6")),
        .instr none (.clz .b32 "%r8" (.reg "%r7")),
        .instr none (.sub .u32 "%r9" (.immU64 31#64) (.reg "%r8")),
        .instr none (.setp .eq .u32 "%p4" (.reg "%r4") (.immU64 0#64)),
        .instr none (.selp .b32 "%r10" (.immU64 0xFFFF_FFFF#64) (.reg "%r9") "%p4"),
        .instr none (.setp .eq .u32 "%p0" (.sreg .tidX) (.immU64 0#64)),
        .instr none (.cvt .none .u64 .u32 "%rd12" (.reg "%r4")),
        .instr none (.cvt .none .u64 .u32 "%rd13" (.reg "%r10")),
        .instr none (.shl .b64 "%rd14" (.reg "%rd13") (.immU64 32#64)),
        .instr none (.bitOr .b64 "%rd15" (.reg "%rd14") (.reg "%rd12")),
        .instr none (.mul .wide .u32 "%rd10" (.reg "%r1") (.immU64 8#64)),
        .instr none (.add .none .u64 "%rd11" (.reg "%rd4") (.reg "%rd10")),
        .instr (some { predReg := "%p0", negated := false })
          (.stGlobal .u64 (.regOffset "%rd11" 0) (.reg "%rd15")),
        .instr none .ret ] }

/-- Mutant of `hashConsProbe32Kernel` dropping the `@%p0` lane-0 guard on `st.global.u64`. -/
def unpredicatedHashConsProbe32Kernel : PTXKernel :=
  { hashConsProbe32Kernel with
    body := hashConsProbe32Kernel.body.map fun
      | .instr _ (.stGlobal ty addr src) => .instr none (.stGlobal ty addr src)
      | st => st }

/-- PTX 8.0 (`sm_70`) parallel warp undo-trail restoration kernel over `[saved_top, cur_top)`. -/
def trailUnwindKernel : PTXKernel :=
  { name := "warp_trail_unwind"
    params :=
      [ { ty := .u64, name := "slots_ptr" },
        { ty := .u64, name := "trail_ptr" },
        { ty := .u32, name := "saved_top" },
        { ty := .u32, name := "cur_top" } ]
    sharedDecls := []
    localBytes := 0
    regDecls :=
      [ { ty := .pred, prefixName := "%p",  count := 3 },
        { ty := .u32,  prefixName := "%r",  count := 9 },
        { ty := .u64,  prefixName := "%rd", count := 7 } ]
    body :=
      [ .instr none (.ldParam .u64 "%rd0" "slots_ptr"),
        .instr none (.ldParam .u64 "%rd1" "trail_ptr"),
        .instr none (.ldParam .u32 "%r3" "saved_top"),
        .instr none (.ldParam .u32 "%r4" "cur_top"),
        .instr none (.mov .u32 "%r0" (.sreg .tidX)),
        .instr none (.mov .u32 "%r1" (.sreg .ctaidX)),
        .instr none (.mad .lo .u32 "%r2" (.reg "%r1") (.immU64 32#64) (.reg "%r0")),
        .instr none (.setp .lt .u32 "%p0" (.reg "%r3") (.reg "%r4")),
        .instr none (.sub .u32 "%r5" (.reg "%r4") (.reg "%r3")),
        .instr none (.setp .lt .u32 "%p1" (.reg "%r2") (.reg "%r5")),
        .instr none (.bitAnd .pred "%p2" (.reg "%p0") (.reg "%p1")),
        .instr (some { predReg := "%p2", negated := false })
          (.add .none .u32 "%r6" (.reg "%r3") (.reg "%r2")),
        .instr (some { predReg := "%p2", negated := false })
          (.mul .wide .u32 "%rd2" (.reg "%r6") (.immU64 8#64)),
        .instr (some { predReg := "%p2", negated := false })
          (.add .none .u64 "%rd3" (.reg "%rd1") (.reg "%rd2")),
        .instr (some { predReg := "%p2", negated := false })
          (.ldGlobal .b64 "%rd4" (.regOffset "%rd3" 0)),
        .instr (some { predReg := "%p2", negated := false })
          (.movUnpack2x32 "%r7" "%r8" (.reg "%rd4")),
        .instr (some { predReg := "%p2", negated := false })
          (.mul .wide .u32 "%rd5" (.reg "%r7") (.immU64 4#64)),
        .instr (some { predReg := "%p2", negated := false })
          (.add .none .u64 "%rd6" (.reg "%rd0") (.reg "%rd5")),
        .instr (some { predReg := "%p2", negated := false })
          (.stGlobal .u32 (.regOffset "%rd6" 0) (.reg "%r8")),
        .instr none .ret ] }

/-- PTX 8.0 (`sm_70`, 64-bit addressing) module bundling both warp kernels. -/
def extendedWarpModule : PTXModule :=
  { versionMajor := 8
    versionMinor := 0
    target := "sm_70"
    addressSize := 64
    kernels := [hashConsProbe32Kernel, trailUnwindKernel] }

private def pushBucketWords (bucket : Array Word128) (needle : Word128) (lane : Nat)
    (los his : Array (BitVec 64)) : Nat → Array (BitVec 64) × Array (BitVec 64)
  | 0 => (los, his)
  | rem + 1 =>
    let (lo, hi) :=
      match bucket[lane]? with
      | some e => (e.lo.toBitVec, e.hi.toBitVec)
      | none => ((~~~needle.lo).toBitVec, (~~~needle.hi).toBitVec)
    pushBucketWords bucket needle (lane + 1) (los.push lo) (his.push hi) rem

def mkHashConsInputs (bucket : Array Word128) (needle : Word128) :
    ByteMemory × ParamMemory :=
  let (los, his) := pushBucketWords bucket needle 0 #[] #[] 32
  let mem := ByteMemory.ofU64Words ((los ++ his ++ #[0#64]).toList)
  let params : ParamMemory :=
    { params :=
        [ ("bucket_lo_ptr", BitVec.ofNat 64 0),
          ("bucket_hi_ptr", BitVec.ofNat 64 (32 * 8)),
          ("needle_lo", needle.lo.toBitVec),
          ("needle_hi", needle.hi.toBitVec),
          ("out_ballot_ptr", BitVec.ofNat 64 (64 * 8)) ] }
  (mem, params)

/-- Execute `hashConsProbe32Kernel` on a bucket of up to 32 `Word128` entries (unused lanes padded
    with bitwise-negated `needle` so they cannot match) via `evalPTXKernel`. -/
def runHashConsProbe32PTX (bucket : Array Word128) (needle : Word128) :
    Except String HashConsBallotOut :=
  if bucket.size > 32 then
    .error s!"runHashConsProbe32PTX: bucket has {bucket.size} entries (max 32)"
  else
    let (globalMem, paramMem) := mkHashConsInputs bucket needle
    let fuel := Nat.max 4096 (hashConsProbe32Kernel.body.length * 32 * 2 + 256)
    match evalPTXKernel fuel hashConsProbe32Kernel { x := 1, y := 1, z := 1 }
            { x := 32, y := 1, z := 1 } globalMem paramMem with
    | .ok outMem =>
      match outMem.readU64Word? 64 with
      | none => .error "runHashConsProbe32PTX: missing output word at index 64"
      | some packed =>
        let w64 : UInt64 := UInt64.ofNat packed.toNat
        .ok { ballot := (w64 &&& 0xFFFFFFFF).toUInt32
              firstLane := (w64 >>> 32).toUInt32 }
    | errOutcome =>
      .error s!"PTX warp_hashcons_probe_32 failed: {reprStr errOutcome}"

private def writeU32Aux (mem : ByteMemory) (baseAddr : Nat) (vals : Array UInt32) (idx : Nat) :
    Nat → Except String ByteMemory
  | 0 => .ok mem
  | rem + 1 =>
    match vals[idx]? with
    | none => .error s!"writeU32Aux: missing value at {idx}"
    | some v =>
      match mem.storeBits (baseAddr + idx * 4) 4 (BitVec.ofNat 64 v.toNat) with
      | none => .error s!"writeU32Aux: out-of-bounds store at {baseAddr + idx * 4}"
      | some mem' => writeU32Aux mem' baseAddr vals (idx + 1) rem

private def writeU64Aux (mem : ByteMemory) (baseAddr : Nat) (vals : Array UInt64) (idx : Nat) :
    Nat → Except String ByteMemory
  | 0 => .ok mem
  | rem + 1 =>
    match vals[idx]? with
    | none => .error s!"writeU64Aux: missing value at {idx}"
    | some v =>
      match mem.storeBits (baseAddr + idx * 8) 8 v.toBitVec with
      | none => .error s!"writeU64Aux: out-of-bounds store at {baseAddr + idx * 8}"
      | some mem' => writeU64Aux mem' baseAddr vals (idx + 1) rem

private def readU32Aux (mem : ByteMemory) (baseAddr idx : Nat) (acc : Array UInt32) :
    Nat → Except String (Array UInt32)
  | 0 => .ok acc
  | rem + 1 =>
    match mem.loadBits (baseAddr + idx * 4) 4 with
    | none => .error s!"readU32Aux: out-of-bounds load at {baseAddr + idx * 4}"
    | some v => readU32Aux mem baseAddr (idx + 1) (acc.push (UInt32.ofNat v.toNat)) rem

private def prepareTrailEntries (trail : Array UInt64) (numSlots savedTop curTop : Nat) :
    Except String (Bool × Array UInt64) :=
  let rec go (idx : Nat) (seen : List UInt32) (hasDup : Bool) (dedup : Array UInt64) :
      Nat → Except String (Bool × Array UInt64)
    | 0 => .ok (hasDup, dedup)
    | rem + 1 =>
      match trail[idx]? with
      | none => .error s!"runTrailUnwindPTX: missing trail entry at {idx}"
      | some entry =>
        let (slotIdx, _) := unpackTrailWord entry
        if slotIdx.toNat >= numSlots then
          .error s!"runTrailUnwindPTX: out-of-bounds slot {slotIdx} (size {numSlots})"
        else if seen.contains slotIdx then
          go (idx + 1) seen true dedup rem
        else
          go (idx + 1) (slotIdx :: seen) hasDup (dedup.push entry) rem
  go savedTop [] false #[] (curTop - savedTop)

/-- Restore `slots` from undo-trail entries `[savedTop, curTop)` via `trailUnwindKernel`.
    Deduplicates duplicate `slotIdx` entries preserving the earliest `prevVal` (LIFO semantics)
    so parallel warp stores remain race-free; returns `.ok slots` when `savedTop >= curTop`. -/
def runTrailUnwindPTX (slots : Array UInt32) (trail : Array UInt64) (savedTop curTop : Nat) :
    Except String (Array UInt32) := do
  if curTop > trail.size then
    throw s!"runTrailUnwindPTX: curTop {curTop} exceeds trail size {trail.size}"
  if savedTop >= curTop then
    return slots
  if curTop >= UInt32.size then
    throw s!"runTrailUnwindPTX: curTop {curTop} exceeds UInt32 range"
  let (hasDup, dedupEntries) ← prepareTrailEntries trail slots.size savedTop curTop
  let (activeTrail, kSaved, kCur) :=
    if hasDup then (dedupEntries, 0, dedupEntries.size) else (trail, savedTop, curTop)
  let trailBase : Nat := ((slots.size * 4 + 7) / 8) * 8
  let g0 := ByteMemory.zeros (trailBase + activeTrail.size * 8)
  let g1 ← writeU32Aux g0 0 slots 0 slots.size
  let g2 ← writeU64Aux g1 trailBase activeTrail 0 activeTrail.size
  let params : ParamMemory :=
    { params :=
        [ ("slots_ptr", BitVec.ofNat 64 0),
          ("trail_ptr", BitVec.ofNat 64 trailBase),
          ("saved_top", BitVec.ofNat 64 kSaved),
          ("cur_top", BitVec.ofNat 64 kCur) ] }
  let numCTAs : Nat := Nat.max 1 ((kCur - kSaved + 31) / 32)
  let fuel := Nat.max 4096 (trailUnwindKernel.body.length * 32 * 2 + 256)
  match evalPTXKernel fuel trailUnwindKernel { x := numCTAs, y := 1, z := 1 }
          { x := 32, y := 1, z := 1 } g2 params with
  | .ok outMem => readU32Aux outMem 0 0 #[] slots.size
  | errOutcome => .error s!"PTX warp_trail_unwind failed: {reprStr errOutcome}"

def witnessNeedle : Word128 := { lo := 0xDEAD_BEEF_0000_0001, hi := 0xCAFE_BABE_0000_0002 }

def witnessBucket : Array Word128 :=
  (List.range 32).toArray.map fun i =>
    if i == 5 || i == 17 || i == 29 then witnessNeedle
    else { lo := 0x1000_0000_0000_0000 + i.toUInt64
           hi := 0xABCD_0000_0000_0000 + i.toUInt64 * 0x101 }

def witnessTrailSlots : Array UInt32 := #[10, 999, 20, 888, 30]

def witnessTrailEntries : Array UInt64 :=
  #[ packTrailWord 1 7777,
     packTrailWord 1 101,
     packTrailWord 3 301,
     packTrailWord 1 102,
     packTrailWord 3 302,
     packTrailWord 0 6666 ]

def dupRawTrailMem : ByteMemory :=
  let g0 := ByteMemory.zeros 40
  match writeU32Aux g0 0 #[10, 20, 30, 40] 0 4 with
  | .error _ => g0
  | .ok g1 =>
    match writeU64Aux g1 16 #[packTrailWord 2 200, packTrailWord 2 201] 0 2 with
    | .error _ => g1
    | .ok g2 => g2

def dupRawTrailParams : ParamMemory :=
  { params :=
      [ ("slots_ptr", BitVec.ofNat 64 0),
        ("trail_ptr", BitVec.ofNat 64 16),
        ("saved_top", BitVec.ofNat 64 0),
        ("cur_top", BitVec.ofNat 64 2) ] }

private local instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

/-- Positive + half-word mismatch witness for `runHashConsProbe32PTX`. -/
theorem hashConsProbe32_hit_and_halfword_reject_witness :
    runHashConsProbe32PTX witnessBucket witnessNeedle =
      .ok { ballot := ((1 : UInt32) <<< 5) ||| ((1 : UInt32) <<< 17) ||| ((1 : UInt32) <<< 29)
            firstLane := 5 } ∧
    runHashConsProbe32PTX witnessBucket { lo := witnessNeedle.lo, hi := witnessNeedle.hi ^^^ 1 } =
      .ok { ballot := 0, firstLane := 0xFFFFFFFF } := by decide +kernel

/-- LIFO duplicate-slot restoration, range isolation, and empty/inverted range witness. -/
theorem trailUnwind_lifo_and_empty_range_witness :
    runTrailUnwindPTX witnessTrailSlots witnessTrailEntries 1 5 =
      .ok #[10, 101, 20, 301, 30] ∧
    runTrailUnwindPTX witnessTrailSlots witnessTrailEntries 4 2 =
      .ok witnessTrailSlots := by decide +kernel

/-- Mutant dropping `@%p0` on `st.global.u64` traps with `.dataRace .global 512`. -/
theorem unpredicatedHashConsProbe32_dataRace :
    let (mem, params) := mkHashConsInputs witnessBucket witnessNeedle
    evalPTXKernel 4096 unpredicatedHashConsProbe32Kernel { x := 1, y := 1, z := 1 }
      { x := 32, y := 1, z := 1 } mem params = .dataRace .global 512 := by
  decide +kernel

/-- Direct raw `trailUnwindKernel` with two active lanes targeting slot 2 traps with `.dataRace .global 8`. -/
theorem duplicateSlotRawTrailUnwind_dataRace :
    evalPTXKernel 4096 trailUnwindKernel { x := 1, y := 1, z := 1 }
      { x := 32, y := 1, z := 1 } dupRawTrailMem dupRawTrailParams = .dataRace .global 8 := by
  decide +kernel

end LeanNative.CUDA.WarpHashConsTrail
