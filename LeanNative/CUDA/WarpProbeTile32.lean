import LeanNative.CUDA.Syntax
import LeanNative.CUDA.Eval

/-!
# Verified PTX 8.0 32-Lane Signature-Probe & Warp Ballot Kernel

Defines a 32-lane `sm_70` PTX 8.0 kernel that checks `((query_sig ^ sig) & mask) == 0`
across each 32-entry tile, computes the 32-bit hit ballot via 5 butterfly
`shfl.sync.bfly.b32` rounds, computes the lowest-set hit lane via `clz.b32`
(`0xFFFFFFFF` on miss), and stores `(firstLane <<< 32) ||| ballot` exclusively from
lane 0 (`@%p0`).

Kernel-checked theorems lock:
- exact agreement with the independent scalar reference across multi-lane hits,
  lowest-set-lane tie-breaking, wildcard `mask = 0`, partial-tile sentinel isolation
  under `querySig = 0xFFFF_FFFF_FFFF_FFFF`, and full misses;
- rejection of oversized (`> 32`-entry) tiles;
- `PTXOutcome.dataRace .global 512` when `@%p0` is dropped from `st.global.u64`.
-/

namespace LeanNative.CUDA.WarpProbeTile32

open LeanNative.CUDA

/-- Signature and bitmask entry for one lane of a 32-lane probe tile. -/
structure SigMaskEntry where
  sig  : UInt64
  mask : UInt64
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Warp-width tile holding up to 32 `(sig, mask)` entries. -/
structure SigTile32 where
  entries : Array SigMaskEntry
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Packed ballot output: `ballot` bitmask and lowest matching lane (`0xFFFFFFFF` on miss). -/
structure WarpProbeOut where
  ballot    : UInt32
  firstLane : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq

private def scalarBallotLoop (entries : Array SigMaskEntry) (querySig : UInt64)
    (lane : Nat) (ballot : UInt32) : Nat → UInt32
  | 0 => ballot
  | rem + 1 =>
    match entries[lane]? with
    | none => ballot
    | some e =>
      let hit := ((querySig ^^^ e.sig) &&& e.mask) == 0
      let next := if hit then ballot ||| ((1 : UInt32) <<< lane.toUInt32) else ballot
      scalarBallotLoop entries querySig (lane + 1) next rem

private def lowestLaneLoop (ballot : UInt32) (lane : Nat) : Nat → UInt32
  | 0 => 0xFFFFFFFF
  | rem + 1 =>
    if ((ballot >>> lane.toUInt32) &&& 1) != 0 then lane.toUInt32
    else lowestLaneLoop ballot (lane + 1) rem

/-- Independent scalar specification for probing up to 32 entries of `tile`. -/
def probeTile32Scalar (tile : SigTile32) (querySig : UInt64) : WarpProbeOut :=
  let limit := Nat.min 32 tile.entries.size
  let ballot := scalarBallotLoop tile.entries querySig 0 0 limit
  let firstLane := if ballot == 0 then 0xFFFFFFFF else lowestLaneLoop ballot 0 32
  { ballot, firstLane }

/-- PTX 8.0 (`sm_70`, 64-bit) warp ballot & signature-probe kernel. -/
def warpProbeTile32Kernel : PTXKernel :=
  { name := "warp_probe_tile32"
    params := [
      { ty := .u64, name := "sigs_ptr" },
      { ty := .u64, name := "masks_ptr" },
      { ty := .u64, name := "query_sig" },
      { ty := .u64, name := "out_ballot_ptr" }
    ]
    regDecls := [
      { ty := .pred, prefixName := "%p",  count := 2 },
      { ty := .u32,  prefixName := "%r",  count := 6 },
      { ty := .u64,  prefixName := "%rd", count := 8 }
    ]
    body := [
      .instr none (.ldParam .u64 "%rd0" "sigs_ptr"),
      .instr none (.ldParam .u64 "%rd1" "masks_ptr"),
      .instr none (.ldParam .u64 "%rd2" "query_sig"),
      .instr none (.ldParam .u64 "%rd3" "out_ballot_ptr"),
      .instr none (.mov .u32 "%r0" (.sreg .tidX)),
      .instr none (.mov .u32 "%r1" (.sreg .ctaidX)),
      .instr none (.mad .lo .u32 "%r2" (.reg "%r1") (.immU64 32#64) (.reg "%r0")),
      .instr none (.mul .wide .u32 "%rd4" (.reg "%r2") (.immU64 8#64)),
      .instr none (.add .none .u64 "%rd5" (.reg "%rd0") (.reg "%rd4")),
      .instr none (.add .none .u64 "%rd6" (.reg "%rd1") (.reg "%rd4")),
      .instr none (.ldGlobal .b64 "%rd5" (.regOffset "%rd5" 0)),
      .instr none (.ldGlobal .b64 "%rd6" (.regOffset "%rd6" 0)),
      .instr none (.bitXor .b64 "%rd5" (.reg "%rd2") (.reg "%rd5")),
      .instr none (.bitAnd .b64 "%rd5" (.reg "%rd5") (.reg "%rd6")),
      .instr none (.setp .eq .u64 "%p0" (.reg "%rd5") (.immU64 0#64)),
      .instr none (.shl .b32 "%r3" (.immU64 1#64) (.reg "%r0")),
      .instr none (.selp .b32 "%r4" (.reg "%r3") (.immU64 0#64) "%p0"),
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
      .instr none (.sub .u32 "%r2" (.immU64 0#64) (.reg "%r4")),
      .instr none (.bitAnd .b32 "%r2" (.reg "%r4") (.reg "%r2")),
      .instr none (.clz .b32 "%r3" (.reg "%r2")),
      .instr none (.sub .u32 "%r3" (.immU64 31#64) (.reg "%r3")),
      .instr none (.setp .eq .u32 "%p1" (.reg "%r4") (.immU64 0#64)),
      .instr none (.selp .b32 "%r5" (.immU64 0xFFFF_FFFF#64) (.reg "%r3") "%p1"),
      .instr none (.setp .eq .u32 "%p0" (.sreg .tidX) (.immU64 0#64)),
      .instr none (.cvt .none .u64 .u32 "%rd4" (.reg "%r4")),
      .instr none (.cvt .none .u64 .u32 "%rd5" (.reg "%r5")),
      .instr none (.shl .b64 "%rd5" (.reg "%rd5") (.immU64 32#64)),
      .instr none (.bitOr .b64 "%rd7" (.reg "%rd5") (.reg "%rd4")),
      .instr none (.mul .wide .u32 "%rd6" (.reg "%r1") (.immU64 8#64)),
      .instr none (.add .none .u64 "%rd6" (.reg "%rd3") (.reg "%rd6")),
      .instr (some { predReg := "%p0", negated := false })
        (.stGlobal .u64 (.regOffset "%rd6" 0) (.reg "%rd7")),
      .instr none .ret
    ] }

/-- Mutant identical to `warpProbeTile32Kernel` except dropping `@%p0` on `st.global.u64`. -/
def unpredicatedWarpProbeTile32Kernel : PTXKernel :=
  { warpProbeTile32Kernel with
    body := warpProbeTile32Kernel.body.map fun
      | .instr (some { predReg := "%p0", negated := false }) (.stGlobal ty addr src) =>
        .instr none (.stGlobal ty addr src)
      | st => st }

/-- Complete PTX 8.0 (`sm_70`, 64-bit) module containing `warpProbeTile32Kernel`. -/
def warpProbeTile32Module : PTXModule :=
  { versionMajor := 8
    versionMinor := 0
    target := "sm_70"
    addressSize := 64
    kernels := [warpProbeTile32Kernel] }

private def packLaneWord (tile : SigTile32) (querySig : UInt64) (lane : Nat) :
    BitVec 64 × BitVec 64 :=
  match tile.entries[lane]? with
  | some e => (e.sig.toBitVec, e.mask.toBitVec)
  | none => ((~~~querySig).toBitVec, 0xFFFF_FFFF_FFFF_FFFF#64)

private def pushTileLanes (tile : SigTile32) (querySig : UInt64) (lane : Nat)
    (sigs masks : Array (BitVec 64)) : Nat → Array (BitVec 64) × Array (BitVec 64)
  | 0 => (sigs, masks)
  | rem + 1 =>
    let (s, m) := packLaneWord tile querySig lane
    pushTileLanes tile querySig (lane + 1) (sigs.push s) (masks.push m) rem

private def packTilesLoop (tiles : Array SigTile32) (querySig : UInt64) (idx : Nat)
    (sigs masks : Array (BitVec 64)) : Nat → Except String (Array (BitVec 64) × Array (BitVec 64))
  | 0 => .ok (sigs, masks)
  | rem + 1 =>
    match tiles[idx]? with
    | none => .ok (sigs, masks)
    | some tile =>
      if tile.entries.size > 32 then
        .error s!"SigTile32 at index {idx} has {tile.entries.size} entries (max 32)"
      else
        let (sigs', masks') := pushTileLanes tile querySig 0 sigs masks 32
        packTilesLoop tiles querySig (idx + 1) sigs' masks' rem

private def readProbeOuts (mem : ByteMemory) (baseWord idx : Nat)
    (acc : Array WarpProbeOut) : Nat → Except String (Array WarpProbeOut)
  | 0 => .ok acc
  | rem + 1 =>
    match mem.readU64Word? (baseWord + idx) with
    | none => .error s!"missing output word at index {baseWord + idx}"
    | some packed =>
      let w := UInt64.ofNat packed.toNat
      let out : WarpProbeOut :=
        { ballot := (w &&& 0xFFFFFFFF).toUInt32, firstLane := (w >>> 32).toUInt32 }
      readProbeOuts mem baseWord (idx + 1) (acc.push out) rem

/-- Pack `tiles` into disjoint 8-byte-aligned `sigs`, `masks`, and `out_ballot` regions,
    execute `warpProbeTile32Kernel` via `evalPTXKernel`, and decode per-tile outputs. -/
def runWarpProbeTile32PTX (tiles : Array SigTile32) (querySig : UInt64) :
    Except String (Array WarpProbeOut) :=
  if tiles.isEmpty then
    .ok #[]
  else
    match packTilesLoop tiles querySig 0 #[] #[] tiles.size with
    | .error msg => .error msg
    | .ok (sigs, masks) =>
      let n := tiles.size
      let lanes := n * 32
      let outBaseWord := lanes * 2
      let globalMem := ByteMemory.ofU64Words ((sigs ++ masks ++ Array.replicate n 0#64).toList)
      let paramMem : ParamMemory := {
        params := [
          ("sigs_ptr", BitVec.ofNat 64 0),
          ("masks_ptr", BitVec.ofNat 64 (lanes * 8)),
          ("query_sig", querySig.toBitVec),
          ("out_ballot_ptr", BitVec.ofNat 64 (outBaseWord * 8))
        ] }
      let gridDim : Dim3 := { x := n, y := 1, z := 1 }
      let blockDim : Dim3 := { x := 32, y := 1, z := 1 }
      let fuel := Nat.max 2048 (warpProbeTile32Kernel.body.length * 32 * 2 + 128)
      match evalPTXKernel fuel warpProbeTile32Kernel gridDim blockDim globalMem paramMem with
      | .ok outMem => readProbeOuts outMem outBaseWord 0 #[] n
      | _ => .error "PTX warp_probe_tile32 failed"

/-- Witness query `0xFFFF_FFFF_FFFF_FFFF` exposes any naive all-ones padding bug. -/
def witnessQuery : UInt64 := 0xFFFF_FFFF_FFFF_FFFF

/-- Partial 20-lane tile with masked hit (lane 5), wildcard `mask = 0` (lane 17), and exact hit (lane 19). -/
def witnessTile0 : SigTile32 :=
  { entries := (List.range 20).toArray.map fun i =>
      if i == 5 then { sig := 0xFFFF_0000_0000_0000, mask := 0xFFFF_0000_0000_0000 }
      else if i == 17 then { sig := 0x0000_0000_0000_0000, mask := 0x0000_0000_0000_0000 }
      else if i == 19 then { sig := 0xFFFF_FFFF_FFFF_FFFF, mask := 0xFFFF_FFFF_FFFF_FFFF }
      else { sig := 0x1234_5678_9ABC_DEF0, mask := 0xFFFF_FFFF_FFFF_FFFF } }

/-- Partial 16-lane tile that produces a full miss (`ballot = 0`, `firstLane = 0xFFFFFFFF`). -/
def witnessTile1 : SigTile32 :=
  { entries := Array.replicate 16 { sig := 0x0000_0000_0000_0000, mask := 0xFFFF_FFFF_FFFF_FFFF } }

/-- Oversized 33-entry tile rejected by `runWarpProbeTile32PTX`. -/
def oversizedTile33 : SigTile32 :=
  { entries := Array.replicate 33 { sig := 0, mask := 0 } }

/-- Single-tile global memory buffer used to exercise `unpredicatedWarpProbeTile32Kernel`. -/
def witnessRaceMem : ByteMemory :=
  ByteMemory.ofU64Words (List.replicate 65 0#64)

/-- Single-tile parameter memory pointing `out_ballot_ptr` at byte offset `512`. -/
def witnessRaceParams : ParamMemory :=
  { params := [
      ("sigs_ptr", BitVec.ofNat 64 0),
      ("masks_ptr", BitVec.ofNat 64 256),
      ("query_sig", witnessQuery.toBitVec),
      ("out_ballot_ptr", BitVec.ofNat 64 512)
    ] }

private local instance {α β : Type} [DecidableEq α] [DecidableEq β] : DecidableEq (Except α β)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun hh => by cases hh; exact h rfl)
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun hh => by cases hh; exact h rfl)
  | .ok _, .error _ => isFalse (fun h => by cases h)
  | .error _, .ok _ => isFalse (fun h => by cases h)

/-- Single-tile PTX witness locking masked hit, wildcard `mask = 0`, and sentinel isolation. -/
theorem warpProbeTile32_hit_and_wildcard_witness :
    runWarpProbeTile32PTX #[witnessTile0] witnessQuery =
      .ok #[probeTile32Scalar witnessTile0 witnessQuery] := by
  decide +kernel

/-- Single-tile PTX witness locking full-miss output (`ballot = 0`, `firstLane = 0xFFFFFFFF`). -/
theorem warpProbeTile32_full_miss_witness :
    runWarpProbeTile32PTX #[witnessTile1] witnessQuery =
      .ok #[probeTile32Scalar witnessTile1 witnessQuery] := by
  decide +kernel

/-- Multi-tile packing validates and packs two partial tiles without error. -/
theorem warpProbeTile32_multi_tile_pack_layout :
    (packTilesLoop #[witnessTile0, witnessTile1] witnessQuery 0 #[] #[] 2).isOk = true := by
  decide +kernel

/-- Oversized tiles with more than 32 lanes are rejected before kernel launch. -/
theorem warpProbeTile32_oversized_rejected :
    (runWarpProbeTile32PTX #[oversizedTile33] 0).isOk = false := by
  decide +kernel

/-- Dropping `@%p0` from `st.global.u64` traps with `.dataRace .global 512`. -/
theorem unpredicatedWarpProbeTile32_dataRace :
    evalPTXKernel 1024 unpredicatedWarpProbeTile32Kernel
      { x := 1, y := 1, z := 1 } { x := 32, y := 1, z := 1 }
      witnessRaceMem witnessRaceParams = .dataRace .global 512 := by
  decide +kernel

end LeanNative.CUDA.WarpProbeTile32
