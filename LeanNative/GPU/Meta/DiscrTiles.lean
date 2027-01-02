import Std.Data.HashMap

/-! # 32-Way Discrimination-Tree Signature Tiles (`LeanNative.GPU.Meta.DiscrTiles`) -/

namespace LeanNative.GPU.Meta.DiscrTiles

structure ArenaRef where
  raw : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable
namespace ArenaRef
def none : ArenaRef := ⟨0xFFFFFFFF⟩
@[inline] def isNone (r : ArenaRef) : Bool := r.raw == 0xFFFFFFFF
@[inline] def isPersistent (r : ArenaRef) : Bool := r.raw != 0xFFFFFFFF && (r.raw &&& 0x80000000) == 0
@[inline] def mkPersistent (idx : Nat) : ArenaRef := ⟨idx.toUInt32 &&& 0x7FFFFFFF⟩
@[inline] def index (r : ArenaRef) : Nat := (r.raw &&& 0x7FFFFFFF).toNat
end ArenaRef

inductive ExprTag where
  | bvar | fvar | mvar | sort | const | app | lam | forallE | letE | lit | mdata | proj
  deriving Repr, DecidableEq, Inhabited, BEq
namespace ExprTag
def toUInt64 : ExprTag → UInt64
  | .bvar => 0 | .fvar => 1 | .mvar => 2 | .sort => 3 | .const => 4 | .app => 5
  | .lam => 6 | .forallE => 7 | .letE => 8 | .lit => 9 | .mdata => 10 | .proj => 11
def ofUInt64? : UInt64 → Option ExprTag
  | 0 => some .bvar | 1 => some .fvar | 2 => some .mvar | 3 => some .sort | 4 => some .const | 5 => some .app
  | 6 => some .lam | 7 => some .forallE | 8 => some .letE | 9 => some .lit | 10 => some .mdata | 11 => some .proj
  | _ => Option.none
end ExprTag

structure PackedExpr where
  lo : UInt64
  hi : UInt64
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable
namespace PackedExpr
def pack (tag : ExprTag) (subKind : UInt8 := 0) (flags : UInt8 := 0)
    (hash16 : UInt16 := 0) (a b c : UInt32 := 0) : PackedExpr :=
  { lo := (tag.toUInt64 <<< 60) ||| (((subKind &&& 0xF).toUInt64) <<< 56) |||
          ((flags.toUInt64) <<< 48) ||| ((hash16.toUInt64) <<< 32) ||| a.toUInt64,
    hi := (b.toUInt64 <<< 32) ||| c.toUInt64 }
def tag? (e : PackedExpr) : Option ExprTag := ExprTag.ofUInt64? (e.lo >>> 60)
def a (e : PackedExpr) : UInt32 := (e.lo &&& 0xFFFFFFFF).toUInt32
def b (e : PackedExpr) : UInt32 := (e.hi >>> 32).toUInt32
def refA (e : PackedExpr) : ArenaRef := ⟨e.a⟩
def refB (e : PackedExpr) : ArenaRef := ⟨e.b⟩
end PackedExpr

structure ExprStore where
  persistent : Array PackedExpr := #[]
  locals : Array PackedExpr := #[]
  deriving Repr, DecidableEq, Inhabited
def ExprStore.readExpr? (s : ExprStore) (r : ArenaRef) : Option PackedExpr :=
  if r.isNone then Option.none else if r.isPersistent then s.persistent[r.index]? else s.locals[r.index]?

structure DiscrSig64 where
  sig : UInt64
  mask : UInt64
  declId : UInt32
  lhsRef : ArenaRef := ArenaRef.none
  rhsRef : ArenaRef := ArenaRef.none
  deriving Repr, DecidableEq, Inhabited, BEq
def DiscrSig64.deadSentinel : DiscrSig64 :=
  { sig := 0xFFFFFFFFFFFFFFFF, mask := 0xFFFFFFFFFFFFFFFF, declId := 0xFFFFFFFF }

structure DiscrEntrySpec where
  declId : UInt32
  lhsRef : ArenaRef
  rhsRef : ArenaRef
  deriving Repr, DecidableEq, Inhabited, BEq

structure Tile32 where
  entries : Array DiscrSig64
  deriving Repr, DecidableEq, Inhabited, BEq
structure DiscrIndex where
  tiles : Array Tile32 := #[]
  headBuckets : Std.HashMap UInt32 (Array Nat) := {}
  wildcardTiles : Array Nat := #[]
  deriving Inhabited

def defaultSpineFuel : Nat := 32
@[inline] def packSig64 (headTag headKey arity arg0Tag arg0Key arg1Tag arg1Key : UInt64) : UInt64 :=
  ((headTag &&& 0xF) <<< 60) ||| ((headKey &&& 0xFFFF) <<< 44) ||| ((arity &&& 0xF) <<< 40) |||
  ((arg0Tag &&& 0xF) <<< 36) ||| ((arg0Key &&& 0xFFFF) <<< 20) ||| ((arg1Tag &&& 0xF) <<< 16) ||| (arg1Key &&& 0xFFFF)
@[inline] def laneMatches (tSig : UInt64) (e : DiscrSig64) : Bool :=
  ((tSig ^^^ e.sig) &&& e.mask) == 0
@[inline] private def exprKey16 (e : PackedExpr) : UInt64 :=
  match e.tag? with | some .const | some .lit => (e.a &&& 0xFFFF).toUInt64 | _ => 0

def stripMData (store : ExprStore) : Nat → ArenaRef → ArenaRef
  | 0, ref => ref
  | fuel + 1, ref => match store.readExpr? ref with
    | some e => match e.tag? with | some .mdata => stripMData store fuel e.refA | _ => ref
    | none => ref
private def uncurrySpineAux (store : ExprStore) : Nat → ArenaRef → List ArenaRef → ArenaRef × List ArenaRef
  | 0, ref, acc => (stripMData store defaultSpineFuel ref, acc)
  | fuel + 1, ref, acc =>
    let stripped := stripMData store defaultSpineFuel ref
    match store.readExpr? stripped with
    | some e => match e.tag? with | some .app => uncurrySpineAux store fuel e.refA (e.refB :: acc) | _ => (stripped, acc)
    | none => (stripped, acc)
def uncurrySpine (store : ExprStore) (fuel : Nat := defaultSpineFuel) (ref : ArenaRef) : ArenaRef × List ArenaRef :=
  uncurrySpineAux store fuel ref []

private def argSlotInfo (store : ExprStore) : Option ArenaRef → UInt64 × UInt64 × Bool
  | none => (0, 0, false)
  | some argRef => match store.readExpr? (uncurrySpine store defaultSpineFuel argRef).1 with
    | none => (0, 0, true)
    | some e => match e.tag? with
      | some .mvar => (ExprTag.mvar.toUInt64, 0, true) | some .bvar => (ExprTag.bvar.toUInt64, 0, true)
      | some .app  => (ExprTag.app.toUInt64, 0, true)  | some tag   => (tag.toUInt64, exprKey16 e, false)
      | none       => (0, 0, true)

def computeTermSig64 (store : ExprStore) (ref : ArenaRef) : UInt64 :=
  let (headRef, args) := uncurrySpine store defaultSpineFuel ref
  match store.readExpr? headRef with
  | none => 0
  | some he => match he.tag? with
    | none => 0
    | some htag =>
      let (a0Tag, a0Key, _) := argSlotInfo store args[0]?
      let (a1Tag, a1Key, _) := argSlotInfo store args[1]?
      packSig64 htag.toUInt64 (exprKey16 he) (Nat.min args.length 15).toUInt64 a0Tag a0Key a1Tag a1Key

def computePatternSigMask64 (store : ExprStore) (ref : ArenaRef) : UInt64 × UInt64 :=
  let (headRef, args) := uncurrySpine store defaultSpineFuel ref
  match store.readExpr? headRef with
  | none => (0, 0)
  | some he => match he.tag? with
    | none | some .mvar | some .bvar | some .app => (0, 0)
    | some htag =>
      let (a0Tag, a0Key, a0Wild) := argSlotInfo store args[0]?
      let (a1Tag, a1Key, a1Wild) := argSlotInfo store args[1]?
      let mask := 0xFFFFFF0000000000 ||| (if a0Wild then 0 else 0x000000FFFFF00000) ||| (if a1Wild then 0 else 0x00000000000FFFFF)
      (packSig64 htag.toUInt64 (exprKey16 he) (Nat.min args.length 15).toUInt64 a0Tag a0Key a1Tag a1Key &&& mask, mask)

private def headConstId? (store : ExprStore) (ref : ArenaRef) : Option UInt32 :=
  match store.readExpr? (uncurrySpine store defaultSpineFuel ref).1 with
  | some he => match he.tag? with | some .const => some he.a | _ => none
  | none => none

private def makeTile32 (entries : Array DiscrSig64) (start : Nat) : Tile32 :=
  { entries := Array.ofFn (n := 32) fun i => (entries[start + i.1]?).getD DiscrSig64.deadSentinel }
def chunkIntoTiles32 (entries : Array DiscrSig64) : Array Tile32 :=
  Array.ofFn (n := (entries.size + 31) / 32) fun tileIdx => makeTile32 entries (tileIdx.1 * 32)
private def appendTileChunk (newTiles allTiles : Array Tile32) : Array Tile32 × Array Nat :=
  (allTiles ++ newTiles, Array.ofFn (n := newTiles.size) fun i => allTiles.size + i.1)

def buildDiscrIndex (store : ExprStore) (specs : Array DiscrEntrySpec) : DiscrIndex :=
  let initPart : Std.HashMap UInt32 (Array DiscrSig64) × Array UInt32 × Array DiscrSig64 := ({}, #[], #[])
  let (headGroups, headKeys, wilds) := specs.foldl (init := initPart) fun (hg, hk, ws) spec =>
    let (sig, mask) := computePatternSigMask64 store spec.lhsRef
    let entry : DiscrSig64 := { sig, mask, declId := spec.declId, lhsRef := spec.lhsRef, rhsRef := spec.rhsRef }
    match headConstId? store spec.lhsRef with
    | some nid => (hg.alter nid (fun | some a => some (a.push entry) | none => some #[entry]), if hg.contains nid then hk else hk.push nid, ws)
    | none => (hg, hk, ws.push entry)
  let initHead : Array Tile32 × Std.HashMap UInt32 (Array Nat) := (#[], {})
  let (tiles1, headBuckets) := headKeys.foldl (init := initHead) fun (ts, hb) nid =>
    let (nextTs, idxs) := appendTileChunk (chunkIntoTiles32 (headGroups.getD nid #[])) ts
    (nextTs, hb.insert nid idxs)
  let (tiles2, wildcardTiles) := appendTileChunk (chunkIntoTiles32 wilds) tiles1
  { tiles := tiles2, headBuckets, wildcardTiles }

private def probeTile32Loop (tile : Tile32) (tSig : UInt64) : Nat → UInt32 → UInt32
  | 0, bits => bits
  | lane + 1, bits =>
    let nextBits := match tile.entries[lane]? with
      | some e => if laneMatches tSig e then bits ||| ((1 : UInt32) <<< lane.toUInt32) else bits
      | none => bits
    probeTile32Loop tile tSig lane nextBits
def probeTile32Cpu (tile : Tile32) (tSig : UInt64) : UInt32 := probeTile32Loop tile tSig 32 0

private def dedupIdxsLoop (acc : List Nat) : List Nat → List Nat
  | [] => acc.reverse
  | idx :: rest => dedupIdxsLoop (if acc.contains idx then acc else idx :: acc) rest
private def collectMatchingLanes (tile : Tile32) (bits : UInt32) : List DiscrSig64 :=
  (List.range 32).filterMap fun lane => if bits.toBitVec.getLsbD lane then tile.entries[lane]? else none
private def queryTileList (idx : DiscrIndex) (tSig : UInt64) (tileIdxs : List Nat) : List DiscrSig64 :=
  tileIdxs.flatMap fun tileIdx => match idx.tiles[tileIdx]? with
    | some tile => let bits := probeTile32Cpu tile tSig; if bits == 0 then [] else collectMatchingLanes tile bits
    | none => []
def queryCandidatesCpu (idx : DiscrIndex) (tSig : UInt64) (headConstNameId? : Option UInt32) : Array DiscrSig64 :=
  let bucket := match headConstNameId? with | some nameId => idx.headBuckets.getD nameId #[] | none => #[]
  (queryTileList idx tSig (dedupIdxsLoop [] (bucket.toList ++ idx.wildcardTiles.toList))).toArray

private def tileLaneHit (tile : Tile32) (tSig : UInt64) (k : Nat) : Bool :=
  match tile.entries[k]? with | some e => laneMatches tSig e | none => false

private theorem one_shift_getLsbD (lane k : Nat) (hl : lane < 32) (hk : k < 32) :
    (((1 : UInt32) <<< lane.toUInt32).toBitVec.getLsbD k) = decide (k = lane) :=
  (by decide : ∀ (l m : Fin 32), (((1 : UInt32) <<< l.1.toUInt32).toBitVec.getLsbD m.1) = decide (m.1 = l.1)) ⟨lane, hl⟩ ⟨k, hk⟩

private theorem probeTile32Loop_getLsbD (tile : Tile32) (tSig : UInt64) :
    ∀ (fuel : Nat) (bits : UInt32) (k : Nat), fuel ≤ 32 → k < 32 →
      (probeTile32Loop tile tSig fuel bits).toBitVec.getLsbD k =
        (bits.toBitVec.getLsbD k || (decide (k < fuel) && tileLaneHit tile tSig k))
  | 0, bits, k, _, _ => by simp [probeTile32Loop]
  | fuel + 1, bits, k, hfuel, hk => by
    dsimp only [probeTile32Loop]; rw [probeTile32Loop_getLsbD tile tSig fuel _ k (by omega) hk]
    cases hcent : tile.entries[fuel]? with
    | none => by_cases hkf : k = fuel; (subst hkf; simp [tileLaneHit, hcent]); simp [show (k < fuel + 1) ↔ (k < fuel) by omega]
    | some e =>
      by_cases hmatch : laneMatches tSig e
      · simp only [hmatch, ↓reduceIte, UInt32.toBitVec_or, BitVec.getLsbD_or, one_shift_getLsbD fuel k (by omega) hk]
        by_cases hkf : k = fuel; (subst hkf; simp [tileLaneHit, hcent, hmatch]); simp [hkf, show (k < fuel + 1) ↔ (k < fuel) by omega]
      · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
        by_cases hkf : k = fuel; (subst hkf; simp [tileLaneHit, hcent, hmatch]); simp [show (k < fuel + 1) ↔ (k < fuel) by omega]

/-- Masked warp match soundness and completeness per lane (`lane < 32`). -/
theorem probeTile32Cpu_lane_iff (tile : Tile32) (tSig : UInt64) (lane : Nat) (hlane : lane < 32) :
    (probeTile32Cpu tile tSig).toBitVec.getLsbD lane =
      match tile.entries[lane]? with | some e => laneMatches tSig e | none => false := by
  unfold probeTile32Cpu; rw [probeTile32Loop_getLsbD tile tSig 32 0 lane (Nat.le_refl 32) hlane]; simp [hlane, tileLaneHit]

private theorem dedupIdxsLoop_mem (acc xs : List Nat) (x : Nat) :
    x ∈ dedupIdxsLoop acc xs ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [dedupIdxsLoop]
  | cons y ys ih =>
    dsimp only [dedupIdxsLoop]; rw [ih]
    by_cases hc : acc.contains y
    · have hy : y ∈ acc := List.contains_iff_mem.mp hc; simp only [hc, ↓reduceIte, List.mem_cons]
      exact ⟨fun | .inl ha => .inl ha | .inr hys => .inr (.inr hys),
             fun | .inl ha => .inl ha | .inr (.inl hxy) => .inl (hxy ▸ hy) | .inr (.inr hys) => .inr hys⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      exact ⟨fun | .inl (.inl hxy) => .inr (.inl hxy) | .inl (.inr ha) => .inl ha | .inr hys => .inr (.inr hys),
             fun | .inl ha => .inl (.inr ha) | .inr (.inl hxy) => .inl (.inl hxy) | .inr (.inr hys) => .inr hys⟩

/-- Query soundness and completeness across head buckets and wildcard tiles for all `lane < 32`. -/
theorem queryCandidatesCpu_sound_and_complete (idx : DiscrIndex) (tSig : UInt64)
    (headConstNameId? : Option UInt32) (e : DiscrSig64) :
    (e ∈ (queryCandidatesCpu idx tSig headConstNameId?).toList → laneMatches tSig e = true) ∧
    (∀ (tileIdx : Nat) (tile : Tile32) (lane : Nat), lane < 32 →
      (tileIdx ∈ (match headConstNameId? with | some n => idx.headBuckets.getD n #[] | none => #[]).toList ∨
       tileIdx ∈ idx.wildcardTiles.toList) →
      idx.tiles[tileIdx]? = some tile → tile.entries[lane]? = some e → laneMatches tSig e = true →
      e ∈ (queryCandidatesCpu idx tSig headConstNameId?).toList) := by
  unfold queryCandidatesCpu queryTileList collectMatchingLanes; simp only [List.mem_flatMap]
  constructor
  · rintro ⟨tileIdx, _, hmatchTile⟩
    cases htile : idx.tiles[tileIdx]? with
    | none => simp [htile] at hmatchTile
    | some tile =>
      rw [htile] at hmatchTile; dsimp only at hmatchTile; split at hmatchTile
      · simp at hmatchTile
      · simp only [List.mem_filterMap, List.mem_range] at hmatchTile
        rcases hmatchTile with ⟨lane, hlane, hl⟩
        split at hl
        · rename_i hbit; have heq := probeTile32Cpu_lane_iff tile tSig lane hlane; rw [hl, hbit] at heq; exact heq.symm
        · contradiction
  · intro tileIdx tile lane hlane hin htile hcent hmatch
    refine ⟨tileIdx, (dedupIdxsLoop_mem _ _ _).mpr (.inr (List.mem_append.mpr hin)), ?_⟩
    rw [htile]; dsimp only
    have hbit : (probeTile32Cpu tile tSig).toBitVec.getLsbD lane = true := by
      rw [probeTile32Cpu_lane_iff tile tSig lane hlane, hcent]; exact hmatch
    have hnz : (probeTile32Cpu tile tSig == 0) = false := by
      cases hzb : (probeTile32Cpu tile tSig == 0) with
      | false => rfl
      | true => have h0 : probeTile32Cpu tile tSig = 0 := eq_of_beq hzb; rw [h0] at hbit; simp [BitVec.getLsbD] at hbit
    simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_range]
    exact ⟨lane, hlane, by simp [hbit, hcent]⟩

/-- Every tile built by `chunkIntoTiles32` is padded to exact 32-lane warp alignment. -/
theorem chunkIntoTiles32_exact_32_lanes (entries : Array DiscrSig64) (t : Tile32)
    (ht : t ∈ (chunkIntoTiles32 entries).toList) : t.entries.size = 32 := by
  unfold chunkIntoTiles32 at ht; rw [Array.toList_ofFn, List.mem_ofFn] at ht; rcases ht with ⟨i, rfl⟩; simp [makeTile32]

private theorem maskN_getLsbD_false (x mask : UInt64) (n k : Nat)
    (hm : mask.toNat < 2 ^ n) (hk : n ≤ k) : (x &&& mask).toBitVec.getLsbD k = false := by
  have hz : mask.toBitVec.getLsbD k = false := by
    dsimp [BitVec.getLsbD, UInt64.toBitVec]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hk))
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hz, Bool.and_false]

private theorem maskN_shl_getLsbD_false (x mask s : UInt64) (n k : Nat)
    (hm : mask.toNat < 2 ^ n) (hsn : n + s.toNat % 64 ≤ k) :
    ((x &&& mask) <<< s).toBitVec.getLsbD k = false := by
  rw [UInt64.toBitVec_shiftLeft]
  change ((x &&& mask).toBitVec <<< (s.toBitVec % 64).toNat).getLsbD k = false
  have hmod : (s.toBitVec % 64).toNat = s.toNat % 64 := rfl
  rw [BitVec.getLsbD_shiftLeft, hmod]
  by_cases hlt : k < s.toNat % 64
  · simp [hlt]
  · have hz := maskN_getLsbD_false x mask n (k - s.toNat % 64) hm (by omega)
    simp only [hlt, decide_false, Bool.not_false, hz, Bool.and_false]

private theorem packSig64_top_bits (htag hk ar a0t a0k a1t a1k : UInt64) :
    (packSig64 htag hk ar a0t a0k a1t a1k).toBitVec.getLsbD 62 = (htag &&& 0xF).toBitVec.getLsbD 2 ∧
    (packSig64 htag hk ar a0t a0k a1t a1k).toBitVec.getLsbD 63 = (htag &&& 0xF).toBitVec.getLsbD 3 := by
  unfold packSig64
  have hsh : ∀ x, (x <<< (60 : UInt64)).toBitVec.getLsbD 62 = x.toBitVec.getLsbD 2 ∧
      (x <<< (60 : UInt64)).toBitVec.getLsbD 63 = x.toBitVec.getLsbD 3 := by
    intro x; rw [UInt64.toBitVec_shiftLeft]
    change (x.toBitVec <<< ((60 : UInt64).toBitVec % 64).toNat).getLsbD 62 = _ ∧ (x.toBitVec <<< ((60 : UInt64).toBitVec % 64).toNat).getLsbD 63 = _
    rw [show ((60 : UInt64).toBitVec % 64).toNat = 60 by decide]; simp
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, (hsh _).1, (hsh _).2,
    maskN_shl_getLsbD_false hk 0xFFFF 44 16 62 (by decide) (by decide), maskN_shl_getLsbD_false hk 0xFFFF 44 16 63 (by decide) (by decide),
    maskN_shl_getLsbD_false ar 0xF 40 4 62 (by decide) (by decide), maskN_shl_getLsbD_false ar 0xF 40 4 63 (by decide) (by decide),
    maskN_shl_getLsbD_false a0t 0xF 36 4 62 (by decide) (by decide), maskN_shl_getLsbD_false a0t 0xF 36 4 63 (by decide) (by decide),
    maskN_shl_getLsbD_false a0k 0xFFFF 20 16 62 (by decide) (by decide), maskN_shl_getLsbD_false a0k 0xFFFF 20 16 63 (by decide) (by decide),
    maskN_shl_getLsbD_false a1t 0xF 16 4 62 (by decide) (by decide), maskN_shl_getLsbD_false a1t 0xF 16 4 63 (by decide) (by decide),
    maskN_getLsbD_false a1k 0xFFFF 16 62 (by decide) (by decide), maskN_getLsbD_false a1k 0xFFFF 16 63 (by decide) (by decide),
    Bool.or_false, and_self]

/-- `computeTermSig64` always emits `headTag < 12` and never matches `DiscrSig64.deadSentinel`. -/
theorem computeTermSig64_deadSentinel_disjoint (store : ExprStore) (ref : ArenaRef) :
    laneMatches (computeTermSig64 store ref) DiscrSig64.deadSentinel = false := by
  have hdead : ∀ w : UInt64, (w.toBitVec.getLsbD 62 && w.toBitVec.getLsbD 63) = false →
      laneMatches w DiscrSig64.deadSentinel = false := by
    intro w _; unfold laneMatches DiscrSig64.deadSentinel; dsimp only
    cases hbeq : (((w ^^^ 0xFFFFFFFFFFFFFFFF) &&& 0xFFFFFFFFFFFFFFFF) == 0) with
    | false => rfl
    | true =>
      have hbv : ((w ^^^ 0xFFFFFFFFFFFFFFFF) &&& 0xFFFFFFFFFFFFFFFF).toBitVec = (0 : UInt64).toBitVec := by rw [eq_of_beq hbeq]
      have hbit : ∀ k, (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k = true → (0 : UInt64).toBitVec.getLsbD k = false → w.toBitVec.getLsbD k = true := by
        intro k h1 h0; have h := congrArg (fun x => x.getLsbD k) hbv
        rw [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor, h1, h0] at h
        cases hb : w.toBitVec.getLsbD k <;> simp_all
      have h62 := hbit 62 (by decide) (by decide); have h63 := hbit 63 (by decide) (by decide); simp_all
  unfold computeTermSig64
  rcases hsp : uncurrySpine store defaultSpineFuel ref with ⟨headRef, args⟩; dsimp only
  cases hread : store.readExpr? headRef with
  | none => exact hdead 0 (by decide)
  | some he => dsimp only; cases htag : he.tag? with
    | none => exact hdead 0 (by decide)
    | some tag =>
      dsimp only; apply hdead
      have ⟨h62, h63⟩ := packSig64_top_bits tag.toUInt64 (exprKey16 he) (Nat.min args.length 15).toUInt64
        (argSlotInfo store args[0]?).1 (argSlotInfo store args[0]?).2.1 (argSlotInfo store args[1]?).1 (argSlotInfo store args[1]?).2.1
      rw [h62, h63]; cases tag <;> decide

end LeanNative.GPU.Meta.DiscrTiles
