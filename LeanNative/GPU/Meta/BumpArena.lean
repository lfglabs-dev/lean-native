/-!
# Per-Warp Bump Expression Arena & Checkpoint Rollback (`LeanNative.GPU.Meta.BumpArena`)

Hash-consed 128-bit expression arena with per-warp identity (`warpId`), LIFO undo-trail
for `MVar`/`LMVar` assignments, checkpoint/rollback `SavedCursor` watermarks, and
kernel-proved watermark clamping and existing-frame preservation theorems.
-/

namespace LeanNative.GPU.Meta.BumpArena

@[inline] def mixHash64 (a b : UInt64) : UInt64 :=
  (a ^^^ (b + 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9

structure ArenaRef where
  raw : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable
namespace ArenaRef
def none : ArenaRef := ⟨0xFFFFFFFF⟩
@[inline] def isNone (r : ArenaRef) : Bool := r.raw == 0xFFFFFFFF
@[inline] def isSome (r : ArenaRef) : Bool := r.raw != 0xFFFFFFFF
@[inline] def mkLocal (idx : Nat) : ArenaRef := ⟨(idx.toUInt32 &&& 0x7FFFFFFF) ||| 0x80000000⟩
@[inline] def isLocal (r : ArenaRef) : Bool := r.raw != 0xFFFFFFFF && (r.raw &&& 0x80000000) != 0
@[inline] def index (r : ArenaRef) : Nat := (r.raw &&& 0x7FFFFFFF).toNat
end ArenaRef

structure LevelRef where
  raw : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable
namespace LevelRef
def none : LevelRef := ⟨0x3FFFFFFF⟩
@[inline] def isNone (r : LevelRef) : Bool := (r.raw &&& 0x3FFFFFFF) == 0x3FFFFFFF
@[inline] def isSome (r : LevelRef) : Bool := (r.raw &&& 0x3FFFFFFF) != 0x3FFFFFFF
@[inline] def mkLocal (idx : Nat) : LevelRef := ⟨(idx.toUInt32 &&& 0x1FFFFFFF) ||| 0x20000000⟩
end LevelRef

inductive LevelTag where | zero | succ | max | imax | param | mvar deriving Repr, DecidableEq, Inhabited, BEq
namespace LevelTag
def toUInt64 : LevelTag → UInt64 | .zero => 0 | .succ => 1 | .max => 2 | .imax => 3 | .param => 4 | .mvar => 5
end LevelTag

structure PackedLevel where
  word : UInt64
  deriving Repr, DecidableEq, Inhabited, BEq
namespace PackedLevel
def pack (tag : LevelTag) (a b : UInt32 := 0) : PackedLevel :=
  ⟨(tag.toUInt64 <<< 60) ||| (((a &&& 0x3FFFFFFF).toUInt64) <<< 30) ||| ((b &&& 0x3FFFFFFF).toUInt64)⟩
end PackedLevel

inductive ExprTag where
  | bvar | fvar | mvar | sort | const | app | lam | forallE | letE | lit | mdata | proj
  deriving Repr, DecidableEq, Inhabited, BEq
namespace ExprTag
def toUInt64 : ExprTag → UInt64
  | .bvar => 0 | .fvar => 1 | .mvar => 2 | .sort => 3 | .const => 4 | .app => 5
  | .lam => 6 | .forallE => 7 | .letE => 8 | .lit => 9 | .mdata => 10 | .proj => 11
end ExprTag

structure PackedExpr where
  lo : UInt64
  hi : UInt64
  deriving Repr, DecidableEq, Inhabited, BEq
namespace PackedExpr
def flagHasMVar : UInt8 := 2
def flagHasFVar : UInt8 := 4
def pack (tag : ExprTag) (subKind flags : UInt8 := 0) (hash16 : UInt16 := 0) (a b c : UInt32 := 0) : PackedExpr :=
  { lo := (tag.toUInt64 <<< 60) ||| (((subKind &&& 0xF).toUInt64) <<< 56) ||| ((flags.toUInt64) <<< 48) ||| ((hash16.toUInt64) <<< 32) ||| a.toUInt64
    hi := (b.toUInt64 <<< 32) ||| c.toUInt64 }
end PackedExpr

structure MVarSlot where
  typeRef : ArenaRef := ArenaRef.none
  lctxStart : UInt32 := 0
  lctxLen : UInt32 := 0
  assignment : ArenaRef := ArenaRef.none
  depth : UInt16 := 0
  deriving Repr, DecidableEq, Inhabited, BEq

structure LocalDeclEntry where
  fvarId : UInt32
  nameId : UInt32
  typeRef : ArenaRef
  valRef : ArenaRef := ArenaRef.none
  deriving Repr, DecidableEq, Inhabited, BEq

structure SavedCursor where
  exprTop : Nat := 0
  levelTop : Nat := 0
  extraTop : Nat := 0
  mvarTop : Nat := 0
  lmvarTop : Nat := 0
  trailTop : Nat := 0
  lctxTop : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq

structure MetaArena where
  warpId : UInt32 := 0
  exprLo : Array UInt64 := #[]
  exprHi : Array UInt64 := #[]
  exprTop : Nat := 0
  levels : Array UInt64 := #[]
  levelTop : Nat := 0
  extra : Array UInt32 := #[]
  extraTop : Nat := 0
  mvars : Array MVarSlot := #[]
  mvarTop : Nat := 0
  lmvars : Array LevelRef := #[]
  lmvarTop : Nat := 0
  trail : Array UInt64 := #[]
  trailTop : Nat := 0
  lctx : Array LocalDeclEntry := #[]
  lctxTop : Nat := 0
  nextFVar : UInt32 := 1
  deriving Repr, DecidableEq, Inhabited, BEq

private def maxExprIdx : Nat := 0x7FFFFFFF
private def maxLevelIdx : Nat := 0x1FFFFFFF
private def maxExtraOff : Nat := 0x80000000
private def maxMVarId : Nat := 0xFFFFFFFF
private def maxLMVarId : Nat := 0x3FFFFFFF
private def maxFVarId : Nat := 0xFFFFFFFF
private def trailLMVarBit : UInt64 := 0x8000000000000000
private def trailIdMask : UInt64 := 0x7FFFFFFFFFFFFFFF
private def localExtraBit : UInt32 := 0x80000000

@[inline] private def mkPackedExpr (tag : ExprTag) (subKind flags : UInt8) (a b c : UInt32) : PackedExpr :=
  let h0 := mixHash64 tag.toUInt64 subKind.toUInt64
  let h2 := mixHash64 (mixHash64 h0 a.toUInt64) ((b.toUInt64 <<< 32) ||| c.toUInt64)
  PackedExpr.pack tag subKind flags ((h2 ^^^ (h2 >>> 32) ^^^ (h2 >>> 16)) &&& 0xFFFF).toUInt16 a b c

private def findExprAux (exprLo exprHi : Array UInt64) (e : PackedExpr) : Nat → Option ArenaRef
  | 0 => Option.none
  | i + 1 =>
    match exprLo[i]?, exprHi[i]? with
    | some lo, some hi => if lo == e.lo && hi == e.hi then some (ArenaRef.mkLocal i) else findExprAux exprLo exprHi e i
    | _, _ => findExprAux exprLo exprHi e i

def init (warpId : UInt32 := 0) (exprCap levelCap extraCap mvarCap : Nat) : MetaArena :=
  { warpId
    exprLo := Array.replicate exprCap 0, exprHi := Array.replicate exprCap 0
    levels := Array.replicate levelCap 0, extra := Array.replicate extraCap 0
    mvars := Array.replicate mvarCap {}, lmvars := Array.replicate mvarCap LevelRef.none
    trail := Array.replicate (Nat.max 64 (mvarCap * 4)) 0
    lctx := Array.replicate (Nat.max 64 (mvarCap * 2)) { fvarId := 0, nameId := 0, typeRef := ArenaRef.none } }

def getMVar? (a : MetaArena) (mvarId : UInt32) : Option MVarSlot :=
  if mvarId.toNat < a.mvarTop then a.mvars[mvarId.toNat]? else Option.none

def getLMVar? (a : MetaArena) (lmvarId : UInt32) : Option LevelRef :=
  if lmvarId.toNat < a.lmvarTop then a.lmvars[lmvarId.toNat]? else Option.none

def allocExpr (a : MetaArena) (e : PackedExpr) : Except String (MetaArena × ArenaRef) :=
  match findExprAux a.exprLo a.exprHi e a.exprTop with
  | some existing => .ok (a, existing)
  | Option.none =>
    if hLo : a.exprTop < a.exprLo.size then
      if hHi : a.exprTop < a.exprHi.size then
        if a.exprTop >= maxExprIdx then .error "arena_oom"
        else
          let a' := { a with
            exprLo := a.exprLo.set a.exprTop e.lo hLo
            exprHi := a.exprHi.set a.exprTop e.hi hHi
            exprTop := a.exprTop + 1 }
          .ok (a', ArenaRef.mkLocal a.exprTop)
      else .error "arena_oom"
    else .error "arena_oom"

def allocLevel (a : MetaArena) (pl : PackedLevel) : Except String (MetaArena × LevelRef) :=
  if hLv : a.levelTop < a.levels.size then
    if a.levelTop >= maxLevelIdx then .error "arena_oom"
    else .ok ({ a with levels := a.levels.set a.levelTop pl.word hLv, levelTop := a.levelTop + 1 }, LevelRef.mkLocal a.levelTop)
  else .error "arena_oom"

private def copyExtraWords (extra : Array UInt32) (base : Nat) (words : Array UInt32) (i : Nat) : Nat → Array UInt32
  | 0 => extra
  | fuel + 1 =>
    if hW : i < words.size then
      if hE : base + i < extra.size then copyExtraWords (extra.set (base + i) words[i] hE) base words (i + 1) fuel
      else extra
    else extra

def allocExtra (a : MetaArena) (words : Array UInt32) : Except String (MetaArena × UInt32) :=
  let n := words.size
  if a.extraTop >= maxExtraOff || a.extraTop + n > a.extra.size || a.extraTop + n > maxExtraOff then .error "arena_oom"
  else
    let extra' := copyExtraWords a.extra a.extraTop words 0 n
    .ok ({ a with extra := extra', extraTop := a.extraTop + n }, a.extraTop.toUInt32 ||| localExtraBit)

def mkFreshMVar (a : MetaArena) (typeRef : ArenaRef) (lctxStart lctxLen : UInt32) : Except String (MetaArena × UInt32 × ArenaRef) :=
  if hMv : a.mvarTop < a.mvars.size then
    if hLo : a.exprTop < a.exprLo.size then
      if hHi : a.exprTop < a.exprHi.size then
        if a.mvarTop >= maxMVarId || a.exprTop >= maxExprIdx then .error "arena_oom"
        else
          let id := a.mvarTop.toUInt32; let pe := mkPackedExpr .mvar 0 PackedExpr.flagHasMVar id 0 0
          let a' := { a with
            exprLo := a.exprLo.set a.exprTop pe.lo hLo
            exprHi := a.exprHi.set a.exprTop pe.hi hHi
            exprTop := a.exprTop + 1
            mvars := a.mvars.set a.mvarTop { typeRef, lctxStart, lctxLen, assignment := ArenaRef.none, depth := 0 } hMv
            mvarTop := a.mvarTop + 1 }
          .ok (a', id, ArenaRef.mkLocal a.exprTop)
      else .error "arena_oom"
    else .error "arena_oom"
  else .error "arena_oom"

def mkFreshLMVar (a : MetaArena) : Except String (MetaArena × UInt32 × LevelRef) :=
  if hLMv : a.lmvarTop < a.lmvars.size then
    if hLv : a.levelTop < a.levels.size then
      if a.lmvarTop >= maxLMVarId || a.levelTop >= maxLevelIdx then .error "arena_oom"
      else
        let id := a.lmvarTop.toUInt32; let pl := PackedLevel.pack .mvar id 0
        .ok ({ a with
          levels := a.levels.set a.levelTop pl.word hLv
          levelTop := a.levelTop + 1
          lmvars := a.lmvars.set a.lmvarTop LevelRef.none hLMv
          lmvarTop := a.lmvarTop + 1 }, id, LevelRef.mkLocal a.levelTop)
    else .error "arena_oom"
  else .error "arena_oom"

def pushLocalDecl (a : MetaArena) (nameId : UInt32) (typeRef valRef : ArenaRef) : Except String (MetaArena × UInt32 × ArenaRef) :=
  if hLc : a.lctxTop < a.lctx.size then
    if hLo : a.exprTop < a.exprLo.size then
      if hHi : a.exprTop < a.exprHi.size then
        if a.exprTop >= maxExprIdx || a.nextFVar.toNat >= maxFVarId then .error "arena_oom"
        else
          let fvarId := a.nextFVar; let pe := mkPackedExpr .fvar 0 PackedExpr.flagHasFVar fvarId 0 0
          .ok ({ a with
            exprLo := a.exprLo.set a.exprTop pe.lo hLo
            exprHi := a.exprHi.set a.exprTop pe.hi hHi
            exprTop := a.exprTop + 1
            lctx := a.lctx.set a.lctxTop { fvarId, nameId, typeRef, valRef } hLc
            lctxTop := a.lctxTop + 1, nextFVar := a.nextFVar + 1 },
            fvarId, ArenaRef.mkLocal a.exprTop)
      else .error "arena_oom"
    else .error "arena_oom"
  else .error "arena_oom"

def assignMVar (a : MetaArena) (mvarId : UInt32) (valRef : ArenaRef) : Except String MetaArena :=
  let idx := mvarId.toNat
  if h : idx < a.mvars.size then
    if idx >= a.mvarTop then .error "invalid_mvar"
    else
      let slot := a.mvars[idx]
      if slot.assignment.isSome then .error "mvar_already_assigned"
      else if hT : a.trailTop < a.trail.size then
        .ok { a with
          mvars := a.mvars.set idx { slot with assignment := valRef } h
          trail := a.trail.set a.trailTop (mvarId.toUInt64 &&& trailIdMask) hT
          trailTop := a.trailTop + 1 }
      else .error "arena_oom"
  else .error "invalid_mvar"

def assignLMVar (a : MetaArena) (lmvarId : UInt32) (valRef : LevelRef) : Except String MetaArena :=
  let idx := lmvarId.toNat
  if h : idx < a.lmvars.size then
    if idx >= a.lmvarTop then .error "invalid_lmvar"
    else if a.lmvars[idx].isSome then .error "lmvar_already_assigned"
    else if hT : a.trailTop < a.trail.size then
      .ok { a with
        lmvars := a.lmvars.set idx valRef h
        trail := a.trail.set a.trailTop (trailLMVarBit ||| lmvarId.toUInt64) hT
        trailTop := a.trailTop + 1 }
    else .error "arena_oom"
  else .error "invalid_lmvar"

def saveState (a : MetaArena) : SavedCursor :=
  { exprTop := a.exprTop, levelTop := a.levelTop, extraTop := a.extraTop,
    mvarTop := a.mvarTop, lmvarTop := a.lmvarTop, trailTop := a.trailTop, lctxTop := a.lctxTop }

private def unwindTrail (mvars : Array MVarSlot) (lmvars : Array LevelRef) (trail : Array UInt64) (top : Nat) : Nat → Array MVarSlot × Array LevelRef
  | 0 => (mvars, lmvars)
  | steps + 1 =>
    let pos := top - 1
    if h : pos < trail.size then
      let entry := trail[pos]; let id := (entry &&& trailIdMask).toNat
      if (entry &&& trailLMVarBit) != 0 then
        let lmvars := if hl : id < lmvars.size then lmvars.set id LevelRef.none hl else lmvars
        unwindTrail mvars lmvars trail pos steps
      else
        let mvars := if hm : id < mvars.size then mvars.set id { mvars[id] with assignment := ArenaRef.none } hm else mvars
        unwindTrail mvars lmvars trail pos steps
    else unwindTrail mvars lmvars trail pos steps

def restoreState (a : MetaArena) (c : SavedCursor) : MetaArena :=
  let targetTrail := Nat.min c.trailTop a.trailTop
  let (mvars, lmvars) := unwindTrail a.mvars a.lmvars a.trail a.trailTop (a.trailTop - targetTrail)
  { a with
    exprTop := Nat.min c.exprTop a.exprTop, levelTop := Nat.min c.levelTop a.levelTop,
    extraTop := Nat.min c.extraTop a.extraTop, mvars, mvarTop := Nat.min c.mvarTop a.mvarTop,
    lmvars, lmvarTop := Nat.min c.lmvarTop a.lmvarTop, trailTop := targetTrail,
    lctxTop := Nat.min c.lctxTop a.lctxTop }

theorem saveState_restoreState_id (a : MetaArena) :
    let a' := restoreState a (saveState a)
    a'.exprTop = a.exprTop ∧ a'.levelTop = a.levelTop ∧ a'.extraTop = a.extraTop ∧
    a'.mvarTop = a.mvarTop ∧ a'.lmvarTop = a.lmvarTop ∧ a'.trailTop = a.trailTop ∧
    a'.lctxTop = a.lctxTop ∧ a'.warpId = a.warpId ∧ a'.mvars = a.mvars ∧ a'.lmvars = a.lmvars := by
  simp [saveState, restoreState, unwindTrail]
theorem restoreState_clamps_watermarks_and_preserves_frame (a : MetaArena) (c : SavedCursor) :
    let a' := restoreState a c
    a'.exprTop ≤ c.exprTop ∧ a'.exprTop ≤ a.exprTop ∧ a'.levelTop ≤ c.levelTop ∧
    a'.extraTop ≤ c.extraTop ∧ a'.mvarTop ≤ c.mvarTop ∧ a'.lmvarTop ≤ c.lmvarTop ∧
    a'.trailTop ≤ c.trailTop ∧ a'.lctxTop ≤ c.lctxTop ∧ a'.warpId = a.warpId ∧ a'.nextFVar = a.nextFVar := by
  simp [restoreState, Nat.min_le_left, Nat.min_le_right]
theorem allocExpr_preserves_prefix_and_frame (a a' : MetaArena) (e : PackedExpr) (ref : ArenaRef)
    (hOk : allocExpr a e = .ok (a', ref)) :
    a'.warpId = a.warpId ∧ a.exprTop ≤ a'.exprTop ∧ a'.exprTop ≤ a.exprTop + 1 ∧
    a'.levelTop = a.levelTop ∧ a'.extraTop = a.extraTop ∧ a'.mvarTop = a.mvarTop ∧
    a'.lmvarTop = a.lmvarTop ∧ a'.trailTop = a.trailTop ∧ a'.lctxTop = a.lctxTop ∧
    (∀ i, i < a.exprTop → a'.exprLo[i]? = a.exprLo[i]? ∧ a'.exprHi[i]? = a.exprHi[i]?) := by
  simp only [allocExpr] at hOk
  split at hOk
  · cases hOk; simp [Nat.le_succ]
  · repeat (split at hOk <;> try contradiction)
    cases hOk; refine ⟨rfl, Nat.le_succ _, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro i hi; have hne : a.exprTop ≠ i := Nat.ne_of_gt hi
    simp [Array.getElem?_set_ne, hne]
theorem allocExpr_hashcons_and_trail_rollback_witness :
    (let a0 := init 3 4 2 2 2
     let e1 := PackedExpr.pack .const 0 0 0 42 0 0
     match allocExpr a0 e1 with
     | .ok (a1, r1) => match allocExpr a1 e1 with
       | .ok (a2, r2) => match mkFreshMVar a2 r1 0 0 with
         | .ok (a3, mvId, _) => match mkFreshLMVar a3 with
           | .ok (a4, lmvId, _) =>
             let saved := saveState a4
             match assignMVar a4 mvId r1 with
             | .ok a5 => match assignLMVar a5 lmvId (LevelRef.mkLocal 0) with
               | .ok a6 =>
                 let a7 := restoreState a6 saved
                 r1 == r2 && a2.exprTop == 1 && a7.warpId == 3 && a7.exprTop == a4.exprTop &&
                 (match getMVar? a7 mvId with | some s => s.assignment == ArenaRef.none | none => false) &&
                 (match getLMVar? a7 lmvId with | some l => l == LevelRef.none | none => false)
               | .error _ => false
             | .error _ => false
           | .error _ => false
         | .error _ => false
       | .error _ => false
     | .error _ => false) = true ∧
    (allocExpr (init 0 0 0 0 0) (PackedExpr.pack .sort 0 0 0 0 0 0)).isOk = false := by decide
end LeanNative.GPU.Meta.BumpArena
