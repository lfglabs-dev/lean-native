/-!
# Arena Loose-BVar Lift, Instantiate & Abstract (`LeanNative.GPU.Meta.ArenaSubst`)

Fuel-bounded local arena expression substitution (`liftLooseBVars`, `instantiateRev`,
`abstractFVars`, `substBVar0`) preserving closedness (`flagLooseBVar`) and maximal
loose-bvar range bounds, with universal closedness and roundtrip theorems.
-/

namespace LeanNative.GPU.Meta.ArenaSubst

@[inline] def mixHash64 (a b : UInt64) : UInt64 :=
  (a ^^^ (b + 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9

structure ArenaRef where
  raw : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq
namespace ArenaRef
def none : ArenaRef := ⟨0xFFFFFFFF⟩
@[inline] def isNone (r : ArenaRef) : Bool := r.raw == 0xFFFFFFFF
@[inline] def mkLocal (idx : Nat) : ArenaRef := ⟨(idx.toUInt32 &&& 0x7FFFFFFF) ||| 0x80000000⟩
@[inline] def isPersistent (r : ArenaRef) : Bool := r.raw != 0xFFFFFFFF && (r.raw &&& 0x80000000) == 0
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
  | 6 => some .lam | 7 => some .forallE | 8 => some .letE | 9 => some .lit | 10 => some .mdata | 11 => some .proj | _ => Option.none
end ExprTag

structure PackedExpr where
  lo : UInt64
  hi : UInt64
  deriving Repr, DecidableEq, Inhabited, BEq
namespace PackedExpr
def flagLooseBVar : UInt8 := 1
def flagHasMVar   : UInt8 := 2
def flagHasFVar   : UInt8 := 4
def pack (tag : ExprTag) (subKind flags : UInt8 := 0) (hash16 : UInt16 := 0) (a b c : UInt32 := 0) : PackedExpr :=
  { lo := (tag.toUInt64 <<< 60) ||| (((subKind &&& 0xF).toUInt64) <<< 56) ||| ((flags.toUInt64) <<< 48) ||| ((hash16.toUInt64) <<< 32) ||| a.toUInt64
    hi := (b.toUInt64 <<< 32) ||| c.toUInt64 }
def tag? (e : PackedExpr) : Option ExprTag := ExprTag.ofUInt64? (e.lo >>> 60)
def subKind (e : PackedExpr) : UInt8 := ((e.lo >>> 56) &&& 0xF).toUInt8
def flags (e : PackedExpr) : UInt8 := ((e.lo >>> 48) &&& 0xFF).toUInt8
def a (e : PackedExpr) : UInt32 := (e.lo &&& 0xFFFFFFFF).toUInt32
def b (e : PackedExpr) : UInt32 := (e.hi >>> 32).toUInt32
def c (e : PackedExpr) : UInt32 := (e.hi &&& 0xFFFFFFFF).toUInt32
def refA (e : PackedExpr) : ArenaRef := ⟨e.a⟩
def refB (e : PackedExpr) : ArenaRef := ⟨e.b⟩
def refC (e : PackedExpr) : ArenaRef := ⟨e.c⟩
def hasLooseBVar (e : PackedExpr) : Bool := (e.flags &&& flagLooseBVar) != 0
def hasFVar (e : PackedExpr) : Bool := (e.flags &&& flagHasFVar) != 0
end PackedExpr

structure PersistentEnv where
  exprs : Array PackedExpr := #[]
  extraWords : Array UInt32 := #[]
  deriving Repr, DecidableEq, Inhabited, BEq

structure MetaArena where
  exprLo : Array UInt64 := #[]
  exprHi : Array UInt64 := #[]
  exprTop : Nat := 0
  extra : Array UInt32 := #[]
  extraTop : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq

namespace MetaArena
def init (exprCap extraCap : Nat) : MetaArena :=
  { exprLo := Array.replicate exprCap 0, exprHi := Array.replicate exprCap 0, extra := Array.replicate extraCap 0 }
def readExpr? (penv : PersistentEnv) (a : MetaArena) (r : ArenaRef) : Option PackedExpr :=
  if r.isNone then Option.none
  else if r.isPersistent then penv.exprs[r.index]?
  else if r.index < a.exprTop then match a.exprLo[r.index]?, a.exprHi[r.index]? with | some lo, some hi => some { lo, hi } | _, _ => Option.none
  else Option.none
def readExtraWord? (penv : PersistentEnv) (a : MetaArena) (taggedOff : UInt32) (elemIdx : Nat := 0) : Option UInt32 :=
  let base := (taggedOff &&& 0x7FFFFFFF).toNat + elemIdx
  if (taggedOff &&& 0x80000000) == 0 then penv.extraWords[base]? else if base < a.extraTop then a.extra[base]? else Option.none
end MetaArena

@[inline] private def mkPackedExpr (tag : ExprTag) (subKind flags : UInt8) (a b c : UInt32) : PackedExpr :=
  let h0 := mixHash64 tag.toUInt64 subKind.toUInt64
  let h2 := mixHash64 (mixHash64 h0 a.toUInt64) ((b.toUInt64 <<< 32) ||| c.toUInt64)
  PackedExpr.pack tag subKind flags ((h2 ^^^ (h2 >>> 32) ^^^ (h2 >>> 16)) &&& 0xFFFF).toUInt16 a b c

@[inline] def nonLooseFlags (f : UInt8) : UInt8 := f &&& (PackedExpr.flagHasMVar ||| PackedExpr.flagHasFVar)
@[inline] def combineRange : Option Nat → Option Nat → Option Nat | some r1, some r2 => some (Nat.max r1 r2) | _, _ => Option.none
@[inline] def binderRange : Option Nat → Option Nat | some k => some (k - 1) | Option.none => Option.none
@[inline] def flagsFrom (baseFlags : UInt8) (range : Option Nat) : UInt8 :=
  let noLoose := nonLooseFlags baseFlags
  match range with | some 0 => noLoose | _ => noLoose ||| PackedExpr.flagLooseBVar
@[inline] private def fastRange (pe : PackedExpr) : Option Nat := if pe.hasLooseBVar then Option.none else some 0

private def findExprAux (exprLo exprHi : Array UInt64) (e : PackedExpr) : Nat → Option ArenaRef
  | 0 => Option.none
  | i + 1 => match exprLo[i]?, exprHi[i]? with
    | some lo, some hi => if lo == e.lo && hi == e.hi then some (ArenaRef.mkLocal i) else findExprAux exprLo exprHi e i
    | _, _ => findExprAux exprLo exprHi e i

def allocExpr (a : MetaArena) (e : PackedExpr) : Except String (MetaArena × ArenaRef) :=
  let { exprLo, exprHi, exprTop, extra, extraTop } := a
  match findExprAux exprLo exprHi e exprTop with
  | some existing => .ok ({ exprLo, exprHi, exprTop, extra, extraTop }, existing)
  | Option.none =>
    if hLo : exprTop < exprLo.size then
      if hHi : exprTop < exprHi.size then
        if exprTop >= 0x7FFFFFFF then .error "arena_oom"
        else .ok ({ exprLo := exprLo.set exprTop e.lo hLo, exprHi := exprHi.set exprTop e.hi hHi, exprTop := exprTop + 1, extra, extraTop }, ArenaRef.mkLocal exprTop)
      else .error "arena_oom"
    else .error "arena_oom"

def allocExtra (a : MetaArena) (words : Array UInt32) : Except String (MetaArena × UInt32) :=
  let { exprLo, exprHi, exprTop, extra, extraTop } := a
  let n := words.size
  if extraTop >= 0x80000000 || extraTop + n > extra.size || extraTop + n > 0x80000000 then .error "arena_oom"
  else
    let rec copy (ex : Array UInt32) (i : Nat) : Nat → Array UInt32
      | 0 => ex
      | f + 1 => if hW : i < words.size then if hE : extraTop + i < ex.size then copy (ex.set (extraTop + i) words[i] hE) (i + 1) f else ex else ex
    .ok ({ exprLo, exprHi, exprTop, extra := copy extra 0 n, extraTop := extraTop + n }, extraTop.toUInt32 ||| 0x80000000)

@[inline] private def allocBVar (a : MetaArena) (idx : Nat) : Except String (MetaArena × ArenaRef × UInt8 × Option Nat) :=
  if idx > 0xFFFFFFFF then .error "bvar_overflow"
  else match allocExpr a (mkPackedExpr .bvar 0 PackedExpr.flagLooseBVar idx.toUInt32 0 0) with
    | .error e => .error e | .ok (a', ref) => .ok (a', ref, PackedExpr.flagLooseBVar, some (idx + 1))

private def findFVarRev (fvars : Array UInt32) (target : UInt32) : Nat → Option Nat
  | 0 => Option.none
  | i + 1 => if h : i < fvars.size then if fvars[i] == target then some (fvars.size - 1 - i) else findFVarRev fvars target i else findFVarRev fvars target i

inductive RewriteMode where | lift (cutoff shift : Nat) | inst (substs : Array ArenaRef) | abs (fvars : Array UInt32)

private def rewriteExprGo (penv : PersistentEnv) (a : MetaArena) (mode : RewriteMode)
    (fuel : Nat) (ref : ArenaRef) (depth : Nat) : Except String (MetaArena × ArenaRef × UInt8 × Option Nat) :=
  match fuel with
  | 0 => .error "fuel_exhausted"
  | fuel' + 1 =>
    match MetaArena.readExpr? penv a ref with
    | Option.none => .error "invalid_expr_ref"
    | some pe =>
      let skip := match mode with
        | .lift _ shift => shift == 0 || !pe.hasLooseBVar
        | .inst substs => !pe.hasLooseBVar || substs.isEmpty
        | .abs fvars => !pe.hasFVar || fvars.isEmpty
      if skip then .ok (a, ref, pe.flags, fastRange pe)
      else
        let finishAlloc (a1 : MetaArena) (tag : ExprTag) (flags : UInt8) (x y z : UInt32) (range : Option Nat) :=
          match allocExpr a1 (mkPackedExpr tag pe.subKind flags x y z) with
          | .error e => .error e | .ok (a2, outRef) => .ok (a2, outRef, flags, range)
        let rwBinder (tag : ExprTag) :=
          let bodyMode := match mode with | .lift c s => .lift (c + 1) s | m => m
          match rewriteExprGo penv a mode fuel' pe.refB depth with
          | .error e => .error e
          | .ok (a1, dom', domF, domR) =>
            match rewriteExprGo penv a1 bodyMode fuel' pe.refC (depth + 1) with
            | .error e => .error e
            | .ok (a2, body', bodyF, bodyR) =>
              let range := combineRange domR (binderRange bodyR)
              if dom' == pe.refB && body' == pe.refC then .ok (a2, ref, pe.flags, range)
              else finishAlloc a2 tag (flagsFrom (domF ||| bodyF) range) pe.a dom'.raw body'.raw range
        match pe.tag? with
        | Option.none => .error "invalid_expr_tag"
        | some .bvar =>
          let idx := pe.a.toNat
          match mode with
          | .lift cutoff shift => if idx < cutoff then .ok (a, ref, pe.flags, some (idx + 1)) else allocBVar a (idx + shift)
          | .inst substs =>
            if idx < depth then .ok (a, ref, pe.flags, some (idx + 1))
            else
              let rel := idx - depth; let n := substs.size
              if rel < n then
                let sIdx := n - 1 - rel
                if h : sIdx < substs.size then
                  let sRef := substs[sIdx]
                  match MetaArena.readExpr? penv a sRef with
                  | Option.none => .error "invalid_expr_ref"
                  | some peS => if depth == 0 || !peS.hasLooseBVar then .ok (a, sRef, peS.flags, fastRange peS) else rewriteExprGo penv a (.lift 0 depth) fuel' sRef 0
                else .error "invalid_subst_index"
              else allocBVar a (idx - n)
          | .abs _ => .ok (a, ref, pe.flags, some (idx + 1))
        | some .fvar => match mode with
          | .abs fvars => match findFVarRev fvars pe.a fvars.size with | Option.none => .ok (a, ref, pe.flags, some 0) | some rel => allocBVar a (depth + rel)
          | .lift _ _ | .inst _ => .ok (a, ref, pe.flags, some 0)
        | some .mvar | some .sort | some .const | some .lit => .ok (a, ref, pe.flags, some 0)
        | some .app =>
          match rewriteExprGo penv a mode fuel' pe.refA depth with
          | .error e => .error e
          | .ok (a1, fn', fnF, fnR) =>
            match rewriteExprGo penv a1 mode fuel' pe.refB depth with
            | .error e => .error e
            | .ok (a2, arg', argF, argR) =>
              let range := combineRange fnR argR
              if fn' == pe.refA && arg' == pe.refB then .ok (a2, ref, pe.flags, range)
              else finishAlloc a2 .app (flagsFrom (fnF ||| argF) range) fn'.raw arg'.raw 0 range
        | some .lam => rwBinder .lam
        | some .forallE => rwBinder .forallE
        | some .letE =>
          let bodyMode := match mode with | .lift c s => .lift (c + 1) s | m => m
          match MetaArena.readExtraWord? penv a pe.c 0, MetaArena.readExtraWord? penv a pe.c 1 with
          | some vRaw, some bRaw =>
            match rewriteExprGo penv a mode fuel' pe.refB depth with
            | .error e => .error e
            | .ok (a1, ty', tyF, tyR) =>
              match rewriteExprGo penv a1 mode fuel' ⟨vRaw⟩ depth with
              | .error e => .error e
              | .ok (a2, val', valF, valR) =>
                match rewriteExprGo penv a2 bodyMode fuel' ⟨bRaw⟩ (depth + 1) with
                | .error e => .error e
                | .ok (a3, body', bodyF, bodyR) =>
                  let range := combineRange (combineRange tyR valR) (binderRange bodyR)
                  if ty' == pe.refB && val' == ⟨vRaw⟩ && body' == ⟨bRaw⟩ then .ok (a3, ref, pe.flags, range)
                  else match allocExtra a3 #[val'.raw, body'.raw] with
                    | .error e => .error e | .ok (a4, newOff) => finishAlloc a4 .letE (flagsFrom (tyF ||| valF ||| bodyF) range) pe.a ty'.raw newOff range
          | _, _ => .error "invalid_extra_ref"
        | some .mdata =>
          match rewriteExprGo penv a mode fuel' pe.refA depth with
          | .error e => .error e
          | .ok (a1, inner', innerF, innerR) =>
            if inner' == pe.refA then .ok (a1, ref, pe.flags, innerR) else finishAlloc a1 .mdata (flagsFrom innerF innerR) inner'.raw pe.b pe.c innerR
        | some .proj =>
          match rewriteExprGo penv a mode fuel' pe.refC depth with
          | .error e => .error e
          | .ok (a1, st', stF, stR) =>
            if st' == pe.refC then .ok (a1, ref, pe.flags, stR) else finishAlloc a1 .proj (flagsFrom stF stR) pe.a pe.b st'.raw stR

def liftLooseBVars (penv : PersistentEnv) (a : MetaArena) (fuel : Nat) (ref : ArenaRef) (cutoff shift : Nat) : Except String (MetaArena × ArenaRef) :=
  match rewriteExprGo penv a (.lift cutoff shift) fuel ref 0 with | .error e => .error e | .ok (a', outRef, _, _) => .ok (a', outRef)

def instantiateRev (penv : PersistentEnv) (a : MetaArena) (fuel : Nat) (ref : ArenaRef) (substs : Array ArenaRef) : Except String (MetaArena × ArenaRef) :=
  match rewriteExprGo penv a (.inst substs) fuel ref 0 with | .error e => .error e | .ok (a', outRef, _, _) => .ok (a', outRef)

def abstractFVars (penv : PersistentEnv) (a : MetaArena) (fuel : Nat) (ref : ArenaRef) (fvars : Array UInt32) : Except String (MetaArena × ArenaRef) :=
  match rewriteExprGo penv a (.abs fvars) fuel ref 0 with | .error e => .error e | .ok (a', outRef, _, _) => .ok (a', outRef)

def substBVar0 (penv : PersistentEnv) (a : MetaArena) (fuel : Nat) (body val : ArenaRef) : Except String (MetaArena × ArenaRef) :=
  instantiateRev penv a fuel body #[val]

theorem flagsFrom_closed_range_and_algebra (baseFlags : UInt8) (k1 k2 : Nat) (r : Option Nat) :
    (flagsFrom baseFlags (some 0) &&& PackedExpr.flagLooseBVar) = 0 ∧
    (flagsFrom baseFlags Option.none &&& PackedExpr.flagLooseBVar) = PackedExpr.flagLooseBVar ∧
    binderRange (some 0) = some 0 ∧ binderRange (some 1) = some 0 ∧
    combineRange (some k1) (some k2) = some (Nat.max k1 k2) ∧
    combineRange r Option.none = Option.none ∧ combineRange Option.none r = Option.none := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, rfl⟩
  · apply UInt8.toBitVec_inj.mp; ext i hi
    simp only [flagsFrom, nonLooseFlags, PackedExpr.flagLooseBVar, PackedExpr.flagHasMVar,
      PackedExpr.flagHasFVar, UInt8.toBitVec_and, UInt8.toBitVec_ofNat]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | omega | decide | simp
  · apply UInt8.toBitVec_inj.mp; ext i hi
    simp only [flagsFrom, nonLooseFlags, PackedExpr.flagLooseBVar, PackedExpr.flagHasMVar,
      PackedExpr.flagHasFVar, UInt8.toBitVec_and, UInt8.toBitVec_or, UInt8.toBitVec_ofNat]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | omega | decide | simp
  · cases r <;> rfl

theorem lift_and_inst_preserve_closed_expr (penv : PersistentEnv) (arena : MetaArena) (fuel : Nat)
    (ref : ArenaRef) (pe : PackedExpr) (cutoff shift : Nat) (substs : Array ArenaRef)
    (hRead : MetaArena.readExpr? penv arena ref = some pe) (hClosed : pe.hasLooseBVar = false) :
    liftLooseBVars penv arena (fuel + 1) ref cutoff shift = .ok (arena, ref) ∧
    instantiateRev penv arena (fuel + 1) ref substs = .ok (arena, ref) := by
  simp [liftLooseBVars, instantiateRev, rewriteExprGo, hRead, hClosed]

theorem abstractFVars_preserves_no_fvar_expr (penv : PersistentEnv) (arena : MetaArena) (fuel : Nat)
    (ref : ArenaRef) (pe : PackedExpr) (fvars : Array UInt32)
    (hRead : MetaArena.readExpr? penv arena ref = some pe) (hNoFVar : pe.hasFVar = false) :
    abstractFVars penv arena (fuel + 1) ref fvars = .ok (arena, ref) := by
  simp [abstractFVars, rewriteExprGo, hRead, hNoFVar]

theorem subst_lift_abstract_roundtrip_witness :
    (let a0 := MetaArena.init 16 4
     match allocExpr a0 (mkPackedExpr .sort 0 0 0 0 0) with
     | .ok (a1, tyRef) => match allocExpr a1 (mkPackedExpr .fvar 0 PackedExpr.flagHasFVar 10 0 0) with
       | .ok (a2, fvRef) => match allocExpr a2 (mkPackedExpr .bvar 0 PackedExpr.flagLooseBVar 0 0 0) with
         | .ok (a3, bv0) => match allocExpr a3 (mkPackedExpr .app 0 (PackedExpr.flagHasFVar ||| PackedExpr.flagLooseBVar) fvRef.raw bv0.raw 0) with
           | .ok (a4, bodyRef) => match allocExpr a4 (mkPackedExpr .lam 0 PackedExpr.flagHasFVar 1 tyRef.raw bodyRef.raw) with
             | .ok (a5, lamRef) => match abstractFVars {} a5 32 lamRef #[10] with
               | .ok (a6, absRef) => match allocExpr a6 (mkPackedExpr .const 0 0 77 0 0) with
                 | .ok (a7, c77) => match substBVar0 {} a7 32 absRef c77 with
                   | .ok (a8, closedRef) =>
                     match MetaArena.readExpr? {} a8 closedRef with
                     | some peClosed => !peClosed.hasLooseBVar && !peClosed.hasFVar
                     | none => false
                   | .error _ => false
                 | .error _ => false
               | .error _ => false
             | .error _ => false
           | .error _ => false
         | .error _ => false
       | .error _ => false
     | .error _ => false) = true := by
  decide

end LeanNative.GPU.Meta.ArenaSubst
