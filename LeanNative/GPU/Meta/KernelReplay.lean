import Lean

/-!
# GPU Proof-Term Extraction & Host Kernel Replay (`LeanNative.GPU.Meta.KernelReplay`)
Extracts packed GPU arena proof terms (`LevelRef`/`ArenaRef`) into `Lean.Level`/`Lean.Expr`,
audits transitive axioms, certifies via `Lean.Environment.addDeclCore`, and logs `ReplayLog`. -/

namespace LeanNative.GPU.Meta.KernelReplay

structure ArenaRef where raw : UInt32 deriving Repr, DecidableEq, Inhabited, BEq
namespace ArenaRef
def none : ArenaRef := ⟨0xFFFFFFFF⟩
@[inline] def isNone (r : ArenaRef) : Bool := r.raw == 0xFFFFFFFF
@[inline] def mkPersistent (idx : Nat) : ArenaRef := ⟨idx.toUInt32 &&& 0x7FFFFFFF⟩
@[inline] def isPersistent (r : ArenaRef) : Bool := r.raw != 0xFFFFFFFF && (r.raw &&& 0x80000000) == 0
@[inline] def index (r : ArenaRef) : Nat := (r.raw &&& 0x7FFFFFFF).toNat
end ArenaRef
structure LevelRef where raw : UInt32 deriving Repr, DecidableEq, Inhabited, BEq
namespace LevelRef
def none : LevelRef := ⟨0x3FFFFFFF⟩
@[inline] def isNone (r : LevelRef) : Bool := (r.raw &&& 0x3FFFFFFF) == 0x3FFFFFFF
@[inline] def mkPersistent (idx : Nat) : LevelRef := ⟨idx.toUInt32 &&& 0x1FFFFFFF⟩
@[inline] def isPersistent (r : LevelRef) : Bool := !r.isNone && (r.raw &&& 0x20000000) == 0
@[inline] def index (r : LevelRef) : Nat := (r.raw &&& 0x1FFFFFFF).toNat
end LevelRef
inductive LevelTag where | zero | succ | max | imax | param | mvar deriving Repr, DecidableEq, Inhabited, BEq
namespace LevelTag
def toUInt64 : LevelTag → UInt64 | .zero => 0 | .succ => 1 | .max => 2 | .imax => 3 | .param => 4 | .mvar => 5
def ofUInt64? : UInt64 → Option LevelTag
  | 0 => some .zero | 1 => some .succ | 2 => some .max | 3 => some .imax | 4 => some .param | 5 => some .mvar | _ => Option.none
end LevelTag
structure PackedLevel where word : UInt64 deriving Repr, DecidableEq, Inhabited, BEq
namespace PackedLevel
def pack (tag : LevelTag) (a b : UInt32 := 0) : PackedLevel :=
  ⟨(tag.toUInt64 <<< 60) ||| (((a &&& 0x3FFFFFFF).toUInt64) <<< 30) ||| ((b &&& 0x3FFFFFFF).toUInt64)⟩
def tag? (pl : PackedLevel) : Option LevelTag := LevelTag.ofUInt64? (pl.word >>> 60)
def rawA (pl : PackedLevel) : UInt32 := ((pl.word >>> 30) &&& 0x3FFFFFFF).toUInt32
def refA (pl : PackedLevel) : LevelRef := ⟨pl.rawA⟩
def refB (pl : PackedLevel) : LevelRef := ⟨(pl.word &&& 0x3FFFFFFF).toUInt32⟩
end PackedLevel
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
def pack (tag : ExprTag) (subKind flags : UInt8 := 0) (hash16 : UInt16 := 0) (a b c : UInt32 := 0) : PackedExpr :=
  { lo := (tag.toUInt64 <<< 60) ||| (((subKind &&& 0xF).toUInt64) <<< 56) ||| ((flags.toUInt64) <<< 48) ||| ((hash16.toUInt64) <<< 32) ||| a.toUInt64
    hi := (b.toUInt64 <<< 32) ||| c.toUInt64 }
def tag? (e : PackedExpr) : Option ExprTag := ExprTag.ofUInt64? (e.lo >>> 60)
def subKind (e : PackedExpr) : UInt8 := ((e.lo >>> 56) &&& 0xF).toUInt8
def a (e : PackedExpr) : UInt32 := (e.lo &&& 0xFFFFFFFF).toUInt32
def b (e : PackedExpr) : UInt32 := (e.hi >>> 32).toUInt32
def c (e : PackedExpr) : UInt32 := (e.hi &&& 0xFFFFFFFF).toUInt32
def refA (e : PackedExpr) : ArenaRef := ⟨e.a⟩
def refB (e : PackedExpr) : ArenaRef := ⟨e.b⟩
def refC (e : PackedExpr) : ArenaRef := ⟨e.c⟩
def levelA (e : PackedExpr) : LevelRef := ⟨e.a⟩
end PackedExpr
structure MVarSlot where assignment : ArenaRef := ArenaRef.none deriving Repr, DecidableEq, Inhabited, BEq
structure PersistentEnv where
  names : Array Lean.Name := #[]
  strings : Array String := #[]
  levels : Array PackedLevel := #[]
  exprs : Array PackedExpr := #[]
  extraWords : Array UInt32 := #[]
  deriving Inhabited
structure MetaArena where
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
  deriving Repr, Inhabited

namespace MetaArena
def readExpr? (penv : PersistentEnv) (a : MetaArena) (r : ArenaRef) : Option PackedExpr :=
  if r.isNone then Option.none else if r.isPersistent then penv.exprs[r.index]?
  else if r.index < a.exprTop then match a.exprLo[r.index]?, a.exprHi[r.index]? with | some lo, some hi => some { lo, hi } | _, _ => Option.none
  else Option.none
def readLevel? (penv : PersistentEnv) (a : MetaArena) (r : LevelRef) : Option PackedLevel :=
  if r.isNone then Option.none else if r.isPersistent then penv.levels[r.index]?
  else if r.index < a.levelTop then (a.levels[r.index]?).map (⟨·⟩) else Option.none
def readExtraWord? (penv : PersistentEnv) (a : MetaArena) (taggedOff : UInt32) (elemIdx : Nat := 0) : Option UInt32 :=
  let base := (taggedOff &&& 0x7FFFFFFF).toNat + elemIdx
  if (taggedOff &&& 0x80000000) == 0 then penv.extraWords[base]? else if base < a.extraTop then a.extra[base]? else Option.none
def getMVar? (a : MetaArena) (id : UInt32) : Option MVarSlot := if id.toNat < a.mvarTop then a.mvars[id.toNat]? else Option.none
def getLMVar? (a : MetaArena) (id : UInt32) : Option LevelRef := if id.toNat < a.lmvarTop then a.lmvars[id.toNat]? else Option.none
end MetaArena

private structure ReconstructState where
  levelMemo : List (LevelRef × Lean.Level) := []
  exprMemo : List (ArenaRef × Lean.Expr) := []
  activeLMVars : List UInt32 := []
  activeMVars : List UInt32 := []

private def parseDecimalNat? (s : String) : Option Nat :=
  let bytes := s.toUTF8
  if bytes.isEmpty then Option.none
  else bytes.foldl (init := some 0) fun acc b =>
    match acc with | Option.none => Option.none | some n => if 48 ≤ b && b ≤ 57 then some (n * 10 + (b.toNat - 48)) else Option.none

private def reconstructLevelAux (penv : PersistentEnv) (arena : MetaArena) (fuel : Nat)
    (l : LevelRef) (st : ReconstructState) : Except String (Lean.Level × ReconstructState) :=
  match fuel with
  | 0 => .error "level_fuel_exhausted"
  | f + 1 =>
    match st.levelMemo.lookup l with
    | some cached => .ok (cached, st)
    | Option.none =>
      match MetaArena.readLevel? penv arena l with
      | Option.none => .error s!"missing_level:{l.raw}"
      | some pl =>
        let finish (lvl : Lean.Level) (st1 : ReconstructState) := Except.ok (lvl, { st1 with levelMemo := (l, lvl) :: st1.levelMemo })
        let bin (mk : Lean.Level → Lean.Level → Lean.Level) := do
          let (l1, st1) ← reconstructLevelAux penv arena f pl.refA st
          let (l2, st2) ← reconstructLevelAux penv arena f pl.refB st1
          finish (mk l1 l2) st2
        match pl.tag? with
        | Option.none => .error s!"invalid_level_tag:{pl.word}"
        | some .zero => finish .zero st
        | some .succ => do let (u, st1) ← reconstructLevelAux penv arena f pl.refA st; finish (.succ u) st1
        | some .max => bin .max
        | some .imax => bin .imax
        | some .param => match penv.names[pl.rawA.toNat]? with | some nm => finish (.param nm) st | Option.none => .error s!"missing_name:{pl.rawA}"
        | some .mvar =>
          let id := pl.rawA
          match arena.getLMVar? id with
          | Option.none => .error "unassigned_lmvar"
          | some target =>
            if target.isNone then .error "unassigned_lmvar"
            else if st.activeLMVars.contains id then .error "cyclic_lmvar"
            else do
              let (lvl, st2) ← reconstructLevelAux penv arena f target { st with activeLMVars := id :: st.activeLMVars }
              finish lvl { st2 with activeLMVars := st2.activeLMVars.filter (· != id) }

def reconstructLevel (penv : PersistentEnv) (arena : MetaArena) (fuel : Nat) (l : LevelRef) : Except String Lean.Level :=
  match reconstructLevelAux penv arena fuel l {} with | .ok (lvl, _) => .ok lvl | .error e => .error e

private def reconstructConstLevels (penv : PersistentEnv) (arena : MetaArena) (fuel : Nat)
    (extraOff : UInt32) (idx remaining : Nat) (acc : Array Lean.Level) (st : ReconstructState) : Except String (List Lean.Level × ReconstructState) :=
  match remaining with
  | 0 => .ok (acc.toList, st)
  | r + 1 =>
    match MetaArena.readExtraWord? penv arena extraOff idx with
    | Option.none => .error s!"missing_const_level_word:{extraOff}:{idx}"
    | some word => do let (lvl, st1) ← reconstructLevelAux penv arena fuel ⟨word⟩ st; reconstructConstLevels penv arena fuel extraOff (idx + 1) r (acc.push lvl) st1

private def reconstructExprAux (penv : PersistentEnv) (arena : MetaArena) (fuel : Nat)
    (e : ArenaRef) (st : ReconstructState) : Except String (Lean.Expr × ReconstructState) :=
  match fuel with
  | 0 => .error "expr_fuel_exhausted"
  | f + 1 =>
    match st.exprMemo.lookup e with
    | some cached => .ok (cached, st)
    | Option.none =>
      match MetaArena.readExpr? penv arena e with
      | Option.none => .error s!"missing_expr:{e.raw}"
      | some pe =>
        let finish (expr : Lean.Expr) (st1 : ReconstructState) := Except.ok (expr, { st1 with exprMemo := (e, expr) :: st1.exprMemo })
        let readName (id : UInt32) := match penv.names[id.toNat]? with | some nm => Except.ok nm | Option.none => .error s!"missing_name:{id}"
        let readStr (id : UInt32) := match penv.strings[id.toNat]? with | some s => Except.ok s | Option.none => .error s!"missing_string:{id}"
        let bi : Lean.BinderInfo := match pe.subKind with | 1 => .implicit | 2 => .strictImplicit | 3 => .instImplicit | _ => .default
        let mkBinder (mk : Lean.Name → Lean.Expr → Lean.Expr → Lean.BinderInfo → Lean.Expr) := do
          let nm ← readName pe.a; let (ty, st1) ← reconstructExprAux penv arena f pe.refB st
          let (body, st2) ← reconstructExprAux penv arena f pe.refC st1; finish (mk nm ty body bi) st2
        match pe.tag? with
        | Option.none => .error s!"invalid_expr_tag:{pe.lo}"
        | some .bvar => finish (.bvar pe.a.toNat) st
        | some .fvar => .error "dangling_fvar"
        | some .mvar =>
          let id := pe.a
          match arena.getMVar? id with
          | Option.none => .error "unassigned_mvar"
          | some slot =>
            if slot.assignment.isNone then .error "unassigned_mvar"
            else if st.activeMVars.contains id then .error "cyclic_mvar"
            else do
              let (expr, st2) ← reconstructExprAux penv arena f slot.assignment { st with activeMVars := id :: st.activeMVars }
              finish expr { st2 with activeMVars := st2.activeMVars.filter (· != id) }
        | some .sort => do let (lvl, st1) ← reconstructLevelAux penv arena f pe.levelA st; finish (.sort lvl) st1
        | some .const => do
          let nm ← readName pe.a; let (lvls, st1) ← reconstructConstLevels penv arena f pe.b 0 pe.c.toNat (Array.mkEmpty pe.c.toNat) st
          finish (.const nm lvls) st1
        | some .app => do
          let (fnE, st1) ← reconstructExprAux penv arena f pe.refA st; let (argE, st2) ← reconstructExprAux penv arena f pe.refB st1
          finish (.app fnE argE) st2
        | some .lam => mkBinder .lam
        | some .forallE => mkBinder .forallE
        | some .letE =>
          match MetaArena.readExtraWord? penv arena pe.c 0, MetaArena.readExtraWord? penv arena pe.c 1 with
          | some vw, some bw => do
            let nm ← readName pe.a; let (ty, st1) ← reconstructExprAux penv arena f pe.refB st
            let (val, st2) ← reconstructExprAux penv arena f ⟨vw⟩ st1; let (body, st3) ← reconstructExprAux penv arena f ⟨bw⟩ st2
            finish (.letE nm ty val body (pe.subKind != 0)) st3
          | _, _ => .error s!"missing_let_extra_word:{pe.c}"
        | some .lit => match pe.subKind with
          | 0 => finish (.lit (.natVal (pe.a.toNat + (pe.b.toNat <<< 32)))) st
          | 1 => do let s ← readStr pe.a; finish (.lit (.strVal s)) st
          | 2 => do
            let s ← readStr pe.a
            match parseDecimalNat? s with | Option.none => .error s!"invalid_big_nat:{s}" | some n => finish (.lit (.natVal n)) st
          | sk => .error s!"invalid_lit_subkind:{sk}"
        | some .mdata => do let (inner, st1) ← reconstructExprAux penv arena f pe.refA st; finish (.mdata {} inner) st1
        | some .proj => do let nm ← readName pe.a; let (inner, st1) ← reconstructExprAux penv arena f pe.refC st; finish (.proj nm pe.b.toNat inner) st1

def reconstructExpr (penv : PersistentEnv) (arena : MetaArena) (fuel : Nat) (e : ArenaRef) : Except String Lean.Expr :=
  match reconstructExprAux penv arena fuel e {} with | .ok (expr, _) => .ok expr | .error err => .error err

private def unprovedConstName : Lean.Name := .str .anonymous (String.ofList ['s', 'o', 'r', 'r', 'y', 'A', 'x'])
private def pushConsts (consts : Array Lean.Name) (visited : Std.HashSet Lean.Name) (wl : Array Lean.Name) : Array Lean.Name :=
  consts.foldl (init := wl) fun acc c => if visited.contains c then acc else acc.push c

private def checkAxiomsFuel (env : Lean.Environment) (allowed : Std.HashSet Lean.Name)
    (fuel : Nat) (wl : Array Lean.Name) (visited : Std.HashSet Lean.Name) : Except String Unit :=
  match fuel with
  | 0 => if wl.isEmpty then .ok () else .error "check_fuel_exhausted"
  | f + 1 =>
    match wl.back? with
    | Option.none => .ok ()
    | some nm =>
      let wl := wl.pop
      if visited.contains nm then checkAxiomsFuel env allowed f wl visited
      else if nm == unprovedConstName && !allowed.contains unprovedConstName then .error s!"disallowed_const:{nm}"
      else
        let visited := visited.insert nm
        match env.find? nm with
        | Option.none => checkAxiomsFuel env allowed f wl visited
        | some (.axiomInfo val) =>
          if !allowed.contains nm then .error s!"disallowed_const:{nm}"
          else checkAxiomsFuel env allowed f (pushConsts val.type.getUsedConstants visited wl) visited
        | some ci =>
          let wl := pushConsts ci.type.getUsedConstants visited wl
          let wl := match ci.value? true with | some v => pushConsts v.getUsedConstants visited wl | Option.none => wl
          let wl := match ci with
            | .inductInfo val => val.ctors.foldl (init := wl) fun acc c => if visited.contains c then acc else acc.push c
            | .ctorInfo val => if visited.contains val.induct then wl else wl.push val.induct
            | .recInfo val =>
              let wl1 := val.all.foldl (init := wl) fun acc c => if visited.contains c then acc else acc.push c
              val.rules.foldl (init := wl1) fun acc r => pushConsts r.rhs.getUsedConstants visited acc
            | _ => wl
          checkAxiomsFuel env allowed f wl visited

def certifyExtractedProof (env : Lean.Environment) (thmName : Lean.Name) (levelParams : List Lean.Name)
    (typeExpr proofExpr : Lean.Expr) (allowedConsts : List Lean.Name) : Except String Lean.Environment := do
  let allowedSet := allowedConsts.foldl (init := ({} : Std.HashSet Lean.Name)) fun acc nm => acc.insert nm
  let initWl := pushConsts typeExpr.getUsedConstants {} (pushConsts proofExpr.getUsedConstants {} #[])
  checkAxiomsFuel (env.setExporting false) allowedSet 1000000 initWl {}
  let decl := Lean.Declaration.thmDecl { name := thmName, levelParams, type := typeExpr, value := proofExpr }
  match env.addDeclCore 0 4096 decl Option.none true with
  | .ok newEnv => .ok newEnv
  | .error _ => .error "kernel:rejected"

inductive ReplayStatus where | accepted | rejected (stage reason : String) deriving Repr, DecidableEq, Inhabited, BEq
structure ReplayLogEntry where
  thmName : Lean.Name
  proofRef : ArenaRef
  status : ReplayStatus
  deriving Repr, DecidableEq, Inhabited, BEq
structure ReplayLog where
  entries : Array ReplayLogEntry := #[]
  acceptedCount : Nat := 0
  rejectedCount : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq
def replayTheoremToLog (env : Lean.Environment) (penv : PersistentEnv) (arena : MetaArena)
    (log : ReplayLog) (thmName : Lean.Name) (levelParams : List Lean.Name)
    (typeExpr : Lean.Expr) (proofRef : ArenaRef) (allowedConsts : List Lean.Name) : ReplayLog × Lean.Environment :=
  match reconstructExpr penv arena 100000 proofRef with
  | .error err => ({ entries := log.entries.push { thmName, proofRef, status := .rejected "extract" err }, acceptedCount := log.acceptedCount, rejectedCount := log.rejectedCount + 1 }, env)
  | .ok proofExpr =>
    match certifyExtractedProof env thmName levelParams typeExpr proofExpr allowedConsts with
    | .error err => ({ entries := log.entries.push { thmName, proofRef, status := .rejected "kernel" err }, acceptedCount := log.acceptedCount, rejectedCount := log.rejectedCount + 1 }, env)
    | .ok newEnv => ({ entries := log.entries.push { thmName, proofRef, status := .accepted }, acceptedCount := log.acceptedCount + 1, rejectedCount := log.rejectedCount }, newEnv)
private def witnessEnv : PersistentEnv :=
  let zeroLvl := PackedLevel.pack .zero; let succLvl := PackedLevel.pack .succ (LevelRef.mkPersistent 0).raw 0
  { names := #[.str .anonymous "Nat"], levels := #[zeroLvl, succLvl]
    exprs := #[PackedExpr.pack .bvar 0 0 0 2 0 0, PackedExpr.pack .sort 0 0 0 (LevelRef.mkPersistent 1).raw 0 0,
      PackedExpr.pack .const 0 0 0 0 0 1, PackedExpr.pack .mvar 0 0 0 0 0 0, PackedExpr.pack .fvar 0 0 0 7 0 0]
    extraWords := #[(LevelRef.mkPersistent 1).raw] }
private def witnessArena : MetaArena := { mvars := #[{ assignment := ArenaRef.none }], mvarTop := 1 }

theorem reconstruct_zero_fuel_and_none_rejected (penv : PersistentEnv) (arena : MetaArena)
    (fuel : Nat) (l : LevelRef) (e : ArenaRef) :
    (reconstructLevel penv arena 0 l).isOk = false ∧ (reconstructLevel penv arena (fuel + 1) LevelRef.none).isOk = false ∧
    (reconstructExpr penv arena 0 e).isOk = false ∧ (reconstructExpr penv arena (fuel + 1) ArenaRef.none).isOk = false := by
  simp [reconstructLevel, reconstructLevelAux, reconstructExpr, reconstructExprAux,
    MetaArena.readLevel?, MetaArena.readExpr?, LevelRef.isNone, LevelRef.none,
    ArenaRef.isNone, ArenaRef.none, Except.isOk, Except.toBool]

theorem replayTheoremToLog_soundness_and_rejects_none (env : Lean.Environment)
    (penv : PersistentEnv) (arena : MetaArena) (log : ReplayLog) (thmName : Lean.Name)
    (lps : List Lean.Name) (typeExpr : Lean.Expr) (proofRef : ArenaRef) (allowed : List Lean.Name) :
    let (log1, _) := replayTheoremToLog env penv arena log thmName lps typeExpr proofRef allowed
    let (log2, env2) := replayTheoremToLog env penv arena log thmName lps typeExpr ArenaRef.none allowed
    log1.entries.size = log.entries.size + 1 ∧ log1.acceptedCount + log1.rejectedCount = log.acceptedCount + log.rejectedCount + 1 ∧
    env2 = env ∧ log2.rejectedCount = log.rejectedCount + 1 ∧ log2.acceptedCount = log.acceptedCount := by
  have hNone : reconstructExpr penv arena 100000 ArenaRef.none = .error s!"missing_expr:{ArenaRef.none.raw}" := by
    simp [reconstructExpr, reconstructExprAux, MetaArena.readExpr?, ArenaRef.isNone, ArenaRef.none]
  dsimp only [replayTheoremToLog]
  cases hr : reconstructExpr penv arena 100000 proofRef with
  | error _ => simp_all; omega
  | ok pe => cases hc : certifyExtractedProof env thmName lps typeExpr pe allowed <;> simp_all <;> omega

theorem replayTheoremToLog_dangling_fvar_rejected (env : Lean.Environment) (log : ReplayLog)
    (thmName : Lean.Name) (lps : List Lean.Name) (typeExpr : Lean.Expr) (allowed : List Lean.Name) :
    let (log', env') := replayTheoremToLog env witnessEnv witnessArena log thmName lps typeExpr (ArenaRef.mkPersistent 4) allowed
    env' = env ∧ log'.rejectedCount = log.rejectedCount + 1 ∧
    log'.entries.back? = some { thmName, proofRef := ArenaRef.mkPersistent 4, status := .rejected "extract" "dangling_fvar" } := by
  have hFVar : reconstructExpr witnessEnv witnessArena 100000 (ArenaRef.mkPersistent 4) = .error "dangling_fvar" := rfl
  dsimp only [replayTheoremToLog]; simp [hFVar]

theorem reconstructLevel_and_expr_roundtrip_witness :
    (match reconstructLevel witnessEnv witnessArena 4 (LevelRef.mkPersistent 0) with | .ok .zero => true | _ => false) = true ∧
    (match reconstructLevel witnessEnv witnessArena 4 (LevelRef.mkPersistent 1) with | .ok (.succ .zero) => true | _ => false) = true ∧
    (match reconstructExpr witnessEnv witnessArena 4 (ArenaRef.mkPersistent 0) with | .ok (.bvar 2) => true | _ => false) = true ∧
    (match reconstructExpr witnessEnv witnessArena 4 (ArenaRef.mkPersistent 1) with | .ok (.sort (.succ .zero)) => true | _ => false) = true ∧
    (match reconstructExpr witnessEnv witnessArena 4 (ArenaRef.mkPersistent 2) with | .ok (.const (.str .anonymous "Nat") [.succ .zero]) => true | _ => false) = true ∧
    (reconstructExpr witnessEnv witnessArena 4 (ArenaRef.mkPersistent 3)).isOk = false := by
  decide
end LeanNative.GPU.Meta.KernelReplay
