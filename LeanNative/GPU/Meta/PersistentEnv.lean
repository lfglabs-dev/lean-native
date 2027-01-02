import Lean
/-! # Persistent DAG Constant/Level/Expr Tables (`LeanNative.GPU.Meta.PersistentEnv`) -/
namespace LeanNative.GPU.Meta.PersistentEnv
inductive ArenaRef | none | mkPersistent (idx : Nat) deriving Repr, DecidableEq, Inhabited, BEq, Hashable
@[inline] def ArenaRef.idx : ArenaRef → Nat | .none => 0 | .mkPersistent i => i
@[inline] def ArenaRef.isSome : ArenaRef → Bool | .none => false | .mkPersistent _ => true
@[inline] def ArenaRef.isPersistent : ArenaRef → Bool | .none => false | .mkPersistent _ => true
abbrev LevelRef := ArenaRef
inductive LevelTag | zero | succ | max | imax | param | mvar deriving Repr, DecidableEq, Inhabited, BEq, Hashable
structure PackedLevel where
  tag : LevelTag
  a : UInt32 := 0
  b : UInt32 := 0
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable
inductive ExprTag | bvar | fvar | mvar | sort | const | app | lam | forallE | letE | lit | mdata | proj deriving Repr, DecidableEq, Inhabited, BEq, Hashable
def binderInfoToUInt8 : Lean.BinderInfo → UInt8 | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
structure PackedExpr where
  tag : ExprTag
  subKind : UInt8 := 0
  a : UInt32 := 0
  b : UInt32 := 0
  c : UInt32 := 0
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable
inductive ReducibilityHint | closedHint | abbrevHint | regular (height : UInt32) deriving Repr, DecidableEq, Inhabited, BEq
inductive ConstKind | postDecl | defnInfo | thmInfo | abstractDef | quotInfo | inductInfo | ctorInfo | recInfo deriving Repr, DecidableEq, Inhabited, BEq
structure PackedConstInfo where
  nameId : UInt32
  kind : ConstKind
  numLevelParams : UInt16 := 0
  levelParamNamesOff : UInt32 := 0
  typeRef : ArenaRef := .none
  valueRef : ArenaRef := .none
  reducibility : ReducibilityHint := .closedHint
  isSafe : Bool := true
  deriving Repr, DecidableEq, Inhabited, BEq
structure PersistentEnv where
  names : Array Lean.Name := #[]
  nameToId : Std.HashMap Lean.Name UInt32 := {}
  levels : Array PackedLevel := #[]
  exprs : Array PackedExpr := #[]
  extraWords : Array UInt32 := #[]
  consts : Array PackedConstInfo := #[]
  constByName : Std.HashMap UInt32 UInt32 := {}
  deriving Inhabited
@[inline] def PersistentEnv.findConstByNameId? (p : PersistentEnv) (nameId : UInt32) : Option PackedConstInfo :=
  match p.constByName[nameId]? with | some cid => p.consts[cid.toNat]? | Option.none => Option.none
def levelEntryOK (namesSize limit : Nat) (pl : PackedLevel) : Bool :=
  match pl.tag with
  | .zero => true | .succ => pl.a.toNat < limit | .max | .imax => pl.a.toNat < limit && pl.b.toNat < limit | .param | .mvar => pl.a.toNat < namesSize
def rangeAll (extra : Array UInt32) (off : Nat) : Nat → (UInt32 → Bool) → Bool
  | 0, _ => true | k + 1, p => match extra[off + k]? with | some w => p w && rangeAll extra off k p | Option.none => false
def exprEntryOK (namesSz levelsSz extraSz limit : Nat) (extra : Array UInt32) (pe : PackedExpr) : Bool :=
  match pe.tag with
  | .bvar => true | .fvar | .mvar => pe.a.toNat < namesSz | .sort => pe.a.toNat < levelsSz
  | .const => pe.a.toNat < namesSz && pe.b.toNat + pe.c.toNat ≤ extraSz && rangeAll extra pe.b.toNat pe.c.toNat (fun w => w.toNat < levelsSz)
  | .app => pe.a.toNat < limit && pe.b.toNat < limit | .lam | .forallE => pe.a.toNat < namesSz && pe.b.toNat < limit && pe.c.toNat < limit
  | .letE => pe.a.toNat < namesSz && pe.b.toNat < limit && pe.c.toNat + 2 ≤ extraSz && rangeAll extra pe.c.toNat 2 (fun w => w.toNat < limit)
  | .lit => pe.subKind == 0 || pe.a.toNat < namesSz | .mdata => pe.a.toNat < limit | .proj => pe.a.toNat < namesSz && pe.c.toNat < limit
def constEntryOK (p : PersistentEnv) (c : PackedConstInfo) : Bool :=
  c.nameId.toNat < p.names.size && c.levelParamNamesOff.toNat + c.numLevelParams.toNat ≤ p.extraWords.size &&
  (!c.typeRef.isSome || (c.typeRef.isPersistent && c.typeRef.idx < p.exprs.size)) && (!c.valueRef.isSome || (c.valueRef.isPersistent && c.valueRef.idx < p.exprs.size))
def LevelDagWF (p : PersistentEnv) : Prop := ∀ (i : Nat) (hi : i < p.levels.size), levelEntryOK p.names.size i p.levels[i] = true
def ExprDagWF (p : PersistentEnv) : Prop := ∀ (i : Nat) (hi : i < p.exprs.size), exprEntryOK p.names.size p.levels.size p.extraWords.size i p.extraWords p.exprs[i] = true
def ConstTableWF (p : PersistentEnv) : Prop :=
  (∀ (i : Nat) (hi : i < p.consts.size), constEntryOK p p.consts[i] = true) ∧
  (∀ (i j : Nat) (ci cj : PackedConstInfo), p.consts[i]? = some ci → p.consts[j]? = some cj → ci.nameId = cj.nameId → i = j) ∧
  (∀ (nid : UInt32), match p.constByName[nid]? with
    | some cid => ∃ ci, p.consts[cid.toNat]? = some ci ∧ ci.nameId = nid
    | Option.none => ∀ (i : Nat) (ci : PackedConstInfo), p.consts[i]? = some ci → ci.nameId ≠ nid)
def checkEnvDagWF (p : PersistentEnv) : Bool :=
  ((List.range p.levels.size).all fun i => match p.levels[i]? with | some pl => levelEntryOK p.names.size i pl | _ => false) &&
  ((List.range p.exprs.size).all fun i => match p.exprs[i]? with | some pe => exprEntryOK p.names.size p.levels.size p.extraWords.size i p.extraWords pe | _ => false) &&
  p.consts.all fun c => constEntryOK p c && match p.constByName[c.nameId]? with | some cid => p.consts[cid.toNat]? == some c | _ => false
private inductive ExprKey | simple (tag : ExprTag) (subKind : UInt8) (a b c : UInt32) | const (nameId : UInt32) (levels : Array UInt32) | letE (binderNameId typeRef valRef bodyRef : UInt32) (subKind : UInt8) deriving DecidableEq, BEq, Hashable
private structure ExportState where
  penv : PersistentEnv := {}
  levelMap : Std.HashMap PackedLevel LevelRef := {}
  exprMap : Std.HashMap ExprKey ArenaRef := {}
  pending : Array Lean.Name := #[]
  queued : Std.HashSet Lean.Name := {}
  trackDeps : Bool := false
private def internNameState (st : ExportState) (n : Lean.Name) : Except String (ExportState × UInt32) :=
  match st.penv.nameToId[n]? with
  | some id => if id.toNat < st.penv.names.size then .ok (st, id) else .error "bad cached name"
  | Option.none => let idNat := st.penv.names.size
    if idNat ≥ 0x3FFFFFFF then .error "name overflow" else .ok ({ st with penv := { st.penv with names := st.penv.names.push n, nameToId := st.penv.nameToId.insert n idNat.toUInt32 } }, idNat.toUInt32)
private def pushExtraWords (st : ExportState) (words : Array UInt32) : Except String (ExportState × UInt32) :=
  if words.isEmpty then .ok (st, 0)
  else let offNat := st.penv.extraWords.size
    if offNat + words.size ≥ 0x80000000 then .error "extraWords overflow" else .ok ({ st with penv := { st.penv with extraWords := st.penv.extraWords ++ words } }, offNat.toUInt32)
private def commitLevel (st : ExportState) (pl : PackedLevel) : Except String (ExportState × LevelRef) :=
  match st.levelMap[pl]? with
  | some ref => if ref.isPersistent && ref.idx < st.penv.levels.size then .ok (st, ref) else .error "bad cached level"
  | Option.none => let idxNat := st.penv.levels.size
    if idxNat ≥ 0x20000000 then .error "level overflow"
    else if levelEntryOK st.penv.names.size idxNat pl then let ref := ArenaRef.mkPersistent idxNat; .ok ({ st with penv := { st.penv with levels := st.penv.levels.push pl }, levelMap := st.levelMap.insert pl ref }, ref)
    else .error "bad level edge"
private def internLevelState (st : ExportState) : Lean.Level → Except String (ExportState × LevelRef)
  | .zero => commitLevel st { tag := .zero }
  | .succ u => do let (st1, ru) ← internLevelState st u; commitLevel st1 { tag := .succ, a := ru.idx.toUInt32 }
  | .max u v => do let (st1, ru) ← internLevelState st u; let (st2, rv) ← internLevelState st1 v; commitLevel st2 { tag := .max, a := ru.idx.toUInt32, b := rv.idx.toUInt32 }
  | .imax u v => do let (st1, ru) ← internLevelState st u; let (st2, rv) ← internLevelState st1 v; commitLevel st2 { tag := .imax, a := ru.idx.toUInt32, b := rv.idx.toUInt32 }
  | .param n => do let (st1, nid) ← internNameState st n; commitLevel st1 { tag := .param, a := nid }
  | .mvar m => do let (st1, nid) ← internNameState st m.name; commitLevel st1 { tag := .mvar, a := nid }
private def internLevelList (st : ExportState) : List Lean.Level → Array UInt32 → Except String (ExportState × Array UInt32)
  | [], acc => .ok (st, acc) | u :: us, acc => do let (st1, ru) ← internLevelState st u; internLevelList st1 us (acc.push ru.idx.toUInt32)
private def commitExpr (st : ExportState) (key : ExprKey) (build : UInt32 → PackedExpr) (extra : Array UInt32 := #[]) : Except String (ExportState × ArenaRef) :=
  match st.exprMap[key]? with
  | some ref => if ref.isPersistent && ref.idx < st.penv.exprs.size then .ok (st, ref) else .error "bad cached expr"
  | Option.none => match pushExtraWords st extra with
    | .error e => .error e
    | .ok (st1, off) => let idxNat := st1.penv.exprs.size; let pe := build off
      if idxNat ≥ 0x80000000 then .error "expr overflow"
      else if exprEntryOK st1.penv.names.size st1.penv.levels.size st1.penv.extraWords.size idxNat st1.penv.extraWords pe then let ref := ArenaRef.mkPersistent idxNat; .ok ({ st1 with penv := { st1.penv with exprs := st1.penv.exprs.push pe }, exprMap := st1.exprMap.insert key ref }, ref)
      else .error "bad expr edge"
private def enqueueConst (st : ExportState) (n : Lean.Name) : ExportState := if !st.trackDeps || st.queued.contains n then st else { st with pending := st.pending.push n, queued := st.queued.insert n }
private def internExprState (st : ExportState) (e : Lean.Expr) : Except String (ExportState × ArenaRef) :=
  match e with
  | .bvar idx => if idx ≥ 0x100000000 then .error "bvar overflow" else commitExpr st (.simple .bvar 0 idx.toUInt32 0 0) (fun _ => { tag := .bvar, a := idx.toUInt32 })
  | .fvar fid => do let (st1, id) ← internNameState st fid.name; commitExpr st1 (.simple .fvar 0 id 0 0) (fun _ => { tag := .fvar, a := id })
  | .mvar mid => do let (st1, id) ← internNameState st mid.name; commitExpr st1 (.simple .mvar 0 id 0 0) (fun _ => { tag := .mvar, a := id })
  | .sort u => do let (st1, lr) ← internLevelState st u; commitExpr st1 (.simple .sort 0 lr.idx.toUInt32 0 0) (fun _ => { tag := .sort, a := lr.idx.toUInt32 })
  | .const dn us => do
    let (st1, nid) ← internNameState (enqueueConst st dn) dn; let (st2, ls) ← internLevelList st1 us #[]
    if ls.size ≥ 0x100000000 then .error "level count" else let nL := ls.size.toUInt32; commitExpr st2 (.const nid ls) (fun o => { tag := .const, a := nid, b := o, c := nL }) ls
  | .app fn arg => do let (st1, fr) ← internExprState st fn; let (st2, ar) ← internExprState st1 arg; commitExpr st2 (.simple .app 0 fr.idx.toUInt32 ar.idx.toUInt32 0) (fun _ => { tag := .app, a := fr.idx.toUInt32, b := ar.idx.toUInt32 })
  | .lam bn ty body bi => do let (st1, b) ← internNameState st bn; let (st2, d) ← internExprState st1 ty; let (st3, r) ← internExprState st2 body; let sk := binderInfoToUInt8 bi; commitExpr st3 (.simple .lam sk b d.idx.toUInt32 r.idx.toUInt32) (fun _ => { tag := .lam, subKind := sk, a := b, b := d.idx.toUInt32, c := r.idx.toUInt32 })
  | .forallE bn ty body bi => do let (st1, b) ← internNameState st bn; let (st2, d) ← internExprState st1 ty; let (st3, r) ← internExprState st2 body; let sk := binderInfoToUInt8 bi; commitExpr st3 (.simple .forallE sk b d.idx.toUInt32 r.idx.toUInt32) (fun _ => { tag := .forallE, subKind := sk, a := b, b := d.idx.toUInt32, c := r.idx.toUInt32 })
  | .letE dn ty val body nd => do
    let (st1, b) ← internNameState st dn; let (st2, t) ← internExprState st1 ty; let (st3, v) ← internExprState st2 val; let (st4, r) ← internExprState st3 body
    let sk : UInt8 := if nd then 1 else 0; commitExpr st4 (.letE b t.idx.toUInt32 v.idx.toUInt32 r.idx.toUInt32 sk) (fun o => { tag := .letE, subKind := sk, a := b, b := t.idx.toUInt32, c := o }) #[v.idx.toUInt32, r.idx.toUInt32]
  | .lit (.natVal n) =>
    if n < 0x10000000000000000 then let lo32 := (n &&& 0xFFFFFFFF).toUInt32; let hi32 := ((n >>> 32) &&& 0xFFFFFFFF).toUInt32; commitExpr st (.simple .lit 0 lo32 hi32 0) (fun _ => { tag := .lit, subKind := 0, a := lo32, b := hi32 })
    else do let (st1, sid) ← internNameState st (Lean.Name.str .anonymous (Nat.repr n)); commitExpr st1 (.simple .lit 2 sid 0 0) (fun _ => { tag := .lit, subKind := 2, a := sid })
  | .lit (.strVal s) => do let (st1, sid) ← internNameState st (Lean.Name.str .anonymous s); commitExpr st1 (.simple .lit 1 sid 0 0) (fun _ => { tag := .lit, subKind := 1, a := sid })
  | .mdata _ inner => do let (st1, ir) ← internExprState st inner; commitExpr st1 (.simple .mdata 0 ir.idx.toUInt32 0 0) (fun _ => { tag := .mdata, a := ir.idx.toUInt32 })
  | .proj tn idx se => if idx ≥ 0x100000000 then .error "proj overflow" else do let (st1, tid) ← internNameState (enqueueConst st tn) tn; let (st2, sr) ← internExprState st1 se; commitExpr st2 (.simple .proj 0 tid idx.toUInt32 sr.idx.toUInt32) (fun _ => { tag := .proj, a := tid, b := idx.toUInt32, c := sr.idx.toUInt32 })
def pushConstInfo (p : PersistentEnv) (info : PackedConstInfo) : Except String PersistentEnv :=
  if p.constByName.contains info.nameId then .error "duplicate constant" else if !constEntryOK p info then .error "invalid constant" else if p.consts.size ≥ 0x100000000 then .error "const overflow"
  else .ok { p with consts := p.consts.push info, constByName := p.constByName.insert info.nameId p.consts.size.toUInt32 }
private def internNameList (st : ExportState) : List Lean.Name → Array UInt32 → Except String (ExportState × Array UInt32)
  | [], acc => .ok (st, acc) | n :: ns, acc => do let (st1, nid) ← internNameState st n; internNameList st1 ns (acc.push nid)
private def buildExportConst (st : ExportState) (nameId lpOff : UInt32) (nLP : UInt16) (typeRef : ArenaRef) : Lean.ConstantInfo → Except String (ExportState × PackedConstInfo)
  | .defnInfo v => do
    let (st1, vr) ← internExprState (v.all.foldl enqueueConst st) v.value
    let red := match v.hints with | .abbrev => .abbrevHint | .regular h => .regular h | _ => .closedHint; let safe := match v.safety with | .safe => true | _ => false
    pure (st1, { nameId, kind := .defnInfo, numLevelParams := nLP, levelParamNamesOff := lpOff, typeRef, valueRef := vr, reducibility := red, isSafe := safe })
  | .thmInfo v => do let (st1, vr) ← internExprState (v.all.foldl enqueueConst st) v.value; pure (st1, { nameId, kind := .thmInfo, numLevelParams := nLP, levelParamNamesOff := lpOff, typeRef, valueRef := vr })
  | .quotInfo _ => pure (st, { nameId, kind := .quotInfo, numLevelParams := nLP, levelParamNamesOff := lpOff, typeRef })
  | .inductInfo v => pure (v.ctors.foldl enqueueConst (v.all.foldl enqueueConst st), { nameId, kind := .inductInfo, numLevelParams := nLP, levelParamNamesOff := lpOff, typeRef })
  | .ctorInfo v => pure (enqueueConst st v.induct, { nameId, kind := .ctorInfo, numLevelParams := nLP, levelParamNamesOff := lpOff, typeRef })
  | .recInfo v => pure (v.all.foldl enqueueConst st, { nameId, kind := .recInfo, numLevelParams := nLP, levelParamNamesOff := lpOff, typeRef })
  | other => match other.value? true with | some val => do let (st1, vr) ← internExprState st val; pure (st1, { nameId, kind := .abstractDef, numLevelParams := nLP, levelParamNamesOff := lpOff, typeRef, valueRef := vr }) | Option.none => pure (st, { nameId, kind := .postDecl, numLevelParams := nLP, levelParamNamesOff := lpOff, typeRef })
private def exportOneConst (st : ExportState) (name : Lean.Name) (ci : Lean.ConstantInfo) : Except String ExportState := do
  let (st1, nameId) ← internNameState st name
  if st1.penv.constByName.contains nameId then return st1
  if ci.levelParams.length ≥ 0x10000 then throw "levelParams overflow"
  let (st2, lpIds) ← internNameList st1 ci.levelParams #[]; let (st3, lpOff) ← pushExtraWords st2 lpIds; let (st4, typeRef) ← internExprState st3 ci.type; let (st5, info) ← buildExportConst st4 nameId lpOff ci.levelParams.length.toUInt16 typeRef ci; let penv1 ← pushConstInfo st5.penv info; pure { st5 with penv := penv1 }
private def exportLoop (env : Lean.Environment) : Nat → ExportState → Except String ExportState
  | fuel, st => match st.pending.back? with | Option.none => .ok st | some name => match fuel with | 0 => .error "fuel exhausted" | fuel1 + 1 => match env.find? name with | Option.none => .error "missing constant" | some ci => do let st1 ← exportOneConst { st with pending := st.pending.pop } name ci; exportLoop env fuel1 st1
def exportEnvCone (env : Lean.Environment) (roots : List Lean.Name) (fuel : Nat := 100000) : Except String PersistentEnv := do let st ← exportLoop env fuel { pending := roots.reverse.toArray, queued := roots.foldl (·.insert ·) {}, trackDeps := true }; return st.penv
def internLevelToEnv (penv : PersistentEnv) (l : Lean.Level) : Except String (PersistentEnv × LevelRef) := do let (st, r) ← internLevelState { penv } l; return (st.penv, r)
def internExprToEnv (penv : PersistentEnv) (e : Lean.Expr) : Except String (PersistentEnv × ArenaRef) := do let (st, r) ← internExprState { penv } e; return (st.penv, r)

private theorem u32_toNat_lt {n : Nat} (h : n < 0x100000000) : n.toUInt32.toNat = n := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]
private theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {y : β} (h : (do let a ← x; f a) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by cases x with | error _ => simp_all [bind, Except.bind] | ok a => exact ⟨a, rfl, h⟩
private theorem levelEntryOK_mono {n1 n2 l1 l2 : Nat} {pl : PackedLevel} (hn : n1 ≤ n2) (hl : l1 ≤ l2) (h : levelEntryOK n1 l1 pl = true) : levelEntryOK n2 l2 pl = true := by
  unfold levelEntryOK at h ⊢; cases htag : pl.tag <;> simp only [htag, Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;> omega
private theorem rangeAll_mono {ex1 ex2 : Array UInt32} {p1 p2 : UInt32 → Bool} (off n : Nat) (hsz : off + n ≤ ex1.size) (hex : ∀ k, k < ex1.size → ex2[k]? = ex1[k]?) (hp : ∀ w, p1 w = true → p2 w = true) (hr : rangeAll ex1 off n p1 = true) : rangeAll ex2 off n p2 = true := by
  induction n with | zero => rfl | succ k ih => unfold rangeAll at hr ⊢; cases hget : ex1[off + k]? with | none => rw [hget] at hr; simp at hr | some w => rw [hget] at hr; simp only [Bool.and_eq_true] at hr; rw [hex (off + k) (by omega), hget]; exact (Bool.and_eq_true _ _).mpr ⟨hp w hr.1, ih (by omega) hr.2⟩
private theorem exprEntryOK_mono {n1 n2 l1 l2 e1 e2 m1 m2 : Nat} {ex1 ex2 : Array UInt32} {pe : PackedExpr} (hn : n1 ≤ n2) (hl : l1 ≤ l2) (he : e1 ≤ e2) (hm : m1 ≤ m2) (hsz : e1 ≤ ex1.size) (hex : ∀ k, k < ex1.size → ex2[k]? = ex1[k]?) (h : exprEntryOK n1 l1 e1 m1 ex1 pe = true) : exprEntryOK n2 l2 e2 m2 ex2 pe = true := by
  unfold exprEntryOK at h ⊢; cases htag : pe.tag <;> simp only [htag, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  case const => exact ⟨⟨by omega, by omega⟩, rangeAll_mono pe.b.toNat pe.c.toNat (by omega) hex (fun w hw => by simp only [decide_eq_true_eq] at hw ⊢; omega) h.2⟩
  case letE => exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, rangeAll_mono pe.c.toNat 2 (by omega) hex (fun w hw => by simp only [decide_eq_true_eq] at hw ⊢; omega) h.2⟩
  case lit => exact h.imp id (fun ha => Nat.lt_of_lt_of_le ha hn)
  all_goals omega
private theorem internNameState_ok {st st1 : ExportState} {n : Lean.Name} {id : UInt32} (hl : LevelDagWF st.penv) (he : ExprDagWF st.penv) (h : internNameState st n = .ok (st1, id)) : LevelDagWF st1.penv ∧ ExprDagWF st1.penv := by
  unfold internNameState at h; split at h
  · split at h <;> first | contradiction | (cases h; exact ⟨hl, he⟩)
  · dsimp only at h; split at h <;> first | contradiction | (cases h; exact ⟨fun i hi => levelEntryOK_mono (by simp) (Nat.le_refl _) (hl i hi), fun i hi => exprEntryOK_mono (by simp) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl) (he i hi)⟩)
private theorem pushExtraWords_ok {st st1 : ExportState} {words : Array UInt32} {off : UInt32} (hl : LevelDagWF st.penv) (he : ExprDagWF st.penv) (h : pushExtraWords st words = .ok (st1, off)) : LevelDagWF st1.penv ∧ ExprDagWF st1.penv := by
  unfold pushExtraWords at h; split at h
  · cases h; exact ⟨hl, he⟩
  · dsimp only at h; split at h <;> first | contradiction | (cases h; exact ⟨hl, fun i hi => exprEntryOK_mono (Nat.le_refl _) (Nat.le_refl _) (by simp) (Nat.le_refl _) (Nat.le_refl _) (fun _ hk => Array.getElem?_append_left hk) (he i hi)⟩)
private theorem commitLevel_ok {st st1 : ExportState} {pl : PackedLevel} {ref : LevelRef} (hl : LevelDagWF st.penv) (he : ExprDagWF st.penv) (h : commitLevel st pl = .ok (st1, ref)) : LevelDagWF st1.penv ∧ ExprDagWF st1.penv ∧ ref.isPersistent = true ∧ ref.idx < st1.penv.levels.size := by
  unfold commitLevel at h; split at h
  · split at h
    · cases h; rename_i hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact ⟨hl, he, hr.1, hr.2⟩
    · contradiction
  · dsimp only at h; split at h
    · contradiction
    · split at h
      · cases h; rename_i _ hok; refine ⟨fun i hi => ?_, fun i hi => exprEntryOK_mono (Nat.le_refl _) (by simp) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl) (he i hi), rfl, by simp [ArenaRef.idx]⟩
        simp only [Array.size_push] at hi; by_cases hlt : i < st.penv.levels.size
        · rw [Array.getElem_push_lt hlt]; exact hl i hlt
        · have heq : i = st.penv.levels.size := by omega
          subst heq; rw [Array.getElem_push_eq]; exact hok
      · contradiction
private theorem commitExpr_ok {st st1 : ExportState} {key : ExprKey} {build : UInt32 → PackedExpr} {extra : Array UInt32} {ref : ArenaRef} (hl : LevelDagWF st.penv) (he : ExprDagWF st.penv) (h : commitExpr st key build extra = .ok (st1, ref)) : LevelDagWF st1.penv ∧ ExprDagWF st1.penv ∧ ref.isPersistent = true ∧ ref.idx < st1.penv.exprs.size := by
  unfold commitExpr at h; split at h
  · split at h
    · cases h; rename_i hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact ⟨hl, he, hr.1, hr.2⟩
    · contradiction
  · cases hex : pushExtraWords st extra with
    | error _ => rw [hex] at h; contradiction
    | ok px =>
      rcases px with ⟨sx, off⟩; have rx := pushExtraWords_ok hl he hex; rw [hex] at h; dsimp only at h; split at h
      · contradiction
      · split at h
        · cases h; rename_i _ hok; refine ⟨rx.1, fun i hi => ?_, rfl, by simp [ArenaRef.idx]⟩
          simp only [Array.size_push] at hi; by_cases hlt : i < sx.penv.exprs.size
          · rw [Array.getElem_push_lt hlt]; exact rx.2 i hlt
          · have heq : i = sx.penv.exprs.size := by omega
            subst heq; rw [Array.getElem_push_eq]; exact hok
        · contradiction
/-- The empty `PersistentEnv` satisfies level DAG, expression DAG, and constant table invariants. -/
theorem empty_envDagWF : LevelDagWF ({} : PersistentEnv) ∧ ExprDagWF ({} : PersistentEnv) ∧ ConstTableWF ({} : PersistentEnv) :=
  ⟨fun _ hi => by simp at hi, fun _ hi => by simp at hi, ⟨fun _ hi => by simp at hi, fun _ _ _ _ h => by simp at h, fun _ => by simp⟩⟩
/-- Interning any `Lean.Level` preserves topological level/expr DAG invariants and produces a bounded persistent reference. -/
theorem internLevelState_preserves_topo (st : ExportState) (l : Lean.Level) (st1 : ExportState) (ref : LevelRef) (hl : LevelDagWF st.penv) (he : ExprDagWF st.penv) (h : internLevelState st l = .ok (st1, ref)) : LevelDagWF st1.penv ∧ ExprDagWF st1.penv ∧ ref.isPersistent = true ∧ ref.idx < st1.penv.levels.size := by
  induction l generalizing st st1 ref with
  | zero => exact commitLevel_ok hl he h
  | succ u ih => obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := ih st s1 _ hl he h1; exact commitLevel_ok r1.1 r1.2.1 h
  | max u v ihu ihv | imax u v ihu ihv => obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := ihu st s1 _ hl he h1; obtain ⟨⟨s2, _⟩, h2, h⟩ := bind_ok h; have r2 := ihv s1 s2 _ r1.1 r1.2.1 h2; exact commitLevel_ok r2.1 r2.2.1 h
  | param n | mvar n => obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := internNameState_ok hl he h1; exact commitLevel_ok r1.1 r1.2 h
private theorem internLevelList_ok (us : List Lean.Level) (acc : Array UInt32) (st st1 : ExportState) (out : Array UInt32) (hl : LevelDagWF st.penv) (he : ExprDagWF st.penv) (h : internLevelList st us acc = .ok (st1, out)) : LevelDagWF st1.penv ∧ ExprDagWF st1.penv := by
  induction us generalizing acc st st1 out with | nil => cases h; exact ⟨hl, he⟩ | cons u us ih => obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := internLevelState_preserves_topo st u s1 _ hl he h1; exact ih _ s1 st1 out r1.1 r1.2.1 h
/-- Interning any `Lean.Expr` preserves topological level/expr DAG invariants and produces a bounded persistent `ArenaRef`. -/
theorem internExprState_preserves_topo (st : ExportState) (e : Lean.Expr) (st1 : ExportState) (ref : ArenaRef) (hl : LevelDagWF st.penv) (he : ExprDagWF st.penv) (h : internExprState st e = .ok (st1, ref)) : LevelDagWF st1.penv ∧ ExprDagWF st1.penv ∧ ref.isPersistent = true ∧ ref.idx < st1.penv.exprs.size := by
  induction e generalizing st st1 ref with
  | bvar idx =>
    simp only [internExprState] at h; split at h
    · contradiction
    · exact commitExpr_ok hl he h
  | fvar _ | mvar _ => simp only [internExprState] at h; obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := internNameState_ok hl he h1; exact commitExpr_ok r1.1 r1.2 h
  | sort u => simp only [internExprState] at h; obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := internLevelState_preserves_topo st u s1 _ hl he h1; exact commitExpr_ok r1.1 r1.2.1 h
  | const dn us =>
    simp only [internExprState] at h; have hm0 : st.penv = (enqueueConst st dn).penv := by unfold enqueueConst; split <;> rfl
    obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := internNameState_ok (hm0 ▸ hl) (hm0 ▸ he) h1; obtain ⟨⟨s2, ls⟩, h2, h⟩ := bind_ok h; have r2 := internLevelList_ok us #[] s1 s2 ls r1.1 r1.2 h2; dsimp only at h; split at h
    · contradiction
    · exact commitExpr_ok r2.1 r2.2 h
  | app fn arg ihf iha => simp only [internExprState] at h; obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := ihf st s1 _ hl he h1; obtain ⟨⟨s2, _⟩, h2, h⟩ := bind_ok h; have r2 := iha s1 s2 _ r1.1 r1.2.1 h2; exact commitExpr_ok r2.1 r2.2.1 h
  | lam bn ty body _ iht ihb | forallE bn ty body _ iht ihb => simp only [internExprState] at h; obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := internNameState_ok hl he h1; obtain ⟨⟨s2, _⟩, h2, h⟩ := bind_ok h; have r2 := iht s1 s2 _ r1.1 r1.2 h2; obtain ⟨⟨s3, _⟩, h3, h⟩ := bind_ok h; have r3 := ihb s2 s3 _ r2.1 r2.2.1 h3; exact commitExpr_ok r3.1 r3.2.1 h
  | letE dn ty val body _ iht ihv ihb => simp only [internExprState] at h; obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := internNameState_ok hl he h1; obtain ⟨⟨s2, _⟩, h2, h⟩ := bind_ok h; have r2 := iht s1 s2 _ r1.1 r1.2 h2; obtain ⟨⟨s3, _⟩, h3, h⟩ := bind_ok h; have r3 := ihv s2 s3 _ r2.1 r2.2.1 h3; obtain ⟨⟨s4, _⟩, h4, h⟩ := bind_ok h; have r4 := ihb s3 s4 _ r3.1 r3.2.1 h4; exact commitExpr_ok r4.1 r4.2.1 h
  | lit l => cases l with
    | natVal n =>
      simp only [internExprState] at h; split at h
      · exact commitExpr_ok hl he h
      · obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := internNameState_ok hl he h1; exact commitExpr_ok r1.1 r1.2 h
    | strVal s => simp only [internExprState] at h; obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := internNameState_ok hl he h1; exact commitExpr_ok r1.1 r1.2 h
  | mdata _ inner ih => simp only [internExprState] at h; obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := ih st s1 _ hl he h1; exact commitExpr_ok r1.1 r1.2.1 h
  | proj tn idx se ih =>
    simp only [internExprState] at h; split at h
    · contradiction
    · have hm0 : st.penv = (enqueueConst st tn).penv := by unfold enqueueConst; split <;> rfl
      obtain ⟨⟨s1, _⟩, h1, h⟩ := bind_ok h; have r1 := internNameState_ok (hm0 ▸ hl) (hm0 ▸ he) h1; obtain ⟨⟨s2, _⟩, h2, h⟩ := bind_ok h; have r2 := ih s1 s2 _ r1.1 r1.2 h2; exact commitExpr_ok r2.1 r2.2.1 h
/-- Pushing a constant preserves `ConstTableWF`, ensures deterministic lookup, and leaves other constants untouched. -/
theorem pushConstInfo_lookup_deterministic (p : PersistentEnv) (c : PackedConstInfo) (p1 : PersistentEnv) (hwf : ConstTableWF p) (h : pushConstInfo p c = .ok p1) :
    ConstTableWF p1 ∧ p1.findConstByNameId? c.nameId = some c ∧ (∀ other, other ≠ c.nameId → p1.findConstByNameId? other = p.findConstByNameId? other) := by
  unfold pushConstInfo at h
  by_cases h1 : p.constByName.contains c.nameId
  · simp [h1] at h
  by_cases h2 : !constEntryOK p c
  · simp [h1, h2] at h
  by_cases h3 : p.consts.size ≥ 0x100000000
  · simp [h1, h2, h3] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, Except.ok.injEq] at h
  have hok : constEntryOK p c = true := by simpa using h2
  have hnone : p.constByName[c.nameId]? = Option.none := by cases hm : p.constByName[c.nameId]? with | none => rfl | some _ => exfalso; exact h1 (by rw [Std.HashMap.contains_eq_isSome_getElem?, hm]; rfl)
  have hfresh : ∀ (i : Nat) (ci : PackedConstInfo), p.consts[i]? = some ci → ci.nameId ≠ c.nameId := by have := hwf.2.2 c.nameId; rw [hnone] at this; exact this
  have hcid : p.consts.size.toUInt32.toNat = p.consts.size := u32_toNat_lt (by omega)
  have hpush : ∀ (k : Nat) (ci : PackedConstInfo), (p.consts.push c)[k]? = some ci → (k < p.consts.size ∧ p.consts[k]? = some ci) ∨ (k = p.consts.size ∧ ci = c) := fun k ci hk => by
    by_cases hlt : k < p.consts.size
    · rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt] at hk; exact Or.inl ⟨hlt, hk⟩
    · by_cases heq : k = p.consts.size
      · subst heq; rw [Array.getElem?_push_size] at hk; cases hk; exact Or.inr ⟨rfl, rfl⟩
      · rw [Array.getElem?_eq_none (by simp; omega)] at hk; cases hk
  subst h; refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi; simp only [Array.size_push] at hi; by_cases hlt : i < p.consts.size
    · rw [Array.getElem_push_lt hlt]; exact hwf.1 i hlt
    · have heq : i = p.consts.size := by omega
      subst heq; rw [Array.getElem_push_eq]; exact hok
  · intro i j ci cj hi hj heqn; rcases hpush i ci hi with ⟨_, hi0⟩ | ⟨rfl, rfl⟩ <;> rcases hpush j cj hj with ⟨_, hj0⟩ | ⟨hjE, rfl⟩
    · exact hwf.2.1 i j ci cj hi0 hj0 heqn
    · exact absurd heqn (hfresh i ci hi0)
    · exact absurd heqn.symm (hfresh j cj hj0)
    · exact hjE.symm
  · intro nid; rw [Std.HashMap.getElem?_insert]; by_cases heq : c.nameId == nid
    · simp only [heq, ↓reduceIte]; exact ⟨c, by rw [hcid, Array.getElem?_push_size], beq_iff_eq.mp heq⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]; have hsub := hwf.2.2 nid
      cases hm : p.constByName[nid]? with
      | some cid =>
        rw [hm] at hsub; rcases hsub with ⟨ci, hget, hn⟩; have hlt : cid.toNat < p.consts.size := Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hget; contradiction
        exact ⟨ci, by rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact hget, hn⟩
      | none =>
        rw [hm] at hsub; intro i ci hget; rcases hpush i ci hget with ⟨_, h0⟩ | ⟨_, rfl⟩
        · exact hsub i ci h0
        · exact fun h => heq (beq_iff_eq.mpr h)
  · simp only [PersistentEnv.findConstByNameId?, Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte, hcid, Array.getElem?_push_size]
  · intro other hne; have hbf : (c.nameId == other) = false := by cases hb : c.nameId == other with | false => rfl | true => exfalso; exact hne (beq_iff_eq.mp hb).symm
    simp only [PersistentEnv.findConstByNameId?, Std.HashMap.getElem?_insert, hbf, Bool.false_eq_true, ↓reduceIte]
    cases hm : p.constByName[other]? with
    | none => rfl
    | some cid => cases hget : p.consts[cid.toNat]? with
      | none => have hsub := hwf.2.2 other; rw [hm] at hsub; rcases hsub with ⟨ci, hci, _⟩; rw [hget] at hci; contradiction
      | some ci =>
        have hlt : cid.toNat < p.consts.size := Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hget; contradiction
        dsimp only; rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt, hget]
/-- Exporting a cone rooted at a missing constant always fails closed regardless of fuel. -/
theorem exportEnvCone_missing_fails_closed (env : Lean.Environment) (missing : Lean.Name) (fuel : Nat) (hmiss : env.find? missing = Option.none) : (exportEnvCone env [missing] fuel).isOk = false := by
  unfold exportEnvCone exportLoop; cases fuel <;> simp [hmiss, Array.back?, Except.isOk, Except.toBool, bind, Except.bind]
end LeanNative.GPU.Meta.PersistentEnv
