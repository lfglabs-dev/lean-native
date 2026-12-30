import LeanNative.Proofs.Passes.HeapRenameObs
import LeanNative.Proofs.Passes.PerceusCancel
import LeanNative.Transform.UnboxScalarTuple

/-!
# UnboxScalarTuple: dead-tuple elimination (`LeanNative.Proofs.Passes.UnboxElim`)

`elim_sound` (Lemma E): if `k'` runs from a heap `h1` that is `h` plus a *ghost* cell `g`
(the dead tuple, `rc = 1`, bound only to `t`), and `eliminateDeadTupleDrop? t objs k' = some kE`,
then `kE` runs from `h` itself, with the postcondition lifted along the identity below `g`.
The prefix of `k'` (pure operations, RC adjustments, and independent `.alloc`s) relates `h1.eraseCell g`
to `h` through a renaming-aware hole invariant (`GhostHoleRel`, `ghostHole_rcStable`, `ghostHole_alloc`);
at `rcDec t 1` the reference frees `g` and drops its fields in one `heapRcDecList`, which the explicit
`rcDec oᵢ 1` chain of `kE` reproduces (`foldr_rcDec_eval`); the rest runs under the
accumulated address renaming (`omniEval_rename`), so the oracle must satisfy `ExtRename`.
-/

namespace LeanNative.Proofs.Passes.UnboxElim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim (heapRel_congr_left)

/-! ## The search without a limit
The proofs below are about this function. `dropTuple_elim`: what the search of the pass
finds in a limited number of steps, this one finds too. -/

/-- Check if `k` consumes `t` solely via a single `.rcDec t 1 kRest` after pure `letLit`/`letOp`,
    non-aliasing `rcInc`/`rcDec`, and independent `.alloc` steps that do not reference `t`,
    replacing `.rcDec t 1 kRest` with `objs` drops + `kRest`. -/
def eliminateDeadTupleDrop? (t : VarId) (objs : List VarId) : Code → Option Code
  | .rcDec src n kRest =>
    if src == t && n == 1 && !kRest.usesVar t then
      some (objs.foldr (fun oi acc => .rcDec oi 1 acc) kRest)
    else if src != t && !objs.contains src then
      (eliminateDeadTupleDrop? t objs kRest).map (.rcDec src n)
    else
      none
  | .letLit dst ty lit k =>
    if dst == t || objs.contains dst then none
    else (eliminateDeadTupleDrop? t objs k).map (.letLit dst ty lit)
  | .letOp dst ty op args k =>
    if dst == t || objs.contains dst || args.contains t || op == .isShared then none
    else (eliminateDeadTupleDrop? t objs k).map (.letOp dst ty op args)
  | .rcInc src n k =>
    if src == t then none else (eliminateDeadTupleDrop? t objs k).map (.rcInc src n)
  | .alloc dst tag objs2 scs2 k =>
    if dst == t || objs.contains dst || objs2.contains t || scs2.any (·.1 == t) then none
    else (eliminateDeadTupleDrop? t objs k).map (.alloc dst tag objs2 scs2)
  | _ => none

theorem contains_of_take {x : VarId} {w : Nat} {l : List VarId} (h : (l.take w).contains x = true) :
    l.contains x = true :=
  List.contains_iff_mem.mpr (List.mem_of_mem_take (List.contains_iff_mem.mp h))

theorem any_of_take {x : VarId} {w : Nat} {l : List (VarId × ScalarTy)}
    (h : (l.take w).any (·.1 == x) = true) : l.any (·.1 == x) = true := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨p, List.mem_of_mem_take hp, e⟩

theorem seekCond_uses {x : VarId} : ∀ (c : GuardCond) (w : Nat), (seekCond x w c).1 = true →
    c.readVars.contains x = true
  | .conj a b, w, h => by
    have := seekCond_uses (x := x) a (w - 1)
    have := seekCond_uses (x := x) b (seekCond x (w - 1) a).2
    simp only [seekCond] at h; simp only [GuardCond.readVars, List.contains_eq_mem, List.mem_append] at *; grind
  | .constBool _, _, h | .varTrue _, _, h | .nonZero .., _, h | .hasTag .., _, h | .isUniqueObj _, _, h
  | .wordEq .., _, h | .wordUlt .., _, h | .ptrDisjoint .., _, h => by
    simp only [seekCond] at h; simp only [GuardCond.readVars]; grind

theorem seekCond_unused {x : VarId} : ∀ (c : GuardCond) (w : Nat), (seekCond x w c).1 = false →
    (seekCond x w c).2 ≠ 0 → w ≠ 0 ∧ c.readVars.contains x = false
  | .conj a b, w, h, l => by
    have := seekCond_unused (x := x) a (w - 1)
    have := seekCond_unused (x := x) b (seekCond x (w - 1) a).2
    simp only [seekCond] at h l; simp only [GuardCond.readVars, List.contains_eq_mem, List.mem_append] at *; grind
  | .constBool _, _, h, l | .varTrue _, _, h, l | .nonZero .., _, h, l | .hasTag .., _, h, l
  | .isUniqueObj _, _, h, l | .wordEq .., _, h, l | .wordUlt .., _, h, l | .ptrDisjoint .., _, h, l => by
    simp only [seekCond] at h l; simp only [GuardCond.readVars]; grind

theorem take_all {α : Type} {w : Nat} {l : List α} (h : w - (l.take w).length ≠ 0) : l.take w = l :=
  List.take_of_length_le (by simp only [List.length_take] at h; omega)

mutual
/-- A search that ends with steps left has seen every use. -/
theorem seek_unused {x : VarId} : ∀ (c : Code) (w : Nat), (seek x w c).1 = false → (seek x w c).2 ≠ 0 →
    w ≠ 0 ∧ c.usesVar x = false
  | .letLit d _ _ k, w, h, l => by
    have := @seek_unused x k (w - 1)
    simp only [seek_eqs] at h l; simp only [Code.usesVar]; grind
  | .letOp d _ _ args k, w, h, l | .call d _ _ args k, w, h, l => by
    have := @seek_unused x k (w - 1 - (args.take w).length)
    have := @take_all _ w args
    simp only [seek_eqs] at h l; simp only [Code.usesVar]; grind
  | .alloc d _ os ss k, w, h, l | .reuse d _ _ os ss k, w, h, l => by
    have := @seek_unused x k (w - 1 - (os.take w).length - (ss.take w).length)
    have := @take_all _ w os
    have := @take_all _ w ss
    simp only [seek_eqs] at h l; simp only [Code.usesVar]; grind
  | .rcInc _ _ k, w, h, l | .rcDec _ _ k, w, h, l => by
    have := @seek_unused x k (w - 1)
    simp only [seek_eqs] at h l; simp only [Code.usesVar]; grind
  | .cases _ as df, w, h, l => by
    have h1 := @seekAlts_unused x as (w - 1)
    have h2 := @seekOpt_unused x df (seekAlts x (w - 1) as).2
    simp only [seek_eqs] at h l
    cases df <;> simp only [Code.usesVar] at h2 ⊢ <;> grind
  | .jp _ ps b k, w, h, l => by
    have := @seek_unused x b (w - 1 - ps.length)
    have := @seek_unused x k
    simp only [seek_eqs] at h l; simp only [Code.usesVar]; grind
  | .jmp _ args, w, h, l => by
    have := @take_all _ w args
    simp only [seek_eqs] at h l; simp only [Code.usesVar]; grind
  | .guard c f r, w, h, l => by
    have := @seekCond_unused x c (w - 1)
    have := @seek_unused x f
    have := @seek_unused x r
    simp only [seek_eqs] at h l; simp only [Code.usesVar]; grind
  | .ret _, w, h, l => by simp only [seek_eqs] at h l; simp only [Code.usesVar]; grind
  | .unreachable, w, h, l => by simp only [seek_eqs] at l; simp only [Code.usesVar]; grind
theorem seekAlts_unused {x : VarId} : ∀ (as : List (Alt Code)) (w : Nat), (seekAlts x w as).1 = false →
    (seekAlts x w as).2 ≠ 0 → w ≠ 0 ∧ Code.usesVarAltList x as = false
  | [], _, _, l => by simp only [seekAlts_eqs] at l; exact ⟨l, by simp only [Code.usesVarAltList]⟩
  | .litAlt _ b :: as, w, h, l => by
    have := @seek_unused x b (w - 1)
    have := @seekAlts_unused x as
    simp only [seekAlts_eqs] at h l; simp only [Code.usesVarAltList, Code.usesVarAlt]; grind
  | .ctorAlt _ os ss b :: as, w, h, l => by
    have := @seek_unused x b (w - 1 - os.length - ss.length)
    have := @seekAlts_unused x as
    simp only [seekAlts_eqs] at h l; simp only [Code.usesVarAltList, Code.usesVarAlt]; grind
theorem seekOpt_unused {x : VarId} : ∀ (df : Option Code) (w : Nat), (seekOpt x w df).1 = false →
    (seekOpt x w df).2 ≠ 0 → w ≠ 0 ∧ (match df with | some d => d.usesVar x | none => false) = false
  | none, _, _, l => ⟨by simpa only [seekAlts_eqs] using l, rfl⟩
  | some b, w, h, l => seek_unused b w h l
end

/-- What the search of the pass finds, the search without a limit finds too. -/
theorem dropTuple_elim {t : VarId} {objs : List VarId} : ∀ (k : Code) (w : Nat) {kE : Code},
    (dropTuple? t objs w k).1 = some kE → eliminateDeadTupleDrop? t objs k = some kE
  | .rcDec src n k, w, kE, h => by
    have ih := fun kE => @dropTuple_elim t objs k (w - 1 - objs.length) kE
    have := @seek_unused t k (w - 1 - objs.length)
    simp only [dropTuple_eqs] at h; simp only [eliminateDeadTupleDrop?]; grind [Option.map_eq_some_iff]
  | .letLit dst _ _ k, w, kE, h => by
    have ih := fun kE => @dropTuple_elim t objs k (w - 1 - objs.length) kE
    simp only [dropTuple_eqs] at h; simp only [eliminateDeadTupleDrop?]; grind [Option.map_eq_some_iff]
  | .letOp dst _ _ args k, w, kE, h => by
    have ih := fun kE => @dropTuple_elim t objs k (w - 1 - objs.length - (args.take w).length) kE
    simp only [dropTuple_eqs] at h; simp only [eliminateDeadTupleDrop?]; grind [Option.map_eq_some_iff]
  | .rcInc src _ k, w, kE, h => by
    have ih := fun kE => @dropTuple_elim t objs k (w - 1) kE
    simp only [dropTuple_eqs] at h; simp only [eliminateDeadTupleDrop?]; grind [Option.map_eq_some_iff]
  | .alloc dst _ objs2 scs2 k, w, kE, h => by
    have ih := fun kE => @dropTuple_elim t objs k
      (w - 1 - objs.length - (objs2.take w).length - (scs2.take w).length) kE
    simp only [dropTuple_eqs] at h; simp only [eliminateDeadTupleDrop?]; grind [Option.map_eq_some_iff]
  | .ret _, _, _, h | .unreachable, _, _, h | .jmp .., _, _, h | .reuse .., _, _, h
  | .call .., _, _, h | .cases .., _, _, h | .jp .., _, _, h | .guard .., _, _, h => by simp [dropTuple_eqs] at h

/-! ## Values related by the identity -/

theorem valRel_id_eq {N : Nat} {v w : Val} (h : ValRel (idBelow N) v w) : w = v := by
  cases v with
  | ptr a => obtain ⟨b, hb, rfl⟩ := h; rw [(idBelow_some hb).1]
  | word _ _ => exact h
  | imm _ => exact h
  | unit => exact h

theorem valsRel_id_eq {N : Nat} : ∀ {vs ws : List Val}, ValsRel (idBelow N) vs ws → ws = vs
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [valRel_id_eq h.1, valsRel_id_eq h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem evalPrimOp_ptr_lookup (op : PrimOp) {h1 h : Heap} {a : Addr}
    (hl : h1.lookup? a = h.lookup? a) : evalPrimOp op [.ptr a] h1 = evalPrimOp op [.ptr a] h := by
  cases op <;> simp only [evalPrimOp, valWellFormed, Heap.isLive, hl]
  all_goals rfl

/-! ## Ghost cells & renaming-aware ghost hole relation (across independent `.alloc`) -/

/-- `h1` is `h` plus the initial ghost cell `cell` at `g`. -/
def GhostRel (g : Addr) (cell : HeapObj) (h1 h : Heap) : Prop :=
  (∀ a, a ≠ g → h1.lookup? a = h.lookup? a) ∧ h1.lookup? g = some cell ∧
    h.nextAddr ≤ h1.nextAddr ∧ CellsPos h1 ∧ KeysNodup h1 ∧ g < h1.nextAddr

/-- Erasing the ghost leaves a heap related to `h` by the identity below `g`. -/
theorem ghost_erase_rel {n₀ : Nat} {g : Addr} {cell : HeapObj} {h1 h : Heap} (G : GhostRel g cell h1 h)
    (S : HeapRel n₀ (idBelow g) h h) : HeapRel n₀ (idBelow g) (h1.eraseCell g) h := by
  refine ⟨S.inj, S.fixes, Nat.le_trans S.n0R G.2.2.1, S.n0O, fun a b hab => ?_, fun a hl => ?_,
    S.liveO, fun a b hab => ?_, cellsPos_eraseCell G.2.2.2.1 g, S.posO,
    keysNodup_eraseCell G.2.2.2.2.1 g, S.nodupO⟩
  · have := S.bound a b hab
    exact ⟨Nat.lt_of_lt_of_le this.1 G.2.2.1, this.2⟩
  · have hag : a ≠ g := fun e => by
      subst e; unfold Heap.isLive at hl; rw [lookup_eraseCell_self] at hl; simp at hl
    apply S.liveR a
    unfold Heap.isLive at hl ⊢
    rwa [lookup_eraseCell_ne _ (Ne.symm hag), G.1 a hag] at hl
  · obtain ⟨rfl, hlt⟩ := idBelow_some hab
    have hag : b ≠ g := Nat.ne_of_lt hlt
    show OptObjRel _ ((h1.eraseCell g).lookup? b) _
    rw [lookup_eraseCell_ne _ (Ne.symm hag), G.1 b hag]
    exact S.corr b b hab

/-- `h1` is `h1.eraseCell g` plus a unique ghost cell `cell` at `g`, where `h1.eraseCell g` is
    related to `h` by an address renaming `σ` (`σ g = none`, `g < h1.nextAddr`). -/
def GhostHoleRel (n₀ : Nat) (σ : AMap) (g : Addr) (cell : HeapObj) (h1 h : Heap) : Prop :=
  HeapRel n₀ σ (h1.eraseCell g) h ∧
  σ g = none ∧
  h1.lookup? g = some cell ∧
  g < h1.nextAddr ∧
  CellsPos h1 ∧
  KeysNodup h1

theorem ghostHole_init {n₀ : Nat} {g : Addr} {cell : HeapObj} {h1 h : Heap}
    (G : GhostRel g cell h1 h) (S : HeapRel n₀ (idBelow g) h h) :
    GhostHoleRel n₀ (idBelow g) g cell h1 h :=
  ⟨ghost_erase_rel G S, by simp [idBelow], G.2.1, G.2.2.2.2.2, G.2.2.2.1, G.2.2.2.2.1⟩

theorem ghostHole_look {n₀ : Nat} {σ : AMap} {g : Addr} {cell : HeapObj} {h1 h : Heap}
    (G : GhostHoleRel n₀ σ g cell h1 h) : LookRel σ h1 h := by
  intro a b o hab hl
  have hag : a ≠ g := fun e => by rw [e, G.2.1] at hab; cases hab
  exact G.1.look a b o hab (by rwa [lookup_eraseCell_ne _ (Ne.symm hag)])

theorem ghostHole_rcStable {n₀ : Nat} {σ : AMap} {g : Addr} {cell : HeapObj} :
    RcStable σ (GhostHoleRel n₀ σ g cell) := by
  intro h1 h G
  refine ⟨ghostHole_look G, fun a b o hab _ => ?_⟩
  have hag : a ≠ g := fun e => by rw [e, G.2.1] at hab; cases hab
  refine ⟨fun c c' hc hrel => ?_, ?_⟩
  · refine ⟨heapRel_congr_left (heapRel_write G.1 hab hc hrel) (fun x => ?_) rfl
      (cellsPos_eraseCell (cellsPos_writeCell G.2.2.2.2.1 a hc) g)
      (keysNodup_eraseCell (keysNodup_writeCell G.2.2.2.2.2 a c) g),
      G.2.1, by rw [lookup_writeCell_ne _ _ hag]; exact G.2.2.1, G.2.2.2.1,
      cellsPos_writeCell G.2.2.2.2.1 a hc, keysNodup_writeCell G.2.2.2.2.2 a c⟩
    by_cases hx : x = g
    · subst hx; rw [lookup_eraseCell_self, lookup_writeCell_ne _ _ hag, lookup_eraseCell_self]
    · rw [lookup_eraseCell_ne _ (Ne.symm hx)]
      by_cases hxa : a = x
      · subst hxa; rw [lookup_writeCell_self _ _ _ hc, lookup_writeCell_self _ _ _ hc]
      · rw [lookup_writeCell_ne _ _ hxa, lookup_writeCell_ne _ _ hxa,
          lookup_eraseCell_ne _ (Ne.symm hx)]
  · refine ⟨heapRel_congr_left (heapRel_erase G.1 hab) (fun x => ?_) rfl
      (cellsPos_eraseCell (cellsPos_eraseCell G.2.2.2.2.1 a) g)
      (keysNodup_eraseCell (keysNodup_eraseCell G.2.2.2.2.2 a) g),
      G.2.1, by rw [lookup_eraseCell_ne _ hag]; exact G.2.2.1, G.2.2.2.1,
      cellsPos_eraseCell G.2.2.2.2.1 a, keysNodup_eraseCell G.2.2.2.2.2 a⟩
    by_cases hx : x = g
    · subst hx; rw [lookup_eraseCell_self, lookup_eraseCell_ne _ hag, lookup_eraseCell_self]
    · rw [lookup_eraseCell_ne _ (Ne.symm hx)]
      by_cases hxa : a = x
      · subst hxa; rw [lookup_eraseCell_self, lookup_eraseCell_self]
      · rw [lookup_eraseCell_ne _ hxa, lookup_eraseCell_ne _ hxa,
          lookup_eraseCell_ne _ (Ne.symm hx)]

theorem valsRel_ptr_dom {σ : AMap} {a : Addr} :
    ∀ {vs ws : List Val}, ValsRel σ vs ws → Val.ptr a ∈ vs → ∃ b, σ a = some b
  | _ :: vs, _ :: ws, h, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨b, hb, -⟩ := h.1; exact ⟨b, hb⟩
    · exact valsRel_ptr_dom h.2 hm
  | [], [], _, hm => by simp at hm
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem ghostHole_alloc {n₀ : Nat} {σ : AMap} {g : Addr} {cell : HeapObj} {h1 h h1' : Heap}
    (G : GhostHoleRel n₀ σ g cell h1 h) {tag : Nat} {objs objs' : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} (hobjs : ValsRel σ objs objs')
    (ha : heapAlloc h1 tag objs scs = some (v, h1')) :
    ∃ σ' w h', heapAlloc h tag objs' scs = some (w, h') ∧ AExt σ σ' ∧ ValRel σ' v w ∧
      GhostHoleRel n₀ σ' g cell h1' h' := by
  unfold heapAlloc at ha
  by_cases hw : objs.all (valWellFormed h1) = true
  · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    have hwE : objs.all (valWellFormed (h1.eraseCell g)) = true := by
      rw [List.all_eq_true] at hw ⊢
      intro u hu
      cases u with
      | ptr a =>
        obtain ⟨b, hab⟩ := valsRel_ptr_dom hobjs hu
        have hag : a ≠ g := fun e => by rw [e, G.2.1] at hab; cases hab
        simpa [valWellFormed, Heap.isLive, lookup_eraseCell_ne _ (Ne.symm hag)] using hw _ hu
      | _ => rfl
    have haE : heapAlloc (h1.eraseCell g) tag objs scs =
        some (.ptr h1.nextAddr,
          { (h1.eraseCell g).writeCell h1.nextAddr
              { rc := 1, tag := tag, objs := objs, scalars := scs } with
            nextAddr := h1.nextAddr + 1 }) := by
      simp only [heapAlloc, hwE, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    obtain ⟨w, h', ha', hext, hv, HE'⟩ := heapAlloc_rel G.1 hobjs haE
    have hNg : h1.nextAddr ≠ g := Nat.ne_of_gt G.2.2.2.1
    refine ⟨_, w, h', ha', hext, hv,
      heapRel_congr_left HE' (fun x => ?_) rfl
        (cellsPos_eraseCell (cellsPos_writeCell G.2.2.2.2.1 _ (HeapObj.minRc_new)) g)
        (keysNodup_eraseCell (keysNodup_writeCell G.2.2.2.2.2 _ _) g),
      by simp [allocMap, Heap.eraseCell, Ne.symm hNg, G.2.1],
      by show (h1.writeCell h1.nextAddr _).lookup? g = some cell
         rw [lookup_writeCell_ne _ _ hNg]; exact G.2.2.1,
      Nat.lt_succ_of_lt G.2.2.2.1,
      cellsPos_writeCell G.2.2.2.2.1 _ (HeapObj.minRc_new),
      keysNodup_writeCell G.2.2.2.2.2 _ _⟩
    show ((h1.writeCell h1.nextAddr _).eraseCell g).lookup? x =
      ((h1.eraseCell g).writeCell h1.nextAddr _).lookup? x
    by_cases hx : x = g
    · subst hx; rw [lookup_eraseCell_self, lookup_writeCell_ne _ _ hNg, lookup_eraseCell_self]
    · rw [lookup_eraseCell_ne _ (Ne.symm hx)]
      by_cases hNx : h1.nextAddr = x
      · subst hNx
        rw [lookup_writeCell_self _ _ _ (HeapObj.minRc_new), lookup_writeCell_self _ _ _ (HeapObj.minRc_new)]
      · rw [lookup_writeCell_ne _ _ hNx, lookup_writeCell_ne _ _ hNx,
          lookup_eraseCell_ne _ (Ne.symm hx)]
  · simp [hw] at ha

end LeanNative.Proofs.Passes.UnboxElim
