import LeanNative.Proofs.Passes.UnboxFacts
import LeanNative.Proofs.Passes.ValNorm

/-!
# UnboxScalarTuple: what `UnboxEnv` lookups guarantee (`LeanNative.Proofs.Passes.UnboxLookup`)

Under `UFacts`, a hit of `lookupBox?`, `lookupObjField?` or `lookupScalarField?` names a
variable holding exactly what the reference `unbox`/`projObj`/`projScalar` would read
(`lookupBox_fact`, `lookupObjField_fact`, `lookupScalarField_fact`). Also the heap-cell
lemmas for `reuse` (`heapReuse_cell`) and `rcInc` (`heapRcInc_keep`).
-/

namespace LeanNative.Proofs.Passes.UnboxSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

theorem lookupBox_fact {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h)
    {b raw : VarId} {s : ScalarTy} (hl : u.lookupBox? b s = some raw) :
    s.bits ≤ 32 ∧ ∃ a, env.lookup? raw = some (.word s a) ∧ env.lookup? b = some (.imm (s.clamp a).toNat) := by
  unfold UnboxEnv.lookupBox? at hl
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hmem := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  obtain ⟨b', s', src⟩ := f
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, hs⟩ := hp
  have hs := sty_eq_of_beq hs
  subst hs
  exact hF.1 _ hmem

theorem mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {x : α}, xs.mapM f = some ys → xs[i]? = some x →
      ∃ y, f x = some y ∧ ys[i]? = some y
  | [], _, _, _, _, hx => by simp at hx
  | x0 :: xs, ys, i, x, hm, hx => by
    simp only [List.mapM_cons] at hm
    cases h0 : f x0 with
    | none => simp [h0] at hm
    | some y0 =>
      cases hr : xs.mapM f with
      | none => simp [h0, hr] at hm
      | some ys' =>
        simp [h0, hr] at hm
        subst hm
        cases i with
        | zero => simp at hx; subst hx; exact ⟨y0, h0, rfl⟩
        | succ i => simpa using mapM_getElem? hr (by simpa using hx)

theorem find_tuple {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h) {t : VarId}
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)}
    (hf : u.localTuples.find? (fun (id, _, _, _) => id == t) = some f) :
    f.1 = t ∧ TupleFact env h f := by
  have hmem := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  obtain ⟨t', tag, objs, scs⟩ := f
  simp only [beq_iff_eq] at hp
  exact ⟨hp, hF.2.1 _ hmem⟩
theorem find_weakTuple {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h) {t : VarId}
    {f : VarId × Nat × List (VarId × ScalarTy)}
    (hf : u.weakTuples.find? (fun (id, _, _) => id == t) = some f) :
    f.1 = t ∧ WeakTupleFact env h f := by
  have hmem := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  obtain ⟨t', numObjs, scs⟩ := f
  simp only [beq_iff_eq] at hp
  exact ⟨hp, hF.2.2.2 _ hmem⟩

theorem lookupObjField_fact {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h)
    {t fv : VarId} {idx : Nat} (hl : u.lookupObjField? t idx = some fv) :
    ∃ a o v, env.lookup? t = some (.ptr a) ∧ h.lookup? a = some o ∧ o.objs[idx]? = some v ∧
      env.lookup? fv = some v ∧ valWellFormed h v = true := by
  unfold UnboxEnv.lookupObjField? at hl
  cases hf : u.localTuples.find? (fun (id, _, _, _) => id == t) with
  | none => simp [hf] at hl
  | some f =>
    obtain ⟨t', tag, objs, scs⟩ := f
    simp only [hf] at hl
    obtain ⟨rfl, a, o, ht, ho, -, hobjs, hwf, -⟩ := find_tuple hF hf
    obtain ⟨v, hv, hov⟩ := mapM_getElem? hobjs hl
    exact ⟨a, o, v, ht, ho, hov, hv, hwf v (List.mem_of_getElem? hov)⟩

/-- A hit on a held tuple: the projection of the live cell reads exactly that variable. -/
theorem heldObjField_fact {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h)
    {t fv : VarId} {idx : Nat} (hl : { u with localTuples := u.heldTuples }.lookupObjField? t idx = some fv)
    {vs : Val} (ht' : env.lookup? t = some vs) {v : Val} (he : evalPrimOp (.projObj idx) [vs] h = some v) :
    env.lookup? fv = some v := by
  unfold UnboxEnv.lookupObjField? at hl
  cases hf : u.heldTuples.find? (fun (id, _, _, _) => id == t) with
  | none => simp [hf] at hl
  | some f =>
    have hp := List.find?_some hf
    have hh := hF.2.2.1 _ (List.mem_of_find?_eq_some hf)
    obtain ⟨t', tag, objs, scs⟩ := f
    simp only [beq_iff_eq] at hp
    subst hp
    simp only [hf] at hl
    obtain ⟨a, ovs, svs, ht, -, hobjs, -, hc⟩ := hh
    rw [ht] at ht'; cases ht'
    obtain ⟨w, hw, hov⟩ := mapM_getElem? hobjs hl
    simp only [evalPrimOp] at he
    cases ho : h.lookup? a with
    | none => simp [ho] at he
    | some o =>
      rw [ho, Option.bind_some, (hc o ho).1, hov] at he
      cases he; exact hw

theorem scRead_some {env : VarEnv} {v : VarId} {sS : ScalarTy} {p : ScalarTy × BitVec 64}
    (h0 : scRead env (v, sS) = some p) : ∃ bv, env.lookup? v = some (.word sS bv) ∧ p = (sS, sS.clamp bv) := by
  simp only [scRead, Option.bind_eq_bind] at h0
  cases hv : env.lookup? v with
  | none => simp [hv] at h0
  | some w =>
    rw [hv, Option.bind_some] at h0
    cases w with
    | word s' bv =>
      dsimp only at h0
      by_cases e : (sS == s') = true
      · simp only [e, ↓reduceIte] at h0
        cases h0
        have e' := sty_eq_of_beq e
        subst e'
        exact ⟨bv, rfl, rfl⟩
      · simp [e] at h0
    | ptr _ => cases h0
    | imm _ => cases h0
    | unit => cases h0

theorem mapM_length' {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.length = ys.length
  | [], ys, hm => by simp at hm; subst hm; rfl
  | x :: xs, ys, hm => by
    simp only [List.mapM_cons] at hm
    cases h0 : f x with
    | none => simp [h0] at hm
    | some y =>
      cases hr : xs.mapM f with
      | none => simp [h0, hr] at hm
      | some ys' =>
        simp [h0, hr] at hm; subst hm
        simp [mapM_length' hr]

theorem lookupScalarVar_mirror {env : VarEnv} {s : ScalarTy} :
    ∀ {off : Nat} {scs : List (VarId × ScalarTy)} {sc : List (ScalarTy × BitVec 64)} {fv : VarId},
      lookupScalarVarAtByte? off s scs = some fv → scs.mapM (scRead env) = some sc →
      ∃ bv, env.lookup? fv = some (.word s bv) ∧ lookupScalarAtByte? off s sc = some (s.clamp bv)
  | _, [], _, _, hl, _ => by simp [lookupScalarVarAtByte?] at hl
  | off, (v, sS) :: rest, sc, fv, hl, hm => by
    simp only [List.mapM_cons] at hm
    cases h0 : scRead env (v, sS) with
    | none => simp [h0] at hm
    | some p =>
      cases hr : rest.mapM (scRead env) with
      | none => simp [h0, hr] at hm
      | some sc' =>
        simp [h0, hr] at hm
        subst hm
        obtain ⟨bv, hv, rfl⟩ := scRead_some h0
        cases off with
        | zero =>
          simp only [lookupScalarVarAtByte?] at hl
          by_cases e2 : (sS == s) = true
          · simp only [e2, ↓reduceIte] at hl
            cases hl
            have e3 := sty_eq_of_beq e2; subst e3
            refine ⟨bv, hv, ?_⟩
            simp [lookupScalarAtByte?, sty_beq_self, LeanNative.Proofs.Passes.ValNorm.clamp_clamp]
          · simp [e2] at hl
        | succ k =>
          simp only [lookupScalarVarAtByte?] at hl
          simp only [lookupScalarAtByte?]
          by_cases e2 : k + 1 < sS.byteSize
          · simp [e2] at hl
          · simp only [e2, ↓reduceIte] at hl ⊢
            exact lookupScalarVar_mirror hl hr

theorem lookupScalarField_fact {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h)
    {t fv : VarId} {off : Nat} {s : ScalarTy} (hl : u.lookupScalarField? t off s = some fv) :
    ∃ a o bv, env.lookup? t = some (.ptr a) ∧ h.lookup? a = some o ∧ ¬ off < o.objs.length * 8 ∧
      lookupScalarAtByte? (off - o.objs.length * 8) s o.scalars = some (s.clamp bv) ∧
      env.lookup? fv = some (.word s bv) := by
  unfold UnboxEnv.lookupScalarField? at hl
  cases hf : u.localTuples.find? (fun (id, _, _, _) => id == t) with
  | none => simp [hf] at hl
  | some f =>
    obtain ⟨t', tag, objs, scs⟩ := f
    simp only [hf, Option.bind_eq_bind, Option.bind_some] at hl
    obtain ⟨rfl, a, o, ht, ho, -, hobjs, -, l, hscs, hsl⟩ := find_tuple hF hf
    have hlen : objs.length = o.objs.length := mapM_length' hobjs
    rw [hlen] at hl
    by_cases e : off < o.objs.length * 8
    · simp [e] at hl
    · simp only [e, ↓reduceIte] at hl
      obtain ⟨bv, hv, hb⟩ := lookupScalarVar_mirror hl hscs
      exact ⟨a, o, bv, ht, ho, e, hsl ▸ ScalarLayout.lookup_layout hb, hv⟩

theorem heldScalarField_fact {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h)
    {t fv : VarId} {off : Nat} {s : ScalarTy}
    (hl : { u with localTuples := u.heldTuples }.lookupScalarField? t off s = some fv)
    {vs : Val} (ht' : env.lookup? t = some vs) {v : Val}
    (he : evalPrimOp (.projScalar off s) [vs] h = some v) :
    ∃ bv, env.lookup? fv = some (.word s bv) ∧ v = .word s (s.clamp bv) := by
  unfold UnboxEnv.lookupScalarField? at hl
  cases hf : u.heldTuples.find? (fun (id, _, _, _) => id == t) with
  | none => simp [hf] at hl
  | some f =>
    have hp := List.find?_some hf
    have hh := hF.2.2.1 _ (List.mem_of_find?_eq_some hf)
    obtain ⟨t', tag, objs, scs⟩ := f
    simp only [beq_iff_eq] at hp
    subst hp
    simp only [hf] at hl
    obtain ⟨a, ovs, svs, ht, -, hobjs, hscs, hc⟩ := hh
    rw [ht] at ht'; cases ht'
    simp only [evalPrimOp] at he
    cases ho : h.lookup? a with
    | none => simp [ho] at he
    | some o =>
      have hlen : objs.length = o.objs.length := (hc o ho).1 ▸ mapM_length' hobjs
      simp only [Option.bind_eq_bind, Option.bind_some, hlen] at hl
      simp only [ho, Option.bind_eq_bind, Option.bind_some] at he
      by_cases e : off < o.objs.length * 8
      · simp [e] at hl
      · simp only [e, ↓reduceIte] at hl he
        obtain ⟨bv, hv, hb⟩ := lookupScalarVar_mirror hl hscs
        rw [(hc o ho).2, ScalarLayout.lookup_layout hb] at he
        exact ⟨bv, hv, by simpa using he.symm⟩

theorem weakScalarField_fact {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h)
    {t fv : VarId} {off : Nat} {s : ScalarTy}
    (hl : u.weakScalarField? t off s = some fv)
    {vs : Val} (ht' : env.lookup? t = some vs) {v : Val}
    (he : evalPrimOp (.projScalar off s) [vs] h = some v) :
    ∃ bv, env.lookup? fv = some (.word s bv) ∧ v = .word s (s.clamp bv) := by
  unfold UnboxEnv.weakScalarField? at hl
  cases hw : u.weakTuples.find? (fun (id, _, _) => id == t) with
  | none => simp [hw] at hl
  | some fw =>
    obtain ⟨t', numObjs, scs⟩ := fw
    simp only [hw, Option.bind_eq_bind, Option.bind_some] at hl
    obtain ⟨rfl, a, svs, -, ht, hscs, hcell⟩ := find_weakTuple hF hw
    rw [ht] at ht'; cases ht'
    simp only [evalPrimOp] at he
    cases ho : h.lookup? a with
    | none => simp [ho] at he
    | some o =>
      obtain ⟨hlen, hos⟩ := hcell o ho
      rw [← hlen] at hl
      simp only [ho, Option.bind_eq_bind, Option.bind_some] at he
      by_cases e : off < o.objs.length * 8
      · simp [e] at hl
      · simp only [e, ↓reduceIte] at hl he
        obtain ⟨bv, hv, hb⟩ := lookupScalarVar_mirror hl hscs
        rw [hos, ScalarLayout.lookup_layout hb] at he
        exact ⟨bv, hv, by simpa using he.symm⟩

/-! ## Heap cells -/

/-- Same addresses at most, with the same fields: what an increment or a drop leaves. -/
def Fewer (h h' : Heap) : Prop :=
  h'.nextAddr = h.nextAddr ∧ ∀ a o', h'.lookup? a = some o' →
    ∃ o, h.lookup? a = some o ∧ o'.objs = o.objs ∧ o'.scalars = o.scalars

theorem Fewer.older {h h' : Heap} (a : Fewer h h') : Older h h' :=
  ⟨Nat.le_of_eq a.1.symm, fun x o _ ho => a.2 x o ho⟩

theorem Fewer.trans {h1 h2 h3 : Heap} (a : Fewer h1 h2) (b : Fewer h2 h3) : Fewer h1 h3 := by
  refine ⟨b.1.trans a.1, fun x o ho => ?_⟩
  obtain ⟨o2, h2', e1, e2⟩ := b.2 x o ho
  obtain ⟨o1, h1', e3, e4⟩ := a.2 x o2 h2'
  exact ⟨o1, h1', e1.trans e3, e2.trans e4⟩

theorem fewer_refl (h : Heap) : Fewer h h := ⟨rfl, fun _ o ho => ⟨o, ho, rfl, rfl⟩⟩

theorem fewer_rc {h : Heap} {a : Addr} {o : HeapObj} (ho : h.lookup? a = some o) {n : Nat} (hn : o.minRc ≤ n) :
    Fewer h (h.writeCell a { o with rc := n }) := by
  refine ⟨rfl, fun b o' ho' => ?_⟩
  by_cases e : a = b
  · subst e
    rw [lookup_writeCell_self _ _ _ (by exact hn)] at ho'; cases ho'
    exact ⟨o, ho, rfl, rfl⟩
  · rw [lookup_writeCell_ne _ _ e] at ho'; exact ⟨o', ho', rfl, rfl⟩

theorem fewer_erase (h : Heap) (a : Addr) : Fewer h (h.eraseCell a) := by
  refine ⟨rfl, fun b o' ho' => ?_⟩
  by_cases e : a = b
  · subst e; rw [lookup_eraseCell_self] at ho'; cases ho'
  · rw [lookup_eraseCell_ne _ e] at ho'; exact ⟨o', ho', rfl, rfl⟩

theorem fewer_decList {f : Nat}
    (hA : ∀ {h h' : Heap} {v : Val} {n : Nat}, heapRcDecAux f h v n = some h' → Fewer h h') :
    ∀ {vs : List Val} {h h' : Heap}, heapRcDecList f h vs = some h' → Fewer h h'
  | [], h, h', e => by simp only [heapRcDecList] at e; cases e; exact fewer_refl h
  | v :: vs, h, h', e => by
    simp only [heapRcDecList] at e
    obtain ⟨h1, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    exact (hA e1).trans (fewer_decList hA e2)

theorem fewer_decAux : ∀ (f : Nat) {h h' : Heap} {v : Val} {n : Nat},
    heapRcDecAux f h v n = some h' → Fewer h h' := by
  intro f
  induction f with
  | zero =>
    intro h h' v n e
    cases n with
    | zero => simp only [heapRcDecAux] at e; split at e <;> cases e; exact fewer_refl h
    | succ n =>
      cases v <;> simp only [heapRcDecAux] at e
      case ptr a =>
        obtain ⟨o, ho, e⟩ := Option.bind_eq_some_iff.mp e
        split at e
        · cases e; exact fewer_refl h
        rename_i hp
        repeat' split at e
        all_goals first | contradiction | cases e
        exact fewer_rc ho (by simp [HeapObj.minRc, hp]; omega)
      all_goals cases e; exact fewer_refl h
  | succ f ih =>
    intro h h' v n e
    cases n with
    | zero => simp only [heapRcDecAux] at e; split at e <;> cases e; exact fewer_refl h
    | succ n =>
      cases v <;> simp only [heapRcDecAux] at e
      case ptr a =>
        obtain ⟨o, ho, e⟩ := Option.bind_eq_some_iff.mp e
        split at e
        · cases e; exact fewer_refl h
        rename_i hp
        split at e
        · contradiction
        split at e
        · cases e; exact fewer_rc ho (by simp [HeapObj.minRc, hp]; omega)
        · exact (fewer_erase h a).trans (fewer_decList ih e)
      all_goals cases e; exact fewer_refl h

theorem fewer_dec {h h' : Heap} {v : Val} {n : Nat} (e : heapRcDec h v n = some h') : Fewer h h' :=
  fewer_decAux _ e

theorem fewer_inc {h h' : Heap} {v : Val} {n : Nat} (e : heapRcInc h v n = some h') : Fewer h h' := by
  unfold heapRcInc at e
  split at e
  · split at e <;> cases e; exact fewer_refl h
  · rename_i hn
    have hn' : n ≠ 0 := fun e => hn (by simp [e])
    split at e
    · cases e; exact fewer_refl h
    · cases e; exact fewer_refl h
    · cases e; exact fewer_refl h
    · split at e
      · cases e
      · rename_i ho
        split at e
        · cases e; exact fewer_refl h
        · cases e; exact fewer_rc ho (Nat.le_trans (Heap.lookup?_minRc ho) (Nat.le_add_right _ _))

theorem Fewer.alive {h h' : Heap} (a : Fewer h h') {v : Val} (hv : valWellFormed h' v = true) :
    valWellFormed h v = true := by
  cases v with
  | ptr b =>
    simp only [valWellFormed, Heap.isLive] at hv ⊢
    cases hb : h'.lookup? b with
    | none => simp [hb] at hv
    | some o => obtain ⟨o', ho', -⟩ := a.2 b o hb; simp [ho']
  | word _ _ => rfl
  | imm _ => rfl
  | unit => rfl

theorem dec_alive {h h' : Heap} {v : Val} {n : Nat} (e : heapRcDec h v n = some h') :
    valWellFormed h v = true := by
  cases v with
  | ptr a =>
    unfold heapRcDec at e
    cases n with
    | zero => simp only [heapRcDecAux] at e; split at e <;> first | assumption | cases e
    | succ n =>
      simp only [heapRcDecAux] at e
      obtain ⟨o, ho, -⟩ := Option.bind_eq_some_iff.mp e
      simp [valWellFormed, Heap.isLive, ho]
  | word _ _ => rfl
  | imm _ => rfl
  | unit => rfl

theorem inc_alive {h h' : Heap} {v : Val} {n : Nat} (e : heapRcInc h v n = some h') :
    valWellFormed h v = true := by
  unfold heapRcInc at e
  split at e
  · split at e <;> first | assumption | cases e
  · cases v with
    | ptr a =>
      dsimp only at e
      split at e
      · cases e
      · rename_i ho; simp [valWellFormed, Heap.isLive, ho]
    | word _ _ => rfl
    | imm _ => rfl
    | unit => rfl

/-- `witnessed x w k`: a run of `k` shows that the value of `x` is alive. -/
theorem witnessed_alive {prog : ProgEnv} {x : VarId} {v : Val} : ∀ (k : Code) {w : Nat}
    {env : VarEnv} {js : JPEnv} {h : Heap} {Q : Val → Heap → Prop}, witnessed x w k = true → env.lookup? x = some v →
    OmniEval prog env js h k Q → valWellFormed h v = true
  | .rcInc y n k, 0, _, _, _, _, hw, _, _ | .rcDec y n k, 0, _, _, _, _, hw, _, _
  | .letLit _ _ _ k, 0, _, _, _, _, hw, _, _ | .letOp _ _ _ _ k, 0, _, _, _, _, hw, _, _
  | .alloc .., 0, _, _, _, _, hw, _, _ | .ret _, 0, _, _, _, _, hw, _, _ => by simp [witnessed] at hw
  | .rcInc y n k, w+1, _, _, _, _, hw, hx, hE => by
    cases hE with
    | rcInc hl hi hk =>
      simp only [witnessed, Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with rfl | hw
      · rw [hx] at hl; cases hl; exact inc_alive hi
      · exact (fewer_inc hi).alive (witnessed_alive k hw hx hk)
  | .rcDec y n k, w+1, _, _, _, _, hw, hx, hE => by
    cases hE with
    | rcDec hl hi hk =>
      simp only [witnessed, Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with rfl | hw
      · rw [hx] at hl; cases hl; exact dec_alive hi
      · exact (fewer_dec hi).alive (witnessed_alive k hw hx hk)
  | .letLit dst _ _ k, w+1, _, _, _, _, hw, hx, hE => by
    cases hE with
    | letLit hk =>
      simp only [witnessed, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
      exact witnessed_alive k hw.2 (by rw [lookup_bind]; simp [Ne.symm hw.1, hx]) hk
  | .letOp dst _ _ _ k, w+1, _, _, _, _, hw, hx, hE => by
    cases hE with
    | letOp _ _ hk =>
      simp only [witnessed, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
      exact witnessed_alive k hw.2 (by rw [lookup_bind]; simp [Ne.symm hw.1, hx]) hk
  | .alloc _ _ objs _ _, _+1, _, _, h, _, hw, hx, hE => by
    cases hE with
    | alloc hm _ ha _ =>
      simp only [witnessed, List.contains_iff_mem] at hw
      obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_of_mem_take hw)
      obtain ⟨w, hw', hv⟩ := mapM_getElem? hm hi
      rw [hx] at hw'; cases hw'
      unfold heapAlloc at ha
      split at ha
      · cases ha
      · rename_i hall
        simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hall
        exact hall _ (List.mem_of_getElem? hv)
  | .ret _, _+1, _, _, _, _, hw, hx, hE => by
    cases hE with
    | ret hl hv _ =>
      simp only [witnessed, beq_iff_eq] at hw
      subst hw; rw [hx] at hl; cases hl; exact hv
  | .reuse .., _, _, _, _, _, hw, _, _ | .call .., _, _, _, _, _, hw, _, _ | .cases .., _, _, _, _, _, hw, _, _
  | .jp .., _, _, _, _, _, hw, _, _ | .jmp .., _, _, _, _, _, hw, _, _ | .guard .., _, _, _, _, _, hw, _, _
  | .unreachable, _, _, _, _, _, hw, _, _ => by simp [witnessed] at hw

theorem heapRcInc_keep {h h' : Heap} {v : Val} {n : Nat} (hI : heapRcInc h v n = some h') :
    ∀ a o, h.lookup? a = some o → ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧
      o'.objs = o.objs ∧ o'.scalars = o.scalars := by
  intro a o ho
  unfold heapRcInc at hI
  by_cases hn : (n == 0) = true
  · simp only [hn, ↓reduceIte] at hI
    split at hI
    · cases hI; exact ⟨o, ho, rfl, rfl, rfl⟩
    · cases hI
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hI
    have hn' : n ≠ 0 := fun e => hn (by simp [e])
    split at hI
    · cases hI; exact ⟨o, ho, rfl, rfl, rfl⟩
    · cases hI; exact ⟨o, ho, rfl, rfl, rfl⟩
    · cases hI; exact ⟨o, ho, rfl, rfl, rfl⟩
    · rename_i b
      cases hb : h.lookup? b with
      | none => simp [hb] at hI
      | some ob =>
        simp only [hb] at hI
        by_cases hp : ob.pers = true
        · rw [if_pos hp] at hI; cases hI; exact ⟨o, ho, rfl, rfl, rfl⟩
        rw [if_neg hp] at hI; cases hI
        by_cases e : b = a
        · subst e
          rw [hb] at ho; cases ho
          exact ⟨_, lookup_writeCell_self _ _ _ (by simp [hp]; omega), rfl, rfl, rfl⟩
        · exact ⟨o, by rw [lookup_writeCell_ne _ _ e]; exact ho, rfl, rfl, rfl⟩

theorem heapRcInc_sub {h h' : Heap} {v : Val} {n : Nat} (hI : heapRcInc h v n = some h') :
    h.nextAddr ≤ h'.nextAddr ∧
      ∀ a o', a < h.nextAddr → h'.lookup? a = some o' →
        ∃ o, h.lookup? a = some o ∧ o'.objs.length = o.objs.length ∧ o'.scalars = o.scalars := by
  unfold heapRcInc at hI
  by_cases hn : (n == 0) = true
  · simp only [hn, ↓reduceIte] at hI
    split at hI
    · cases hI; exact ⟨Nat.le_refl _, fun _ o' _ ho' => ⟨o', ho', rfl, rfl⟩⟩
    · cases hI
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hI
    split at hI
    · cases hI; exact ⟨Nat.le_refl _, fun _ o' _ ho' => ⟨o', ho', rfl, rfl⟩⟩
    · cases hI; exact ⟨Nat.le_refl _, fun _ o' _ ho' => ⟨o', ho', rfl, rfl⟩⟩
    · cases hI; exact ⟨Nat.le_refl _, fun _ o' _ ho' => ⟨o', ho', rfl, rfl⟩⟩
    · rename_i b
      cases hb : h.lookup? b with
      | none => simp [hb] at hI
      | some ob =>
        simp only [hb] at hI
        by_cases hp : ob.pers = true
        · rw [if_pos hp] at hI; cases hI; exact ⟨Nat.le_refl _, fun _ o' _ ho' => ⟨o', ho', rfl, rfl⟩⟩
        rw [if_neg hp] at hI; cases hI
        refine ⟨Nat.le_refl _, fun a o' _ ho' => ?_⟩
        by_cases e : b = a
        · subst e
          have hpos : n ≠ 0 := fun e => hn (by simp [e])
          rw [lookup_writeCell_self _ _ _ (by simp [hp]; omega)] at ho'
          cases ho'
          exact ⟨ob, hb, rfl, rfl⟩
        · rw [lookup_writeCell_ne _ _ e] at ho'
          exact ⟨o', ho', rfl, rfl⟩

theorem heapReuse_cell {h h' : Heap} {slot : Val} {tag : Nat} {objs : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val}
    (hlive : ∀ b, h.isLive b = true → b < h.nextAddr)
    (hR : heapReuse h slot tag objs scs = some (v, h')) :
    ∃ a, a < h'.nextAddr ∧ v = .ptr a ∧
      h'.lookup? a = some { rc := 1, tag := tag, objs := objs, scalars := scs } ∧
      ∀ w ∈ objs, valWellFormed h' w = true := by
  unfold heapReuse at hR
  split at hR
  · obtain ⟨e1, e2, e3⟩ := heapAlloc_cell hR
    exact ⟨_, heapAlloc_nextAddr_lt hR, e1, e2, e3⟩
  · rename_i a
    cases ho : h.lookup? a with
    | none => simp [ho] at hR
    | some o =>
      simp only [ho, Option.bind_eq_bind, Option.bind_some] at hR
      split at hR
      · cases hD : heapRcDecList h.cells.length (h.eraseCell a) o.objs with
        | none => simp [hD] at hR
        | some hD' =>
          simp only [hD, Option.bind_some] at hR
          split at hR
          · cases hR
          · rename_i hw
            split at hR
            · simp only [Option.some.injEq, Prod.mk.injEq] at hR
              obtain ⟨rfl, rfl⟩ := hR
              have hna : hD'.nextAddr = h.nextAddr :=
                (heapRcDecList_sub (@heapRcDecAux_sub h.cells.length) o.objs hD).1
              have halive : a < h.nextAddr := hlive a (by simp [Heap.isLive, ho])
              refine ⟨a, hna.symm ▸ halive, rfl,
                lookup_writeCell_self _ _ _ (HeapObj.minRc_new), fun w hw' => ?_⟩
              simp only [Bool.not_eq_true', List.all_eq_false, not_exists, not_and] at hw
              exact valWellFormed_writeCell (HeapObj.minRc_new) (by simpa using hw w hw')
            · obtain ⟨e1, e2, e3⟩ := heapAlloc_cell hR
              exact ⟨_, heapAlloc_nextAddr_lt hR, e1, e2, e3⟩
      · cases hD : heapRcDec h (.ptr a) 1 with
        | none => simp [hD] at hR
        | some hD' =>
          simp only [hD, Option.bind_some] at hR
          obtain ⟨e1, e2, e3⟩ := heapAlloc_cell hR
          exact ⟨_, heapAlloc_nextAddr_lt hR, e1, e2, e3⟩
  · cases hR

end LeanNative.Proofs.Passes.UnboxSim
