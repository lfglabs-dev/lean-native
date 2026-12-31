import LeanNative.Proofs.Ingest.IngestUnfoldSim
import LeanNative.Proofs.Ingest.IngestUnfoldFrag
import LeanNative.Proofs.Ingest.LCNFConform

/-!
# Track C (stream C3): heap-reading simulation cases for `ingest_sound` (`IngestSimHeap`)

One lemma per construct, in the shape of `sim_cf`'s induction step (`HeapIH P`, definitionally C4's `SimIHP P`, with closure facts `HeapPClosed P`): from the `LCNFEval` rule's
premises and the induction hypothesis for the continuation (already specialised to the fragment
predicate and the `LNIR0` join-point table `jpsN`), conclude `OmniEval` of the lowered `let`.

* `simH_uproj`: `readScalar?` (the semantics' read of a `.usize` slot) agrees with `evalPrimOp (.projScalar …)`
  (`readScalar_projScalar`).
* `simH_sproj`, `simH_unboxWide`: so does the byte read `readLcnfScalar?` (`readLcnfScalar_projScalar`).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure LeanNative.Semantics.Wave1Specs

/-- Agreement on every LCNF variable outside the dead reset tokens `S` (`VarAgreeEx ctx [] = VarAgree`). -/
def VarAgreeEx (ctx : IngestCtx) (S : List FVarId) (ρ : LEnv) (env : VarEnv) : Prop :=
  ∀ fv v, fv ∉ S → ρ.lookup? fv = some v → ∃ vid ty, ctx.lookupVar? fv = some (vid, ty) ∧ env.lookup? vid = some v

theorem varAgreeEx_nil {ctx : IngestCtx} {ρ : LEnv} {env : VarEnv} :
    VarAgreeEx ctx [] ρ env ↔ VarAgree ctx ρ env :=
  ⟨fun h fv v hρ => h fv v (List.not_mem_nil) hρ, fun h fv v _ hρ => h fv v hρ⟩

/-- The continuation hypothesis the `simH_*` lemmas take. Its body is *definitionally* C4's
    `SimIHP P progN jpsN S ρ h k Q` (`IngestUnfoldIH`, which imports this file), so a `SimIHP` hypothesis
    is passed as is. -/
def HeapIH (P : IngestCtx → Prop) (progN : ProgEnv) (jpsN : JPEnv) (S : List FVarId) (ρ : LEnv) (h : Heap)
    (k : Lean.Compiler.LCNF.Code .impure) (Q : Val → Heap → Prop) : Prop :=
  ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv),
    lowerImpureCode n ctx k = .ok (c, ctx') → CtxWF ctx → P ctx → VarAgreeEx ctx S ρ env →
    OmniEval progN env jpsN h c Q

/-- Closure facts on `P`; definitionally C4's `PClosed P` (pass `pCF_closed kk jps jpsN`). -/
def HeapPClosed (P : IngestCtx → Prop) : Prop :=
  (∀ c, P c → P c.allocTemp.2) ∧
  (∀ c c', BumpOf c c' → P c → P c') ∧
  (∀ c fv vid, P c → P (c.recordReset fv vid)) ∧
  (∀ c fv ty, ty ≠ .unit → P c → P (c.allocVar fv ty).2)

/-- The `P := True`, `S := []` instance of `HeapIH` (see `IngestUnfoldIH.simIHP_true`). -/
def SimIH (progN : ProgEnv) (jpsN : JPEnv) (ρ : LEnv) (h : Heap) (k : Lean.Compiler.LCNF.Code .impure)
    (Q : Val → Heap → Prop) : Prop :=
  ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv),
    lowerImpureCode n ctx k = .ok (c, ctx') → CtxWF ctx → VarAgree ctx ρ env →
    OmniEval progN env jpsN h c Q

/-! ## Scalar slot reads -/

theorem slotAt_lookupScalarAtByte : ∀ (off : Nat) (s : ScalarTy) (sc : List (ScalarTy × BitVec 64))
    (j : Nat) (p : ScalarTy × BitVec 64), slotAt? off s sc = some j → sc[j]? = some p →
    lookupScalarAtByte? off s sc = some (s.clamp p.2)
  | _, _, [], _, _, h, _ => by simp [slotAt?] at h
  | off, s, (s', b) :: rest, j, p, h, hp => by
    simp only [slotAt?] at h
    by_cases h0 : off = 0
    · subst h0
      simp only [↓reduceIte] at h
      split at h
      · rename_i hs
        subst hs
        cases h
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        have : (s' == s') = true := by cases s' <;> rfl
        simp [lookupScalarAtByte?, this]
      · cases h
    · simp only [h0, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i hlt
        cases hj : slotAt? (off - s'.byteSize) s rest with
        | none => rw [hj] at h; cases h
        | some j' =>
          rw [hj] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [List.getElem?_cons_succ] at hp
          obtain ⟨off', rfl⟩ : ∃ off', off = off' + 1 := ⟨off - 1, by omega⟩
          simp only [lookupScalarAtByte?, hlt, ↓reduceIte]
          exact slotAt_lookupScalarAtByte _ s rest j' p hj hp

/-- The semantics' scalar read is `LNIR0`'s `projScalar`. -/
theorem readScalar_projScalar {h : Heap} {a : Addr} {o : HeapObj} (ha : h.lookup? a = some o)
    {off : Nat} {s : ScalarTy} {v : Val} (hr : readScalar? o off s = some v) :
    evalPrimOp (.projScalar off s) [.ptr a] h = some v := by
  simp only [readScalar?, fieldSlot?, Option.bind_eq_bind] at hr
  split at hr
  · simp at hr
  · rename_i hge
    cases hj : slotAt? (off - o.objs.length * 8) s o.scalars with
    | none => rw [hj] at hr; simp at hr
    | some j =>
      rw [hj] at hr
      simp only [Option.bind_some] at hr
      cases hp : o.scalars[j]? with
      | none => rw [hp] at hr; simp at hr
      | some p =>
        rw [hp] at hr
        simp only [Option.bind_some, Option.some.injEq] at hr
        subst hr
        have hl := slotAt_lookupScalarAtByte _ _ _ _ _ hj hp
        simp [evalPrimOp, ha, hge, hl]

/-- The semantics' byte read is `LNIR0`'s `projScalar`, at every width. -/
theorem readLcnfScalar_projScalar {h : Heap} {a : Addr} {o : HeapObj} (ha : h.lookup? a = some o)
    {off : Nat} {s : ScalarTy} {v : Val} (hr : readLcnfScalar? o off s = some v) :
    evalPrimOp (.projScalar off s) [.ptr a] h = some v := by
  unfold readLcnfScalar? at hr
  split at hr
  · cases hr
  · rename_i hge
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hr
    simp [evalPrimOp, ha, hge, hb]

/-! ## `uproj`, `sproj`, wide `unbox` -/

theorem simH_uproj {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {i : Nat} {y : FVarId} {a : Addr} {o : HeapObj} {v : Val}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .uproj i y) (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hr : readScalar? o (i * 8) .usize = some v) {P : IngestCtx → Prop} (hPc : HeapPClosed P) (ih : HeapIH P progN jpsN [] (ρ.bind d.fvarId v) h k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx')) (hw : CtxWF ctx)
    (hP : P ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨srcId, sty, k', hlk, hk, rfl⟩ := lower_let_uproj_inv hv hl
  refine .letOp (argVals := [.ptr a]) ?_ (readScalar_projScalar ha hr)
    (ih n _ _ _ _ hk (allocVar_wf hw _ _) (hPc.2.2.2 _ _ _ (by simp) hP) (varAgreeEx_nil.2 (hA.bind hw _ _ _)))
  simp [hA.lookup hy hlk]

theorem simH_sproj {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {m off : Nat} {y : FVarId} {a : Addr} {o : HeapObj}
    {s : ScalarTy} {v : Val} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .sproj m off y) (hs : scalarOfType? d.type = some s)
    (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hr : readLcnfScalar? o (m * 8 + off) s = some v) {P : IngestCtx → Prop} (hPc : HeapPClosed P) (ih : HeapIH P progN jpsN [] (ρ.bind d.fvarId v) h k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx')) (hw : CtxWF ctx)
    (hP : P ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨srcId, sty, s', k', hty, hlk, hk, rfl⟩ := lower_let_sproj_inv hv hl
  rw [classify_of_scalarOfType hs] at hty
  cases hty
  refine .letOp (argVals := [.ptr a]) ?_ (readLcnfScalar_projScalar ha hr)
    (ih n _ _ _ _ hk (allocVar_wf hw _ _) (hPc.2.2.2 _ _ _ (by simp) hP) (varAgreeEx_nil.2 (hA.bind hw _ _ _)))
  simp [hA.lookup hy hlk]

theorem simH_unboxWide {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {y : FVarId} {a : Addr} {o : HeapObj}
    {s : ScalarTy} {v : Val} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .unbox y) (hs : scalarOfType? d.type = some s) (hbits : 32 < s.bits)
    (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hr : readLcnfScalar? o 0 s = some v) {P : IngestCtx → Prop} (hPc : HeapPClosed P) (ih : HeapIH P progN jpsN [] (ρ.bind d.fvarId v) h k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx')) (hw : CtxWF ctx)
    (hP : P ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨srcId, sty, s', k', hty, hlk, hk, rfl⟩ := lower_let_unbox_inv hv hl
  rw [classify_of_scalarOfType hs] at hty
  cases hty
  have hnb : ¬ s.bits ≤ 32 := by omega
  simp only [hnb, ↓reduceIte]
  refine .letOp (argVals := [.ptr a]) ?_ (readLcnfScalar_projScalar ha hr)
    (ih n _ _ _ _ hk (allocVar_wf hw _ _) (hPc.2.2.2 _ _ _ (by simp) hP) (varAgreeEx_nil.2 (hA.bind hw _ _ _)))
  simp [hA.lookup hy hlk]


/-! ## Field writes: `setTag`, `uset`, `sset`, `oset` (runtime shims through `extCall`)

Ingest lowers each field write to a call of a `lean_native_rt_ctor_set*` C shim, so `LNIR0` runs it
through `OmniEval.callExtern`. `ShimAgreeOn ok` is the shims' contract stated with the semantics' own
heap updates. The final theorems assume `ShimAgreeOn CtorObj`, like `OracleAgree`: what `lean_ctor_set*` do in
`lean.h` on a constructor. The index arguments are the ingest literals *after* `evalLit` (clamped). Where a clause has such an argument, it
asks for an index that fits `unsigned`, an aligned scalar offset, an object as the stored field, or a new tag of a constructor
(`LeanMaxCtorTag` is 243). Each of the four asks that the object that is written satisfies `ok`, as the rules of `LCNFEvalOn ok` do.
Without that condition (`ShimAgree`) C breaks the contract: `StoreWitness.arrayC_not_shimAgree`. -/

/-- The `lean_native_rt_ctor_set*` and `lean_native_rt_del_object` shims are external and implement
    the semantics' field writes and shallow constructor deletions. -/
structure ShimAgreeOn (ok : HeapObj → Prop) (progN : ProgEnv) : Prop where
  ext : ∀ s, (s = "lean_native_rt_ctor_set" ∨ s = "lean_native_rt_ctor_set_usize" ∨
      s = "lean_native_rt_ctor_set_tag" ∨ s = "lean_native_rt_del_object" ∨
      ∃ ty sw, ssetShim? ty = .ok (s, sw)) →
    progN.decls.find? (·.name == s) = none
  oset : ∀ (h h' : Heap) (a : Addr) (i : Nat) (v : Val) (Qm : Val → Heap → Prop),
    i < 2 ^ 32 → isObjVal v = true → StoreOk ok h a → heapObjSet h a i v = some h' → Qm .unit h' →
    progN.extCall "lean_native_rt_ctor_set" [.ptr a, .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 i)), v] h Qm
  uset : ∀ (h h' : Heap) (a : Addr) (o : HeapObj) (i j : Nat) (b : BitVec 64) (Qm : Val → Heap → Prop),
    i < 2 ^ 32 → h.lookup? a = some o → fieldSlot? o (i * 8) .usize = some j →
    StoreOk ok h a → heapScalarSet h a j .usize b = some h' →
    Qm .unit h' →
    progN.extCall "lean_native_rt_ctor_set_usize"
      [.ptr a, .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 i)), .word .usize b] h Qm
  sset : ∀ (ty : Lean.Expr) (shim : String) (sw s : ScalarTy) (h h' : Heap) (a : Addr) (o : HeapObj)
      (i off : Nat) (b : BitVec 64) (Qm : Val → Heap → Prop),
    ssetShim? ty = .ok (shim, sw) → scalarOfType? ty = some s →
    8 * i + off < 2 ^ 32 → (8 * i + off) % s.byteSize = 0 →
    h.lookup? a = some o → StoreOk ok h a → writeLcnfScalar? h a (i * 8 + off) s b = some h' →
    Qm .unit h' →
    progN.extCall shim [.ptr a, .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 (8 * i + off))), .word s b] h Qm
  setTag : ∀ (h h' : Heap) (a : Addr) (c : Nat) (Qm : Val → Heap → Prop),
    c < 244 → StoreOk ok h a → heapTagSet h a c = some h' → Qm .unit h' →
    progN.extCall "lean_native_rt_ctor_set_tag" [.ptr a, .word .i8 (ScalarTy.i8.clamp (BitVec.ofNat 64 c))] h Qm
  del : ∀ (h h' : Heap) (v : Val) (Qm : Val → Heap → Prop),
    heapDelShallow h v = some h' → Qm .unit h' →
    progN.extCall "lean_native_rt_del_object" [v] h Qm

/-- The contract without a condition on the object. C breaks it for a store into an array
    (`StoreWitness.arrayC_not_shimAgree`); the final theorems ask for `ShimAgreeOn CtorObj`. -/
abbrev ShimAgree : ProgEnv → Prop := ShimAgreeOn AnyObj

/-- The laws for more objects give those for fewer. -/
theorem ShimAgreeOn.of_imp {ok ok' : HeapObj → Prop} {progN : ProgEnv} (hS : ShimAgreeOn ok progN)
    (hi : ∀ o, ok' o → ok o) : ShimAgreeOn ok' progN where
  ext := hS.ext
  oset := fun h h' a i v Q h1 h2 h3 => hS.oset h h' a i v Q h1 h2 (h3.imp hi)
  uset := fun h h' a o i j b Q h1 h2 h3 h4 => hS.uset h h' a o i j b Q h1 h2 h3 (h4.imp hi)
  sset := fun ty shim sw s h h' a o i off b Q h1 h2 h3 h4 h5 h6 =>
    hS.sset ty shim sw s h h' a o i off b Q h1 h2 h3 h4 h5 (h6.imp hi)
  setTag := fun h h' a c Q h1 h2 => hS.setTag h h' a c Q h1 (h2.imp hi)
  del := hS.del

/-- Binding a variable at or above `nextVar` (an ingest temporary) preserves agreement. -/
theorem VarAgree.temp {ctx : IngestCtx} {ρ : LEnv} {env : VarEnv} (hA : VarAgree ctx ρ env) (hw : CtxWF ctx)
    {x : VarId} (hx : ctx.nextVar ≤ x) (v : Val) : VarAgree ctx ρ (env.bind x v) := by
  intro fv w hρ
  obtain ⟨vid, ty, hl, he⟩ := hA fv w hρ
  have hlt : vid < ctx.nextVar := hw.1 _ (lookupVar_mem hl)
  exact ⟨vid, ty, hl, by rw [venv_lookup_bind_ne env v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hx))]; exact he⟩

/-- The two shim temporaries (index literal, `unit` result) preserve agreement. -/
theorem VarAgree.temp2 {ctx : IngestCtx} {ρ : LEnv} {env : VarEnv} (hA : VarAgree ctx ρ env) (hw : CtxWF ctx)
    (v w : Val) :
    VarAgree ctx.allocTemp.2.allocTemp.2 ρ ((env.bind ctx.nextVar v).bind (ctx.nextVar + 1) w) :=
  (hA.temp hw (Nat.le_refl _) v).temp hw (Nat.le_succ _) w

theorem lookup_below {ctx : IngestCtx} {ρ : LEnv} {env : VarEnv} (hA : VarAgree ctx ρ env) (hw : CtxWF ctx)
    {fv : FVarId} {v : Val} {vid : VarId} {ty : LNIRType} (hρ : ρ.lookup? fv = some v)
    (hl : ctx.lookupVar? fv = some (vid, ty)) (w : Val) :
    (env.bind ctx.nextVar w).lookup? vid = some v := by
  have hlt : vid < ctx.nextVar := hw.1 _ (lookupVar_mem hl)
  rw [venv_lookup_bind_ne env w (Nat.ne_of_lt hlt)]; exact hA.lookup hρ hl

theorem simH_setTag {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h h' : Heap} {y : FVarId} {cidx : Nat}
    {a : Addr} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop} (hS : ShimAgree progN)
    (hc : cidx < 244) (hy : ρ.lookup? y = some (.ptr a)) (ht : heapTagSet h a cidx = some h')
    {P : IngestCtx → Prop} (hPc : HeapPClosed P) (ih : HeapIH P progN jpsN [] ρ h' k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.setTag y cidx k) = .ok (c, ctx')) (hw : CtxWF ctx)
    (hP : P ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨xId, xTy, k', hlx, hk, rfl⟩ := lower_setTag_inv hl
  refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ (hS.ext _ (by simp))
    (hS.setTag _ _ _ _ _ hc .any ht ⟨rfl, rfl⟩) ?_)
  · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_below hA hw hy hlx]
  · rintro v hm ⟨rfl, rfl⟩
    exact ih n _ _ _ _ hk (allocTemp_wf (allocTemp_wf hw))
      (hPc.2.1 _ _ ((BumpOf.allocTemp _).trans (BumpOf.allocTemp _)) hP) (varAgreeEx_nil.2 (hA.temp2 hw _ _))

theorem simH_uset {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h h' : Heap} {y z : FVarId} {i j : Nat}
    {a : Addr} {o : HeapObj} {b : BitVec 64} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hS : ShimAgree progN) (hi : i < 2 ^ 32)
    (hy : ρ.lookup? y = some (.ptr a)) (hz : ρ.lookup? z = some (.word .usize b))
    (ha : h.lookup? a = some o) (hj : fieldSlot? o (i * 8) .usize = some j)
    (hs : heapScalarSet h a j .usize b = some h') {P : IngestCtx → Prop} (hPc : HeapPClosed P) (ih : HeapIH P progN jpsN [] ρ h' k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.uset y i z k) = .ok (c, ctx')) (hw : CtxWF ctx)
    (hP : P ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨xId, xTy, yId, yTy, k', hlx, hly, hk, rfl⟩ := lower_uset_inv hl
  refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ (hS.ext _ (by simp))
    (hS.uset _ _ _ _ _ _ _ _ hi ha hj .any hs ⟨rfl, rfl⟩) ?_)
  · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_below hA hw hy hlx,
      lookup_below hA hw hz hly]
  · rintro v hm ⟨rfl, rfl⟩
    exact ih n _ _ _ _ hk (allocTemp_wf (allocTemp_wf hw))
      (hPc.2.1 _ _ ((BumpOf.allocTemp _).trans (BumpOf.allocTemp _)) hP) (varAgreeEx_nil.2 (hA.temp2 hw _ _))

theorem simH_sset {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h h' : Heap} {y z : FVarId} {i off : Nat}
    {ty : Lean.Expr} {s : ScalarTy} {a : Addr} {o : HeapObj} {b : BitVec 64}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hS : ShimAgree progN) (hst : scalarOfType? ty = some s)
    (hi : 8 * i + off < 2 ^ 32) (hal : (8 * i + off) % s.byteSize = 0) (hy : ρ.lookup? y = some (.ptr a))
    (hz : ρ.lookup? z = some (.word s b)) (ha : h.lookup? a = some o)
    (hs : writeLcnfScalar? h a (i * 8 + off) s b = some h')
    {P : IngestCtx → Prop} (hPc : HeapPClosed P) (ih : HeapIH P progN jpsN [] ρ h' k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.sset y i off z ty k) = .ok (c, ctx')) (hw : CtxWF ctx)
    (hP : P ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨xId, xTy, yId, yTy, shim, sw, k', hlx, hly, hsh, hk, rfl⟩ := lower_sset_inv hl
  refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_
    (hS.ext _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨ty, sw, hsh⟩)))))
    (hS.sset _ _ _ _ _ _ _ _ _ _ _ _ hsh hst hi hal ha .any hs ⟨rfl, rfl⟩) ?_)
  · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_below hA hw hy hlx,
      lookup_below hA hw hz hly]
  · rintro v hm ⟨rfl, rfl⟩
    exact ih n _ _ _ _ hk (allocTemp_wf (allocTemp_wf hw))
      (hPc.2.1 _ _ ((BumpOf.allocTemp _).trans (BumpOf.allocTemp _)) hP) (varAgreeEx_nil.2 (hA.temp2 hw _ _))

/-- `oset` with an object or erased argument (`resolveArgs ctx [arg]`). -/
theorem simH_oset {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h h' : Heap} {y : FVarId} {i : Nat}
    {arg : Lean.Compiler.LCNF.Arg .impure} {a : Addr} {v : Val} {k : Lean.Compiler.LCNF.Code .impure}
    {Q : Val → Heap → Prop} (hS : ShimAgree progN) (hi : i < 2 ^ 32) (hvo : isObjVal v = true)
    (hy : ρ.lookup? y = some (.ptr a)) (hv : argVal ρ arg = some v) (hs : heapObjSet h a i v = some h') {P : IngestCtx → Prop} (hPc : HeapPClosed P) (ih : HeapIH P progN jpsN [] ρ h' k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.oset y i arg k) = .ok (c, ctx')) (hw : CtxWF ctx)
    (hP : P ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨xId, xTy, yIds, ctx1, wrap, k', hlx, hr, hk, rfl⟩ := lower_oset_inv hl
  have hext := hS.ext "lean_native_rt_ctor_set" (by simp)
  cases arg with
  | type _ _ => simp [argVal] at hv
  | fvar fv =>
    simp only [resolveArgs, bind, Except.bind] at hr
    split at hr
    · rename_i vid fty hlf
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      simp only [argVal] at hv
      refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ hext
        (hS.oset _ _ _ _ _ _ hi hvo .any hs ⟨rfl, rfl⟩) ?_)
      · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_below hA hw hy hlx,
          lookup_below hA hw hv hlf]
      · rintro w hm ⟨rfl, rfl⟩
        exact ih n _ _ _ _ hk (allocTemp_wf (allocTemp_wf hw))
          (hPc.2.1 _ _ ((BumpOf.allocTemp _).trans (BumpOf.allocTemp _)) hP) (varAgreeEx_nil.2 (hA.temp2 hw _ _))
    · simp at hr
  | erased =>
    simp only [resolveArgs, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    simp only [argVal, Option.some.injEq] at hv
    subst hv
    have hw1 : CtxWF ctx.allocTemp.2 := allocTemp_wf hw
    have hA1 : VarAgree ctx.allocTemp.2 ρ (env.bind ctx.nextVar (.imm 0)) :=
      hA.temp hw (Nat.le_refl _) _
    refine .letLit (.letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ hext
      (hS.oset _ _ _ _ _ _ hi hvo .any hs ⟨rfl, rfl⟩) ?_))
    · have e1 := lookup_below hA1 hw1 hy hlx (evalLit (.word .i32 (BitVec.ofNat 64 i)))
      simp only [IngestCtx.allocTemp, evalLit] at e1
      have e2 : ((env.bind ctx.nextVar (.imm 0)).bind (ctx.nextVar + 1)
          (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 i)))).lookup? ctx.nextVar = some (.imm 0) := by
        rw [venv_lookup_bind_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)), venv_lookup_bind_self]
      simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, e1, e2]
    · rintro w hm ⟨rfl, rfl⟩
      exact ih n _ _ _ _ hk (allocTemp_wf (allocTemp_wf hw1))
        (hPc.2.1 _ _ (((BumpOf.allocTemp _).trans (BumpOf.allocTemp _)).trans (BumpOf.allocTemp _)) hP) (varAgreeEx_nil.2 (hA1.temp2 hw1 _ _))

end LeanNative.Proofs.Ingest
