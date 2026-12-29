import LeanNative.Proofs.Passes.DeadSimJP
import LeanNative.Proofs.Passes.PerceusCancel
import LeanNative.Proofs.Passes.PerceusUniqStep

/-!
# The Perceus simulation with reuse, for every program (`LeanNative.Proofs.Passes.DeadSim`)

`perceus_dsim`: every reference evaluation is matched by an evaluation of `perceusCode ov c`,
including the fused `rcDec slot 1; alloc` sites, with no condition on the code. The two runs are
related by `DRel`: aliases of a fused slot dangle in the reference run and point to the reused cell in
the optimized run, and the reference is stuck where such an alias would show the difference.

The oracle must satisfy `ExtDead`: an external call that is defined on the reference heap is defined
on a heap with the same live cells, with a related outcome. It must not find out that an argument
that dangles in the reference is live in the optimized run (counterexamples #99 and #100 use an
oracle that does).

A fused site is handled in two steps: the induction hypothesis gives an evaluation of
`rcDec slot 1; alloc` in the optimized program, and `fuse_eval` turns it into one of `reuse`. The
rest of the code then runs on a heap that differs in one address (`omniEval_dead`).
-/

namespace LeanNative.Proofs.Passes.DeadRel

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Transform.SinkBoxDrop (Boxes forget noteOp noteAlloc isBox)
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusUniq (heapAlloc_eq perceusCode_fused)

/-- External calls depend only on the live cells of the heap, up to the renaming `ρ`. -/
def ExtDead (prog : ProgEnv) : Prop :=
  ∀ (fn : String) (args args' : List Val) (hR hO : Heap) (ρ : AMap) (Q : Val → Heap → Prop),
    prog.extCall fn args hR Q → DRel ρ hR hO → ValsRel ρ args args' →
    prog.extCall fn args' hO (LiftD ρ Q)

/-- `ExtDead`, only for renamings that move no address below `n₀`. -/
def ExtDeadFrom (n₀ : Nat) (prog : ProgEnv) : Prop :=
  ∀ (fn : String) (args args' : List Val) (hR hO : Heap) (ρ : AMap) (Q : Val → Heap → Prop),
    prog.extCall fn args hR Q → DRel ρ hR hO → Keeps n₀ ρ → ValsRel ρ args args' →
    prog.extCall fn args' hO (LiftD ρ Q)

theorem ExtDead.from {prog : ProgEnv} (hXD : ExtDead prog) (n₀ : Nat) : ExtDeadFrom n₀ prog :=
  fun fn args args' hR hO ρ Q hx H _ hv => hXD fn args args' hR hO ρ Q hx H hv

theorem heapReuse_res {h h' : Heap} {s v : Val} {tag : Nat} {objs : List Val}
    {scs : List (ScalarTy × BitVec 64)} (hU : heapReuse h s tag objs scs = some (v, h')) :
    ∃ a, v = .ptr a := by
  have hal : ∀ {h0 : Heap}, heapAlloc h0 tag objs scs = some (v, h') → ∃ a, v = .ptr a :=
    fun hA => ⟨_, (heapAlloc_eq hA).2.1⟩
  unfold heapReuse at hU
  split at hU
  · exact hal hU
  · rename_i a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hU
    obtain ⟨o, -, hU⟩ := hU
    split at hU
    · simp only [Option.bind_eq_some_iff] at hU
      obtain ⟨hd, -, hU⟩ := hU
      split at hU
      · cases hU
      · split at hU
        · cases hU; exact ⟨a, rfl⟩
        · exact hal hU
    · simp only [Option.bind_eq_some_iff] at hU
      obtain ⟨hd, -, hU⟩ := hU
      exact hal hU
  · cases hU

theorem orLift_liftDFrom {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : DRel ρ hR hO) {Q : Val → Heap → Prop} {v : Val}
    {h : Heap} (hq : OrLift n₀ hO.nextAddr (LiftD ρ Q) v h) : LiftD ρ Q v h := by
  rcases hq with hq | hq
  · exact hq
  · exact liftD_comp (fun a b hab => (H.bound a b hab).2) hq

/-- `orLift_liftDFrom` without a kept address. -/
theorem orLift_liftD {ρ : AMap} {hR hO : Heap} (H : DRel ρ hR hO) {Q : Val → Heap → Prop} {v : Val} {h : Heap}
    (hq : OrLift 0 hO.nextAddr (LiftD ρ Q) v h) : LiftD ρ Q v h :=
  orLift_liftDFrom H hq

/-- The same code from heaps related by `DRel`, under a renaming that keeps the addresses below `n₀`. -/
theorem omniEval_deadFrom {n₀ : Nat} {prog : ProgEnv} (hXD : ExtDeadFrom n₀ prog)
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval prog envR jpsR hR c Q) :
    ∀ {ρ : AMap} {hO : Heap} {envO : VarEnv} {jpsO : JPEnv},
      DRel ρ hR hO → Keeps n₀ ρ → EnvRel ρ [] envR envO → DJpsRel SameBody ρ jpsR jpsO →
      OmniEval prog envO jpsO hO (c) (LiftD ρ Q) := by
  have hnil : ∀ x, x ∉ ([] : List VarId) := fun _ hm => absurd hm List.not_mem_nil
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    intro ρ hO envO jpsO H hK hE hJ
    obtain ⟨w, hlw, hv⟩ := envRel_lookup hE (hnil x) hl
    exact .ret hlw (wf_look H.look hv hw) ⟨ρ, aext_refl ρ, v, h, hq, hv, H⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro ρ hO envO jpsO H hK hE hJ
    exact .letLit (ih H hK (envRel_bind' dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE) hJ)
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    intro ρ hO envO jpsO H hK hE hJ
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    obtain ⟨w, he', hv⟩ := evalPrimOp_look H.look hvs he
    exact .letOp hm' he' (ih H hK (envRel_bind' dst hv hE) hJ)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hs ha _ ih =>
    intro ρ hO envO jpsO H hK hE hJ
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    have hs' := scalars_rel hE (fun p _ => hnil p.1) hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapAlloc_drel H hvs ha
    exact .alloc hm' hs' ha' (OmniEval.mono (ih H' (hK.mono hext) (envRel_bind' dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) (djpsRel_mono hext hJ)) (fun _ _ hq => liftD_mono hext hq))
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hs ha _ ih =>
    intro ρ hO envO jpsO H hK hE hJ
    obtain ⟨sw, hsl', hsv⟩ := envRel_lookup hE (hnil slot) hsl
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    have hs' := scalars_rel hE (fun p _ => hnil p.1) hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapReuse_drel H hsv hvs ha
    exact .reuse hsl' hm' hs' ha' (OmniEval.mono (ih H' (hK.mono hext) (envRel_bind' dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) (djpsRel_mono hext hJ)) (fun _ _ hq => liftD_mono hext hq))
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    intro ρ hO envO jpsO H hK hE hJ
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE (hnil src) hl
    obtain ⟨hO', hi', H'⟩ := heapRcInc_of drel_rcStable H hv hi
    exact .rcInc hl' hi' (ih H' hK hE hJ)
  | @rcDec env jps h h' src v n k Q hl hi _ ih =>
    intro ρ hO envO jpsO H hK hE hJ
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE (hnil src) hl
    obtain ⟨hO', hi', H'⟩ := heapRcDec_drel H hv hi
    exact .rcDec hl' hi' (ih H' hK hE hJ)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    intro ρ hO envO jpsO H hK hE hJ
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    obtain ⟨cO, hb', hEc⟩ := bindParamList_rel hvs (envRel_nil ρ) hb
    refine .callInternal hm' hf hb' (ihb H hK hEc trivial) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    exact OmniEval.mono (ihk v hR' hq H' (hK.mono hext)
      (envRel_bind' dst hv (envRel_mono hext (fun _ hm => hm) hE)) (djpsRel_mono hext hJ))
      (fun _ _ hq => liftD_mono hext hq)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    intro ρ hO envO jpsO H hK hE hJ
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    refine .callExtern hm' hf (hXD fn argVals ws h hO ρ Qmid hx H hK hvs) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    exact OmniEval.mono (ihk v hR' hq H' (hK.mono hext)
      (envRel_bind' dst hv (envRel_mono hext (fun _ hm => hm) hE)) (djpsRel_mono hext hJ))
      (fun _ _ hq => liftD_mono hext hq)
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro ρ hO envO jpsO H hK hE hJ
    obtain ⟨sw, hl', hsv⟩ := envRel_lookup hE (hnil scrut) hl
    obtain ⟨envO', br', hmc', hor⟩ := matchCases_look H.look hE hsv
      (fun a a' => a' = a)
      (fun c c' => c' = c)
      (altsRel_of_mem alts (fun _ _ => rfl)) (fun c hc => ⟨c, hc, rfl⟩) hmc
    refine .cases hl' hmc' ?_
    rcases hor with ⟨a, a', -, rfl, rfl, rfl, hE', -⟩ | ⟨rfl, hE', -⟩
    · exact ih H hK hE' hJ
    · exact ih H hK hE' hJ
  | @jp env jps h id params body k Q _ ih =>
    intro ρ hO envO jpsO H hK hE hJ
    exact .jp (ih H hK hE ⟨⟨rfl, rfl, hJ, hE, rfl⟩, djpsRel_filter id hJ⟩)
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro ρ hO envO jpsO H hK hE hJ
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    obtain ⟨⟨i', ps', capO, cjO, bO⟩, hf', hrel⟩ := djpsRel_find id hJ hf
    simp only [DJPRel] at hrel
    obtain ⟨rfl, rfl, hJc, hEc, rfl⟩ := hrel
    obtain ⟨envO', hb', hE'⟩ := bindParamList_rel hvs hEc hb
    exact .jmp hm' hf' hb' (ih H hK hE' ⟨⟨rfl, rfl, hJc, hEc, rfl⟩, djpsRel_filter id hJc⟩)
  | @guardTrue env jps h cond fast refFallback Q hg _ ih =>
    intro ρ hO envO jpsO H hK hE hJ
    exact .guardTrue (evalGuard_drel H hE cond hg) (ih H hK hE hJ)
  | @guardFalse env jps h cond fast refFallback Q hg _ ih =>
    intro ρ hO envO jpsO H hK hE hJ
    exact .guardFalse (evalGuard_drel H hE cond hg) (ih H hK hE hJ)

/-- The same code from heaps related by `DRel`. -/
theorem omniEval_dead {prog : ProgEnv} (hXD : ExtDead prog)
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval prog envR jpsR hR c Q) :
    ∀ {ρ : AMap} {hO : Heap} {envO : VarEnv} {jpsO : JPEnv},
      DRel ρ hR hO → EnvRel ρ [] envR envO → DJpsRel SameBody ρ jpsR jpsO →
      OmniEval prog envO jpsO hO (c) (LiftD ρ Q) :=
  fun H => omniEval_deadFrom (hXD.from 0) hEv H (keeps_zero _)

/-- **One fused site**: `reuse` in place of `rcDec slot 1; alloc`, in the optimized program. The two
    heaps differ in the address of the new cell, so the rest of the code runs under `DRel`. -/
theorem fuse_evalFrom {n₀ : Nat} {prog : ProgEnv} (hXD : ExtDeadFrom n₀ prog) {env : VarEnv} {jps : JPEnv}
    {h h1 : Heap} {slot dst : VarId} {b : Addr} {tag : Nat} {objs : List VarId}
    {scs : List (VarId × ScalarTy)} {k : Code} {Q : Val → Heap → Prop}
    (hsl : env.lookup? slot = some (.ptr b)) (hD : heapRcDec h (.ptr b) 1 = some h1)
    (H : DRel (idBelow h.nextAddr) h h) (hn : n₀ ≤ h.nextAddr) (hb : b < h.nextAddr)
    (hE : EnvRel (idBelow h.nextAddr) [] env env)
    (hJ : DJpsRel SameBody (idBelow h.nextAddr) jps jps)
    (hEv : OmniEval prog env jps h1 (.alloc dst tag objs scs k) Q) :
    OmniEval prog env jps h (.reuse dst slot tag objs scs k) (LiftD (idBelow h.nextAddr) Q) := by
  have hnil : ∀ x, x ∉ ([] : List VarId) := fun _ hm => absurd hm List.not_mem_nil
  cases hEv with
  | alloc hm hs ha hk =>
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    have hs' := scalars_rel hE (fun p _ => hnil p.1) hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := drel_fuse H (idBelow_of_lt hb) hD hvs ha
    exact .reuse hsl hm' hs' ha' (OmniEval.mono (omniEval_deadFrom hXD hk H'
      ((keeps_idBelow hn).mono hext) (envRel_bind' dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) (djpsRel_mono hext hJ))
      (fun _ _ hq => liftD_mono hext hq))

theorem fuse_eval {prog : ProgEnv} (hXD : ExtDead prog) {env : VarEnv} {jps : JPEnv}
    {h h1 : Heap} {slot dst : VarId} {b : Addr} {tag : Nat} {objs : List VarId}
    {scs : List (VarId × ScalarTy)} {k : Code} {Q : Val → Heap → Prop}
    (hsl : env.lookup? slot = some (.ptr b)) (hD : heapRcDec h (.ptr b) 1 = some h1)
    (H : DRel (idBelow h.nextAddr) h h) (hb : b < h.nextAddr)
    (hE : EnvRel (idBelow h.nextAddr) [] env env)
    (hJ : DJpsRel SameBody (idBelow h.nextAddr) jps jps)
    (hEv : OmniEval prog env jps h1 (.alloc dst tag objs scs k) Q) :
    OmniEval prog env jps h (.reuse dst slot tag objs scs k) (LiftD (idBelow h.nextAddr) Q) :=
  fuse_evalFrom (hXD.from 0) hsl hD H (Nat.zero_le _) hb hE hJ hEv

/-- **The Perceus simulation** with reuse, for every program. The renaming keeps the addresses below `n₀`,
    and the oracle needs its laws only for such renamings. -/
theorem perceus_dsimFrom {n₀ : Nat} {progR progO : ProgEnv} (hDecls : progO.decls = progR.decls.map runDecl)
    (hExtEq : progO.extCall = progR.extCall) (hX : ExtRename n₀ progO)
    (hXD : ExtDeadFrom n₀ progO)
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval progR envR jpsR hR c Q) :
    ∀ {ρ : AMap} {hO : Heap} {envO : VarEnv} {jpsO : JPEnv} {ov : Boxes},
      DRel ρ hR hO → Keeps n₀ ρ → EnvRel ρ [] envR envO → DJpsRel PercBody ρ jpsR jpsO → BoxInv ov envR →
      OmniEval progO envO jpsO hO (perceusCode ov c) (LiftD ρ Q) := by
  have hnil : ∀ x, x ∉ ([] : List VarId) := fun _ hm => absurd hm List.not_mem_nil
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    intro ρ hO envO jpsO ov H hK hE hJ _
    obtain ⟨w, hlw, hv⟩ := envRel_lookup hE (hnil x) hl
    exact .ret hlw (wf_look H.look hv hw) ⟨ρ, aext_refl ρ, v, h, hq, hv, H⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    exact .letLit (ih H hK (envRel_bind' dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE) hJ
      (boxInv_forget hB dst _))
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    obtain ⟨w, he', hv⟩ := evalPrimOp_look H.look hvs he
    exact .letOp hm' he' (ih H hK (envRel_bind' dst hv hE) hJ (boxInv_noteOp hB hm he))
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hs ha _ ih =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    have hs' := scalars_rel hE (fun p _ => hnil p.1) hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapAlloc_drel H hvs ha
    obtain ⟨-, rfl, -⟩ := heapAlloc_eq ha
    exact .alloc hm' hs' ha' (OmniEval.mono (ih H' (hK.mono hext) (envRel_bind' dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) (djpsRel_mono hext hJ)
      (boxInv_noteAlloc hB dst _ objs scalars)) (fun _ _ hq => liftD_mono hext hq))
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hs ha _ ih =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    obtain ⟨sw, hsl', hsv⟩ := envRel_lookup hE (hnil slot) hsl
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    have hs' := scalars_rel hE (fun p _ => hnil p.1) hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapReuse_drel H hsv hvs ha
    obtain ⟨a, rfl⟩ := heapReuse_res ha
    exact .reuse hsl' hm' hs' ha' (OmniEval.mono (ih H' (hK.mono hext) (envRel_bind' dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) (djpsRel_mono hext hJ)
      (boxInv_noteAlloc hB dst a objs scalars)) (fun _ _ hq => liftD_mono hext hq))
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    rw [perceusCode_rcInc]
    by_cases hn : n = 0
    · subst hn
      obtain rfl := PerceusRC.heapRcInc_zero hi
      exact ih H hK hE hJ hB
    · have hn' : (n == 0) = false := by simpa using hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w, hl', hv⟩ := envRel_lookup hE (hnil src) hl
      obtain ⟨hO', hi', H'⟩ := heapRcInc_of drel_rcStable H hv hi
      have hb : ∀ a b, ρ a = some b → b < hO.nextAddr := fun a b e => (H.bound a b e).2
      exact OmniEval.mono (incOut_eval hX hn hl' hi' (drel_selfFrom H (hK.le_next H)) (envRel_bound_self hb hE)
        (djpsRel_self hb hJ) (ih H' hK hE hJ hB)) (fun _ _ hq => orLift_liftDFrom H hq)
  | @rcDec env jps h h' src v n k Q hl hi _ ih =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE (hnil src) hl
    by_cases hfu : fuses ov src n (perceusCode ov k) = true
    · obtain ⟨hO', hi', H'⟩ := heapRcDec_drel H hv hi
      have hk := ih H' hK hE hJ hB
      rw [perceusCode]
      revert hfu hk
      generalize perceusCode ov k = k'
      intro hfu hk
      cases k' with
      | alloc d t os ss k1 =>
        simp only [fuses, Bool.and_eq_true] at hfu
        obtain ⟨⟨hn, hsrc⟩, hbx⟩ := hfu
        obtain rfl : n = 1 := by simpa using hn
        obtain ⟨ch, hmem⟩ := containsBox_mem hsrc
        obtain ⟨a, rfl⟩ := hB ⟨src, ch⟩ hmem v hl
        obtain ⟨b, hab, rfl⟩ := hv
        simp only [hsrc, hbx]
        have hb : ∀ a b, ρ a = some b → b < hO.nextAddr := fun a b e => (H.bound a b e).2
        exact OmniEval.mono (fuse_evalFrom hXD hl' hi' (drel_of_heapRel (drel_self H)) (hK.le_next H) (hb a b hab)
          (envRel_bound_self hb hE) (djpsRel_same hb hJ) hk) (fun _ _ hq => liftD_trans hb hq)
      | _ => simp [fuses] at hfu
    · have hnf : noFuseSite ov src n (perceusCode ov k) = true := by simp [noFuseSite, hfu]
      rw [perceusCode_rcDec_noFuse hnf]
      by_cases hn : n = 0
      · subst hn
        obtain rfl := PerceusRC.heapRcDec_zero hi
        exact ih H hK hE hJ hB
      · have hn' : (n == 0) = false := by simpa using hn
        simp only [hn', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hO', hi', H'⟩ := heapRcDec_drel H hv hi
        exact .rcDec hl' hi' (ih H' hK hE hJ hB)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    obtain ⟨cO, hb', hEc⟩ := bindParamList_rel hvs (envRel_nil ρ) hb
    have hf' : progO.decls.find? (·.name == fn) = some (runDecl d) := by
      rw [hDecls]; exact find_runDecl hf
    refine .callInternal hm' hf' hb' (ihb H hK hEc trivial (boxInv_nil _)) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    exact OmniEval.mono (ihk v hR' hq H' (hK.mono hext)
      (envRel_bind' dst hv (envRel_mono hext (fun _ hm => hm) hE)) (djpsRel_mono hext hJ)
      (boxInv_forget hB dst v)) (fun _ _ hq => liftD_mono hext hq)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    have hf' : progO.decls.find? (·.name == fn) = none := by
      rw [hDecls]; exact find_runDecl_none hf
    rw [← hExtEq] at hx
    refine .callExtern hm' hf' (hXD fn argVals ws h hO ρ Qmid hx H hK hvs) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    exact OmniEval.mono (ihk v hR' hq H' (hK.mono hext)
      (envRel_bind' dst hv (envRel_mono hext (fun _ hm => hm) hE)) (djpsRel_mono hext hJ)
      (boxInv_forget hB dst v)) (fun _ _ hq => liftD_mono hext hq)
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    obtain ⟨sw, hl', hsv⟩ := envRel_lookup hE (hnil scrut) hl
    obtain ⟨envO', br', hmc', hor⟩ := matchCases_look H.look hE hsv
      (fun a a' => a' = perceusAlt ov a ∧ a ∈ alts)
      (fun c c' => c' = perceusCode ov c ∧ default? = some c) (dO := perceusOpt ov default?)
      (altsRel_perceus ov alts) (fun c hc => ⟨perceusCode ov c, by rw [hc]; rfl, rfl, hc⟩) hmc
    refine .cases hl' hmc' ?_
    rcases hor with ⟨a, a', -, ⟨rfl, -⟩, rfl, rfl, hE', hle⟩ | ⟨⟨rfl, -⟩, hE', rfl⟩
    · rw [altBody_perceusAlt]
      exact ih H hK hE' hJ (boxInv_alt hB a hle)
    · exact ih H hK hE' hJ hB
  | @jp env jps h id params body k Q _ ih =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    exact .jp (ih H hK hE ⟨⟨rfl, rfl, hJ, hE, ov, rfl, hB⟩, djpsRel_filter id hJ⟩ hB)
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro ρ hO envO jpsO ov H hK hE hJ _
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    obtain ⟨⟨i', ps', capO, cjO, bO⟩, hf', hrel⟩ := djpsRel_find id hJ hf
    simp only [DJPRel] at hrel
    obtain ⟨rfl, rfl, hJc, hEc, ovb, rfl, hBb⟩ := hrel
    obtain ⟨envO', hb', hE'⟩ := bindParamList_rel hvs hEc hb
    exact .jmp hm' hf' hb' (ih H hK hE' ⟨⟨rfl, rfl, hJc, hEc, ovb, rfl, hBb⟩, djpsRel_filter id hJc⟩
      (boxInv_params hBb hb))
  | @guardTrue env jps h cond fast refFallback Q hg _ ih =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    exact .guardTrue (evalGuard_drel H hE cond hg) (ih H hK hE hJ hB)
  | @guardFalse env jps h cond fast refFallback Q hg _ ih =>
    intro ρ hO envO jpsO ov H hK hE hJ hB
    exact .guardFalse (evalGuard_drel H hE cond hg) (ih H hK hE hJ hB)

/-- **The Perceus simulation** with reuse, for every program. -/
theorem perceus_dsim {progR progO : ProgEnv} (hDecls : progO.decls = progR.decls.map runDecl)
    (hExtEq : progO.extCall = progR.extCall) (hX : ExtRename 0 progO) (hXD : ExtDead progO)
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval progR envR jpsR hR c Q) :
    ∀ {ρ : AMap} {hO : Heap} {envO : VarEnv} {jpsO : JPEnv} {ov : Boxes},
      DRel ρ hR hO → EnvRel ρ [] envR envO → DJpsRel PercBody ρ jpsR jpsO → BoxInv ov envR →
      OmniEval progO envO jpsO hO (perceusCode ov c) (LiftD ρ Q) :=
  fun H => perceus_dsimFrom hDecls hExtEq hX (hXD.from 0) hEv H (keeps_zero _)

end LeanNative.Proofs.Passes.DeadRel
