import LeanNative.Proofs.Lowering.LowerJPDag

/-!
# Blocks and join points of lowered code, for any class of code (`RtBlocks`)

`LowerJPBlocks` and `LowerJPDag` prove the shape of lowered code (unique labels, one incoming edge per
predecessor, each used join point elaborated once) for the scalar fragment `jCode`. Here the same facts
hold for every class `F : Code → Prop` whose code lowers by well-formed steps (`CfgOK F rt`). `CFGStep` also
says that the first new block starts with the instructions that were pending (`acc`).
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Lowering.LowerSim

/-- Well-formedness of `st.allJps` during lowering: ids are the positions, and every body is in `F`. -/
def JPTblG (F : Code → Prop) (st : LowerState) : Prop :=
  st.allJps.map (·.uid) = List.range st.nextJpUid ∧
  ∀ info ∈ st.allJps, hasNoDupNat (info.params.map (·.id)) = true ∧ F info.body

/-- What lowering one piece of code does to the state: counters grow, blocks `X` are appended, the first
of them has label `lbl` and starts with `acc`. -/
def StepG (F : Code → Prop) (lbl : String) (acc : List LLVMInstr) (st st' : LowerState) : Prop :=
  st.nextTmp ≤ st'.nextTmp ∧ st.nextBlk ≤ st'.nextBlk ∧ st.nextJpUid ≤ st'.nextJpUid ∧
  st'.localSigs = st.localSigs ∧ st'.externSigs = st.externSigs ∧
  JPTblG F st' ∧
  (∀ info ∈ st.allJps, ∃ info' ∈ st'.allJps,
    JPCoreEq info' info ∧ info'.elaborated = info.elaborated) ∧
  (∀ info' ∈ st'.allJps, st.nextJpUid ≤ info'.uid → info'.elaborated = false) ∧
  ∃ X, st'.blocks = st.blocks ++ X ∧
    (∀ b ∈ X, b.phis = []) ∧
    ((∀ n, lbl = blkLabel n → n < st.nextBlk) → LP X lbl st.nextBlk st'.nextBlk) ∧
    (∀ u, ∃ Δ, incomingOf st'.allJps u = incomingOf st.allJps u ++ Δ ∧
      List.Sublist (Δ.map Prod.fst) (X.map (·.label))) ∧
    ∃ b X' rest, X = b :: X' ∧ b.label = lbl ∧ b.body = acc ++ rest

/-- The class `F` lowers by well-formed steps. -/
def CfgOK (F : Code → Prop) (rt : LLVMType) : Prop :=
  ∀ fuel lbl acc st c st', JPTblG F st → F c →
    lowerCodeCFG rt fuel lbl [] acc st c = some st' → StepG F lbl acc st st'

theorem StepG.of_sameJps {F : Code → Prop} {lbl acc} {st st1 st' : LowerState}
    (h1 : st.nextTmp ≤ st1.nextTmp) (hb : st1.blocks = st.blocks) (hj : st1.allJps = st.allJps)
    (hnb : st1.nextBlk = st.nextBlk) (hnj : st1.nextJpUid = st.nextJpUid)
    (hl : st1.localSigs = st.localSigs) (hx : st1.externSigs = st.externSigs)
    {ins : List LLVMInstr} (hs : StepG F lbl (acc ++ ins) st1 st') : StepG F lbl acc st st' := by
  obtain ⟨t1, b1, j1, ls1, es1, htbl, hold, hnew, X, hX, hph, hLP, hinc, b0, X0, r0, e0, l0, d0⟩ := hs
  refine ⟨Nat.le_trans h1 t1, hnb ▸ b1, hnj ▸ j1, ls1.trans hl, es1.trans hx, htbl, ?_, ?_,
    X, hb ▸ hX, hph, hnb ▸ hLP, ?_, b0, X0, ins ++ r0, e0, l0,
    by rw [d0, List.append_assoc]⟩
  · intro info hi
    exact hold info (hj ▸ hi)
  · intro info' hi' hu
    exact hnew info' hi' (hnj ▸ hu)
  · intro u
    simpa [hj] using hinc u

private theorem find_uid_map_preserve {jps : List JPInfo} (f : JPInfo → JPInfo)
    (hf : ∀ j ∈ jps, (f j).uid = j.uid) (u : Nat) :
    (jps.map f).find? (·.uid == u) = (jps.find? (·.uid == u)).map f := by
  induction jps with
  | nil => rfl
  | cons j js ih =>
    have h1 := hf j (by simp)
    by_cases he : (j.uid == u) = true
    · have he' : ((f j).uid == u) = true := by rw [h1]; exact he
      simp [List.find?, he, he']
    · have he0 : (j.uid == u) = false := Bool.eq_false_iff.2 he
      have he' : ((f j).uid == u) = false := by rw [h1]; exact he0
      simp [List.find?, he0, he', ih (fun x hx => hf x (by simp [hx]))]

theorem registerJP_step {F : Code → Prop} {st st1 : LowerState} {id : JoinPointId} {ps : List Param} {body : Code}
    (htbl : JPTblG F st) (hbody : F body)
    (hr : st.registerJP id ps body = some st1) :
    JPTblG F st1 ∧ st1.nextTmp = st.nextTmp ∧ st1.blocks = st.blocks ∧
    st1.nextBlk = st.nextBlk ∧ st1.nextJpUid = st.nextJpUid + 1 ∧
    st1.localSigs = st.localSigs ∧ st1.externSigs = st.externSigs ∧
    (∀ info ∈ st.allJps, ∃ info' ∈ st1.allJps,
      JPCoreEq info' info ∧ info'.elaborated = info.elaborated) ∧
    (∀ info' ∈ st1.allJps, st.nextJpUid ≤ info'.uid → info'.elaborated = false) ∧
    (∀ u, incomingOf st1.allJps u = incomingOf st.allJps u) := by
  unfold LowerState.registerJP at hr
  split at hr
  · simp at hr
  · rename_i hnd
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hnd
    simp only [Option.some.injEq] at hr
    subst hr
    refine ⟨⟨?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [List.map_append, htbl.1, List.range_succ]
    · intro info hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact htbl.2 info hi
      · exact ⟨hnd, hbody⟩
    · intro info hi
      exact ⟨info, List.mem_append_left _ hi, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · intro info' hi' hu
      simp only [List.mem_append, List.mem_singleton] at hi'
      rcases hi' with hi' | rfl
      · have hlt := (find_uid_of_mem htbl.1 hi').2
        omega
      · rfl
    · intro u
      unfold incomingOf
      by_cases hu : u < st.nextJpUid
      · obtain ⟨x, hx⟩ : ∃ x, st.allJps.find? (·.uid == u) = some x := by
          have hmem : u ∈ st.allJps.map (·.uid) := by rw [htbl.1]; exact List.mem_range.2 hu
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hmem
          exact ⟨y, (find_uid_of_mem htbl.1 hy).1⟩
        rw [List.find?_append, hx]; rfl
      · have hnone := find_uid_none_ge htbl.1 (Nat.not_lt.1 hu)
        rw [List.find?_append, hnone]
        simp only [Option.none_or, List.find?_singleton]
        by_cases he : (st.nextJpUid == u) = true <;> simp [he]

theorem recordJump_step {F : Code → Prop} {st st1 : LowerState} {id : JoinPointId} {lbl targetLbl : BlockLabel}
    {acc : List LLVMInstr} {args : List VarId} (htbl : JPTblG F st)
    (hr : st.recordJump id lbl args = some (targetLbl, st1)) :
    StepG F lbl acc st (st1.addBlock { label := lbl, phis := [], body := acc, term := .br targetLbl }) := by
  unfold LowerState.recordJump at hr
  simp only [bind, Option.bind] at hr
  cases ha : st.activeJps.find? (·.1 == id) with
  | none => simp [ha] at hr
  | some pair =>
    obtain ⟨orig, targetUid⟩ := pair
    simp only [ha] at hr
    cases hf : st.allJps.find? (·.uid == targetUid) with
    | none => simp [hf] at hr
    | some info =>
      simp only [hf] at hr
      split at hr
      · simp at hr
      · split at hr
        · simp at hr
        · rename_i argOps hmap
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          let markBackedge : Bool := st.countdownUid == some targetUid
          let upd := fun j : JPInfo =>
            if j.uid == targetUid then
              { j with
                incoming := j.incoming ++ [(lbl, argOps)]
                backedge := if markBackedge then j.backedge ++ [lbl] else j.backedge }
            else j
          have huid : ∀ j ∈ st.allJps, (upd j).uid = j.uid := by
            intro j _; dsimp only [upd]; split <;> rfl
          have htbl' : JPTblG F
              ({ st with allJps := st.allJps.map upd }.addBlock
                { label := lbl, phis := [], body := acc, term := .br (jpLabel targetUid) }) := by
            refine ⟨?_, ?_⟩
            · simp only [LowerState.addBlock]
              rw [List.map_map]
              have : (List.map ((fun x : JPInfo => x.uid) ∘ upd) st.allJps) = st.allJps.map (·.uid) :=
                List.map_congr_left huid
              exact this.trans htbl.1
            · intro info' hi'
              simp only [LowerState.addBlock, List.mem_map] at hi'
              obtain ⟨j, hj, rfl⟩ := hi'
              have hjok := htbl.2 j hj
              dsimp only [upd]
              split <;> exact hjok
          refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl, htbl', ?_, ?_,
            [{ label := lbl, phis := [], body := acc, term := .br (jpLabel targetUid) }],
            rfl, by simp, fun _ => LP_one _ _ _, ?_, _, [], [], rfl, rfl, by simp⟩
          · intro j hj
            refine ⟨upd j, List.mem_map_of_mem hj, ?_, ?_⟩
            · dsimp only [upd]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · dsimp only [upd]; split <;> rfl
          · intro info' hi' hu
            simp only [LowerState.addBlock, List.mem_map] at hi'
            obtain ⟨j, hj, rfl⟩ := hi'
            rw [huid j hj] at hu
            have hlt := (find_uid_of_mem htbl.1 hj).2
            omega
          · intro u
            simp only [LowerState.addBlock, incomingOf]
            rw [find_uid_map_preserve upd huid u]
            cases hfu : st.allJps.find? (·.uid == u) with
            | none =>
              exact ⟨[], by simp, List.nil_sublist _⟩
            | some ju =>
              dsimp only [Option.map, upd]
              split
              · exact ⟨[(lbl, argOps)], rfl, by simp⟩
              · exact ⟨[], by simp, List.nil_sublist _⟩

/-- Compose two consecutive `StepG`s across a two-way branch (`guard` or `cases` compare block). -/
theorem StepG.branch2 {F : Code → Prop} {lbl acc} {st st1 s4 s5 s6 st' : LowerState}
    (b0 : LLVMBlock) (hb0 : b0.label = lbl) (hph0 : b0.phis = [])
    {ins : List LLVMInstr} (hbd0 : b0.body = acc ++ ins)
    (ht1 : st.nextTmp ≤ st1.nextTmp) (hb1 : st1.blocks = st.blocks)
    (hj1 : st1.allJps = st.allJps) (hnb1 : st1.nextBlk = st.nextBlk)
    (hnj1 : st1.nextJpUid = st.nextJpUid) (hl1 : st1.localSigs = st.localSigs)
    (hx1 : st1.externSigs = st.externSigs)
    (hb4 : s4.blocks = st1.blocks ++ [b0]) (hj4 : s4.allJps = st1.allJps)
    (hnb4 : s4.nextBlk = st1.nextBlk + 2) (hnj4 : s4.nextJpUid = st1.nextJpUid)
    (ht4 : st1.nextTmp ≤ s4.nextTmp) (hl4 : s4.localSigs = st1.localSigs)
    (hx4 : s4.externSigs = st1.externSigs)
    (hs5 : StepG F (blkLabel st1.nextBlk) [] s4 s5)
    (hb6 : s6.blocks = s5.blocks) (hj6 : s6.allJps = s5.allJps)
    (hnb6 : s6.nextBlk = s5.nextBlk) (hnj6 : s6.nextJpUid = s5.nextJpUid)
    (ht6 : s5.nextTmp ≤ s6.nextTmp) (hl6 : s6.localSigs = s5.localSigs)
    (hx6 : s6.externSigs = s5.externSigs)
    (hs6 : StepG F (blkLabel (st1.nextBlk + 1)) [] s6 st') :
    StepG F lbl acc st st' := by
  obtain ⟨t5, nb5, nj5, ls5, es5, htbl5, hold5, hnew5, X1, hX1, hph1, hLP1, hinc1, -⟩ := hs5
  obtain ⟨t6, nb6, nj6, ls6, es6, htbl6, hold6, hnew6, X2, hX2, hph2, hLP2, hinc2, -⟩ := hs6
  refine ⟨by omega, by omega, by omega,
    ls6.trans (hl6.trans (ls5.trans (hl4.trans hl1))),
    es6.trans (hx6.trans (es5.trans (hx4.trans hx1))),
    htbl6, ?_, ?_, b0 :: (X1 ++ X2), ?_, ?_, ?_, ?_, b0, _, ins, rfl, hb0, hbd0⟩
  · intro info hi
    obtain ⟨i5, hi5, hc5, he5⟩ := hold5 info (hj4 ▸ hj1 ▸ hi)
    obtain ⟨i6, hi6, hc6, he6⟩ := hold6 i5 (hj6 ▸ hi5)
    exact ⟨i6, hi6, hc6.trans hc5, he6.trans he5⟩
  · intro info' hi' hu
    by_cases hmid : s5.nextJpUid ≤ info'.uid
    · exact hnew6 info' hi' (hnj6 ▸ hmid)
    · have hlt : info'.uid < s5.nextJpUid := Nat.not_le.1 hmid
      have hmem5 : info'.uid ∈ s5.allJps.map (·.uid) := by
        rw [htbl5.1]; exact List.mem_range.2 hlt
      obtain ⟨i5, hi5, huid5⟩ := List.mem_map.1 hmem5
      obtain ⟨i6, hi6, hc6, he6⟩ := hold6 i5 (hj6 ▸ hi5)
      have heq : i6 = info' := eq_of_mem_uid htbl6.1 hi6 hi' (hc6.1.trans huid5)
      subst heq
      rw [he6]
      exact hnew5 i5 hi5 (by omega)
  · rw [hX2, hb6, hX1, hb4, hb1]
    simp [List.append_assoc]
  · intro b hb
    simp only [List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | hb | hb
    · exact hph0
    · exact hph1 b hb
    · exact hph2 b hb
  · intro H
    have p1 : LP X1 (blkLabel st.nextBlk) (st.nextBlk + 2) s5.nextBlk := by
      have := hLP1 (fun n hn => by have := blkLabel_inj hn; omega)
      simpa [hnb4, hnb1] using this
    have p2 : LP X2 (blkLabel (st.nextBlk + 1)) s5.nextBlk st'.nextBlk := by
      have := hLP2 (fun n hn => by have := blkLabel_inj hn; omega)
      simpa [hnb6, hnb1] using this
    exact LP_combine b0 hb0 H p1 p2 (by omega) (hnb6 ▸ nb6)
  · intro u
    obtain ⟨Δ1, e1, s1⟩ := hinc1 u
    obtain ⟨Δ2, e2, s2⟩ := hinc2 u
    rw [hj6] at e2
    rw [hj4, hj1] at e1
    refine ⟨Δ1 ++ Δ2, by rw [e2, e1, List.append_assoc], ?_⟩
    rw [List.map_cons, List.map_append, List.map_append]
    exact List.Sublist.cons _ (List.Sublist.append s1 s2)

/-- State invariant preserved from `"entry"` lowering through every `drainDeferredJPs` iteration. -/
def WFG (F : Code → Prop) (st : LowerState) : Prop :=
  JPTblG F st ∧
  (∀ b ∈ st.blocks, b.phis = []) ∧
  (st.blocks.map (·.label)).Nodup ∧
  (∀ b ∈ st.blocks, b.label = "entry" ∨
    (∃ n, n < st.nextBlk ∧ b.label = blkLabel n) ∨
    (∃ info ∈ st.allJps, info.elaborated = true ∧ b.label = jpLabel info.uid)) ∧
  (∀ u, List.Sublist ((incomingOf st.allJps u).map Prod.fst) (st.blocks.map (·.label)))

/-- Exact `stBody` state built by `drainDeferredJPs` when elaborating `info`. -/
theorem drain_step_wf {F : Code → Prop} {rt codeFuel} (HF : CfgOK F rt) {st stAfter : LowerState} {info : JPInfo}
    (hwf : WFG F st)
    (hfind : st.allJps.find? (fun i => !i.incoming.isEmpty && !i.elaborated) = some info)
    (hl : lowerCodeCFG rt codeFuel (jpLabel info.uid) [] [] (jpBodySt st info) info.body = some stAfter) :
    WFG F stAfter ∧
    st.nextTmp ≤ stAfter.nextTmp ∧ st.nextBlk ≤ stAfter.nextBlk ∧ st.nextJpUid ≤ stAfter.nextJpUid ∧
    stAfter.localSigs = st.localSigs ∧ stAfter.externSigs = st.externSigs ∧
    (∀ j ∈ st.allJps, ∃ j' ∈ stAfter.allJps, JPCoreEq j' j ∧
      j'.elaborated = (if j.uid == info.uid then true else j.elaborated)) ∧
    (∀ j' ∈ stAfter.allJps, st.nextJpUid ≤ j'.uid → j'.elaborated = false) := by
  obtain ⟨htbl, hph, hnd, hkind, hsub⟩ := hwf
  have himem : info ∈ st.allJps := List.mem_of_find?_eq_some hfind
  have hielab : info.elaborated = false := by
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact hp.2
  obtain ⟨_, hbody⟩ := htbl.2 info himem
  let mark := fun j : JPInfo => if j.uid == info.uid then { j with elaborated := true } else j
  have hmuid : ∀ j ∈ st.allJps, (mark j).uid = j.uid := by
    intro j _; dsimp only [mark]; split <;> rfl
  have fp := jpParamsFold_pres info.uid info.params
    { st with allJps := st.allJps.map mark, varTys := info.capVars, varOps := info.capOps,
              activeJps := info.capActiveJps,
              countdownUid := countdownWatch st.fastArmUid info }
  have htblB : JPTblG F (jpBodySt st info) := by
    refine ⟨?_, ?_⟩
    · show (jpBodySt st info).allJps.map (·.uid) = List.range (jpBodySt st info).nextJpUid
      have e1 : (jpBodySt st info).allJps = st.allJps.map mark := fp.1
      have e2 : (jpBodySt st info).nextJpUid = st.nextJpUid := fp.2.2.2.2.1
      rw [e1, e2, List.map_map]
      have : List.map ((fun x : JPInfo => x.uid) ∘ mark) st.allJps = st.allJps.map (·.uid) :=
        List.map_congr_left hmuid
      exact this.trans htbl.1
    · intro j' hj'
      rw [show (jpBodySt st info).allJps = st.allJps.map mark from fp.1] at hj'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
      have hjok := htbl.2 j hj
      dsimp only [mark]; split <;> exact hjok
  have hs := HF codeFuel (jpLabel info.uid) [] (jpBodySt st info) info.body
    stAfter htblB hbody hl
  obtain ⟨t1, nb1, nj1, ls1, es1, htblA, holdA, hnewA, X, hX, hphX, hLPA, hincA, -⟩ := hs
  have hbt : (jpBodySt st info).nextTmp = st.nextTmp := fp.2.2.1
  have hbnb : (jpBodySt st info).nextBlk = st.nextBlk := fp.2.2.2.1
  have hbnj : (jpBodySt st info).nextJpUid = st.nextJpUid := fp.2.2.2.2.1
  have hbls : (jpBodySt st info).localSigs = st.localSigs := fp.2.2.2.2.2.1
  have hbes : (jpBodySt st info).externSigs = st.externSigs := fp.2.2.2.2.2.2
  have hbb : (jpBodySt st info).blocks = st.blocks := fp.2.1
  have hbj : (jpBodySt st info).allJps = st.allJps.map mark := fp.1
  rw [hbt] at t1
  rw [hbnb] at nb1 hLPA
  rw [hbnj] at nj1 hnewA
  rw [hbls] at ls1
  rw [hbes] at es1
  rw [hbb] at hX
  have hLP : LP X (jpLabel info.uid) st.nextBlk stAfter.nextBlk :=
    hLPA (fun n hn => absurd hn.symm (blkLabel_ne_jpLabel n info.uid))
  have holdM : ∀ j ∈ st.allJps, ∃ j' ∈ stAfter.allJps, JPCoreEq j' j ∧
      j'.elaborated = (if j.uid == info.uid then true else j.elaborated) := by
    intro j hj
    have hmj : mark j ∈ (jpBodySt st info).allJps := by
      rw [hbj]; exact List.mem_map_of_mem hj
    obtain ⟨j', hj', hc', he'⟩ := holdA (mark j) hmj
    refine ⟨j', hj', hc'.trans ?_, he'.trans ?_⟩
    · dsimp only [mark]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [mark]; split <;> simp
  refine ⟨⟨htblA, ?_, ?_, ?_, ?_⟩, t1, nb1, nj1, ls1, es1, holdM, hnewA⟩
  · intro b hb
    rw [hX] at hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hph b hb
    · exact hphX b hb
  · rw [hX, List.map_append, List.nodup_append]
    refine ⟨hnd, hLP.1, ?_⟩
    intro a ha c hc hac
    obtain ⟨b1, hb1, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.1 hc
    rcases hLP.2 b2 hb2 with hjp2 | ⟨n2, hn2, hlo2, -⟩
    · rcases hkind b1 hb1 with hent1 | ⟨n1, -, hblk1⟩ | ⟨i1, hi1, hel1, hjp1⟩
      · exact entry_ne_jpLabel info.uid (hent1.symm.trans (hac.trans hjp2))
      · exact blkLabel_ne_jpLabel n1 info.uid (hblk1.symm.trans (hac.trans hjp2))
      · have huid : i1.uid = info.uid := jpLabel_inj (hjp1.symm.trans (hac.trans hjp2))
        have heq := eq_of_mem_uid htbl.1 hi1 himem huid
        subst heq
        rw [hielab] at hel1
        cases hel1
    · rcases hkind b1 hb1 with hent1 | ⟨n1, hlt1, hblk1⟩ | ⟨i1, -, -, hjp1⟩
      · exact entry_ne n2 (hent1.symm.trans (hac.trans hn2))
      · have := blkLabel_inj (hblk1.symm.trans (hac.trans hn2))
        omega
      · exact blkLabel_ne_jpLabel n2 i1.uid (hn2.symm.trans (hac.symm.trans hjp1))
  · intro b hb
    rw [hX] at hb
    rcases List.mem_append.1 hb with hb | hb
    · rcases hkind b hb with hent | ⟨n, hlt, hblk⟩ | ⟨i1, hi1, hel1, hjp1⟩
      · exact Or.inl hent
      · exact Or.inr (Or.inl ⟨n, by omega, hblk⟩)
      · obtain ⟨j1, hj1, hc1, he1⟩ := holdM i1 hi1
        refine Or.inr (Or.inr ⟨j1, hj1, ?_, hc1.1.symm ▸ hjp1⟩)
        rw [he1, hel1]; split <;> rfl
    · rcases hLP.2 b hb with hjp | ⟨n, hn, _, hhi⟩
      · obtain ⟨j0, hj0, hc0, he0⟩ := holdM info himem
        simp only [beq_self_eq_true, ite_true] at he0
        exact Or.inr (Or.inr ⟨j0, hj0, he0, hc0.1.symm ▸ hjp⟩)
      · exact Or.inr (Or.inl ⟨n, hhi, hn⟩)
  · intro u
    obtain ⟨Δ, e, s⟩ := hincA u
    have hincM : incomingOf (jpBodySt st info).allJps u = incomingOf st.allJps u := by
      rw [hbj]
      unfold incomingOf
      rw [find_uid_map_preserve mark hmuid u]
      cases st.allJps.find? (·.uid == u) with
      | none => rfl
      | some j => simp only [Option.map_some]; dsimp only [mark]; split <;> rfl
    rw [hincM] at e
    rw [e, hX, List.map_append, List.map_append]
    exact List.Sublist.append (hsub u) s

theorem drain_inv {F : Code → Prop} {rt codeFuel} (HF : CfgOK F rt) :
    ∀ budget {st st2 : LowerState},
      WFG F st →
      drainDeferredJPs rt budget codeFuel st = some st2 →
      WFG F st2 ∧
      st.nextTmp ≤ st2.nextTmp ∧ st.nextBlk ≤ st2.nextBlk ∧ st.nextJpUid ≤ st2.nextJpUid ∧
      st2.localSigs = st.localSigs ∧ st2.externSigs = st.externSigs ∧
      (∀ j ∈ st.allJps, ∃ j2 ∈ st2.allJps, JPCoreEq j2 j ∧
        (j.elaborated = true → j2.elaborated = true)) ∧
      (∀ j2 ∈ st2.allJps, j2.incoming.isEmpty = false → j2.elaborated = true)
  | 0, _, _, _, hd => by simp [drainDeferredJPs] at hd
  | budget + 1, st, st2, hwf, hd => by
    unfold drainDeferredJPs at hd
    cases hfind : st.allJps.find? (fun i => !i.incoming.isEmpty && !i.elaborated) with
    | none =>
      simp only [hfind, Option.some.injEq] at hd
      subst hd
      refine ⟨hwf, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl,
        fun j hj => ⟨j, hj, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, id⟩, ?_⟩
      intro j2 hj2 hne
      have hnone := List.find?_eq_none.1 hfind j2 hj2
      cases hj2e : j2.elaborated
      · simp [hj2e] at hnone
        rw [hnone] at hne
        cases hne
      · rfl
    | some info =>
      simp only [hfind, List.forIn_pure_yield_eq_foldl] at hd
      simp only [pure, bind, Option.bind] at hd
      have hbodyEq :
          List.foldl (fun (b : LowerState) (a : Param) =>
            b.bindVar a.id a.ty (.reg (jpPhiReg info.uid a.id)))
            { st with
              allJps := List.map (fun j => if j.uid == info.uid then { j with elaborated := true } else j) st.allJps
              varTys := info.capVars, varOps := info.capOps, activeJps := info.capActiveJps
              countdownUid := countdownWatch st.fastArmUid info }
            info.params = jpBodySt st info := rfl
      rw [hbodyEq] at hd
      cases hl : lowerCodeCFG rt codeFuel (jpLabel info.uid) [] [] (jpBodySt st info) info.body with
      | none => rw [hl] at hd; cases hd
      | some stAfter =>
        rw [hl] at hd
        dsimp only at hd
        obtain ⟨hwfA, tA, nbA, njA, lsA, esA, holdA, _⟩ := drain_step_wf HF hwf hfind hl
        obtain ⟨hwf2, t2, nb2, nj2, ls2, es2, hold2, hall2⟩ := drain_inv HF budget hwfA hd
        refine ⟨hwf2, Nat.le_trans tA t2, Nat.le_trans nbA nb2, Nat.le_trans njA nj2,
          ls2.trans lsA, es2.trans esA, ?_, hall2⟩
        intro j hj
        obtain ⟨jA, hjA, hcA, heA⟩ := holdA j hj
        obtain ⟨j2, hj2, hc2, he2⟩ := hold2 jA hjA
        refine ⟨j2, hj2, hc2.trans hcA, fun hje => he2 ?_⟩
        rw [heA, hje]; split <;> rfl

/-- Any unelaborated `info ∈ st.allJps` that ends up with non-empty `incoming` in `st2` was
    elaborated at an exact intermediate step `stD` of `drainDeferredJPs`. -/
theorem drain_elaborates_of_false {F : Code → Prop} {rt codeFuel} (HF : CfgOK F rt) :
    ∀ budget {st st2 : LowerState} {info : JPInfo},
      WFG F st →
      drainDeferredJPs rt budget codeFuel st = some st2 →
      info ∈ st.allJps → info.elaborated = false →
      (incomingOf st2.allJps info.uid).isEmpty = false →
      ∃ remBudget stD infoD stAfter,
        WFG F stD ∧
        st.nextTmp ≤ stD.nextTmp ∧ st.nextJpUid ≤ stD.nextJpUid ∧
        stD.localSigs = st.localSigs ∧ stD.externSigs = st.externSigs ∧
        JPCoreEq infoD info ∧
        lowerCodeCFG rt codeFuel (jpLabel info.uid) [] [] (jpBodySt stD infoD) info.body = some stAfter ∧
        WFG F stAfter ∧
        drainDeferredJPs rt remBudget codeFuel stAfter = some st2
  | 0, _, _, _, _, hd, _, _, _ => by simp [drainDeferredJPs] at hd
  | budget + 1, st, st2, info, hwf, hd, himem, hifalse, hne2 => by
    unfold drainDeferredJPs at hd
    cases hfind : st.allJps.find? (fun i => !i.incoming.isEmpty && !i.elaborated) with
    | none =>
      simp only [hfind, Option.some.injEq] at hd
      subst hd
      have hfu := (find_uid_of_mem hwf.1.1 himem).1
      simp only [incomingOf, hfu] at hne2
      have hnone := List.find?_eq_none.1 hfind info himem
      simp [hifalse] at hnone
      rw [hnone] at hne2
      cases hne2
    | some picked =>
      simp only [hfind, List.forIn_pure_yield_eq_foldl] at hd
      simp only [pure, bind, Option.bind] at hd
      have hbodyEq :
          List.foldl (fun (b : LowerState) (a : Param) =>
            b.bindVar a.id a.ty (.reg (jpPhiReg picked.uid a.id)))
            { st with
              allJps := List.map (fun j => if j.uid == picked.uid then { j with elaborated := true } else j) st.allJps
              varTys := picked.capVars, varOps := picked.capOps, activeJps := picked.capActiveJps
              countdownUid := countdownWatch st.fastArmUid picked }
            picked.params = jpBodySt st picked := rfl
      rw [hbodyEq] at hd
      cases hl : lowerCodeCFG rt codeFuel (jpLabel picked.uid) [] [] (jpBodySt st picked) picked.body with
      | none => rw [hl] at hd; cases hd
      | some stAfter =>
        rw [hl] at hd
        dsimp only at hd
        obtain ⟨hwfA, tA, _, njA, lsA, esA, holdA, _⟩ := drain_step_wf HF hwf hfind hl
        by_cases heqU : picked.uid = info.uid
        · have hpmem := List.mem_of_find?_eq_some hfind
          have hpeq : picked = info := eq_of_mem_uid hwf.1.1 hpmem himem heqU
          subst hpeq
          exact ⟨budget, st, picked, stAfter, hwf, Nat.le_refl _, Nat.le_refl _, rfl, rfl,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hl, hwfA, hd⟩
        · obtain ⟨infoA, hiA, hcA, heA⟩ := holdA info himem
          have hneB : (info.uid == picked.uid) = false :=
            Bool.eq_false_iff.2 (fun e => heqU (eq_of_beq e).symm)
          simp only [hneB, Bool.false_eq_true, ite_false, hifalse] at heA
          rw [← hcA.1] at hne2
          obtain ⟨remB, stD, infoD, stAfterD, hwfD, tD, njD, lsD, esD, hcD, hlD, hwfAD, hdD⟩ :=
            drain_elaborates_of_false HF budget hwfA hd hiA heA hne2
          refine ⟨remB, stD, infoD, stAfterD, hwfD, Nat.le_trans tA tD, Nat.le_trans njA njD,
            lsD.trans lsA, esD.trans esA, hcD.trans hcA, ?_, hwfAD, hdD⟩
          simpa [hcA.1, hcA.2.2.2.1] using hlD

/-! ## 4. `attachJPPhis` invariants, `LabelsNodup`, and `phi` resolution -/

/-- Exact `PhiNode` list built by `attachJPPhis` for an elaborated `JPInfo`. -/
private theorem attach_mapM_inv {jps : List JPInfo} :
    ∀ (bs out : List LLVMBlock),
      (bs.mapM fun blk =>
        match jps.find? (fun info => jpLabel info.uid == blk.label) with
        | none => some blk
        | some info =>
          if info.incoming.isEmpty then none
          else some { blk with phis := jpPhisOf info }) = some out →
      out.map (·.label) = bs.map (·.label) ∧
      (∀ b ∈ bs, (∀ u, b.label ≠ jpLabel u) → b ∈ out) ∧
      (∀ b ∈ bs, ∀ info, jps.find? (fun i => jpLabel i.uid == b.label) = some info →
        { b with phis := jpPhisOf info } ∈ out)
  | [], out, h => by
    simp at h; subst h; exact ⟨rfl, by simp, by simp⟩
  | b :: bs, out, h => by
    rw [List.mapM_cons] at h
    cases hf : jps.find? (fun info => jpLabel info.uid == b.label) with
    | none =>
      simp only [hf, bind, Option.bind] at h
      split at h
      · simp at h
      · rename_i rest hm
        simp only [pure, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2, h3⟩ := attach_mapM_inv bs rest hm
        refine ⟨by simp [h1], ?_, ?_⟩
        · intro x hx hno
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (h2 x hx hno)
        · intro x hx info hfi
          rcases List.mem_cons.1 hx with rfl | hx
          · rw [hf] at hfi; cases hfi
          · exact List.mem_cons_of_mem _ (h3 x hx info hfi)
    | some info =>
      by_cases hinc : info.incoming.isEmpty = true
      · simp only [hf, hinc, ite_true, bind, Option.bind] at h
        cases h
      · have hincF : info.incoming.isEmpty = false := Bool.eq_false_iff.2 hinc
        simp only [hf, hincF, Bool.false_eq_true, ite_false, bind, Option.bind] at h
        split at h
        · simp at h
        · rename_i rest hm
          simp only [pure, Option.some.injEq] at h
          subst h
          obtain ⟨h1, h2, h3⟩ := attach_mapM_inv bs rest hm
          refine ⟨by simp [h1], ?_, ?_⟩
          · intro x hx hno
            rcases List.mem_cons.1 hx with rfl | hx
            · have hbeq : (jpLabel info.uid == x.label) = true :=
                List.find?_some (p := fun i : JPInfo => jpLabel i.uid == x.label) hf
              have hlbl : jpLabel info.uid = x.label := eq_of_beq hbeq
              exact absurd hlbl.symm (hno info.uid)
            · exact List.mem_cons_of_mem _ (h2 x hx hno)
          · intro x hx info' hfi
            rcases List.mem_cons.1 hx with rfl | hx
            · rw [hf] at hfi
              cases hfi
              exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (h3 x hx info' hfi)

theorem attachJPPhis_inv {F : Code → Prop} {st2 : LowerState} {bs : List LLVMBlock}
    (hwf : WFG F st2) (ha : attachJPPhis st2 = some bs) :
    bs.map (·.label) = st2.blocks.map (·.label) ∧
    (bs.map (·.label)).Nodup ∧
    (∀ b ∈ st2.blocks, (∀ u, b.label ≠ jpLabel u) → b ∈ bs) ∧
    (∀ b ∈ st2.blocks, ∀ info ∈ st2.allJps, b.label = jpLabel info.uid →
      { b with phis := jpPhisOf info } ∈ bs ∧ (info.incoming.map Prod.fst).Nodup) := by
  have h12 := attach_mapM_inv (jps := st2.allJps) st2.blocks bs ha
  refine ⟨h12.1, h12.1 ▸ hwf.2.2.1, h12.2.1, ?_⟩
  intro b hb info him hlbl
  have hf : st2.allJps.find? (fun i => jpLabel i.uid == b.label) = some info := by
    rw [hlbl]; exact find_jpLabel_of_uid hwf.1.1 him
  have hfu := (find_uid_of_mem hwf.1.1 him).1
  have hsub := hwf.2.2.2.2 info.uid
  simp only [incomingOf, hfu] at hsub
  exact ⟨h12.2.2 b hb info hf, hwf.2.2.1.sublist hsub⟩

theorem entry_wf_of_cfg {F : Code → Prop} {st0 st1 : LowerState}
    (hb0 : st0.blocks = []) (hj0 : st0.allJps = [])
    (hnb0 : st0.nextBlk = 0) (hnj0 : st0.nextJpUid = 0)
    (hs : StepG F "entry" [] st0 st1) :
    WFG F st1 ∧ ∀ info ∈ st1.allJps, info.elaborated = false := by
  obtain ⟨_, _, _, _, _, htbl1, _, hnew1, X, hX, hph, hLP0, hinc1, -⟩ := hs
  rw [hb0, List.nil_append] at hX
  subst hX
  have hLP : LP st1.blocks "entry" 0 st1.nextBlk :=
    hnb0 ▸ hLP0 (fun n hn => absurd hn (entry_ne n))
  refine ⟨⟨htbl1, hph, hLP.1, ?_, ?_⟩, fun info hi => hnew1 info hi (by rw [hnj0]; exact Nat.zero_le _)⟩
  · intro b hb
    rcases hLP.2 b hb with hent | ⟨n, hn, _, hhi⟩
    · exact Or.inl hent
    · exact Or.inr (Or.inl ⟨n, hhi, hn⟩)
  · intro u
    obtain ⟨Δ, e, s⟩ := hinc1 u
    have h0 : incomingOf st0.allJps u = [] := by simp [incomingOf, hj0]
    rw [h0, List.nil_append] at e
    rw [e]
    exact s

theorem drain_mono_blocks_inc {F : Code → Prop} {rt codeFuel} (HF : CfgOK F rt) :
    ∀ budget {st st2 : LowerState},
      WFG F st →
      drainDeferredJPs rt budget codeFuel st = some st2 →
      (∀ b ∈ st.blocks, b ∈ st2.blocks) ∧
      (∀ u p, p ∈ incomingOf st.allJps u → p ∈ incomingOf st2.allJps u)
  | 0, _, _, _, hd => by simp [drainDeferredJPs] at hd
  | budget + 1, st, st2, hwf, hd => by
    unfold drainDeferredJPs at hd
    cases hfind : st.allJps.find? (fun i => !i.incoming.isEmpty && !i.elaborated) with
    | none =>
      simp only [hfind, Option.some.injEq] at hd
      subst hd
      exact ⟨fun _ h => h, fun _ _ h => h⟩
    | some info =>
      simp only [hfind, List.forIn_pure_yield_eq_foldl] at hd
      simp only [pure, bind, Option.bind] at hd
      have hbodyEq :
          List.foldl (fun (b : LowerState) (a : Param) =>
            b.bindVar a.id a.ty (.reg (jpPhiReg info.uid a.id)))
            { st with
              allJps := List.map (fun j => if j.uid == info.uid then { j with elaborated := true } else j) st.allJps
              varTys := info.capVars, varOps := info.capOps, activeJps := info.capActiveJps
              countdownUid := countdownWatch st.fastArmUid info }
            info.params = jpBodySt st info := rfl
      rw [hbodyEq] at hd
      cases hl : lowerCodeCFG rt codeFuel (jpLabel info.uid) [] [] (jpBodySt st info) info.body with
      | none => rw [hl] at hd; cases hd
      | some stAfter =>
        rw [hl] at hd
        dsimp only at hd
        obtain ⟨hwfA, _⟩ := drain_step_wf HF hwf hfind hl
        obtain ⟨sub2, inc2⟩ := drain_mono_blocks_inc HF budget hwfA hd
        have himem : info ∈ st.allJps := List.mem_of_find?_eq_some hfind
        obtain ⟨_, hbody⟩ := hwf.1.2 info himem
        let mark := fun j : JPInfo => if j.uid == info.uid then { j with elaborated := true } else j
        have hmuid : ∀ j ∈ st.allJps, (mark j).uid = j.uid := by
          intro j _; dsimp only [mark]; split <;> rfl
        have fp := jpParamsFold_pres info.uid info.params
          { st with allJps := st.allJps.map mark, varTys := info.capVars, varOps := info.capOps,
                    activeJps := info.capActiveJps,
                    countdownUid := countdownWatch st.fastArmUid info }
        have htblB : JPTblG F (jpBodySt st info) := by
          refine ⟨?_, ?_⟩
          · have e1 : (jpBodySt st info).allJps = st.allJps.map mark := fp.1
            have e2 : (jpBodySt st info).nextJpUid = st.nextJpUid := fp.2.2.2.2.1
            show (jpBodySt st info).allJps.map (·.uid) = List.range (jpBodySt st info).nextJpUid
            rw [e1, e2, List.map_map]
            have hmc : List.map ((fun x : JPInfo => x.uid) ∘ mark) st.allJps = st.allJps.map (·.uid) :=
              List.map_congr_left hmuid
            exact hmc.trans hwf.1.1
          · intro j' hj'
            rw [show (jpBodySt st info).allJps = st.allJps.map mark from fp.1] at hj'
            obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
            have hjok := hwf.1.2 j hj
            dsimp only [mark]; split <;> exact hjok
        obtain ⟨_, _, _, _, _, _, _, _, X, hX, _, _, hincA, -⟩ :=
          HF codeFuel (jpLabel info.uid) [] (jpBodySt st info) info.body
            stAfter htblB hbody hl
        have hbb : (jpBodySt st info).blocks = st.blocks := fp.2.1
        have hbj : (jpBodySt st info).allJps = st.allJps.map mark := fp.1
        rw [hbb] at hX
        refine ⟨fun b hb => sub2 b (by rw [hX]; exact List.mem_append_left _ hb), ?_⟩
        intro u p hp
        obtain ⟨Δ, e, _⟩ := hincA u
        have hincM : incomingOf (jpBodySt st info).allJps u = incomingOf st.allJps u := by
          rw [hbj]
          unfold incomingOf
          rw [find_uid_map_preserve mark hmuid u]
          cases st.allJps.find? (·.uid == u) with
          | none => rfl
          | some j => simp only [Option.map_some]; dsimp only [mark]; split <;> rfl
        rw [hincM] at e
        exact inc2 u p (by rw [e]; exact List.mem_append_left _ hp)

/-- Witness that intermediate lowering state `st'` flows monotonically into a `drainDeferredJPs`
    start state `stTop` producing `st2`. -/
def DrainsTo (F : Code → Prop) (rt : LLVMType) (codeFuel : Nat)
    (st' st2 : LowerState) : Prop :=
  ∃ stTop topB,
    st'.nextTmp ≤ stTop.nextTmp ∧ st'.nextJpUid ≤ stTop.nextJpUid ∧
    stTop.localSigs = st'.localSigs ∧ stTop.externSigs = st'.externSigs ∧
    (∀ b ∈ st'.blocks, b ∈ stTop.blocks) ∧
    (∀ u p, p ∈ incomingOf st'.allJps u → p ∈ incomingOf stTop.allJps u) ∧
    (∀ j ∈ st'.allJps, ∃ jT ∈ stTop.allJps, JPCoreEq jT j ∧ jT.elaborated = j.elaborated) ∧
    WFG F stTop ∧
    drainDeferredJPs rt topB codeFuel stTop = some st2

theorem DrainsTo.of_direct {F : Code → Prop} {rt codeFuel budget} {st' st2 : LowerState}
    (hwf : WFG F st')
    (hd : drainDeferredJPs rt budget codeFuel st' = some st2) :
    DrainsTo F rt codeFuel st' st2 :=
  ⟨st', budget, Nat.le_refl _, Nat.le_refl _, rfl, rfl, fun _ h => h, fun _ _ h => h,
   fun j hj => ⟨j, hj, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, hwf, hd⟩

theorem DrainsTo.of_cfgStep {F : Code → Prop} {rt codeFuel lbl acc} {sA sB st' st2 : LowerState}
    (hbEq : sB.blocks = sA.blocks) (hjEq : sB.allJps = sA.allJps)
    (htEq : sA.nextTmp ≤ sB.nextTmp) (hnjEq : sA.nextJpUid ≤ sB.nextJpUid)
    (hlsEq : sB.localSigs = sA.localSigs) (hesEq : sB.externSigs = sA.externSigs)
    (hs : StepG F lbl acc sB st')
    (htd : DrainsTo F rt codeFuel st' st2) :
    DrainsTo F rt codeFuel sA st2 := by
  obtain ⟨t1, _, nj1, ls1, es1, _, hold1, _, X, hX, _, _, hinc1, -⟩ := hs
  obtain ⟨stTop, topB, tT, njT, lsT, esT, subT, incT, holdT, hwfT, hdT⟩ := htd
  refine ⟨stTop, topB, by omega, by omega,
    lsT.trans (ls1.trans hlsEq), esT.trans (es1.trans hesEq),
    ?_, ?_, ?_, hwfT, hdT⟩
  · intro b hb
    exact subT b (by rw [hX, hbEq]; exact List.mem_append_left _ hb)
  · intro u p hp
    obtain ⟨Δ, e, _⟩ := hinc1 u
    rw [hjEq] at e
    exact incT u p (by rw [e]; exact List.mem_append_left _ hp)
  · intro j hj
    obtain ⟨j', hj', hc1, he1⟩ := hold1 j (hjEq ▸ hj)
    obtain ⟨jT, hjT, hcT, heT⟩ := holdT j' hj'
    exact ⟨jT, hjT, hcT.trans hc1, heT.trans he1⟩

theorem DrainsTo.sub_st2 {F : Code → Prop} {rt codeFuel} (HF : CfgOK F rt) {st' st2 : LowerState}
    (htd : DrainsTo F rt codeFuel st' st2) :
    (∀ b ∈ st'.blocks, b ∈ st2.blocks) ∧
    (∀ u p, p ∈ incomingOf st'.allJps u → p ∈ incomingOf st2.allJps u) ∧
    (∀ j ∈ st'.allJps, ∃ j2 ∈ st2.allJps, JPCoreEq j2 j) := by
  obtain ⟨stTop, topB, _, _, _, _, subT, incT, holdT, hwfT, hdT⟩ := htd
  obtain ⟨sub2, inc2⟩ := drain_mono_blocks_inc HF topB hwfT hdT
  obtain ⟨_, _, _, _, _, _, hold2, _⟩ := drain_inv HF topB hwfT hdT
  refine ⟨fun b hb => sub2 b (subT b hb), fun u p hp => inc2 u p (incT u p hp), ?_⟩
  intro j hj
  obtain ⟨jT, hjT, hcT, _⟩ := holdT j hj
  obtain ⟨j2, hj2, hc2, _⟩ := hold2 jT hjT
  exact ⟨j2, hj2, hc2.trans hcT⟩

/-! ## 2. Frame invariant `FrameInv` and instruction preservation -/


end LeanNative.Proofs.Lowering.RtSim
