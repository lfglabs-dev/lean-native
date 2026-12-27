import LeanNative.Proofs.Lowering.RtStep
import LeanNative.Proofs.Lowering.LowerCases

/-!
# Running the blocks of a lowered function (`RtExec`)

`Ends RR fn σ b G`: for every large enough call depth and block fuel, block `b` run from `σ` ends with one
result, and `G` holds of it. `Concl` says the same of the block that lowering opened at label `lbl`, after its
first instructions `acc`.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.HeapRename

def Ends (RR : Nat → RunCall) (fn : LLVMFn) (σ : ExecState) (b : LLVMBlock) (G : CalleeRes → Prop) : Prop :=
  ∃ out K, G out ∧ ∀ N, K ≤ N → ∀ k, K ≤ k → execBlockBy (RR N) fn k σ b = out

/-- The result of a run that stopped at a call without an answer. -/
abbrev stopped : CalleeRes := .ub "unmodeled external call"

theorem Ends.mono {RR fn σ b} {G G' : CalleeRes → Prop} (h : Ends RR fn σ b G) (hG : ∀ o, G o → G' o) :
    Ends RR fn σ b G' := by
  obtain ⟨o, K, h1, h2⟩ := h; exact ⟨o, K, hG _ h1, h2⟩

/-- Calls never hand back a `returned` outcome as an error, and so no instruction does. -/
theorem calls_not_returned (mod_ : LLVMModule) (oracle : Oracle) (N : Nat) (s d c r g a rv) :
    Calls mod_ oracle N s d c r g a ≠ .inl (.returned rv) := by
  cases N with
  | zero => simp only [Calls, runCallWith]; repeat' split
            all_goals simp
  | succ N => simp only [Calls, runCallWith]; repeat' split
              all_goals simp

theorem execInstrsBy_not_returned (mod_ : LLVMModule) (oracle : Oracle) (N : Nat) (rv) : ∀ (is : List LLVMInstr) (σ : ExecState),
    execInstrsBy (Calls mod_ oracle N) σ is ≠ .inl (.returned rv)
  | [], _ => by simp [execInstrsBy]
  | i :: is, σ => by
    have h : ∀ o, stepInstrBy (Calls mod_ oracle N) σ i = .inl o → o ≠ .returned rv := by
      intro o ho e
      subst e
      cases i with
      | call => exact calls_not_returned _ _ _ _ _ _ _ _ _ _ ho
      | _ => simp only [stepInstrBy, binResult, divOrRem, shiftResult, floatResult, gepResult] at ho; revert ho; repeat' split
             all_goals simp
    simp only [execInstrsBy]
    cases hs : stepInstrBy (Calls mod_ oracle N) σ i with
    | inl o => simpa using h o hs
    | inr σ' => exact execInstrsBy_not_returned mod_ oracle N rv is σ'

variable {mod_ : LLVMModule} {oracle : Oracle}

theorem Ends.step {Stop fn σ} {b : LLVMBlock} {ins rest P G} (hph : b.phis = []) (h : Step (Calls mod_ oracle) Stop σ ins P)
    (hG : Stop → G stopped) (hk : ∀ σ', P σ' → Ends (Calls mod_ oracle) fn σ' { b with body := rest } G) :
    Ends (Calls mod_ oracle) fn σ { b with body := ins ++ rest } G := by
  rcases h with ⟨σ', K1, h1, hp⟩ | ⟨hs, K1, h1⟩
  · obtain ⟨o, K2, hg, h2⟩ := hk σ' hp
    refine ⟨o, K1 + K2 + 1, hg, fun N hN k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [← h2 N (by omega) (k + 1) (by omega)]
    simp only [execBlockBy, hph, evalPhis, commitPhis, List.map_nil, List.foldl_nil]
    rw [RtSim.execInstrsBy_append, h1 N (by omega)]
    dsimp only
    cases he : execInstrsBy (Calls mod_ oracle N) σ' rest with
    | inr _ => rfl
    | inl o' => cases o' with
      | returned => exact absurd he (execInstrsBy_not_returned _ _ _ _ _ _)
      | ub => rfl
      | outOfFuel => rfl
  · refine ⟨stopped, K1 + 1, hG hs, fun N hN k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [execBlockBy, hph, evalPhis, commitPhis, List.map_nil, List.foldl_nil]
    rw [RtSim.execInstrsBy_append, h1 N (by omega)]

theorem Ends.ret {RR fn σ lbl ty op} {G : CalleeRes → Prop} (h : G (.returned (some (evalTypedOperand σ ty op)) σ.mem)) :
    Ends RR fn σ { label := lbl, phis := [], body := [], term := .ret (some (ty, op)) } G := by
  refine ⟨_, 1, h, fun N _ k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [execBlockBy, evalPhis, commitPhis, execInstrsBy]

theorem Ends.br {RR fn σ lbl t nb} {G : CalleeRes → Prop} (hf : findBlock fn t = some nb)
    (h : Ends RR fn { σ with prevBlock := some lbl } nb G) :
    Ends RR fn σ { label := lbl, phis := [], body := [], term := .br t } G := by
  obtain ⟨o, K, hg, h⟩ := h
  refine ⟨o, K + 1, hg, fun N hN k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [execBlockBy, evalPhis, commitPhis, execInstrsBy, hf, h N (by omega) k (by omega)]

theorem Ends.condBr {RR fn σ lbl c tL eL nb} {b : Bool} {G : CalleeRes → Prop}
    (hc : evalOperand σ c = .bits .i1 (if b then 1#1 else 0#1)) (hf : findBlock fn (if b then tL else eL) = some nb)
    (h : Ends RR fn { σ with prevBlock := some lbl } nb G) :
    Ends RR fn σ { label := lbl, phis := [], body := [], term := .condBr c tL eL } G := by
  obtain ⟨o, K, hg, h⟩ := h
  refine ⟨o, K + 1, hg, fun N hN k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  cases b <;> simp at hf hc <;>
    simp [execBlockBy, evalPhis, commitPhis, execInstrsBy, hc, hf, h N (by omega) k (by omega)]

/-- The phi nodes of a block, then the block without them. -/
theorem Ends.phis {RR fn σ} {b : LLVMBlock} {phis} {G : CalleeRes → Prop} (hb : b.phis = [])
    (h : Ends RR fn (commitPhis σ (evalPhis σ σ.prevBlock phis)) b G) : Ends RR fn σ { b with phis := phis } G := by
  obtain ⟨o, K, hg, h⟩ := h
  refine ⟨o, K + 1, hg, fun N hN k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [← h N (by omega) (k + 1) (by omega)]
  have e : commitPhis (commitPhis σ (evalPhis σ σ.prevBlock phis))
      (evalPhis (commitPhis σ (evalPhis σ σ.prevBlock phis)) (commitPhis σ (evalPhis σ σ.prevBlock phis)).prevBlock b.phis) =
      commitPhis σ (evalPhis σ σ.prevBlock phis) := by rw [hb]; rfl
  simp only [execBlockBy, e]

/-! ## The block that lowering opened -/

def Concl (RR : Nat → RunCall) (fn : LLVMFn) (st' : LowerState) (lbl : BlockLabel) (acc : List LLVMInstr) (σ : ExecState)
    (G : CalleeRes → Prop) : Prop :=
  ∃ b ∈ st'.blocks, b.label = lbl ∧ b.phis = [] ∧ ∃ rest, b.body = acc ++ rest ∧ Ends RR fn σ { b with body := rest } G

theorem Concl.mono {RR fn st' lbl acc σ} {G G' : CalleeRes → Prop} (h : Concl RR fn st' lbl acc σ G) (hG : ∀ o, G o → G' o) :
    Concl RR fn st' lbl acc σ G' := by
  obtain ⟨b, h1, h2, h3, r, h4, h5⟩ := h; exact ⟨b, h1, h2, h3, r, h4, h5.mono hG⟩

/-- Instructions `ins`, then what follows them. -/
theorem Concl.step {F : Code → Prop} {Stop : Prop} {fn st1 st' lbl acc σ ins P G} (hs : StepG F lbl (acc ++ ins) st1 st')
    (h : Step (Calls mod_ oracle) Stop σ ins P) (hG : Stop → G stopped)
    (hk : ∀ σ', P σ' → Concl (Calls mod_ oracle) fn st' lbl (acc ++ ins) σ' G) : Concl (Calls mod_ oracle) fn st' lbl acc σ G := by
  rcases h with ⟨σ', K1, h1, hp⟩ | ⟨hst, h1⟩
  · obtain ⟨b, b1, b2, b3, r, b4, b5⟩ := hk σ' hp
    refine ⟨b, b1, b2, b3, ins ++ r, by rw [b4, List.append_assoc], ?_⟩
    exact Ends.step b3 (Stop := Stop) (P := fun x => x = σ') (Or.inl ⟨σ', K1, h1, rfl⟩) hG (by rintro _ rfl; exact b5)
  · obtain ⟨-, -, -, -, -, -, -, -, X, hX, hph, -, -, b, X', r, rfl, b2, b4⟩ := hs
    refine ⟨b, by rw [hX]; simp, b2, hph b (by simp), ins ++ r, by rw [b4, List.append_assoc], ?_⟩
    exact Ends.step (hph b (by simp)) (P := fun _ => False) (Or.inr ⟨hst, h1⟩) hG (by simp)

/-- What the later proofs need of a lowered function `fn`, without its latch marks. -/
structure FnOK (F : Code → Prop) (rt : LLVMType) (cf : Nat) (st2 : LowerState) (fn : LLVMFn) : Prop where
  cfg : CfgOK F rt
  wf : WFG F st2
  plain : ∀ b ∈ st2.blocks, (∀ u, b.label ≠ jpLabel u) → findBlock fn b.label = some b
  join : ∀ b ∈ st2.blocks, ∀ info ∈ st2.allJps, b.label = jpLabel info.uid →
    findBlock fn b.label = some { b with phis := jpPhisOf info } ∧ (info.incoming.map Prod.fst).Nodup

/-- A comparison block whose condition is `b`: the run goes on in the branch that `b` selects. -/
theorem Concl.cmp {Stop : Prop} {F rt cf st2 fn cur s5 st' lbl ins ty o c sv so sj σ G} {b : Bool} (hF : FnOK F rt cf st2 fn)
    (htd : DrainsTo F rt cf st' st2)
    (h5 : StepG F (blkLabel cur.nextBlk) [] (cmpSt cur (cmpBlk cur lbl ins ty o c) sv so sj) s5)
    (h6 : StepG F (blkLabel (cur.nextBlk + 1)) [] s5 st')
    (hcmp : ∀ R : RunCall, stepInstrBy R σ (.icmp (tmpReg cur.nextTmp) .eq ty o c) =
      .inr (bindReg σ (tmpReg cur.nextTmp) (.bits .i1 (if b then 1#1 else 0#1))))
    (hG : Stop → G stopped)
    (hk : let σ' := { bindReg σ (tmpReg cur.nextTmp) (.bits .i1 (if b then 1#1 else 0#1)) with prevBlock := some lbl }
      if b then Concl (Calls mod_ oracle) fn s5 (blkLabel cur.nextBlk) [] σ' G
        else Concl (Calls mod_ oracle) fn st' (blkLabel (cur.nextBlk + 1)) [] σ' G) :
    Concl (Calls mod_ oracle) fn st' lbl ins σ G := by
  have hsub := (htd.sub_st2 hF.cfg).1
  have sub {a b : LowerState} {l i} (h : StepG F l i a b) : ∀ x ∈ a.blocks, x ∈ b.blocks := by
    obtain ⟨-, -, -, -, -, -, -, -, X, hX, -⟩ := h
    intro x hx; rw [hX]; exact List.mem_append_left _ hx
  refine ⟨cmpBlk cur lbl ins ty o c, sub h6 _ (sub h5 _ (by simp [cmpSt])), rfl, rfl, _, rfl, ?_⟩
  obtain ⟨nb, hnb, hl, h⟩ : ∃ nb ∈ st'.blocks, nb.label = (if b then blkLabel cur.nextBlk else blkLabel (cur.nextBlk + 1)) ∧
      Ends (Calls mod_ oracle) fn { bindReg σ (tmpReg cur.nextTmp) (.bits .i1 (if b then 1#1 else 0#1)) with prevBlock := some lbl } nb G := by
    cases b
    · obtain ⟨b, h1, h2, h3, r, h4, h5⟩ := hk
      simp only [List.nil_append] at h4; subst h4
      exact ⟨b, h1, h2, h5⟩
    · obtain ⟨b, h1, h2, h3, r, h4, h5⟩ := hk
      simp only [List.nil_append] at h4; subst h4
      exact ⟨b, sub h6 _ h1, h2, h5⟩
  have hf : findBlock fn nb.label = some nb :=
    hF.plain nb (hsub nb hnb) (fun u => by rw [hl]; split <;> exact blkLabel_ne_jpLabel _ _)
  rw [hl] at hf
  refine Ends.step (b := cmpBlk cur lbl ins ty o c) (ins := [_]) (rest := []) rfl (Stop := Stop) (P := fun x => x = _)
    (.pure _ (fun R => by simp only [execInstrsBy, hcmp R]; rfl) rfl) hG ?_
  rintro _ rfl
  exact Ends.condBr (b := b) (by simp) hf h

end LeanNative.Proofs.Lowering.RtSim
