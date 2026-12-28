import LeanNative.Proofs.Lowering.RtStep
import LeanNative.Proofs.Lowering.LowerCases

/-!
# Running the blocks of a lowered function (`RtExec`)

`Ends mod_ oracle Stops fn σ b G`: block `b`, run from `σ`, ends with a result in `G`, or it stops at a call from which
the C function does not return. `Concl` says the same of the block that lowering opened at label `lbl`, after its
first instructions `acc`.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.HeapRename

def Ends (mod_ : LLVMModule) (oracle : Oracle) (Stops : StopsAt) (fn : LLVMFn) (σ : ExecState) (b : LLVMBlock)
    (G : CalleeRes → Prop) : Prop :=
  Runs oracle Stops (runBlock mod_ fn σ b) stopped G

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

variable {mod_ : LLVMModule} {oracle : Oracle} {Stops : StopsAt}

theorem Ends.step {fn σ} {b : LLVMBlock} {ins rest P G} (hph : b.phis = []) (h : Step mod_ oracle Stops σ ins P)
    (hk : ∀ σ', P σ' → Ends mod_ oracle Stops fn σ' { b with body := rest } G) :
    Ends mod_ oracle Stops fn σ { b with body := ins ++ rest } G := by
  refine Runs.bind h (fun o N k _ hk e => ?_) ?_
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [runInstrs] at e
    simp only [runBlock, runInstrs, execBlockBy, blockTrace, hph, evalPhis, commitPhis, List.map_nil, List.foldl_nil]
    rw [RtSim.execInstrsBy_append, instrsTrace_append, e]
    simp
  · rintro _ ⟨σ', rfl, hp⟩
    refine ⟨_, fun o N k _ hk e => ?_, hk σ' hp⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [runInstrs] at e
    simp only [runBlock, runInstrs, execBlockBy, blockTrace, hph, evalPhis, commitPhis, List.map_nil, List.foldl_nil]
    rw [RtSim.execInstrsBy_append, instrsTrace_append, e]
    dsimp only
    rw [List.append_assoc]
    congr 1
    cases he : execInstrsBy (Calls mod_ o N) σ' rest with
    | inr _ => rfl
    | inl o' => cases o' with
      | returned => exact absurd he (execInstrsBy_not_returned _ _ _ _ _ _)
      | ub => rfl
      | outOfFuel => rfl

theorem Ends.ret {fn σ lbl ty op} {G : CalleeRes → Prop} (h : G (.returned (some (evalTypedOperand σ ty op)) σ.mem)) :
    Ends mod_ oracle Stops fn σ { label := lbl, phis := [], body := [], term := .ret (some (ty, op)) } G := by
  refine Runs.done _ (fun o N k hk => ?_) h
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [runBlock, execBlockBy, blockTrace, nextLabel, evalPhis, commitPhis, execInstrsBy, instrsTrace]

/-- One more block, without calls. -/
theorem Ends.next {fn σ b σ' b' d} {G : CalleeRes → Prop} (hd : d ≤ 1)
    (e : ∀ R k, execBlockBy R fn (k + 1) σ b = execBlockBy R fn (k + d) σ' b')
    (t : ∀ R RT k, blockTrace R RT fn (k + 1) σ b = blockTrace R RT fn (k + d) σ' b')
    (h : Ends mod_ oracle Stops fn σ' b' G) : Ends mod_ oracle Stops fn σ b G := by
  refine Runs.map id h (fun K => ⟨K + 1, fun N k hN hk => ⟨N, k - 1 + d, by omega, by omega, fun o => ?_⟩⟩) rfl fun _ g => g
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact Prod.ext (t _ _ k) (e _ k)

theorem Ends.br {fn σ lbl t nb} {G : CalleeRes → Prop} (hf : findBlock fn t = some nb)
    (h : Ends mod_ oracle Stops fn { σ with prevBlock := some lbl } nb G) :
    Ends mod_ oracle Stops fn σ { label := lbl, phis := [], body := [], term := .br t } G :=
  Ends.next (d := 0) (by omega) (fun R k => by simp [execBlockBy, evalPhis, commitPhis, execInstrsBy, hf])
    (fun R RT k => by simp [blockTrace, nextLabel, evalPhis, commitPhis, execInstrsBy, instrsTrace, hf]) h

theorem Ends.condBr {fn σ lbl c tL eL nb} {b : Bool} {G : CalleeRes → Prop}
    (hc : evalOperand σ c = .bits .i1 (if b then 1#1 else 0#1)) (hf : findBlock fn (if b then tL else eL) = some nb)
    (h : Ends mod_ oracle Stops fn { σ with prevBlock := some lbl } nb G) :
    Ends mod_ oracle Stops fn σ { label := lbl, phis := [], body := [], term := .condBr c tL eL } G := by
  refine Ends.next (d := 0) (by omega) (fun R k => ?_) (fun R RT k => ?_) h
  all_goals cases b <;> simp at hf hc <;>
    simp [execBlockBy, blockTrace, nextLabel, evalPhis, commitPhis, execInstrsBy, instrsTrace, hc, hf]

/-- The phi nodes of a block, then the block without them. -/
theorem Ends.phis {fn σ} {b : LLVMBlock} {phis} {G : CalleeRes → Prop} (hb : b.phis = [])
    (h : Ends mod_ oracle Stops fn (commitPhis σ (evalPhis σ σ.prevBlock phis)) b G) :
    Ends mod_ oracle Stops fn σ { b with phis := phis } G := by
  have e : commitPhis (commitPhis σ (evalPhis σ σ.prevBlock phis))
      (evalPhis (commitPhis σ (evalPhis σ σ.prevBlock phis)) (commitPhis σ (evalPhis σ σ.prevBlock phis)).prevBlock b.phis) =
      commitPhis σ (evalPhis σ σ.prevBlock phis) := by rw [hb]; rfl
  exact Ends.next (d := 1) (Nat.le_refl _) (fun R k => by simp only [execBlockBy, e]) (fun R RT k => by simp only [blockTrace, e]) h

/-! ## The block that lowering opened -/

def Concl (mod_ : LLVMModule) (oracle : Oracle) (Stops : StopsAt) (fn : LLVMFn) (st' : LowerState) (lbl : BlockLabel) (acc : List LLVMInstr) (σ : ExecState)
    (G : CalleeRes → Prop) : Prop :=
  ∃ b ∈ st'.blocks, b.label = lbl ∧ b.phis = [] ∧ ∃ rest, b.body = acc ++ rest ∧ Ends mod_ oracle Stops fn σ { b with body := rest } G

/-- Instructions `ins`, then what follows them, which may end in a `G'` that implies `G`. -/
theorem Concl.step {F : Code → Prop} {fn st1 st' lbl acc σ ins P G} (hs : StepG F lbl (acc ++ ins) st1 st')
    (h : Step mod_ oracle Stops σ ins P)
    (hk : ∀ σ', P σ' → ∃ G', Concl mod_ oracle Stops fn st' lbl (acc ++ ins) σ' G' ∧ ∀ o, G' o → G o) :
    Concl mod_ oracle Stops fn st' lbl acc σ G := by
  rcases Runs.split h with ⟨_, ⟨σ', rfl, hp⟩, h⟩ | h
  · obtain ⟨G', ⟨b, b1, b2, b3, r, b4, b5⟩, hG⟩ := hk σ' hp
    refine ⟨b, b1, b2, b3, ins ++ r, by rw [b4, List.append_assoc], ?_⟩
    exact Ends.step b3 (P := fun x => x = σ') (Runs.mono h fun _ e => ⟨σ', e, rfl⟩) (by rintro _ rfl; exact Runs.mono b5 hG)
  · obtain ⟨-, -, -, -, -, -, -, -, X, hX, hph, -, -, b, X', r, rfl, b2, b4⟩ := hs
    refine ⟨b, by rw [hX]; simp, b2, hph b (by simp), ins ++ r, by rw [b4, List.append_assoc], ?_⟩
    exact Ends.step (hph b (by simp)) (P := fun _ => False) (Runs.mono h fun _ => False.elim) (by simp)

/-- What the later proofs need of a lowered function `fn`, without its latch marks. -/
structure FnOK (F : Code → Prop) (rt : LLVMType) (cf : Nat) (st2 : LowerState) (fn : LLVMFn) : Prop where
  cfg : CfgOK F rt
  wf : WFG F st2
  plain : ∀ b ∈ st2.blocks, (∀ u, b.label ≠ jpLabel u) → findBlock fn b.label = some b
  join : ∀ b ∈ st2.blocks, ∀ info ∈ st2.allJps, b.label = jpLabel info.uid →
    findBlock fn b.label = some { b with phis := jpPhisOf info } ∧ (info.incoming.map Prod.fst).Nodup

/-- A comparison block whose condition is `b`: the run goes on in the branch that `b` selects. -/
theorem Concl.cmp {F rt cf st2 fn cur s5 st' lbl ins ty o c sv so sj σ G} {b : Bool} (hF : FnOK F rt cf st2 fn)
    (htd : DrainsTo F rt cf st' st2)
    (h5 : StepG F (blkLabel cur.nextBlk) [] (cmpSt cur (cmpBlk cur lbl ins ty o c) sv so sj) s5)
    (h6 : StepG F (blkLabel (cur.nextBlk + 1)) [] s5 st')
    (hcmp : ∀ R : RunCall, stepInstrBy R σ (.icmp (tmpReg cur.nextTmp) .eq ty o c) =
      .inr (bindReg σ (tmpReg cur.nextTmp) (.bits .i1 (if b then 1#1 else 0#1))))
    (hk : let σ' := { bindReg σ (tmpReg cur.nextTmp) (.bits .i1 (if b then 1#1 else 0#1)) with prevBlock := some lbl }
      if b then Concl mod_ oracle Stops fn s5 (blkLabel cur.nextBlk) [] σ' G
        else Concl mod_ oracle Stops fn st' (blkLabel (cur.nextBlk + 1)) [] σ' G) :
    Concl mod_ oracle Stops fn st' lbl ins σ G := by
  have hsub := (htd.sub_st2 hF.cfg).1
  have sub {a b : LowerState} {l i} (h : StepG F l i a b) : ∀ x ∈ a.blocks, x ∈ b.blocks := by
    obtain ⟨-, -, -, -, -, -, -, -, X, hX, -⟩ := h
    intro x hx; rw [hX]; exact List.mem_append_left _ hx
  refine ⟨cmpBlk cur lbl ins ty o c, sub h6 _ (sub h5 _ (by simp [cmpSt])), rfl, rfl, _, rfl, ?_⟩
  obtain ⟨nb, hnb, hl, h⟩ : ∃ nb ∈ st'.blocks, nb.label = (if b then blkLabel cur.nextBlk else blkLabel (cur.nextBlk + 1)) ∧
      Ends mod_ oracle Stops fn { bindReg σ (tmpReg cur.nextTmp) (.bits .i1 (if b then 1#1 else 0#1)) with prevBlock := some lbl } nb G := by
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
  refine Ends.step (b := cmpBlk cur lbl ins ty o c) (ins := [_]) (rest := []) rfl (P := fun x => x = _)
    (.pure _ (fun R => by simp only [execInstrsBy, hcmp R]; rfl) rfl) ?_
  rintro _ rfl
  exact Ends.condBr (b := b) (by simp) hf h

end LeanNative.Proofs.Lowering.RtSim
