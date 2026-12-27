import LeanNative.Proofs.Passes.PipelineUp

/-!
# The pipeline theorem on a module where `DropToken` moves a drop

`clearing` is `lean_ctor_set` on an exclusive cell, for `box(0)`: what the replacement for `del` calls. It keeps the laws of the
pipeline theorems, and `token_firing` uses it on a loop step that frees a cell and allocates one.
-/

namespace LeanNative.Proofs.Passes.TokenFiring

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm LeanNative.Proofs.Passes.BlankCells
open LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.ObsUp LeanNative.Proofs.Passes.PerceusSim LeanNative.Proofs.Passes.PipelineRefines

def clearing : ExtOracle := fun fn args h Q =>
  ∃ (a : Addr) (i : BitVec 64) (tag : Nat) (os : List Val) (fs : List (ScalarTy × BitVec 64)),
    fn = "lean_native_rt_ctor_set" ∧ args = [.ptr a, .word .i32 i, .imm 0] ∧ i.toNat < os.length ∧
    h.lookup? a = some ⟨1, tag, os, fs⟩ ∧ Q .unit (h.writeCell a ⟨1, tag, os.set i.toNat (.imm 0), fs⟩)

theorem valsRel_set_box {ρ : AMap} : ∀ (n : Nat) {vs ws : List Val}, ValsRel ρ vs ws →
    ValsRel ρ (vs.set n (.imm 0)) (ws.set n (.imm 0))
  | _, [], [], _ => trivial
  | 0, _ :: _, _ :: _, ⟨_, h⟩ => ⟨rfl, h⟩
  | n+1, _ :: _, _ :: _, ⟨h, t⟩ => ⟨h, valsRel_set_box n t⟩

theorem clearing_rename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf clearing m) := by
  intro fn args args' hR hO ρ Q hc H hv
  obtain ⟨a, i, tag, os, fs, rfl, rfl, hi, hl, hQ⟩ := hc
  obtain ⟨b, hab, rfl⟩ : ∃ b, ρ a = some b ∧ args' = [.ptr b, .word .i32 i, .imm 0] := by
    cases args' with
    | nil => cases hv
    | cons v vs =>
      obtain ⟨⟨b, hab, rfl⟩, ht⟩ := hv
      exact ⟨b, hab, congrArg _ (valsRel_noPtr (by simp [NoPtr]) ht)⟩
  obtain ⟨⟨rc, tg, objs, gs⟩, hl', hr⟩ := lookup_rel H hab hl
  simp only [ObjRel] at hr
  obtain ⟨rfl, rfl, rfl, hvs⟩ := hr
  refine ⟨b, i, tg, objs, gs, rfl, rfl, by rw [valsRel_length hvs]; exact hi, hl', ρ, aext_refl ρ, .unit, _, hQ, rfl, ?_⟩
  exact heapRel_write H hab (Nat.le_refl 1) ⟨rfl, rfl, rfl, valsRel_set_box _ hvs⟩

theorem clearing_norm (m : Module) : ExtNorm (progOf clearing m) := by
  intro fn args h Q hc _ hn
  obtain ⟨a, i, tag, os, fs, hf, ha, hi, hl, hQ⟩ := hc
  refine ⟨a, i, tag, os, fs, hf, ha, hi, hl, hQ, trivial, ?_⟩
  intro c hc v hv
  rcases List.mem_cons.mp hc with rfl | hm
  · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact lookup_objs_norm hn hl v hv
    · trivial
  · exact hn c (List.mem_filter.mp hm).1 v hv

theorem clearing_dead (m : Module) : ExtDead (progOf clearing m) := by
  intro fn args args' hR hO ρ Q hc H hv
  obtain ⟨a, i, tag, os, fs, rfl, rfl, hi, hl, hQ⟩ := hc
  obtain ⟨b, hab, rfl⟩ : ∃ b, ρ a = some b ∧ args' = [.ptr b, .word .i32 i, .imm 0] := by
    cases args' with
    | nil => cases hv
    | cons v vs =>
      obtain ⟨⟨b, hab, rfl⟩, ht⟩ := hv
      exact ⟨b, hab, congrArg _ (valsRel_noPtr (by simp [NoPtr]) ht)⟩
  obtain ⟨⟨rc, tg, objs, gs⟩, hl', hr⟩ := H.look a b _ hab hl
  simp only [ObjRel] at hr
  obtain ⟨rfl, rfl, rfl, hvs⟩ := hr
  refine ⟨b, i, tg, objs, gs, rfl, rfl, by rw [valsRel_length hvs]; exact hi, hl', ρ, aext_refl ρ, .unit, _, hQ, rfl, ?_⟩
  exact drel_write H hab (H.owns hab (by simp [Heap.isLive, hl])) (Nat.le_refl 1) ⟨rfl, rfl, rfl, valsRel_set_box _ hvs⟩

theorem clearing_setter : ScalarSetter.SetterSpec clearing := by
  intro s fn h tag os pre post old off v Q hf _ _ hc
  obtain ⟨_, _, _, _, _, rfl, _⟩ := hc
  cases s <;> exact absurd hf (by decide)

/-- `del t` in the form of `ExpandDel`, then an allocation of the same size. -/
def tokenModule : Module :=
  { moduleName := "token", decls := [{
    name := "step", params := [], retTy := .obj, body :=
      .letLit 0 .obj (.imm 7) <| .alloc 1 0 [0] [] <| .letOp 2 (.scalar .i8) .isShared [1] <|
      .jp 1 [] (.alloc 5 1 [0] [] (.ret 5)) <|
      .cases 2 [.litAlt (.word .i8 0) <|
        .letLit 3 (.scalar .i32) (.word .i32 0) <| .letLit 4 .obj (.imm 0) <|
        .call 6 .unit "lean_native_rt_ctor_set" [1,3,4] <| .rcDec 1 1 (.jmp 1 [])]
        (some (.rcDec 1 1 (.jmp 1 []))) }] }

/-- **`DropToken` moves the drop** to the join, with its theorem for this module. `PerceusReuse` then makes the waiting cell `9` out
of cell `1`, and the allocation behind the join takes it over. `LocalUnique` is false after the move, since the store stands between
the test of the count and the drop, so `optimizeModule_refines` does not speak about this output, and
`PipelineUp.beforeCountdown_refinesUp` does. -/
theorem token_firing :
    DropToken.idle (twoRounds (InlineCases.runModule tokenModule)) = false ∧
    ModRefines clearing perceusAdm (twoRounds (InlineCases.runModule tokenModule)) (tokens tokenModule) ∧
    ModRefinesUp clearing (pipelineAdm fun _ _ _ _ _ => True) tokenModule (beforeCountdown tokenModule) ∧
    ¬ PerceusUniq.LocalUnique (SinkBoxDrop.runModule (tokens tokenModule)) ∧
    (optimizeModule tokenModule).1.decls.map (·.body) =
      [.letLit 7 .obj (.imm 0) <| .letLit 0 .obj (.imm 7) <| .alloc 1 0 [0] [] <| .letOp 2 (.scalar .i8) .isShared [1] <|
        .jp 1 [{ id := 8, ty := .obj }] (.reuse 5 8 1 [0] [] (.ret 5)) <|
        .cases 2 [.litAlt (.word .i8 0) <|
          .letLit 3 (.scalar .i32) (.word .i32 0) <| .letLit 4 .obj (.imm 0) <|
          .call 6 .unit "lean_native_rt_ctor_set" [1,3,4] <| .reuse 9 1 0 [7] [] (.jmp 1 [9])]
          (some (.rcDec 1 1 (.jmp 1 [7])))] := by
  refine ⟨by decide +kernel, DropTokenSim.dropToken_modRefines clearing_rename _, ?_, by decide +kernel, ?_⟩
  · exact PipelineUp.beforeCountdown_refinesUp (ExtOn.extRenameOn_all clearing_rename) (extDeadOn_all clearing_dead)
      (ExtOn.extCallsIn_all _) clearing_norm clearing_setter (by rw [show InlineCases.runModule tokenModule = tokenModule from rfl]; exact ModRefines.refl _ _ _)
  rw [← optimizeModuleCore_eq]; exact oneBody (by decide +kernel)

end LeanNative.Proofs.Passes.TokenFiring
