import LeanNative.Proofs.Passes.PipelineRefines

/-!
# The pipeline theorem on a module where `DropToken` moves a drop

`clearing` is `lean_ctor_set` on an exclusive cell, for `box(0)`: what the replacement for `del` calls. It keeps the laws of the
pipeline theorem, `ExtFrame` among them, and `token_firing` uses it on a loop step that frees a cell and allocates one.
-/

namespace LeanNative.Proofs.Passes.TokenFiring

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm LeanNative.Proofs.Passes.BlankCells
open LeanNative.Proofs.Passes.DropTokenSim (ExtFrame NoRef HeapNoRef)
open LeanNative.Proofs.Passes.PerceusSim LeanNative.Proofs.Passes.PipelineRefines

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

/-- The store finds only the cell that it is given. -/
theorem clearing_frame (m : Module) : ExtFrame (progOf clearing m) := by
  intro fn args G h Q _ _ hH hc
  obtain ⟨a, i, tag, os, fs, hf, ha, hi, hl, hQ⟩ := hc
  obtain ⟨hG, hl'⟩ := lookup_of_strip hl
  refine ⟨a, i, tag, os, fs, hf, ha, hi, hl', ?_, ?_, Nat.le_refl _, (by rintro _ ⟨⟩), ?_⟩
  · rw [strip_writeCell h _ hG]; exact hQ
  · exact keep_writeCell h _ hG
  · rw [strip_writeCell h _ hG]
    intro b o hb v hv
    by_cases e : b = a
    · subst e
      rw [lookup_writeCell_self _ _ _ (Nat.le_refl 1)] at hb
      cases hb
      rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · exact hH _ _ hl v hv
      · rintro _ ⟨⟩
    · rw [lookup_writeCell_ne _ _ (Ne.symm e)] at hb
      exact hH b o hb v hv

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
the test of the count and the drop, so `optimizeModule_refines` does not speak about this output. -/
theorem token_firing :
    DropToken.idle (twoRounds (InlineCases.runModule tokenModule)) = false ∧
    ModRefines clearing perceusAdm (twoRounds (InlineCases.runModule tokenModule)) (tokens tokenModule) ∧
    ¬ PerceusUniq.LocalUnique (SinkBoxDrop.runModule (tokens tokenModule)) ∧
    (optimizeModule tokenModule).1.decls.map (·.body) =
      [.letLit 7 .obj (.imm 0) <| .letLit 0 .obj (.imm 7) <| .alloc 1 0 [0] [] <| .letOp 2 (.scalar .i8) .isShared [1] <|
        .jp 1 [{ id := 8, ty := .obj }] (.reuse 5 8 1 [0] [] (.ret 5)) <|
        .cases 2 [.litAlt (.word .i8 0) <|
          .letLit 3 (.scalar .i32) (.word .i32 0) <| .letLit 4 .obj (.imm 0) <|
          .call 6 .unit "lean_native_rt_ctor_set" [1,3,4] <| .reuse 9 1 0 [7] [] (.jmp 1 [9])]
          (some (.rcDec 1 1 (.jmp 1 [7])))] := by
  refine ⟨by decide +kernel, DropTokenSim.dropToken_modRefines (clearing_rename) clearing_frame _, by decide +kernel, ?_⟩
  rw [← optimizeModuleCore_eq]; exact oneBody (by decide +kernel)

end LeanNative.Proofs.Passes.TokenFiring
