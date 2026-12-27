import LeanNative.Proofs.Passes.DropTokenProofs
import LeanNative.Proofs.Passes.DeadPass
import LeanNative.Proofs.Passes.PipelineRefines

/-!
# No cell may wait during a call (`LeanNative.Proofs.Passes.FrameCex`)

`DropToken` keeps a cell that the program has dropped until the next allocation. If a call to a function outside the
module stood in between, that function would run in a heap with one more cell than in the source program. `ExtFrame` says
that this makes no difference to it. The laws that the pipeline theorems assume do not give `ExtFrame`: `alone` answers only
if no cell is live. It meets the laws (`alone_rename`, `alone_dead`, `alone_norm`, `alone_objExt`), but not `ExtFrame`,
and a drop that is moved behind its call turns a program with an outcome into one without (`wait_stuck`). In C
such a function would ask the allocator how much memory is in use.

So `DropToken.check` refuses a cell that waits during a call, and `dropToken_modRefines` needs no `ExtFrame`.
-/

namespace LeanNative.Proofs.Passes.FrameCex

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.ValNorm LeanNative.Proofs.Passes.BlankCells

def NoRef (G : List Addr) (v : Val) : Prop := ∀ a, v = .ptr a → a ∉ G

/-- No cell refers to `G`. -/
def HeapNoRef (G : List Addr) (h : Heap) : Prop := ∀ a o, h.lookup? a = some o → ∀ v ∈ o.objs, NoRef G v

/-- A run without the blank cells `G`, which neither the arguments nor the heap refer to, is also a run with them: they stay
as they are, and nothing refers to them afterwards. -/
def ExtFrame (prog : ProgEnv) : Prop :=
  ∀ (fn : String) (args : List Val) (G : List Addr) (h : Heap) (Q : Val → Heap → Prop),
    (∀ g ∈ G, g < h.nextAddr ∧ ∃ o, h.lookup? g = some o ∧ Blank o) → (∀ v ∈ args, NoRef G v) →
    HeapNoRef G (strip G h) → prog.extCall fn args (strip G h) Q →
    prog.extCall fn args h fun v h' =>
      Q v (strip G h') ∧ Keep G h h' ∧ h.nextAddr ≤ h'.nextAddr ∧ NoRef G v ∧ HeapNoRef G (strip G h')

/-- `f ()` returns `box(0)` if no cell is live, and has no outcome otherwise. -/
def alone : ExtOracle := fun fn args h Q => fn = "f" ∧ args = [] ∧ (∀ a, h.isLive a = false) ∧ Q (.imm 0) h

theorem noArgs {ρ : AMap} {args : List Val} (hv : ValsRel ρ [] args) : args = [] := by
  cases args with
  | nil => rfl
  | cons => cases hv

theorem alone_rename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf alone m) := by
  rintro fn args args' hR hO ρ Q ⟨rfl, rfl, hl, hQ⟩ H hv
  refine ⟨rfl, noArgs hv, fun b => ?_, ρ, aext_refl ρ, _, hR, hQ, rfl, H⟩
  obtain ⟨-, -, -, -, -, -, back, look, -⟩ := H
  cases hb : hO.isLive b with
  | false => rfl
  | true =>
    obtain ⟨a, hab⟩ := back b hb
    have h1 := look a b hab
    have h2 := hl a
    simp only [Heap.isLive, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h2
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hb
    rw [h2, ho] at h1; exact h1.elim

theorem alone_dead (m : Module) : ExtDead (progOf alone m) := by
  rintro fn args args' hR hO ρ Q ⟨rfl, rfl, hl, hQ⟩ H hv
  refine ⟨rfl, noArgs hv, fun b => ?_, ρ, aext_refl ρ, _, hR, hQ, rfl, H⟩
  cases hb : hO.isLive b with
  | false => rfl
  | true => obtain ⟨a, ha, -⟩ := H.2.2.2.1 b hb; rw [hl a] at ha; cases ha

theorem alone_norm (m : Module) : ExtNorm (progOf alone m) := fun _ _ _ _ ⟨hf, ha, hl, hQ⟩ _ hh =>
  ⟨hf, ha, hl, hQ, trivial, hh⟩

theorem alone_objExt (sigs : List (String × List LNIRType × LNIRType)) : ObjTypes.ObjExt sigs alone :=
  fun _ _ _ _ _ _ _ hh ⟨hf, ha, hl, hQ⟩ => ⟨hf, ha, hl, hQ, fun _ => rfl, hh⟩

/-- A blank cell. -/
def oneCell : Heap := { cells := [(0, ⟨1, 0, [.imm 0], []⟩)], nextAddr := 1 }

theorem alone_not_frame (m : Module) : ¬ ExtFrame (progOf alone m) := by
  intro hF
  have := hF "f" [] [0] oneCell (fun _ _ => True)
    (by simp only [List.mem_singleton]; rintro g rfl
        exact ⟨Nat.one_pos, _, rfl, rfl, rfl, by simp⟩)
    (by simp) (by intro a o ho; cases ho) ⟨rfl, rfl, fun _ => rfl, trivial⟩
  exact absurd (this.2.2.1 0) (by decide)

theorem oneCell_drop : heapRcDec oneCell (.ptr 0) 1 = some { nextAddr := 1 } := by
  show heapRcDecAux 1 oneCell (.ptr 0) 1 = _
  have hl : oneCell.lookup? 0 = some ⟨1, 0, [.imm 0], []⟩ := rfl
  rw [heapRcDecAux]
  · simp [hl, heapRcDecList, heapRcDecAux]
    rfl
  · exact fun h => nomatch h

/-- `dec x0; let x2 := f (); ret x2`, and the same with the drop behind the call. -/
def early : Code := .letLit 1 .obj (.imm 0) <| .alloc 0 0 [1] [] <| .rcDec 0 1 <| .call 2 .obj "f" [] (.ret 2)
def late : Code := .letLit 1 .obj (.imm 0) <| .alloc 0 0 [1] [] <| .call 2 .obj "f" [] <| .rcDec 0 1 (.ret 2)

def none' : Module := { moduleName := "none", decls := [] }

/-- **The call must not come first.** `early` returns `box(0)`; `late`, where the cell waits during the call, has no outcome. -/
theorem wait_stuck : OmniEval (progOf alone none') [] [] {} early (fun v _ => v = .imm 0) ∧
    ¬ ∃ Q, OmniEval (progOf alone none') [] [] {} late Q := by
  constructor
  · refine .letLit (.alloc rfl rfl rfl (.rcDec rfl oneCell_drop ?_))
    refine .callExtern (Qmid := fun v _ => v = .imm 0) rfl rfl ⟨rfl, rfl, fun _ => rfl, rfl⟩ ?_
    rintro v h rfl
    exact .ret rfl rfl rfl
  · rintro ⟨Q, hE⟩
    cases hE with | letLit hE => ?_
    cases hE with | alloc hm hs ha hE => ?_
    cases hm; cases hs; cases ha
    cases hE with
    | callInternal _ hf => cases hf
    | callExtern _ _ hx _ => exact absurd (hx.2.2.1 0) (by decide)

end LeanNative.Proofs.Passes.FrameCex
