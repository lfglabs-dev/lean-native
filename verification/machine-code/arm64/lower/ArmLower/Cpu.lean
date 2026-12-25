import Feas.Words

/-!
# A CPU with or without SVE

The model executes every instruction that it can decode. A real CPU without SVE takes an exception at an SVE
instruction. `CpuStep` adds this to the model, so that a theorem about `Reaches ⟨false⟩` says that the code runs no
such instruction.
-/

namespace ArmLower

open Arm64 AsmCore Feas

/-- What the code asks about the CPU. `emit` makes no other instruction outside Armv8.0-A
with Advanced SIMD. -/
structure Cpu where
  sve : Bool
  deriving Repr, DecidableEq

def needsSve : Arm64.Instr → Bool
  | .sve _ => true
  | _ => false

/-- One step of `cpu`: a step of the model, or the exception for an instruction that `cpu` does not have. -/
inductive CpuStep (cpu : Cpu) (prog : CpuProgram) (s : St) : St → Prop where
  | step {s'} (h : Step prog s s')
      (hc : ∀ i, prog.fetchMem s.mem s.pc = some i → needsSve i = true → cpu.sve = true) : CpuStep cpu prog s s'
  | undefined {i} (hr : s.status = .Running) (hf : prog.fetchMem s.mem s.pc = some i) (hi : needsSve i = true)
      (hc : cpu.sve = false) : CpuStep cpu prog s { s with status := .Exception "undefined instruction" }

/-- `StepReaches` for `cpu`: every execution from `s` comes to a state with `done`, after finitely many steps. -/
inductive Reaches (cpu : Cpu) (prog : CpuProgram) (done : St → Prop) : St → Prop where
  | here {s} (h : done s) : Reaches cpu prog done s
  | step {s} (hr : s.status = .Running) (hp : ∃ s', CpuStep cpu prog s s')
      (hn : ∀ s', CpuStep cpu prog s s' → Reaches cpu prog done s') : Reaches cpu prog done s

theorem Reaches.mono {cpu : Cpu} {prog : CpuProgram} {P Q : St → Prop} {s : St} (h : Reaches cpu prog P s)
    (k : ∀ u, P u → Q u) : Reaches cpu prog Q s := by
  induction h with
  | here h => exact .here (k _ h)
  | step hr hp _ ih => exact .step hr hp ih

/-- On a CPU with SVE this is the model as it is. -/
theorem Reaches.model {prog : CpuProgram} {P : St → Prop} {s : St} (h : Reaches ⟨true⟩ prog P s) :
    StepReaches prog P s := by
  induction h with
  | here h => exact .here h
  | step hr hp _ ih =>
    refine .step hr ?_ fun s' h => ih s' (.step h fun _ _ _ => rfl)
    obtain ⟨s', h⟩ := hp
    cases h with
    | step h _ => exact ⟨s', h⟩
    | undefined _ _ _ hc => cases hc

theorem Reaches.of_model {prog : CpuProgram} {P : St → Prop} {s : St} (h : StepReaches prog P s) :
    Reaches ⟨true⟩ prog P s := by
  induction h with
  | here h => exact .here h
  | step hr hp _ ih =>
    obtain ⟨s', h⟩ := hp
    refine .step hr ⟨s', .step h fun _ _ _ => rfl⟩ fun s' h => ?_
    cases h with
    | step h _ => exact ih s' h
    | undefined _ _ _ hc => cases hc

/-- `cpu` has what the instructions `is` need. -/
def Allowed (cpu : Cpu) (is : List Arm64.Instr) : Prop := ∀ i ∈ is, needsSve i = true → cpu.sve = true

theorem Allowed.sve {cpu : Cpu} (h : cpu.sve = true) (is : List Arm64.Instr) : Allowed cpu is := fun _ _ _ => h

theorem Allowed.none {cpu : Cpu} {is : List Arm64.Instr} (h : is.all (!needsSve ·) = true) : Allowed cpu is :=
  fun i hi hn => by have := List.all_eq_true.1 h i hi; simp [hn] at this

theorem allowed_append {cpu : Cpu} {is js : List Arm64.Instr} :
    Allowed cpu (is ++ js) ↔ Allowed cpu is ∧ Allowed cpu js := by
  simp only [Allowed, List.mem_append]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

end ArmLower
