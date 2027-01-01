import LeanNative.Proofs.Continuity.JointWitness

/-!
# The final theorem for a module that every stage changes (`LeanNative.Proofs.Continuity.JointFinal`)

`program_emitted` is `build_emit_llvm_rt_from` for the module `program` and the model `joint`: every premise is proved, and no
call may stop. `program_returns` turns it into a run of the emitted text that returns 19, for every large enough call depth.
`program_calls`: the optimized code still calls array functions, integer functions, `is_scalar` and `unbox`.

The external functions are those of the model. Nothing here says that the C code of the runtime behaves like the model.
-/

namespace LeanNative.Proofs.Continuity.JointWitness

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs
open LeanNative.Backend
open LeanNative.Proofs.Lowering.RtSim LeanNative.Proofs.Continuity.RtModel
open LeanNative.Proofs.Lowering.ObjRel (VRel TysO)
open LeanNative.Proofs.Passes LeanNative.Proofs.Passes.PipelineUp
open LeanNative.Proofs.Passes.PipelineRefines LeanNative.Proofs.Passes.UnpackLoopsPass
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.ObsUp LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Continuity.RtWitness (obsUp_tree)
open LeanNative.Proofs.Continuity.Joint

theorem env_cases {x v} (h : env.lookup? x = some v) : x = 0 ∧ v = .imm 3 := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have he := List.find?_some hp
  replace he := beq_iff_eq.mp he
  have hm := List.mem_of_find?_eq_some hp
  simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  exact ⟨he.symm, rfl⟩

/-- The start is one that the optimizer theorem allows. -/
theorem start_adm : startsFrom 0 startAdm "main" mainDecl.params [] env start := by
  have no : ∀ c ∈ start.cells, False := fun c h => List.not_mem_nil h
  have hm : ∀ x ∈ mainDecl.params.map (·.id), x = 0 := by simp [mainDecl]
  refine ⟨⟨fun x v hx => ?_, ⟨⟨fun c h => (no c h).elim, by unfold KeysNodup; exact List.nodup_nil, fun a ha => ?_,
    fun a o ho b hb => (no _ (ValNorm.lookup_mem ho)).elim⟩, fun x a hx => ?_, by simp, ?_, fun c h => (no c h).elim⟩, fun x hx => ?_,
    fun x hx => ?_, fun c h => (no c h).elim⟩, Nat.le_refl 0⟩
  · rw [(env_cases hx).1]; simp [mainDecl]
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
    exact (no _ (ValNorm.lookup_mem ho)).elim
  · cases (env_cases hx).2
  · intro p hp
    simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; trivial
  · rw [hm x hx]; exact ⟨_, rfl⟩
  · replace hx : x ∈ [0] := hx
    rw [List.mem_singleton.1 hx]; exact ⟨_, rfl, rfl⟩

/-- **The final theorem, applied to `program`, with every premise proved.** The compiler emits text for the module, the text
parses, and its function `main` returns what the function returns before all stages: 19. No call may stop. -/
theorem program_emitted : ∃ llText llEmit fnEmit,
    emitModuleLLVMExtAttr? (selected "joint" (unpackLoops program) [] .x86_64) .x86_64 = some llText ∧
    parseModule llText = some llEmit ∧ llEmit.fns.find? (·.name == "main") = some fnEmit ∧
    RunsTo llEmit jointC Never fnEmit [.ptr 7#64] mem []
      (Good (Holds 0) .obj at8 start fun v h => denote h v = some (.imm 19)) := by
  obtain ⟨-, llText, llEmit, hEmit, hParse, -, H⟩ :=
    build_emit_llvm_rt_from (stage_laws _) program_unpack "joint" [] emitted Joint.table .x86_64 program_ok joint_laws
  obtain ⟨d', fnEmit, -, h2, -, hf, run⟩ := H "main" mainDecl rfl (by decide)
  have hr : d'.retTy = .obj := by
    have : ((optimizeAll program).findDecl? "main").map (·.retTy) = some .obj := by decide +kernel
    rw [h2] at this
    exact Option.some.inj this
  have ho : runs (optimizeAll program) 400 env [] start d'.body is19 = true := by
    have := optimized_run
    rwa [h2] at this
  refine ⟨llText, llEmit, fnEmit, hEmit, hParse, hf, hr ▸ ?_⟩
  refine run [] env start _ [.imm 3] [.ptr 7#64] at8 mem [] start_adm (obsUp_tree (.imm 19)) rfl
    ⟨⟨7#64, ⟨rfl, by decide⟩, rfl⟩, trivial⟩ ?_
    start_mem ((runs_omni program_run).mono fun v h e => ?_) (runs_keeps ho) (runs_reads ho)
  · intro v hv a ha
    rw [List.mem_singleton.1 hv] at ha; cases ha
  · rw [is19_eq e]; simp [denote, denoteAux]

/-- The run of the emitted `main 3` with call depth and block count `k`. -/
def emittedRun (k : Nat) : Option CalleeRes := do
  let ll ← parseModule (← emitModuleLLVMExtAttr? (selected "joint" (unpackLoops program) [] .x86_64) .x86_64)
  let fn ← ll.fns.find? (·.name == "main")
  let entry ← fn.blocks.head?
  let σ ← bindArgs { mem := mem, globals := [] } fn.params [.ptr 7#64]
  return execBlockBy (Calls ll jointC k) fn k σ entry

theorem denote_imm {h : Heap} {v : Val} {n : Nat} (e : denote h v = some (.imm n)) : v = .imm n := by
  cases v with
  | imm k => simpa [denote, denoteAux] using e
  | ptr a =>
    unfold denote at e
    cases hf : h.cells.length + 1 with
    | zero => simp [hf, denoteAux] at e
    | succ k =>
      simp only [hf, denoteAux, Option.bind_eq_bind] at e
      obtain ⟨o, -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨c, -, e⟩ := Option.bind_eq_some_iff.1 e
      cases e
  | _ => simp [denote, denoteAux] at e

/-- **The emitted function returns 19**, from some call depth on: the pointer with the bits of 39 = 2 * 19 + 1. -/
theorem program_returns : ∃ k m, ∀ n, k ≤ n → emittedRun n = some (.returned (some (.ptr 39#64)) m) := by
  obtain ⟨llText, ll, fn, h1, h2, h3, entry, rest, σ, h4, h5, hr⟩ := program_emitted
  obtain ⟨T, out, hG, k, hk⟩ := hr.result
  rcases hG with ⟨-, lv, m, v, h', φ', rfl, hq, -, hv, -⟩ | ⟨-, _, _, _, _, _, hs⟩
  · cases denote_imm hq
    obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hv
    cases hp
    exact ⟨k, m, fun n hn => by simp [emittedRun, h1, h2, h3, h4, h5, show execBlockBy (Calls ll jointC n) fn n σ entry = _ from congrArg Prod.snd (hk n n hn hn)]⟩
  · exact hs.elim

/-- After all stages `main` still calls array functions, an addition and a conversion, and the function `f`, which calls
`is_scalar`, `unbox` and a comparison. -/
theorem program_calls :
    ((called (optimizeAll program) "main").any fun l =>
      ("f" :: ["mk_empty_array_with_capacity", "array_push", "array_fset", "array_fget_borrowed", "array_get_size", "nat_add",
        "uint64_to_nat"].map ("lean_native_rt_" ++ ·)).all l.contains) = true ∧
    ((called (optimizeAll program) "f").any fun l =>
      (["is_scalar", "unbox", "nat_dec_lt"].map ("lean_native_rt_" ++ ·)).all l.contains) = true := by decide +kernel

end LeanNative.Proofs.Continuity.JointWitness
