import LeanNative.Proofs.Continuity.RtCount
import LeanNative.Proofs.Continuity.RtWitness

/-!
# The checks of the counts and of the reads on a function that calls the runtime (`RtCountWitness`)

`pairDecl` appends two strings, takes a second reference to the result and returns a pair of it. `pair_emitted` is
`pipeline_emit_llvm_rt_counts` for this function, with every premise proved, so the premises do not contradict each other.
The heap also has the two streams, which are persistent objects; the function does not reach them. `say` of `RtWitness`
returns a stream, and the check refuses it.
-/

namespace LeanNative.Proofs.Continuity.RtWitness

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs
open LeanNative.Proofs.Lowering.RtSim LeanNative.Proofs.Continuity.RtModel
open LeanNative.Proofs.Passes LeanNative.Proofs.Passes.OptStep LeanNative.Proofs.Passes.PipelineHeld
open LeanNative.Proofs.Passes.PipelineUp LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.InlOwn

/-- `s ++ t`, twice in a pair. The function has the name and the parameters of `say`. -/
def pairDecl : Decl :=
  { sayDecl with
    body :=
      .call 3 .obj "lean_native_rt_string_append" [0, 1] <|
      .rcInc 3 1 <| .rcDec 1 1 <| .alloc 4 0 [3, 3] [] (.ret 4) }

def pairModule : Module := { moduleName := "say", decls := [pairDecl] }

/-- `string_append` raises no count, and its result starts with the count 1. -/
def grow : Bounds := [("lean_native_rt_string_append", 0)]

/-- The assumption on the declared functions holds for `ext`: the objects in `P` are the two streams. -/
theorem append_raises : ExtRaises (grow.lookup ·) (· < 2) ext := by
  intro f w vals h Q hg hn hv hc hx
  have hf : ("lean_native_rt_string_append", 0) = (f, w) := by
    have := lookup_mem hg
    simpa [grow, eq_comm] using this
  cases hf
  obtain ⟨⟨v, h'⟩, he, hq⟩ : ∃ r, append h vals = some r ∧ Q r.1 r.2 := hx
  refine ⟨fun v1 h1 => v1 = v ∧ h1 = h', ⟨_, he, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨a, b, x, y, h1, rfl, -, -, -, -, -, hd, ha⟩ := append_inv he
  have R := (raises_dec hc (hv _ (by simp)) hd).alloc hn (by simp) ha
  exact ⟨hq, R.2, R.1⟩

/-- `string_append` keeps constructor objects. -/
theorem append_tags : ExtTags (fun f => (grow.lookup f).isSome) ext := by
  refine ext_tags.mono fun f hf => ?_
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hf
  have : f = "lean_native_rt_string_append" ∧ w = 0 := by simpa [grow] using lookup_mem hw
  rw [this.1]; decide

/-- The decided conditions of the theorem. `findBounds` finds the bound. -/
theorem pair_ok : rtEmitOK "say" pairModule [] ["say"] table .x86_64 = true ∧
    findBounds (optimizeModuleCore pairModule) grow ["say"] = [("say", 1)] ∧
    countsOK (optimizeModuleCore pairModule) grow [("say", 1)] = true ∧
    readsOK (optimizeModuleCore pairModule) grow [("say", 1)] = true := by decide +kernel

/-- What the function returns. -/
def pairResult (xs ys : List (BitVec 8)) : ValTree := .node 0 [str (xs ++ ys), str (xs ++ ys)] []

theorem pair_ref (xs ys : List (BitVec 8)) (c : BitVec 8) :
    OmniEval (progOf ext pairModule) (env c) [] (heap xs ys) pairDecl.body
      fun v h => denote h v = some (pairResult xs ys) := by
  refine .callExtern (argVals := [.ptr 2, .ptr 3]) rfl rfl (Qmid := fun v h => v = .ptr 4 ∧ h = _) ⟨(.ptr 4, _), by
      simp [append, dec1_eq, heapAlloc, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell, heap]
      rfl, rfl, rfl⟩ ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .rcInc rfl rfl (.rcDec rfl (by
    simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell]
    rfl) ?_)
  refine .alloc rfl rfl rfl (.ret rfl rfl ?_)
  simp [pairResult, str, bytes, denote, denoteAux, denoteListAux, Heap.lookup?, Heap.writeCell]

/-- **The theorem, applied to `pairDecl`**: for all strings `xs` and `ys`, the emitted function returns the pair or stops
because the model has no memory left. -/
theorem pair_emitted : ∃ llText llEmit fnEmit,
    emitModuleLLVMExtAttr? (selected "say" pairModule [] .x86_64) .x86_64 = some llText ∧
    parseModule llText = some llEmit ∧ llEmit.fns.find? (·.name == "say") = some fnEmit ∧
    ∀ xs ys c, RunsTo llEmit oracle (Full (rtTable table) meaning) fnEmit (llArgs c) (mem xs ys) []
      (Good (Holds 2) .obj at8 (heap xs ys) fun v h => denote h v = some (pairResult xs ys)) := by
  obtain ⟨-, llText, llEmit, hEmit, hParse, -, H⟩ :=
    pipeline_emit_llvm_rt_counts (ext_laws pairModule) "say" [] ["say"] table .x86_64 pair_ok.1 pair_ok.2.2.1 pair_ok.2.2.2
      (Pers := (· < 2)) (laws_congr (model_laws fits _) ext_meaning)
  obtain ⟨d', fnEmit, -, h2, -, hf, run⟩ := H "say" pairDecl 1 rfl (by simp) rfl
  have hr : d'.retTy = .obj := by
    rw [← optimizeModuleCore_eq] at h2
    have : ((optimizeModuleCore pairModule).findDecl? "say").map (·.retTy) = some .obj := by decide +kernel
    rw [h2] at this
    exact Option.some.inj this
  refine ⟨llText, llEmit, fnEmit, hEmit, hParse, hf, fun xs ys c => hr ▸ ?_⟩
  refine run (· < 2) [] (env c) (heap xs ys) _ (args c) (llArgs c) at8 (mem xs ys) [] (say_adm xs ys c) (obsUp_tree _) rfl
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨⟨rfl, ?_⟩, word_norm c⟩, trivial⟩ ?_ (say_mem xs ys) (pair_ref xs ys c)
    (fun _ h => h) append_raises append_tags ?_ ?_ ⟨by decide, fun a ha => Nat.lt_of_lt_of_le ha (show 2 ≤ 4 by decide), fun _ _ => Iff.rfl, ?_⟩
  · show LLVMVal.bits .i8 c = .bits .i8 (BitVec.ofNat 8 (c.setWidth 64).toNat)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  · intro v hv a ha
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst ha
    rcases hv with h | h | h <;> cases h
    · show 2 < 4; decide
    · show 3 < 4; decide
  · intro v hv a ha
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst ha
    rcases hv with h | h | h <;> cases h <;> decide
  · simp [CountsAgree, heap]
  · intro x hx hp
    refine ⟨fun _ => ?_, fun v hv => by rw [(heap_cells hx).2] at hv; cases hv⟩
    simp only [heap, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact absurd (show 0 < 2 by decide) hp
    · exact absurd (show 1 < 2 by decide) hp
    · show 1 + 1 < 2 ^ 31; decide
    · show 1 + 1 < 2 ^ 31; decide

/-! ## Rejections -/

/-- `say` calls `get_stdout`, which can return a persistent object and has no bound in `grow`. No bounds pass the check. -/
theorem counts_refuse_say (w : Nat) : countsOK (optimizeModuleCore sayModule) grow [("say", w)] = false := by
  have h : ((optimizeModuleCore sayModule).findDecl? "say").any (Code.exactEq ·.body sayDecl.body) = true := by
    decide +kernel
  obtain ⟨d, hd, hb⟩ := (Option.any_eq_true _ _).1 h
  have hg : (optimizeModuleCore sayModule).findDecl? "lean_native_rt_get_stdout" = none := by decide +kernel
  simp [countsOK, hd, Code.exactEq_sound _ _ hb, sayDecl, incs, callIncs, hg,
    show grow.lookup "lean_native_rt_get_stdout" = none by decide]

/-- A bound that is too small is refused. -/
theorem counts_refuse_small : countsOK (optimizeModuleCore pairModule) grow [("say", 0)] = false := by decide +kernel

end LeanNative.Proofs.Continuity.RtWitness
