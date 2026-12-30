import LeanNative.Proofs.Continuity.RtCount
import LeanNative.Proofs.Continuity.RtWitness

/-!
# The checks of the counts and of the reads on a function that calls the runtime (`RtCountWitness`)

`pairDecl` appends two strings, takes a second reference to the result and returns a pair of it. `pair_emitted` is
`pipeline_emit_llvm_rt_counts` for this function, with every premise proved, so the premises do not contradict each other.
The heap also has the two streams, which are persistent objects; the function does not reach them. `say` of `RtWitness`
returns a stream. The streams have the persistent mark, so `say_emitted_counts` is the same theorem for `say`, with no object
excluded. Without a bound for `get_stdout` the check refuses it.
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

/-- The assumption on `string_append` holds for `ext`, whatever objects are in `P`. -/
theorem append_raises {P : Addr → Prop} : ExtRaises (grow.lookup ·) P ext := by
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

/-! ## A function that returns a persistent object -/

/-- `grow`, and a bound for `get_stdout`: it takes one reference to the stream. In a heap in which the stream has the mark,
it raises no count at all, but the bound is asked for every heap. -/
def growAll : Bounds := ("lean_native_rt_get_stdout", 1) :: grow

theorem all_cases {f w} (h : growAll.lookup f = some w) :
    (f = "lean_native_rt_get_stdout" ∧ w = 1) ∨ (f = "lean_native_rt_string_append" ∧ w = 0) := by
  simpa [growAll, grow] using lookup_mem h

/-- The assumption on the declared functions holds for `ext` with no object excluded. -/
theorem all_raises : ExtRaises (growAll.lookup ·) (fun _ => False) ext := by
  intro f w vals h Q hg hn hv hc hx
  rcases all_cases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨rfl, h', hi, hq⟩ : vals = [] ∧ ∃ h', heapRcInc h (.ptr 0) 1 = some h' ∧ Q (.ptr 0) h' := hx
    refine ⟨fun v1 h1 => v1 = .ptr 0 ∧ h1 = h', ⟨rfl, _, hi, rfl, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    have old : ∀ c ∈ h.cells, c.2.pers = true ∨ c.2.rc ≤ 1 + 1 ∨
        ∃ o, (c.1, o) ∈ h.cells ∧ o.pers = false ∧ c.2.rc ≤ o.rc + 1 := fun c hc => by
      cases hp : c.2.pers with
      | true => exact .inl rfl
      | false => exact .inr (.inr ⟨c.2, hc, hp, Nat.le_succ _⟩)
    refine ⟨hq, fun _ _ => id, ?_⟩
    obtain ⟨o, ho, ⟨-, rfl⟩ | ⟨hp, rfl⟩⟩ := LeanNative.Proofs.Lowering.ObjRel.heapRcInc_ptr_one hi
    · exact ⟨Nat.le_refl _, fun _ h => h.elim, fun c hc _ => ⟨fun _ _ _ _ => id, old c hc⟩⟩
    · refine ⟨Nat.le_refl _, fun _ h => h.elim, fun c hc _ => ⟨fun _ _ _ _ => id, ?_⟩⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact .inr (.inr ⟨o, mem_of_lookup ho, hp, Nat.le_refl _⟩)
      · exact old c (List.mem_filter.1 hc).1
  · exact append_raises _ _ _ _ _ (by decide) hn hv hc hx

theorem all_tags : ExtTags (fun f => (growAll.lookup f).isSome) ext := by
  refine ext_tags.mono fun f hf => ?_
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hf
  rcases all_cases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

/-- The decided conditions of the theorem for `say`. -/
theorem say_counts_ok : findBounds (optimizeModuleCore sayModule) growAll ["say"] = [("say", 2)] ∧
    countsOK (optimizeModuleCore sayModule) growAll [("say", 2)] = true ∧
    readsOK (optimizeModuleCore sayModule) growAll [("say", 2)] = true := by decide +kernel

/-- **The theorem for a function that takes and returns a persistent object**: `say` calls `get_stdout` and puts the
stream into its result. No object is excluded (`Pers` and `P` are empty). The premise on the start asks nothing of the count
of a marked cell. -/
theorem say_emitted_counts : ∃ llText llEmit fnEmit,
    emitModuleLLVMExtAttr? (selected "say" sayModule [] .x86_64) .x86_64 = some llText ∧
    parseModule llText = some llEmit ∧ llEmit.fns.find? (·.name == "say") = some fnEmit ∧
    ∀ xs ys c, RunsTo llEmit oracle (Full (rtTable table) meaning) fnEmit (llArgs c) (mem xs ys) []
      (Good (Holds 2) .obj at8 (heap xs ys) fun v h => denote h v = some (result xs ys c)) := by
  obtain ⟨-, llText, llEmit, hEmit, hParse, -, H⟩ :=
    pipeline_emit_llvm_rt_counts (ext_laws sayModule) "say" [] ["say"] table .x86_64 say_ok say_counts_ok.2.1 say_counts_ok.2.2
      (Pers := fun _ => False) (laws_congr (model_laws fits _) ext_meaning)
  obtain ⟨d', fnEmit, -, h2, -, hf, run⟩ := H "say" sayDecl 2 rfl (by simp) rfl
  have hr : d'.retTy = .obj := by
    rw [← optimizeModuleCore_eq] at h2
    have : ((optimizeModuleCore sayModule).findDecl? "say").map (·.retTy) = some .obj := by decide +kernel
    rw [h2] at this
    exact Option.some.inj this
  refine ⟨llText, llEmit, fnEmit, hEmit, hParse, hf, fun xs ys c => hr ▸ ?_⟩
  refine run (fun _ => False) [] (env c) (heap xs ys) _ (args c) (llArgs c) at8 (mem xs ys) [] (say_adm xs ys c) (obsUp_tree _) rfl
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨⟨rfl, ?_⟩, word_norm c⟩, trivial⟩ ?_ (say_mem xs ys) (say_ref xs ys c)
    (fun _ h => h) all_raises all_tags (fun _ _ _ _ => id) ?_
    ⟨by decide, fun _ h => h.elim, fun _ h => h.elim, fun x hx _ => ⟨fun hm => ?_, fun _ _ _ _ => id⟩⟩
  · show LLVMVal.bits .i8 c = .bits .i8 (BitVec.ofNat 8 (c.setWidth 64).toNat)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  · intro v hv a ha
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst ha
    rcases hv with h | h | h <;> cases h
    · show 2 < 4; decide
    · show 3 < 4; decide
  · simp [CountsAgree, heap]
  · simp only [heap, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · cases hm
    · cases hm
    · show 1 + 2 < 2 ^ 31; decide
    · show 1 + 2 < 2 ^ 31; decide

/-! ## Rejections -/

/-- `say` calls `get_stdout`, which has no bound in `grow`. No bounds pass the check. -/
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
