import LeanNative.Proofs.Continuity.JointFinal

/-!
# The counts and tags for the joint model (`LeanNative.Proofs.Continuity.JointCounts`)

`pipeline_emit_llvm_rt_counts` replaces two conditions on the run by checks on the code, and asks two more laws of the declared
functions: a bound on the references that a call takes (`ExtRaises`) and that a constructor object stays one (`ExtTags`). `joint_raises`
and `joint_tags` prove both for `joint` and every function of `table`, with the bound 0. `program_counts` is that theorem
for `program`.

This is a witness: it shows that the laws do not contradict each other. It does not show that the C runtime obeys them.
-/

namespace LeanNative.Proofs.Continuity.Joint

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Lowering.RtSim
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.ArrayShim

/-- What a declared function of `joint` does to the heap: nothing, one new array, or its array argument is written or replaced. -/
def Step (vs : List Val) (h : Heap) (v : Val) (h' : Heap) : Prop :=
  (h' = h ∧ ∀ a, v ≠ .ptr a) ∨
  (∃ xs, AllImm xs ∧ v = .ptr h.nextAddr ∧ h' = freshArr h xs) ∨
  (∃ a o xs, .ptr a ∈ vs ∧ h.lookup? a = some o ∧ o.tag = arrTag ∧ (∀ x ∈ xs, x ∈ o.objs ∨ ∃ n, x = .imm n) ∧
    v = .ptr a ∧ h' = h.writeCell a ⟨1, arrTag, xs, [], false⟩) ∨
  ∃ a xs, .ptr a ∈ vs ∧ AllImm xs ∧ v = .ptr h.nextAddr ∧ h' = freshArr (h.eraseCell a) xs

theorem arr_step {f : String} {vs : List Val} {h : Heap} {Q : Val → Heap → Prop} (hc : arr f vs h Q) :
    arr f vs h fun v h' => Q v h' ∧ Step vs h v h' := by
  have imm : ∀ n, Step vs h (.imm n) h := fun n => .inl ⟨rfl, by simp⟩
  have put : ∀ {a : Addr} {o : HeapObj} {i n : Nat}, .ptr a ∈ vs → h.lookup? a = some o → o.tag = arrTag →
      Step vs h (.ptr a) (h.writeCell a ⟨1, arrTag, o.objs.set i (.imm n), [], false⟩) := fun hm hl ht =>
    .inr (.inr (.inl ⟨_, _, _, hm, hl, ht, fun x hx => (List.mem_or_eq_of_mem_set hx).imp id fun e => ⟨_, e⟩, rfl, rfl⟩))
  rcases hc with ⟨n, a, b, q⟩ | ⟨n, a, b, c, q⟩ | ⟨n, a, b, c, d, e, g, q⟩ | ⟨n, a, b, c, d, e, g, i, j, k, q⟩ |
    ⟨n, a, b, c, d, e, g, i, j, k, q⟩ | ⟨n, a, b, c, d, e, g, i, j, q⟩ | ⟨n, a, b, c, d, e, g, i, j, k, q⟩ |
    ⟨n, a, b, c, d, e, g, i, q⟩ | ⟨n, a, b, c, d, e, g, i, q⟩
  · exact .inl ⟨n, a, b, ⟨q.1, .inr (.inl ⟨[], (fun _ h => nomatch h), rfl, rfl⟩)⟩, q.2⟩
  · exact .inr (.inl ⟨n, a, b, c, ⟨q.1, .inr (.inl ⟨_, fun x hx => ⟨_, List.eq_of_mem_replicate hx⟩, rfl, rfl⟩)⟩, q.2⟩)
  · refine .inr (.inr (.inl ⟨n, a, b, c, d, e, g, fun v h' ho => ⟨⟨(q v h' ho).1, ?_⟩, (q v h' ho).2⟩⟩))
    have all : AllImm (c ++ [.imm b]) := fun x hx => by
      rcases List.mem_append.1 hx with h1 | h1
      · exact e x h1
      · exact ⟨b, List.mem_singleton.1 h1⟩
    have hm : .ptr a ∈ vs := by rw [d]; exact List.mem_cons_self
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inr (.inl ⟨a, _, _, hm, g, rfl, fun x hx => .inr (all x hx), rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨a, _, hm, all, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, k, ⟨q.1, imm _⟩, q.2⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, k, ⟨q.1, imm _⟩, q.2⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, ⟨q.1, put (by rw [g]; exact List.mem_cons_self) i rfl⟩, q.2⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, k,
      ⟨q.1, put (by rw [g]; exact List.mem_cons_self) j rfl⟩, q.2⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, ⟨q.1, .inl ⟨rfl, by simp⟩⟩, q.2⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨n, a, b, c, d, e, g, i, ⟨q.1, imm _⟩, q.2⟩)))))))

/-- Every function but the stores does one `Step`. -/
theorem joint_step {f : String} (hf : f ∉ storeNames) {vs : List Val} {h : Heap} {Q : Val → Heap → Prop} (hc : joint f vs h Q) :
    joint f vs h fun v h' => Q v h' ∧ Step vs h v h' := by
  rcases hc with ⟨rfl, v, e, q⟩ | hc | ⟨h', hs, -⟩ | ⟨r, hn, q⟩
  · exact .inl ⟨rfl, v, e, fun w hw => ⟨q w hw, .inl ⟨rfl, by simp⟩⟩⟩
  · exact .inr (.inl (arr_step hc))
  · exact absurd (store_mem hs) hf
  · refine .inr (.inr (.inr ⟨r, hn, q, .inl ⟨rfl, fun a e => ?_⟩⟩))
    rcases nat_result hn with ⟨n, rfl, -⟩ | ⟨s, w, rfl, -⟩ <;> cases e

variable {P : Addr → Prop} {h h' : Heap} {vs : List Val} {v : Val}

theorem raises_put {a : Addr} {o : HeapObj} (hF : ∀ c ∈ h.cells, ¬ P c.1 → ∀ v ∈ c.2.objs, Outside P v) (ha : ¬ P a)
    (ho : o.rc ≤ 1) (hs : ∀ v ∈ o.objs, Outside P v) : Raises P 0 h (h.writeCell a o) := by
  refine ⟨Nat.le_refl _, held_write ha, fun c hc hp => ?_⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨hs, .inr (.inl (by simpa using ho))⟩
  · have hm := (List.mem_filter.1 hc).1
    refine ⟨hF c hm hp, ?_⟩
    cases e : c.2.pers
    · exact .inr (.inr ⟨_, hm, e, Nat.le_refl _⟩)
    · exact .inl rfl

theorem raises_erase {a : Addr} (hF : ∀ c ∈ h.cells, ¬ P c.1 → ∀ v ∈ c.2.objs, Outside P v) (ha : ¬ P a) :
    Raises P 0 h (h.eraseCell a) := by
  refine ⟨Nat.le_refl _, held_erase ha, fun c hc hp => ?_⟩
  have hm := (List.mem_filter.1 hc).1
  refine ⟨hF c hm hp, ?_⟩
  cases e : c.2.pers
  · exact .inr (.inr ⟨_, hm, e, Nat.le_refl _⟩)
  · exact .inl rfl

theorem step_raises (S : Step vs h v h') (hn : ∀ a, P a → a < h.nextAddr) (hv : ∀ v ∈ vs, Outside P v)
    (hF : ∀ c ∈ h.cells, ¬ P c.1 → ∀ v ∈ c.2.objs, Outside P v) : Outside P v ∧ Raises P 0 h h' := by
  have imm : ∀ {xs}, AllImm xs → ∀ x ∈ xs, Outside P x := fun ha x hx a e => by
    obtain ⟨n, rfl⟩ := ha x hx; cases e
  have new : ¬ P h.nextAddr := fun hp => Nat.lt_irrefl _ (hn _ hp)
  rcases S with ⟨rfl, hv⟩ | ⟨xs, hx, rfl, rfl⟩ | ⟨a, o, xs, hm, hl, -, hx, rfl, rfl⟩ | ⟨a, xs, hm, hx, rfl, rfl⟩
  · refine ⟨fun a e => absurd e (hv a), Nat.le_refl _, fun _ _ => Iff.rfl, fun c hc hp => ⟨hF c hc hp, ?_⟩⟩
    cases e : c.2.pers
    · exact .inr (.inr ⟨_, hc, e, Nat.le_refl _⟩)
    · exact .inl rfl
  · have R := raises_put (o := ⟨1, arrTag, xs, [], false⟩) hF new (Nat.le_refl 1) (imm hx)
    exact ⟨fun a e => by cases e; exact new, Nat.le_succ _, R.held, R.free⟩
  · have ha : ¬ P a := hv _ hm a rfl
    refine ⟨fun b e => by cases e; exact ha, raises_put hF ha (Nat.le_refl 1) fun x hm => ?_⟩
    rcases hx x hm with h1 | ⟨n, rfl⟩
    · exact hF _ (mem_of_lookup hl) ha x h1
    · intro a e; cases e
  · have ha : ¬ P a := hv _ hm a rfl
    have E := raises_erase hF ha
    have R := raises_put (h := h.eraseCell a) (o := ⟨1, arrTag, xs, [], false⟩) (a := h.nextAddr) (fun c hc hp => (E.free c hc hp).1) new
      (Nat.le_refl 1) (imm hx)
    refine ⟨fun b e => by cases e; exact new, Nat.le_succ _, fun c hp => (R.held c hp).trans (E.held c hp), fun c hc hp => ?_⟩
    obtain ⟨h1, h2⟩ := R.free c hc hp
    refine ⟨h1, h2.imp id (Or.imp id fun ⟨o, ho, hq⟩ => ⟨o, (List.mem_filter.1 ho).1, hq⟩)⟩

theorem step_tags (S : Step vs h v h') (hL : LiveBelow h) : TagsKept h h' := by
  have T := TagsKept.refl hL
  have new : ∀ {h1 : Heap} {xs}, h1.nextAddr = h.nextAddr → TagsKept h h1 → TagsKept h (freshArr h1 xs) := by
    intro h1 xs e H
    refine ⟨Nat.le_trans H.next (Nat.le_succ _), fun b o' hl => ?_⟩
    rcases lookup_write_live (h := h1) (b := b) hl with ⟨rfl, -⟩ | hl
    · exact ⟨Nat.lt_succ_self _, fun hb => absurd (e ▸ hb) (Nat.lt_irrefl _)⟩
    · exact ⟨Nat.lt_succ_of_lt (H.cell b o' hl).1, (H.cell b o' hl).2⟩
  rcases S with ⟨rfl, -⟩ | ⟨xs, -, -, rfl⟩ | ⟨a, o, xs, -, hl, ht, -, -, rfl⟩ | ⟨a, xs, -, -, -, rfl⟩
  · exact T
  · exact new rfl T
  · exact T.write (hL a o hl) (.inr ⟨o, hl, ht⟩)
  · exact new rfl (T.erase a)

/-- The bound 0 for every function of `table`. -/
def noGrow : Bounds := table.map fun p => (p.1, 0)

theorem grow_cases {f : String} {w : Nat} (h : noGrow.lookup f = some w) : w = 0 ∧ f ∉ storeNames := by
  have : ∀ p ∈ noGrow, p.2 = 0 ∧ p.1 ∉ storeNames := by decide
  exact this _ (lookup_mem h)

/-- **No declared function of `joint` takes a reference**, and none reaches an object in `P` that its arguments do not reach. -/
theorem joint_raises {P : Addr → Prop} : ExtRaises (noGrow.lookup ·) P joint := by
  intro f w vals h Q hg hn hv hF hc
  obtain ⟨rfl, hf⟩ := grow_cases hg
  exact ⟨_, joint_step hf hc, fun v h' q => ⟨q.1, step_raises q.2 hn hv hF⟩⟩

/-- **A constructor object stays one** in every call of a declared function of `joint`. -/
theorem joint_tags : ExtTags (fun f => (noGrow.lookup f).isSome) joint := by
  intro f vals h Q hg hL hc
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hg
  exact ⟨_, joint_step (grow_cases hw).2 hc, fun v h' q => ⟨q.1, step_tags q.2 hL⟩⟩

end LeanNative.Proofs.Continuity.Joint

namespace LeanNative.Proofs.Continuity.JointWitness

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs
open LeanNative.Backend
open LeanNative.Proofs.Lowering.RtSim LeanNative.Proofs.Continuity.RtModel
open LeanNative.Proofs.Passes LeanNative.Proofs.Passes.PipelineRefines LeanNative.Proofs.Passes.UnpackLoopsPass
open LeanNative.Proofs.Continuity.RtWitness (obsUp_tree)
open LeanNative.Proofs.Continuity.Joint

/-- No function but `go` takes a reference. `go`, which reads a field of its argument, is not called any more and has no bound. -/
def bounds : Bounds := (emitted.filter (· != "go")).map (·, 0)

/-- The checks of the counts and of the reads accept the optimized `program`. -/
theorem counts_ok : countsOK (optimizeAll program) noGrow bounds = true ∧ readsOK (optimizeAll program) noGrow bounds = true := by
  decide +kernel

/-- The function `main` of the module that the loop stage gives has the old parameters and returns 19 as well. -/
theorem unpacked_run : ((unpackLoops program).decls.find? (·.name == "main")).any (fun d =>
    decide (d.params = mainDecl.params) && runs (unpackLoops program) 400 env [] start d.body is19) = true := by decide +kernel

/-- **The theorem with the checks on the code, applied to `program`**, with every premise proved. It starts after the loop stage.
Unlike in `program_emitted`, a call may stop if the model has no memory left. -/
theorem program_counts : ∃ llText llEmit fnEmit,
    emitModuleLLVMExtAttr? (selected "joint" (unpackLoops program) [] .x86_64) .x86_64 = some llText ∧
    parseModule llText = some llEmit ∧ llEmit.fns.find? (·.name == "main") = some fnEmit ∧
    RunsTo llEmit jointC (Full (rtTable base) pick) fnEmit [.ptr 7#64] mem []
      (Good (Holds 0) .obj at8 start fun v h => denote h v = some (.imm 19)) := by
  obtain ⟨d, hd, hm⟩ := (Option.any_eq_true _ _).1 unpacked_run
  obtain ⟨hp, hb⟩ := Bool.and_eq_true_iff.1 hm
  replace hp := of_decide_eq_true hp
  obtain ⟨-, llText, llEmit, hEmit, hParse, -, H⟩ :=
    pipeline_emit_llvm_rt_counts (stage_laws (unpackLoops program)) "joint" [] emitted Joint.table .x86_64 program_ok counts_ok.1 counts_ok.2
      (joint_laws_counts fun _ => False)
  obtain ⟨d', fnEmit, -, h2, -, hf, run⟩ := H "main" d 0 hd (by decide) (by decide)
  have hr : d'.retTy = .obj := by
    rw [← optimizeModuleCore_eq] at h2
    have : ((optimizeAll program).findDecl? "main").map (·.retTy) = some .obj := by decide +kernel
    rw [show optimizeAll program = optimizeModuleCore (unpackLoops program) from rfl, h2] at this
    exact Option.some.inj this
  refine ⟨llText, llEmit, fnEmit, hEmit, hParse, hf, hr ▸ ?_⟩
  rw [hp] at run
  refine run (fun _ => False) [] env start _ [.imm 3] [.ptr 7#64] at8 mem [] start_adm (obsUp_tree (.imm 19)) rfl
    ⟨⟨7#64, ⟨rfl, by decide⟩, rfl⟩, trivial⟩ ?_ start_mem ((runs_omni hb).mono fun v h e => ?_)
    (fun _ h => h) joint_raises joint_tags (fun _ _ _ _ => id) (fun _ h => nomatch h)
    ⟨by decide, fun _ h => h.elim, fun _ h => h.elim, fun _ h => nomatch h⟩
  · intro v hv a ha
    rw [List.mem_singleton.1 hv] at ha; cases ha
  · rw [is19_eq e]; simp [denote, denoteAux]

end LeanNative.Proofs.Continuity.JointWitness
