import LeanNative.Proofs.Ingest.IngestPartWitness

/-!
# Witness for `ingest_sound_closed_world` (`LeanNative.Proofs.Ingest.IngestPartWorldWitness`)

`entry (a : UInt64) (w : world) := callInc a` and `outer (a : UInt64) := entry a ◾`, with `entry` in the callee table, as
production has it. Lean writes `◾` for a world token that it does not need. `entry` is marked `unsafe`, and the table marks it
as an accepted copy of the toolchain's `while` loop: that is how such a copy reaches the theorem.

* `world_part_ok`, `old_check_rejects`: the part passes `closedPartOKW` and not `closedPartOK`.
* `part_sound_entry`: the lowered `entry` gets one argument, and does what the source does with two.
* `part_sound_outer`: the call `entry a ◾` is a call with one argument.

Refused:

* `untabled_call_rejected`: the same call if `entry` is not in the table. Ingest then drops the argument by its own class,
  and `CexWorld.refutesCall` shows such a call that goes wrong.
* `wrong_class_rejected`: `entry ◾ ◾`. Only the world parameter takes any argument.
* `unmarked_copy_rejected`: `entry` without the mark of the table, also if another name has it. `unmarked_safe_ok`: the
  same table takes a safe `entry`.
* `polymorphic_world_rejected`: a parameter of type `lcVoid α`. Ingest drops it, and `bindL?` binds the argument.

`spin_inFragment`, `spin_no_run`: the check takes a loop without end, and the source has no evaluation for it.
-/

namespace LeanNative.Proofs.Ingest.IngestPartWorldWitness
open Lean.Compiler.LCNF (Code LetDecl Arg Decl)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Ingest.IngestSoundWitness LeanNative.Proofs.Ingest.IngestPartWitness
open LeanNative.Semantics.Wave1Specs

def fvW : Lean.FVarId := { name := `w0 }

/-- `entry` with the mark `unsafe`, as Lean gives it to the copies of the toolchain's `while` loop. -/
def entryCopy : Decl .impure := { entryDecl with safe := false }

theorem mangle_entry : mangleDeclName "" `entry = "l_entry" := by
  have h : String.Internal.mangle "entry" = "entry" := by mangle_str
  mangle_decl h
theorem mangle_outer : mangleDeclName "" `outer = "l_outer" := by
  have h : String.Internal.mangle "outer" = "outer" := by mangle_str
  mangle_decl h

/-- `outer a := entry args`. -/
def outerWith (args : Array (Arg .impure)) : Decl .impure :=
  { wrapDecl `outer `entry with
    value := .code (.let { fvarId := fvR, binderName := `r, type := u64, value := .fap `entry args } (.return fvR)) }

def outerDecl : Decl .impure := outerWith #[.fvar fvA, .erased]

/-- `whileCopy`: `BuildExe.whileCopies` has accepted the declaration. -/
def entryInfo : CalleeInfo :=
  { sym := "l_entry", keep := [true, false], params := [.scalar .i64], retTy := .scalar .i64, arity := 2,
    isExtern := false, whileCopy := true }

def table : List (Lean.Name × CalleeInfo) := (`entry, entryInfo) :: callees

def src : LProg := { lp with decls := [sampleImpureAddOneLCNF, callLocalDecl, entryCopy, outerDecl] }
def keepAll : List Lean.Name := [`inc64, `callInc, `entry, `outer]

def low (d : Decl .impure) : LNIR0.Decl :=
  match lowerImpureDecl d "" 16384 table with
  | .ok dN => dN
  | .error _ => default

def tgt : ProgEnv :=
  { decls := [low sampleImpureAddOneLCNF, low callLocalDecl, low entryCopy, low outerDecl], extCall := extN }

theorem src_part : part keepAll src.decls = src.decls := rfl

theorem low_name {d : Decl .impure} {s : String} (h : (low d).name = mangleDeclName "" d.name)
    (hs : mangleDeclName "" d.name = s) : (low d).name = s := h.trans hs

theorem n1 : (low sampleImpureAddOneLCNF).name = "l_inc64" := low_name rfl mangle_inc64
theorem n2 : (low callLocalDecl).name = "l_callInc" := low_name rfl mangle_callInc
theorem n3 : (low entryCopy).name = "l_entry" := low_name rfl mangle_entry
theorem n4 : (low outerDecl).name = "l_outer" := low_name rfl mangle_outer

theorem find1 : tgt.decls.find? (·.name == "l_inc64") = some (low sampleImpureAddOneLCNF) := by simp [tgt, n1]
theorem find2 : tgt.decls.find? (·.name == "l_callInc") = some (low callLocalDecl) := by simp [tgt, n1, n2]
theorem find3 : tgt.decls.find? (·.name == "l_entry") = some (low entryCopy) := by simp [tgt, n1, n2, n3]
theorem find4 : tgt.decls.find? (·.name == "l_outer") = some (low outerDecl) := by simp [tgt, n1, n2, n3, n4]

theorem valid_table {d : Decl .impure} {dN : LNIR0.Decl} (hn : dN.name = mangleDeclName "" d.name)
    (h : IngestValidate.normDecl d "" 16384 table = some (dN.params, dN.retTy, IngestValidate.encCode dN.body))
    (hr : dN.recursive = d.recursive) : IngestValidate.validateDecl d dN "" 16384 table = true := by
  simp [IngestValidate.validateDecl, IngestValidate.validateBody, hn, h, hr]

theorem lowered_of {d : Decl .impure} {s : String} {dN : LNIR0.Decl} (hs : mangleDeclName "" d.name = s)
    (hl : lowerImpureDecl d "" 16384 table = .ok dN) (hf : tgt.decls.find? (·.name == s) = some dN)
    (hv : IngestValidate.validateDecl d dN "" 16384 table = true) : loweredIn "" table [d] tgt.decls = true := by
  subst hs
  simp only [loweredIn, List.all_cons, List.all_nil, hf, hl, hv, Bool.and_self]

theorem src_lowered : loweredIn "" table src.decls tgt.decls = true := by
  have h1 := lowered_of (d := sampleImpureAddOneLCNF) mangle_inc64 rfl find1 (valid_table rfl rfl rfl)
  have h2 := lowered_of (d := callLocalDecl) mangle_callInc rfl find2 (valid_table rfl rfl rfl)
  have h3 := lowered_of (d := entryCopy) mangle_entry rfl find3 (valid_table rfl rfl rfl)
  have h4 := lowered_of (d := outerDecl) mangle_outer rfl find4 (valid_table rfl rfl rfl)
  simp only [loweredIn, List.all_cons, List.all_nil, Bool.and_true] at h1 h2 h3 h4
  simp only [loweredIn, src, List.all_cons, List.all_nil, h1, h2, h3, h4, Bool.and_self]

theorem src_mangle : MangleInjective "" [`inc64, `callInc, `entry, `outer] table = true := by
  unfold MangleInjective
  simp only [table, List.all_cons, List.map_cons, List.map_nil, mangle_inc64, mangle_callInc, mangle_entry, mangle_outer]
  decide

theorem src_apply : noApplyDecl tgt.decls = true :=
  noApply_of (ns := ["l_inc64", "l_callInc", "l_entry", "l_outer"])
    (by simp only [tgt, List.map_cons, List.map_nil, n1, n2, n3, n4]) (by decide)

theorem world_part_ok : closedPartOKW "" table src.decls keepAll tgt.decls = true := by
  have hF : ProgInFragment { decls := src.decls } table = true := by decide
  have hS : progSimFragW { decls := src.decls } table = true := by decide
  have hC : ∀ C, (tabled C `entry).isSome = true → src.decls.all (declCallsOK src.decls C) = true := by
    intro C hC
    have h3 : declCallsOK src.decls C entryCopy = true := by
      refine callOK_both (S := src.decls) (fn := `callInc) (Γ := [(fvW, .void), (fvA, .word .i64)]) (dc := .word .i64) (args := #[.fvar fvA])
        (dd := callLocalDecl) rfl rfl ?_
      cases (tabled C `callInc).isSome <;> rfl
    have h4 : declCallsOK src.decls C outerDecl = true := by
      refine callOK_both (S := src.decls) (fn := `entry) (Γ := [(fvA, .word .i64)]) (dc := .word .i64) (args := #[.fvar fvA, .erased])
        (dd := entryCopy) rfl rfl ?_
      rw [hC]; rfl
    rw [List.all_eq_true]
    intro d hd
    simp only [src, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · rfl
    · exact callInc_callsOK rfl
    · exact h3
    · exact h4
  have hE : (tabled (table.filter (callable (closedOut table src.decls tgt.decls) src.decls ·.1)) `entry).isSome =
      true := rfl
  simp only [closedPartOKW, partOKW, src_part, hF, hS, hC _ hE, src_lowered, src_apply, Bool.and_true, Bool.true_and]
  exact src_mangle

theorem old_check_rejects (made : List LNIR0.Decl) : closedPartOK "" table src.decls keepAll made = false := by
  have h : progSimFrag { decls := part keepAll src.decls } table = false := by decide
  simp only [closedPartOK, partOK, h, Bool.false_and, Bool.and_false]

theorem table_ext {fn info} (h : tabled table fn = some info) (hf : fn = `extAdd2) : info = IngestSoundWitness.extInfo := by
  subst hf
  exact (Option.some.inj h).symm

theorem src_extConf : ExtResultsConform table src.extCall := by
  intro fn info ht args h Q hA hh hE
  cases table_ext ht hE.1
  exact wit_extConf fn IngestSoundWitness.extInfo (by rw [hE.1]; rfl) args h Q hA hh hE

theorem src_oracle : OracleAgree table src.extCall tgt.extCall := by
  intro f info hf args h Q hE
  have hi : info = IngestSoundWitness.extInfo := by
    obtain ⟨rfl, -⟩ := hE
    exact (Option.some.inj hf).symm
  subst hi
  exact wit_oracle f IngestSoundWitness.extInfo (by rw [hE.1]; rfl) args h Q hE

theorem tgt_shim {ok : HeapObj → Prop} : ShimAgreeOn ok tgt where
  ext := by
    intro s hs
    rw [List.find?_eq_none]
    intro d hd hb
    have hn : d.name ∈ ["l_inc64", "l_callInc", "l_entry", "l_outer"] := by
      simp only [tgt, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp [n1, n2, n3, n4]
    rw [beq_iff_eq.1 hb] at hn
    rcases hs with rfl | rfl | rfl | rfl | ⟨ty, sw, hsw⟩
    · exact absurd hn (by decide)
    · exact absurd hn (by decide)
    · exact absurd hn (by decide)
    · exact absurd hn (by decide)
    · rcases sset_sym hsw with rfl | rfl | rfl | rfl <;> exact absurd hn (by decide)
  oset := (wit_shim (ok := ok)).oset
  uset := (wit_shim (ok := ok)).uset
  sset := (wit_shim (ok := ok)).sset
  setTag := (wit_shim (ok := ok)).setTag
  del := (wit_shim (ok := ok)).del

theorem run_entry {ok : HeapObj → Prop} (x : BitVec 64) :
    LCNFEvalOn ok src [(fvW, .unit), (fvA, .word .i64 x)] [] {}
      (.let { fvarId := fvR, binderName := `r, type := u64, value := .fap `callInc #[.fvar fvA] } (.return fvR))
      (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) :=
  .fapLocal (dd := callLocalDecl) (Qmid := fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) rfl rfl (fun _ => rfl)
    rfl rfl rfl (.fapLocal rfl rfl hnp_inc64 rfl LCNFEvalWit.inc64_value (LCNFEvalWit.inc64_bind x)
      (LCNFEvalWit.inc64_lcnfEval src x {}) fun _ _ ⟨hv, hh⟩ => .ret rfl (by subst hv; rfl) ⟨by subst hv; rfl, hh⟩)
    fun _ _ ⟨hv, hh⟩ => .ret rfl (by subst hv; rfl) ⟨by subst hv; rfl, hh⟩

theorem run_outer {ok : HeapObj → Prop} (x : BitVec 64) :
    LCNFEvalOn ok src [(fvA, .word .i64 x)] [] {}
      (.let { fvarId := fvR, binderName := `r, type := u64, value := .fap `entry #[.fvar fvA, .erased] } (.return fvR))
      (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) :=
  .fapLocal (dd := entryCopy) rfl rfl (fun _ => rfl) rfl rfl rfl
    (Qmid := fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) (run_entry x)
    fun _ _ ⟨hv, hh⟩ => .ret rfl (by subst hv; rfl) ⟨by subst hv; rfl, hh⟩

theorem inputs_entry (x : BitVec 64) : InputsConform entryCopy [.word .i64 x, .unit] {} := by
  refine ⟨?_, heapConformB_empty⟩
  show (valClsB (.word .i64 x) (.word .i64) && (valClsB .unit .void && true)) = true
  simp [valClsB, clamp_i64]

/-- The lowered `entry` gets the number only. -/
theorem part_sound_entry (x : BitVec 64) :
    ∃ dN envN, tgt.decls.find? (·.name == "l_entry") = some dN ∧
      bindParamList dN.params [.word .i64 x] [] = some envN ∧
      OmniEval tgt envN [] {} dN.body (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) := by
  obtain ⟨dN, envN, h1, h2, h3, -⟩ := ingest_sound_closed_world (lp := src) (p := tgt) world_part_ok src_extConf
    applyResultsConform_none src_oracle applyAgree_none tgt_shim (d := entryCopy) (by rw [src_part]; simp [src]) rfl (inputs_entry x) rfl (run_entry x)
  exact ⟨dN, envN, by rw [← mangle_entry]; exact h1, h2, h3⟩

/-- `entry a ◾` runs as the source says. -/
theorem part_sound_outer (x : BitVec 64) :
    ∃ dN envN, tgt.decls.find? (·.name == "l_outer") = some dN ∧
      bindParamList dN.params [.word .i64 x] [] = some envN ∧
      OmniEval tgt envN [] {} dN.body (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) := by
  obtain ⟨dN, envN, h1, h2, h3, -⟩ := ingest_sound_closed_world (lp := src) (p := tgt) world_part_ok src_extConf
    applyResultsConform_none src_oracle applyAgree_none tgt_shim (d := outerDecl) (by rw [src_part]; simp [src]) rfl (args := [.word .i64 x])
    ⟨args_u64 _ rfl x, heapConformB_empty⟩ rfl (run_outer x)
  exact ⟨dN, envN, by rw [← mangle_outer]; exact h1, h2, h3⟩

/-! ## Refused -/

/-- `src` with an `entry` that is not `unsafe`, so that only the call without a table entry is wrong. -/
def safeDecls : List (Decl .impure) := [sampleImpureAddOneLCNF, callLocalDecl, entryDecl, outerDecl]

theorem untabled_call_rejected : ProgInFragment { decls := safeDecls } callees = false := by decide

theorem untabled_part_rejected (made : List LNIR0.Decl) :
    closedPartOKW "" callees safeDecls keepAll made = false := by
  have h : ProgInFragment { decls := part keepAll safeDecls } callees = false := by decide
  simp only [closedPartOKW, partOKW, h, Bool.false_and]

/-- `src` with `outer a := entry ◾ ◾`. -/
def wrongDecls : List (Decl .impure) :=
  [sampleImpureAddOneLCNF, callLocalDecl, entryCopy, outerWith #[.erased, .erased]]

theorem wrong_class_rejected (made : List LNIR0.Decl) :
    closedPartOKW "" table wrongDecls keepAll made = false := by
  have h : ProgInFragment { decls := part keepAll wrongDecls } table = false := by decide
  simp only [closedPartOKW, partOKW, h, Bool.false_and]

/-- `entry` with `w : lcVoid α`. -/
def polyDecl : Decl .impure :=
  { entryCopy with params := #[{ fvarId := fvA, binderName := `a, type := u64, borrow := false },
      { fvarId := fvW, binderName := `w, type := .app (Lean.mkConst ``lcVoid) (Lean.mkConst `α), borrow := false }] }

theorem polymorphic_world_rejected (made : List LNIR0.Decl) :
    closedPartOKW "" table [sampleImpureAddOneLCNF, callLocalDecl, polyDecl] keepAll made = false := by
  have h : ProgInFragment { decls := part keepAll [sampleImpureAddOneLCNF, callLocalDecl, polyDecl] } table = false := by
    decide
  simp only [closedPartOKW, partOKW, h, Bool.false_and]

/-- `table` without the mark of `entry`, and with that mark on another name. -/
def unmarked : List (Lean.Name × CalleeInfo) :=
  (`entry, { entryInfo with whileCopy := false }) :: (`other, entryInfo) :: callees

theorem unmarked_copy_rejected (made : List LNIR0.Decl) :
    closedPartOKW "" unmarked src.decls keepAll made = false := by
  have h : ProgInFragment { decls := part keepAll src.decls } unmarked = false := by decide
  simp only [closedPartOKW, partOKW, h, Bool.false_and]

/-- Only the mark is wrong: the same table takes the same program if `entry` is not `unsafe`. -/
theorem unmarked_safe_ok :
    ProgInFragment { decls := safeDecls } unmarked = true := by decide

/-! ## A loop without end -/

def spinBody : Code .impure :=
  .let { fvarId := fvR, binderName := `r, type := u64, value := .fap `spin #[.fvar fvA] } (.return fvR)

/-- `spin a := spin a`, marked `unsafe`. -/
def spinCopy : Decl .impure := { wrapDecl `spin `spin with value := .code spinBody, safe := false, recursive := true }

def spinTable : List (Lean.Name × CalleeInfo) :=
  [(`spin, { sym := "l_spin", keep := [true], params := [.scalar .i64], retTy := .scalar .i64, arity := 1,
             isExtern := false, whileCopy := true })]

def spinProg : LProg := { lp with decls := [spinCopy] }

theorem spin_inFragment : ProgInFragment { decls := [spinCopy] } spinTable = true := by decide

/-- `spin` has no evaluation with any result, so `ingest_sound_closed_world` says nothing about a call of it. -/
theorem spin_no_run (ρ : LEnv) (jps : List LJPEntry) (h : Heap) (Q : Val → Heap → Prop) :
    ¬ LCNFEval spinProg ρ jps h spinBody Q := by
  intro hE
  generalize hc : spinBody = c at hE
  induction hE with
  | fapLocal hd _ _ hf hb _ _ _ ih _ =>
    cases hc
    cases hd
    cases hf
    cases hb
    exact ih rfl
  | fapExt hd _ _ hf =>
    cases hc
    cases hd
    cases hf
  | fapPrim hd _ hp =>
    cases hc
    cases hd
    cases hp
  | _ => cases hc <;> contradiction

end LeanNative.Proofs.Ingest.IngestPartWorldWitness
