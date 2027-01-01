import LeanNative.Proofs.Ingest.IngestPart
import LeanNative.Proofs.Ingest.IngestSoundWitness

/-!
# Witness for `ingest_sound_closed` (`LeanNative.Proofs.Ingest.IngestPartWitness`)

The program of `IngestSoundWitness` with an entry point `entry (a : UInt64) (w : world) := callInc a`. The module holds
`inc64` and `callInc` only, as when `build-exe` leaves the rest in stock C.

* `whole_rejected`: the world token puts the program outside `ingest_sound_final`.
* `part_ok`, `part_sound_callInc`: `inc64` and `callInc` pass, and the module runs `callInc` as the source does.
* `open_part_rejected`: without `inc64` the part is not closed, and `callInc` is refused.
* `wrong_module_rejected`: a module whose `callInc` returns its argument is refused.
-/

namespace LeanNative.Proofs.Ingest.IngestPartWitness
open Lean.Compiler.LCNF (Code LetDecl Arg Decl)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Ingest.IngestSoundWitness LeanNative.Semantics.Wave1Specs

def entryDecl : Decl .impure :=
  { name := `entry, levelParams := [], type := .forallE `a u64 u64 .default,
    params := #[{ fvarId := fvA, binderName := `a, type := u64, borrow := false },
      { fvarId := { name := `w0 }, binderName := `w, type := Lean.mkConst ``lcVoid, borrow := false }], safe := true,
    value := .code (.let { fvarId := fvR, binderName := `r, type := u64, value := .fap `callInc #[.fvar fvA] }
      (.return fvR)),
    recursive := false, inlineAttr? := none }

def whole : LProg := { lp with decls := entryDecl :: lp.decls }
def keep : List Lean.Name := [`inc64, `callInc]
def made : ProgEnv := { decls := [lowered sampleImpureAddOneLCNF, lowered callLocalDecl], extCall := extN }

theorem whole_rejected : progSimFrag whole callees = false := by decide

theorem part_decls : part keep whole.decls = [sampleImpureAddOneLCNF, callLocalDecl] := rfl

theorem name_inc64 : (lowered sampleImpureAddOneLCNF).name = "l_inc64" := mangle_inc64
theorem name_callInc : (lowered callLocalDecl).name = "l_callInc" := mangle_callInc

theorem find_inc64 : made.decls.find? (·.name == "l_inc64") = some (lowered sampleImpureAddOneLCNF) := by
  simp [made, name_inc64]

theorem find_callInc : made.decls.find? (·.name == "l_callInc") = some (lowered callLocalDecl) := by
  simp [made, name_inc64, name_callInc]

theorem valid_of {d : Decl .impure} {dN : LNIR0.Decl} (hn : dN.name = mangleDeclName "" d.name)
    (h : IngestValidate.normDecl d "" 16384 callees = some (dN.params, dN.retTy, IngestValidate.encCode dN.body))
    (hr : dN.recursive = d.recursive) : IngestValidate.validateDecl d dN "" 16384 callees = true := by
  simp [IngestValidate.validateDecl, IngestValidate.validateBody, hn, h, hr]

theorem part_lowered : loweredIn "" callees [sampleImpureAddOneLCNF, callLocalDecl] made.decls = true := by
  have h1 : made.decls.find? (·.name == mangleDeclName "" sampleImpureAddOneLCNF.name) =
      some (lowered sampleImpureAddOneLCNF) := by
    rw [show mangleDeclName "" sampleImpureAddOneLCNF.name = "l_inc64" from mangle_inc64]; exact find_inc64
  have h2 : made.decls.find? (·.name == mangleDeclName "" callLocalDecl.name) = some (lowered callLocalDecl) := by
    rw [show mangleDeclName "" callLocalDecl.name = "l_callInc" from mangle_callInc]; exact find_callInc
  have v1 := valid_of (d := sampleImpureAddOneLCNF) (dN := lowered sampleImpureAddOneLCNF) rfl rfl rfl
  have v2 := valid_of (d := callLocalDecl) (dN := lowered callLocalDecl) rfl rfl rfl
  simp only [loweredIn, List.all_cons, List.all_nil, h1, h2, wit_lower_inc64, wit_lower_callInc, v1, v2, Bool.and_self]

theorem part_mangle : MangleInjective "" [`inc64, `callInc] callees = true := by
  unfold MangleInjective
  simp only [List.map_cons, List.map_nil, mangle_inc64, mangle_callInc]
  decide

/-- A call that both checks of the arguments accept, whether the table has the callee or not. -/
theorem callOK_both {S C Γ dc fn args dd} (hp : (matchScalarPrimOp? fn).isSome = false)
    (hf : findLocalIn S fn = some dd) (h : localCallOK dd (tabled C fn).isSome Γ args dc = true) :
    (callOK S C Γ dc fn args && true) = true := by
  simp only [callOK, hp, hf, h, Bool.and_true, Bool.false_eq_true, if_false]

theorem callInc_callsOK {S C} (hf : findLocalIn S `inc64 = some sampleImpureAddOneLCNF) :
    declCallsOK S C callLocalDecl = true := by
  refine callOK_both (Γ := [(fvA, .word .i64)]) (dc := .word .i64) (args := #[.fvar fvA]) rfl hf ?_
  cases (tabled C `inc64).isSome <;> rfl

theorem noApply_of {ds : List LNIR0.Decl} {ns : List String} (h : ds.map (·.name) = ns)
    (hn : ns.all (fun s => (List.range (maxApplyArity + 1)).all fun n => s != s!"lean_native_rt_apply_{n}") = true) :
    noApplyDecl ds = true := by
  subst h
  simpa only [noApplyDecl, List.all_map, Function.comp_def] using hn

theorem made_apply : noApplyDecl made.decls = true :=
  noApply_of (ns := ["l_inc64", "l_callInc"]) (by simp only [made, List.map_cons, List.map_nil, name_inc64, name_callInc])
    (by decide)

/-- The callee table names no function of the program, so only the declarations decide the calls. -/
theorem part_ok : closedPartOK "" callees whole.decls keep made.decls = true := by
  have hF : ProgInFragment { decls := [sampleImpureAddOneLCNF, callLocalDecl] } callees = true := by decide
  have hS : progSimFrag { decls := [sampleImpureAddOneLCNF, callLocalDecl] } callees = true := by decide
  have hC : ∀ C, [sampleImpureAddOneLCNF, callLocalDecl].all (declCallsOK [sampleImpureAddOneLCNF, callLocalDecl] C) =
      true := fun C => by
    rw [List.all_cons, List.all_cons, callInc_callsOK rfl]; rfl
  simp only [closedPartOK, partOK, part_decls, hF, hS, hC, part_lowered, made_apply, Bool.and_true, Bool.true_and]
  exact part_mangle

theorem made_shim {ok : HeapObj → Prop} : ShimAgreeOn ok made where
  ext := by
    intro s hs
    have h := (wit_shim (ok := ok)).ext s hs
    rw [List.find?_eq_none] at h ⊢
    intro d hd
    refine h d ?_
    change d ∈ [lowered sampleImpureAddOneLCNF, lowered callLocalDecl, lowered callExtDecl]
    simp only [made, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
    exact hd.elim .inl fun h => .inr (.inl h)
  oset := (wit_shim (ok := ok)).oset
  uset := (wit_shim (ok := ok)).uset
  sset := (wit_shim (ok := ok)).sset
  setTag := (wit_shim (ok := ok)).setTag
  del := (wit_shim (ok := ok)).del

theorem run_callInc {ok : HeapObj → Prop} (x : BitVec 64) :
    LCNFEvalOn ok whole [(fvA, .word .i64 x)] [] {}
      (.let { fvarId := fvR, binderName := `r, type := u64, value := .fap `inc64 #[.fvar fvA] } (.return fvR))
      (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) :=
  .fapLocal rfl rfl hnp_inc64 rfl LCNFEvalWit.inc64_value (LCNFEvalWit.inc64_bind x)
    (LCNFEvalWit.inc64_lcnfEval whole x {}) fun _ _ ⟨hv, hh⟩ => .ret rfl (by subst hv; rfl) ⟨by subst hv; rfl, hh⟩

/-- The module runs `callInc` as the source does, whatever becomes of `entry` and `callExt`. -/
theorem part_sound_callInc (x : BitVec 64) :
    ∃ dN envN, made.decls.find? (·.name == "l_callInc") = some dN ∧
      bindParamList dN.params [.word .i64 x] [] = some envN ∧
      OmniEval made envN [] {} dN.body (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) := by
  obtain ⟨dN, envN, h1, h2, h3, -⟩ := ingest_sound_closed (lp := whole) (p := made) part_ok wit_extConf
    applyResultsConform_none wit_oracle applyAgree_none made_shim (d := callLocalDecl) (by rw [part_decls]; simp) rfl (wit_inputs_callInc x) rfl (run_callInc x)
  exact ⟨dN, envN, by rw [← mangle_callInc]; exact h1, h2, h3⟩

/-! ## Refused -/

theorem open_part_rejected (produced : List LNIR0.Decl) :
    closedPartOK "" callees whole.decls [`callInc] produced = false := by
  have h : ProgInFragment { decls := part [`callInc] whole.decls } callees = false := by decide
  simp only [closedPartOK, partOK, h, Bool.false_and]

/-- The callee table with `inc64` in it. -/
def tabledCallees : List (Lean.Name × CalleeInfo) :=
  (`inc64, { IngestSoundWitness.extInfo with sym := "l_inc64" }) :: callees

/-- `inc64` in the callee table, as production has it: the call is covered, and `closedOut` alone refuses it. -/
theorem tabled_callee_rejected (produced : List LNIR0.Decl) :
    closedPartOK "" tabledCallees whole.decls [`callInc] produced = false := by
  have h : ∀ C, tabled C `inc64 = none →
      (part [`callInc] whole.decls).all (declCallsOK (part [`callInc] whole.decls) C) = false := by
    intro C hC
    have hp : part [`callInc] whole.decls = [callLocalDecl] := rfl
    have hl : findLocalIn [callLocalDecl] `inc64 = none := rfl
    have hm : (matchScalarPrimOp? `inc64).isSome = false := rfl
    simp only [hp, List.all_cons, declCallsOK, callLocalDecl, wrapDecl, callsAux, letCallsOK, callOK]
    simp only [callLocalDecl, wrapDecl] at hl
    simp [hl, hm, hC]
    split <;> rfl
  have ht : tabled (tabledCallees.filter
      (callable (closedOut tabledCallees whole.decls produced) (part [`callInc] whole.decls) ·.1)) `inc64 = none := by
    cases ht : tabled _ `inc64 with
    | none => rfl
    | some info =>
      have := callable_out (tabled_filter ht) rfl
      simp only [closedOut, show findLocalIn whole.decls `inc64 = some sampleImpureAddOneLCNF from rfl,
        Option.isNone_some, Bool.false_and] at this
      cases this
  simp only [closedPartOK, partOK, h _ ht, Bool.and_false, Bool.false_and]

/-- `callInc` compiled to `return a`. -/
def wrongDecl : LNIR0.Decl := { lowered callLocalDecl with body := .ret 0 }

theorem wrong_module_rejected :
    closedPartOK "" callees whole.decls keep [lowered sampleImpureAddOneLCNF, wrongDecl] = false := by
  have hf : [lowered sampleImpureAddOneLCNF, wrongDecl].find? (·.name == mangleDeclName "" callLocalDecl.name) =
      some wrongDecl := by
    rw [show mangleDeclName "" callLocalDecl.name = "l_callInc" from mangle_callInc]
    simp [name_inc64, show wrongDecl.name = "l_callInc" from mangle_callInc]
  have hv : IngestValidate.validateDecl callLocalDecl wrongDecl "" 16384 callees = false := by
    cases h : IngestValidate.validateDecl callLocalDecl wrongDecl "" 16384 callees with
    | false => rfl
    | true =>
      have := core_validateDecl_unique h (valid_of (d := callLocalDecl) (dN := lowered callLocalDecl) rfl rfl rfl)
      exact absurd (congrArg (fun d : LNIR0.Decl => match d.body with | .ret _ => true | _ => false) this) (by decide)
  simp only [closedPartOK, partOK, show part keep whole.decls = [sampleImpureAddOneLCNF, callLocalDecl] from rfl,
    loweredIn, List.all_cons, hf, wit_lower_callInc, hv, Bool.and_false, Bool.false_and]

end LeanNative.Proofs.Ingest.IngestPartWitness
