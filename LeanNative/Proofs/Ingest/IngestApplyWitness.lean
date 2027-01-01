import LeanNative.Proofs.Ingest.IngestPartWitness

/-!
# Witness for the call of a closure (`LeanNative.Proofs.Ingest.IngestApplyWitness`)

`callIt (f a : object) : object := f a ◾`. Ingest lowers the call to `lean_native_rt_apply_2(f, a, box(0))`. The closure of
the witness returns its first argument, in both oracles. Both require that `f` points to a closure; unlike the C runtime, they
leave the counts alone.

* `call_ok`, `call_sound`: `closedPartOK` takes the module, and the lowered `callIt` returns `a` if `f` points to a closure;
  `call_runs` is one such call, without an open premise.

Refused, each with one change to `callIt` or to its module:

* `sixteen_ok`, `seventeen_rejected`: ingest takes 1 to 16 arguments. For more, the runtime has the function `lean_apply_m`.
* `word_arg_rejected`, `word_closure_rejected`, `world_arg_rejected`: only objects are applied, and only to objects.
* `word_result_rejected`: a closure returns an object, never an unboxed number.
* `apply_symbol_rejected`: a module that itself declares `lean_native_rt_apply_2`. The call would run that declaration.

`word_oracle_not_conform`, `silent_oracle_not_agree`: the two assumed laws are not true of every oracle.
-/

namespace LeanNative.Proofs.Ingest.IngestApplyWitness
open Lean.Compiler.LCNF (Code LetDecl Arg Decl Param)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Ingest.IngestSoundWitness LeanNative.Proofs.Ingest.IngestPartWitness

def tObj : Lean.Expr := Lean.Compiler.LCNF.ImpureType.object
def fvF : Lean.FVarId := { name := `f0 }

/-- `callIt (f : tyF) (a : tyA) : tyR := f args`. -/
def callWith (tyF tyA tyR : Lean.Expr) (args : Array (Arg .impure)) : Decl .impure :=
  { name := `callIt, levelParams := [], type := .forallE `f tyF (.forallE `a tyA tyR .default) .default,
    params := #[{ fvarId := fvF, binderName := `f, type := tyF, borrow := false },
      { fvarId := fvA, binderName := `a, type := tyA, borrow := false }], safe := true,
    value := .code (.let { fvarId := fvR, binderName := `r, type := tyR, value := .fvar fvF args } (.return fvR)),
    recursive := false, inlineAttr? := none }

def callIt : Decl .impure := callWith tObj tObj tObj #[.fvar fvA, .erased]

/-- `f` points to a live object with the tag of a closure. -/
def isClosureAt (f : Val) (h : Heap) : Prop := ∃ p o, f = .ptr p ∧ h.lookup? p = some o ∧ o.tag = 245

/-- Only a closure can be called, and it returns the first of its two arguments. -/
def applyToFirst (f : Val) (vs : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  isClosureAt f h ∧ ∃ a b, vs = [a, b] ∧ Q a h

def src : LProg := { decls := [callIt], applyCall := applyToFirst }

def low : LNIR0.Decl :=
  match lowerImpureDecl callIt "" 16384 [] with
  | .ok dN => dN
  | .error _ => default

/-- The `lean_native_rt_ctor_set*` functions as in `IngestSoundWitness`, and `lean_native_rt_apply_2`. -/
def extA (sym : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  extN sym args h Q ∨ (sym = "lean_native_rt_apply_2" ∧ ∃ f a b, args = [f, a, b] ∧ isClosureAt f h ∧ Q a h)

def tgt : ProgEnv := { decls := [low], extCall := extA }

theorem mangle_callIt : mangleDeclName "" `callIt = "l_callIt" := by
  have h : String.Internal.mangle "callIt" = "callIt" := by mangle_str
  mangle_decl h

theorem name_low : low.name = "l_callIt" := mangle_callIt

theorem call_lowered (more : List LNIR0.Decl) : loweredIn "" [] [callIt] (low :: more) = true := by
  have hf : (low :: more).find? (·.name == mangleDeclName "" callIt.name) = some low := by
    simp [show mangleDeclName "" callIt.name = "l_callIt" from mangle_callIt, name_low]
  have hl : lowerImpureDecl callIt "" 16384 [] = .ok low := rfl
  have hv : IngestValidate.validateDecl callIt low "" 16384 [] = true := by
    have hn : low.name = mangleDeclName "" callIt.name := rfl
    have h : IngestValidate.normDecl callIt "" 16384 [] =
        some (low.params, low.retTy, IngestValidate.encCode low.body) := rfl
    have hr : low.recursive = callIt.recursive := rfl
    simp [IngestValidate.validateDecl, IngestValidate.validateBody, hn, h, hr]
  simp only [loweredIn, List.all_cons, List.all_nil, hf, hl, hv, Bool.and_self]

/-- Every check but the last, also for a module with more declarations. -/
theorem call_part (more : List LNIR0.Decl) : partOK "" [] [callIt] [`callIt] (closedOut [] [callIt] (low :: more))
    (low :: more) = true := by
  have hp : part [`callIt] [callIt] = [callIt] := rfl
  have hF : ProgInFragment { decls := [callIt] } [] = true := by decide
  have hS : progSimFrag { decls := [callIt] } [] = true := by decide
  have hC : ∀ C, [callIt].all (declCallsOK [callIt] C) = true := fun _ => rfl
  have hM : MangleInjective "" [`callIt] [] = true := by
    unfold MangleInjective
    simp only [List.map_cons, List.map_nil, mangle_callIt]
    decide
  simp only [partOK, hp, hF, hS, hC, call_lowered, Bool.and_true, Bool.true_and]
  exact hM

theorem call_ok : closedPartOK "" [] src.decls [`callIt] tgt.decls = true := by
  have hA : noApplyDecl tgt.decls = true :=
    noApply_of (ns := ["l_callIt"]) (by simp only [tgt, List.map_cons, List.map_nil, name_low]) (by decide)
  simp only [closedPartOK, hA, Bool.and_true]
  exact call_part []

theorem applyToFirst_conform : ApplyResultsConform src.applyCall := by
  rintro f vs h Q - - - hvs hh ⟨hf, a, b, rfl, hQ⟩
  refine ⟨hf, a, b, rfl, hQ, ?_, hh⟩
  have ha := hvs a (by simp)
  cases a <;> first | rfl | cases ha

theorem applyToFirst_agree : ApplyAgree src.applyCall tgt.extCall := by
  rintro f vs h Q - - ⟨hf, a, b, rfl, hQ⟩
  exact .inr ⟨show s!"lean_native_rt_apply_{2}" = _ by decide, f, a, b, rfl, hf, hQ⟩

theorem tgt_shim {ok : HeapObj → Prop} : ShimAgreeOn ok tgt where
  ext := by
    intro s hs
    rw [List.find?_eq_none]
    intro d hd hb
    simp only [tgt, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    rw [name_low] at hb
    have hn := beq_iff_eq.1 hb
    rcases hs with rfl | rfl | rfl | rfl | ⟨ty, sw, hsw⟩
    · exact absurd hn (by decide)
    · exact absurd hn (by decide)
    · exact absurd hn (by decide)
    · exact absurd hn (by decide)
    · rcases sset_sym hsw with rfl | rfl | rfl | rfl <;> exact absurd hn (by decide)
  oset := by intro h h' a i v Qm h1 h2 h3 h4 h5; exact .inl ((wit_shim (ok := ok)).oset h h' a i v Qm h1 h2 h3 h4 h5)
  uset := by
    intro h h' a o i j b Qm h1 h2 h3 h4 h5 h6
    exact .inl ((wit_shim (ok := ok)).uset h h' a o i j b Qm h1 h2 h3 h4 h5 h6)
  sset := by intro ty shim sw s h h' a o i off b Qm h1 h2 h3 h4 h5 h6 h7 h8
             exact .inl ((wit_shim (ok := ok)).sset ty shim sw s h h' a o i off b Qm h1 h2 h3 h4 h5 h6 h7 h8)
  setTag := by intro h h' a c Qm h1 h2 h3 h4; exact .inl ((wit_shim (ok := ok)).setTag h h' a c Qm h1 h2 h3 h4)
  del := by intro h h' v Qm h1 h2; exact .inl ((wit_shim (ok := ok)).del h h' v Qm h1 h2)

/-- The source: `callIt f a` ends in `a`, with the heap unchanged. A returned pointer must be live. -/
theorem run_call {ok : HeapObj → Prop} (f a : Val) (h : Heap) (hf : isClosureAt f h) (hw : valWellFormed h a = true) :
    LCNFEvalOn ok src [(fvA, a), (fvF, f)] [] h
      (.let { fvarId := fvR, binderName := `r, type := tObj, value := .fvar fvF #[.fvar fvA, .erased] } (.return fvR))
      (fun v h' => v = a ∧ h' = h) :=
  .fvarApp (vf := f) (vs := [a, .imm 0]) (Qmid := fun v h' => v = a ∧ h' = h) rfl rfl rfl rfl
    ⟨hf, a, .imm 0, rfl, rfl, rfl⟩
    fun v _ ⟨hv, hh⟩ => .ret (v := v) rfl (by rw [hv, hh]; exact hw) ⟨hv, hh⟩

theorem call_sound (f a : Val) (h : Heap) (hI : InputsConform callIt [f, a] h)
    (hf : isClosureAt f h) (hw : valWellFormed h a = true) :
    ∃ dN envN, tgt.decls.find? (·.name == "l_callIt") = some dN ∧ bindParamList dN.params [f, a] [] = some envN ∧
      OmniEval tgt envN [] h dN.body (fun v h' => v = a ∧ h' = h) := by
  obtain ⟨dN, envN, h1, h2, h3, -⟩ := ingest_sound_closed (lp := src) (p := tgt) call_ok
    (fun _ _ _ _ _ _ _ _ hx => hx.elim) applyToFirst_conform (fun _ _ _ _ _ _ hx => hx.elim) applyToFirst_agree tgt_shim
    (d := callIt) (by simp [src, part, callIt, callWith]) rfl hI rfl (run_call f a h hf hw)
  exact ⟨dN, envN, by rw [← mangle_callIt]; exact h1, h2, h3⟩

/-- A heap with one closure, at address 0. -/
def oneClosure : Heap := { cells := [(0, { rc := 1, tag := 245, objs := [], scalars := [] })], nextAddr := 1 }

/-- `call_sound` for one call, without an open premise: the closure at 0 called with the number 5 gives 5. -/
theorem call_runs :
    ∃ dN envN, tgt.decls.find? (·.name == "l_callIt") = some dN ∧
      bindParamList dN.params [.ptr 0, .imm 5] [] = some envN ∧
      OmniEval tgt envN [] oneClosure dN.body (fun v h' => v = .imm 5 ∧ h' = oneClosure) :=
  call_sound (.ptr 0) (.imm 5) oneClosure ⟨rfl, rfl⟩ ⟨0, _, rfl, rfl, rfl⟩ rfl

/-! ## Refused -/

def taken (d : Decl .impure) : Bool := ProgInFragment { decls := [d] } []

theorem sixteen_ok : taken (callWith tObj tObj tObj (Array.replicate 16 (.fvar fvA))) = true := by decide
theorem seventeen_rejected : taken (callWith tObj tObj tObj (Array.replicate 17 (.fvar fvA))) = false := by decide
theorem word_arg_rejected : taken (callWith tObj u64 tObj #[.fvar fvA, .erased]) = false := by decide
theorem word_closure_rejected : taken (callWith u64 tObj tObj #[.fvar fvA, .erased]) = false := by decide
theorem world_arg_rejected :
    taken (callWith tObj (Lean.mkConst ``lcVoid) tObj #[.fvar fvA, .erased]) = false := by decide
theorem word_result_rejected : taken (callWith tObj tObj u64 #[.fvar fvA, .erased]) = false := by decide

/-- A declaration with the name of the runtime function. -/
def shadow : LNIR0.Decl := { low with name := "lean_native_rt_apply_2" }

/-- `call_part [shadow]` is true: only `noApplyDecl` refuses the module. -/
theorem apply_symbol_rejected : closedPartOK "" [] src.decls [`callIt] [low, shadow] = false := by
  have h : noApplyDecl [low, shadow] = false := by
    have hs : ((List.range (maxApplyArity + 1)).all fun n => shadow.name != s!"lean_native_rt_apply_{n}") = false := by
      decide
    simp only [noApplyDecl, List.all_cons, hs, Bool.false_and, Bool.and_false]
  simp only [closedPartOK, h, Bool.and_false]

theorem word_oracle_not_conform :
    ¬ ApplyResultsConform (fun _ _ h Q => Q (.word .i64 0#64) h) := fun hc => by
  have h := hc (.imm 0) [.imm 0] {} (fun _ _ => True) (by decide) (by decide) rfl (by simp [isObjVal])
    (by intro p hp; cases hp) trivial
  exact absurd h.2.1 (by simp [ValConf, valClsB])

theorem silent_oracle_not_agree : ¬ ApplyAgree applyToFirst (fun _ _ _ _ => False) := fun hc =>
  hc (.ptr 0) [.imm 0, .imm 0] oneClosure (fun _ _ => True) (by decide) (by decide) ⟨⟨0, _, rfl, rfl, rfl⟩, _, _, rfl, trivial⟩

end LeanNative.Proofs.Ingest.IngestApplyWitness
