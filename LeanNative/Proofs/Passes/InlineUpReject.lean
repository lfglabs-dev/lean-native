import LeanNative.Proofs.Passes.InlFoldReuseReject
import LeanNative.Proofs.Passes.InlineDanglingReject
import LeanNative.Proofs.Passes.InlineForward
import LeanNative.Proofs.Passes.ObsUp

/-!
# Where inlining does not refine its input (`LeanNative.Proofs.Passes.InlineUpReject`)

The witnesses hold already for `ModRefinesUp`. All but the last hold for every oracle, under `strongAdm`.

* `inline_not_up_dangling`: `InlineCases` alone fails on `inlModule`, where a freed pointer is passed to
  a function that ignores it. `inlineForwardOK_inl`: with `CopyForward` the same module is covered.
* `inlineForward_not_up_dup`: the condition on names is needed.
* `inlineForward_not_up_type`: the condition on `copy` is needed. The callee declares its parameter with
  another type than the caller's variable, and `CopyForward` keeps a `copy` between different types.
* `inlineForward_not_up_reuse`: the condition on `reuse` is needed. Its oracle `extSelfBad` is normalizing,
  which is all that `inlineForward_modRefines` asks of an oracle.
-/

namespace LeanNative.Proofs.Passes.InlineUpReject

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.InlineForward
open LeanNative.Proofs.Passes.InlineDanglingReject
open LeanNative.Proofs.Passes.InlineDupReject
open LeanNative.Proofs.Passes.PerceusReuseReject (strongAdm heap0 retZero strongAdm_heap0)

/-- The heap after the only cell of `heap0` is freed. -/
def freed : Heap := { cells := [], nextAddr := 1 }

/-- One reference run that returns 0 and that the other code does not have refutes the refinement. -/
theorem not_up {ext : ExtOracle} {m m' : Module} {d d' : Decl} (hd : m.decls.find? (·.name == "f") = some d)
    (hd' : m'.decls.find? (·.name == "f") = some d')
    (hE : OmniEval (progOf ext m) [(0, .ptr 0)] [] heap0 d.body retZero)
    (hO : ¬ OmniEval (progOf ext m') [(0, .ptr 0)] [] heap0 d'.body retZero) :
    ¬ ModRefinesUp ext strongAdm m m' := by
  intro hR
  obtain ⟨d2, hd2, -, hr⟩ := hR "f" d hd
  rw [hd'] at hd2; cases hd2
  exact hO (hr [] _ heap0 retZero strongAdm_heap0 (fun _ _ _ _ he hq => he.1 _ hq) hE)

/-- `dec x0; x := copy x0; …` is stuck. -/
theorem stuck_copy {prog : ProgEnv} {x : VarId} {t : LNIRType} {k : Code} {Q : Val → Heap → Prop} :
    ¬ OmniEval prog [(0, .ptr 0)] [] heap0 (.rcDec 0 1 (.letOp x t .copy [0] k)) Q := by
  intro hO
  cases hO with
  | rcDec hl hD hk =>
    cases hl
    simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, heap0] at hD
    subst hD
    cases hk with
    | letOp hargs hop _ =>
      cases hargs
      simp [evalPrimOp, valWellFormed, Heap.isLive, Heap.lookup?] at hop

/-- `f` frees `x0` and passes it to a callee `g` that returns 0. -/
theorem free_call_run {ext : ExtOracle} {m : Module} {g : Decl} {e : VarEnv}
    (hf : m.decls.find? (·.name == "g") = some g) (hb : bindParamList g.params [.ptr 0] [] = some e)
    (hg : g.body = .letLit 1 .obj (.imm 0) (.ret 1)) :
    OmniEval (progOf ext m) [(0, .ptr 0)] [] heap0 fDecl.body retZero := by
  refine .rcDec (h' := freed) rfl
    (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, heap0, freed]) ?_
  refine .callInternal (Qmid := fun v _ => v = .imm 0) rfl hf hb (by rw [hg]; exact .letLit (.ret rfl rfl rfl)) ?_
  rintro _ _ rfl
  exact .ret rfl rfl (by simp [retZero, denote, denoteAux])

/-! ## InlineCases alone -/

/-- **`InlineCases` alone does not refine every module**, even for `ObsUp` postconditions. -/
theorem inline_not_up_dangling (ext : ExtOracle) :
    ¬ ModRefinesUp ext strongAdm inlModule (InlineCases.runModule inlModule) :=
  not_up rfl rfl (free_call_run (g := gDecl) rfl rfl rfl) (by rw [inline_f_body]; exact stuck_copy)

/-- The same module passes the check of the two stages together. -/
theorem inlineForwardOK_inl : inlineForwardOK inlModule = true := by decide +kernel

/-- `CopyForward` deletes the stuck `copy`. -/
theorem inlineForward_inl_body : (inlineForward inlModule).decls.map (·.body) =
    [.rcDec 0 1 (.letLit 4 .obj (.imm 0) (.ret 4)), .letLit 1 .obj (.imm 0) (.ret 1)] := rfl

/-- **The theorem used on this run**: the two stages return 0, as the reference does. -/
theorem inlineForward_inl_run {ext : ExtOracle} (hN : ∀ m, ValNorm.ExtNorm (progOf ext m)) :
    ∃ d', (inlineForward inlModule).decls.find? (·.name == "f") = some d' ∧
      OmniEval (progOf ext (inlineForward inlModule)) [(0, .ptr 0)] [] heap0 d'.body retZero := by
  obtain ⟨d', hd', -, hr⟩ := inlineForward_modRefines hN inlineForwardOK_inl "f" fDecl rfl
  obtain ⟨-, -, -, hEN, hHN⟩ := strongAdm_heap0
  refine ⟨d', hd', hr [] _ heap0 retZero ⟨fun x v hx => ?_, hEN, hHN⟩ PerceusReuseReject.retZero_obsClosed
    (free_call_run (g := gDecl) rfl rfl rfl)⟩
  by_cases h : (0 == x) = true
  · simp [fDecl, eq_of_beq h]
  · simp [VarEnv.lookup?, h] at hx

/-! ## Each condition of the check is needed -/

theorem dup_not_ok : inlineForwardOK dupModule = false := by decide +kernel

/-- Two functions named `g`: the call runs the first one, which returns 0, and the inliner takes the second. -/
theorem inlineForward_not_up_dup (ext : ExtOracle) :
    ¬ ModRefinesUp ext strongAdm dupModule (inlineForward dupModule) := by
  refine not_up (d := fDupDecl) (d' := { fDupDecl with body := .letLit 3 .obj (.imm 1) (.ret 3) }) rfl rfl ?_ ?_
  · refine .callInternal (d := gRecDecl) (Qmid := fun v _ => v = .imm 0) rfl rfl rfl (.letLit (.ret rfl rfl rfl)) ?_
    rintro _ _ rfl
    exact .ret rfl rfl (by simp [retZero, denote, denoteAux])
  · intro hO
    cases hO with
    | letLit hk =>
      cases hk with
      | ret hl _ hq =>
        cases hl
        simp [retZero, denote, denoteAux, evalLit] at hq

/-- `g` as in `inlModule`, with a parameter declared as a machine word. -/
def gWordDecl : Decl := { gDecl with params := [{ id := 0, ty := .scalar .i64 }] }

def typeModule : Module := { moduleName := "ty", decls := [fDecl, gWordDecl] }

/-- Only the condition on `copy` fails. -/
theorem type_not_ok : inlineForwardOK typeModule = false ∧ NamesNodup typeModule ∧
    InlFoldRc.ReuseFree (InlineFold.inlineModule typeModule) := by decide +kernel

/-- A `copy` that `CopyForward` keeps may be stuck where the call was not. -/
theorem inlineForward_not_up_type (ext : ExtOracle) :
    ¬ ModRefinesUp ext strongAdm typeModule (inlineForward typeModule) :=
  not_up rfl rfl (free_call_run (g := gWordDecl) rfl rfl rfl) (by exact stuck_copy)

/-- Only the condition on `reuse` fails. -/
theorem reuse_not_ok : inlineForwardOK InlOwn.reuseModule = false ∧ NamesNodup InlOwn.reuseModule ∧
    (inlineForward InlOwn.reuseModule).decls.all (noCopy ·.body) = true := by decide +kernel

/-- Folding trusts the tag that `reuse` wrote, and an allocation overwrites the cell. -/
theorem inlineForward_not_up_reuse :
    ¬ ModRefinesUp InlOwn.extSelfBad inlineAdm InlOwn.reuseModule (inlineForward InlOwn.reuseModule) := by
  intro hR
  obtain ⟨d', hd', -, hr⟩ := hR "main" InlOwn.reuseMainDecl rfl
  cases (Option.some.inj hd' : _ = d')
  exact InlOwn.reuseFold_not_zero (m := inlineForward InlOwn.reuseModule) rfl
    (hr [] [] {} retZero ⟨fun _ _ h => by simp [VarEnv.lookup?] at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
      (fun _ _ _ _ he hq => he.1 _ hq) InlOwn.reuseMain_run)

end LeanNative.Proofs.Passes.InlineUpReject
