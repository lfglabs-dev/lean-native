import LeanNative.Proofs.Continuity.JointCounts
import LeanNative.Proofs.Passes.OwnTable

/-!
# All runtime laws for one model (`LeanNative.Proofs.Continuity.JointTogether`)

`joint_together` collects the laws that the final theorems for an optimized and emitted module take, for the one model
`joint` and the module `program`, which `unpackLoops`, `UnboxScalarArray` and `RangeSpec` each change. The laws of
ingestion relate `joint` to the external functions of the source program. Here these are `source`: each function in the table of callees does what `joint` does at its symbol.

The theorem shows that the premises do not contradict each other. It does not show that the C code of the runtime obeys them.
Two parts hold in a weak form: closure calls have no meaning in the source program (`fun _ _ _ _ => False`), and the ownership
table has no rows, for which `ExtOwnSig` holds for every oracle.
-/

namespace LeanNative.Proofs.Continuity.Joint

open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Ingest
open LeanNative.Proofs.Lowering.RtSim LeanNative.Proofs.Continuity.RtModel
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.PipelineRefines
open LeanNative.Proofs.Passes.UnpackLoopsPass
open LeanNative.Proofs.Passes.Own LeanNative.Proofs.Passes.OptStep LeanNative.Transform
open LeanNative.Proofs.Continuity.JointWitness

theorem joint_mono {f : String} {vs : List Val} {h : Heap} {Q Q' : Val → Heap → Prop} (hi : ∀ v h', Q v h' → Q' v h')
    (hc : joint f vs h Q) : joint f vs h Q' := by
  rcases hc with ⟨e, v, e', q⟩ | hc | ⟨h', e, q⟩ | ⟨r, e, q⟩
  · exact .inl ⟨e, v, e', fun w hw => hi _ _ (q w hw)⟩
  · exact .inr (.inl (arr_mono hi hc))
  · exact .inr (.inr (.inl ⟨h', e, hi _ _ q⟩))
  · exact .inr (.inr (.inr ⟨r, e, hi _ _ q⟩))

/-- The external functions of a source program with the table `callees`: `f` does what `joint` does at the symbol of `f`. A call whose
result does not have the declared type, or that puts a word into an object field, has no meaning. -/
def source (callees : List (Lean.Name × CalleeInfo)) (f : Lean.Name) (args : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop :=
  ∃ info, tabled callees f = some info ∧
    (if info.arity == 0 && !info.isExtern then joint (constReadSym info.sym) [] h
      else joint (calleeCallSym info) (keepVals info.keep args) h)
      fun v h' => Q v h' ∧ (HeapConf h → ValConf (lnirCls info.retTy) v ∧ HeapConf h')

theorem source_agrees (callees) (raw : Module) : OracleAgree callees (source callees) (progOf joint raw).extCall := by
  intro f info hi args h Q ⟨i, e, hc⟩
  cases (show some info = some i from hi.symm.trans e)
  split at hc
  · rename_i hz; rw [ite_eq_left hz]; exact joint_mono (fun _ _ q => q.1) hc
  · rename_i hz; rw [ite_eq_right hz]; exact joint_mono (fun _ _ q => q.1) hc

theorem source_conform (callees) : ExtResultsConform callees (source callees) := by
  rintro f info hi args h Q - hh ⟨i, e, hc⟩
  cases (show some info = some i from hi.symm.trans e)
  refine ⟨info, e, ?_⟩
  split at hc
  · rename_i hz; rw [ite_eq_left hz]; exact joint_mono (fun _ _ q => ⟨⟨q.1, q.2 hh⟩, q.2⟩) hc
  · rename_i hz; rw [ite_eq_right hz]; exact joint_mono (fun _ _ q => ⟨⟨q.1, q.2 hh⟩, q.2⟩) hc

/-- A table with one callee, the addition of natural numbers. -/
def adds : List (Lean.Name × CalleeInfo) :=
  [(`Nat.add, { sym := "lean_nat_add", keep := [true, true], params := [.obj, .obj], retTy := .obj, arity := 2, isExtern := true })]

/-- The source oracle is not empty: `Nat.add 2 3` is 5 there. -/
theorem source_add : source adds `Nat.add [.imm 2, .imm 3] ⟨[], 0⟩ fun v h' => v = .imm 5 ∧ h' = ⟨[], 0⟩ := by
  refine ⟨_, rfl, ?_⟩
  exact .inr (.inr (.inr ⟨.imm 5, by decide +kernel, ⟨rfl, rfl⟩, fun hh => ⟨rfl, hh⟩⟩))

/-- **One model meets all runtime laws that the final theorems for an optimized and emitted module take.** In this order: the laws
of the stages, and of the loop stage; the laws of the emitted code, once with no stop and once for the counts
of C, with the two laws of the declared functions; the laws of stores in ingested code, for constructor objects and for all
objects; for every table of callees the agreement with the source program; determinism, a result
for every call that answers (`ExternSerial`), and the ownership law for the empty table. `unpackLoops`, `UnboxScalarArray` and
`RangeSpec` each change `program` (`stages_change`). -/
theorem joint_together :
    (RuntimeLawsFrom (fun _ => true) joint 0 (unpackLoops program) ∧ UnpackLawful (fun _ => true) joint program) ∧
    (RtLaws jointC Never Small (Holds 0) (rtTable table) joint ∧
      (∀ Pers, RtLaws jointC (Full (rtTable base) pick) (CountsAgree Pers) (Holds 0) (rtTable table) joint) ∧
      (∀ P, ExtRaises (noGrow.lookup ·) P joint) ∧ ExtTags (fun f => (noGrow.lookup f).isSome) joint) ∧
    (ShimAgreeOn CtorObj (progOf joint program) ∧ ShimAgreeOn AnyObj (progOf joint program)) ∧
    (∀ callees, OracleAgree callees (source callees) (progOf joint program).extCall ∧
      ExtResultsConform callees (source callees) ∧
      ApplyAgree (fun _ _ _ _ => False) (progOf joint program).extCall ∧ ApplyResultsConform fun _ _ _ _ => False) ∧
    (∀ m, ExternDet (progOf joint m)) ∧ (∀ m, ExternSerial (progOf joint m)) ∧ ExtOwnSig (tableSig []) joint := by
  have S : ShimAgree (progOf joint program) := joint_shims (by decide)
  exact ⟨⟨stage_laws _, program_unpack⟩, ⟨joint_laws, joint_laws_counts, fun _ => joint_raises, joint_tags⟩,
    ⟨S.of_imp fun _ _ => trivial, S⟩,
    fun cs => ⟨source_agrees cs _, source_conform cs, applyAgree_none, applyResultsConform_none⟩,
    joint_det, joint_serial, extOwnSig_empty joint⟩

end LeanNative.Proofs.Continuity.Joint
