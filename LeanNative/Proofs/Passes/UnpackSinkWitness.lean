import LeanNative.Proofs.Passes.UnpackWitness
import LeanNative.Proofs.Passes.RangeSpecWitness

/-!
# An object that waits until a path needs it (`LeanNative.Proofs.Passes.UnpackSinkWitness`)

The premises of `runModule_refines` hold together on a function without a loop, where the stage moves a fresh object behind a
join point and a `Nat` addition into the one branch that needs it. Without its test for small operands the addition would be
wrong.
-/

namespace LeanNative.Proofs.Passes.UnpackSinkWitness

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.UnpackLoops
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.PipelineRefines
open LeanNative.Proofs.Passes.ObjTypes (objAdm)
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.RangeSpecWitness (obsClosed_imm)
open LeanNative.Proofs.Passes.UnpackLoopsPass LeanNative.Proofs.Passes.UnpackExt

def natAdd : String := "lean_native_rt_nat_add"

/-- A fresh object with a word goes to a join point. There two `Nat`s are added, and then one branch takes the word out while
    the other returns the object. -/
def sinkModule : Module :=
  { moduleName := "sink", externSigs := [(natAdd, [.obj, .obj], .obj)], decls := [
    { name := "f", params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .obj }, { id := 2, ty := .obj }], retTy := .obj, body :=
        .jp 3 [{ id := 4, ty := .obj }]
          (.call 5 .obj natAdd [1, 2] <| .letOp 6 (.scalar .i64) (.projScalar 0 .i64) [4] <|
            .cases 6 [.litAlt (.word .i64 0) (.rcDec 4 1 (.ret 5))] (some (.ret 4))) <|
          .alloc 7 0 [] [(0, .i64)] <| .jmp 3 [7] }] }

/-- A plan written by hand; the theorem holds for every plan. -/
def sinkPlan : Plan := { decls := ["f"], keep := fun _ _ _ _ => true, guards := 2 }

/-- The objects built on the path that takes the first branch each time, and after that on the path that takes the other branch
    at the last decision. -/
def built : List (JoinPointId × List Nat) → Code → List Nat
  | J, .letLit _ _ _ k | J, .letOp _ _ _ _ k | J, .rcInc _ _ k | J, .rcDec _ _ k | J, .call _ _ _ _ k => built J k
  | J, .alloc _ _ _ _ k | J, .reuse _ _ _ _ _ k => (built J k).map (· + 1)
  | J, .cases _ [.litAlt _ a] (some b) => built J a ++ built J b
  | J, .jp i _ b k => built ((i, built J b) :: J) k
  | J, .jmp i _ => (J.lookup i).getD []
  | _, _ => [0]

/-- The premises hold together, and the object is built only where it is returned or where the runtime adds: the old code
    builds it on both of its paths. In the new code the paths are, from left to right: small operands with a small sum, and the
    first and the second branch; a sum that is not small; operands that are not small. -/
theorem sink_firing :
    ModRefines model2 (fun f ps r e h => unpackAdm f ps r e h ∧ objAdm f ps r e h) sinkModule
      (UnpackLoops.runModule (fun _ => sinkPlan) sinkModule) ∧
    (sinkModule.decls.map fun d => built [] d.body) = [[1, 1]] ∧
    ((UnpackLoops.runModule (fun _ => sinkPlan) sinkModule).decls.map fun d => built [] d.body) = [[0, 1, 1, 1, 1, 1]] :=
  ⟨runModule_refines model2_shims.store model2_shims.delete model2_shims.word model2_shims.range (fun _ _ => rfl)
    (extRenameOn_all model2_rename) _ (extCallsIn_all _) (model2_objExt _), by decide +kernel, by decide +kernel⟩

/-! ## Without the test -/

def addModule : Module :=
  { moduleName := "add", externSigs := [(natAdd, [.obj, .obj], .obj)], decls := [
    { name := "f", params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }], retTy := .obj, body :=
        .call 2 .obj natAdd [0, 1] (.ret 2) }] }

/-- The addition in registers for all operands. -/
def untested : Module :=
  { addModule with decls := [
    { name := "f", params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }], retTy := .obj, body :=
        .call 3 (.scalar .i64) wordSym [0] <| .call 4 (.scalar .i64) wordSym [1] <| .letOp 5 (.scalar .i64) (.add .i64) [3, 4] <|
        .call 6 .obj boxSym [5] <| .ret 6 }] }

/-- **The test for small operands is needed**: two `Nat`s of `2^63` give `2^64`, which no box of a word is. -/
theorem untested_not_refines : ¬ ModRefines model2 (fun _ _ _ _ _ => True) addModule untested := by
  intro hR
  obtain ⟨d', hd', -, hr⟩ := hR "f" _ rfl
  simp only [untested, List.find?, beq_self_eq_true, Option.some.injEq] at hd'
  subst hd'
  have hRef : OmniEval (progOf model2 addModule) [(0, .imm (2 ^ 63)), (1, .imm (2 ^ 63))] [] {}
      (.call 2 .obj natAdd [0, 1] (.ret 2)) (fun v _ => v = .imm (2 ^ 64)) := by
    refine .callExtern (argVals := [.imm (2 ^ 63), .imm (2 ^ 63)]) (Qmid := fun v h => v = .imm (2 ^ 64) ∧ h = {}) rfl rfl ?_ ?_
    · have e : model2 natAdd = model' natAdd := model2_off (by decide)
      simp only [progOf]
      rw [e]
      exact ⟨rfl, rfl⟩
    · rintro v h ⟨rfl, rfl⟩
      exact .ret rfl rfl rfl
  have hOpt := hr [] _ {} _ trivial (obsClosed_imm _) hRef
  have call : ∀ {env : VarEnv} {h : Heap} {d : VarId} {ty : LNIRType} {fn : String} {as : List VarId} {vs : List Val} {k : Code}
      {Q : Val → Heap → Prop}, OmniEval (progOf model2 untested) env [] h (.call d ty fn as k) Q → fn ≠ "f" → fn ≠ setter →
      as.mapM env.lookup? = some vs → ∃ R, model' fn vs h R ∧ ∀ v h', R v h' → OmniEval (progOf model2 untested) (env.bind d v) [] h' k Q := by
    intro env h d ty fn as vs k Q e h1 h2 h3
    have hn : (progOf model2 untested).decls.find? (·.name == fn) = none := by
      simp [progOf, untested, Ne.symm h1]
    cases e with
    | callInternal _ hf => rw [hn] at hf; cases hf
    | callExtern ha _ hx hk =>
      rw [h3] at ha; cases ha
      rw [show (progOf model2 untested).extCall fn = model' fn from model2_off h2] at hx
      exact ⟨_, hx, hk⟩
  obtain ⟨_, q, e⟩ := call hOpt (by decide) (by decide) rfl
  obtain ⟨_, q', e'⟩ := call (e _ _ q) (by decide) (by decide) rfl
  cases e' _ _ q' with
  | letOp ha hv hk =>
    cases ha
    simp only [evalPrimOp] at hv
    cases hv
    obtain ⟨_, q2, e2⟩ := call hk (by decide) (by decide) rfl
    cases e2 _ _ q2 with
    | ret hx _ hQ =>
      cases hx
      have := Val.imm.inj hQ
      omega

end LeanNative.Proofs.Passes.UnpackSinkWitness
