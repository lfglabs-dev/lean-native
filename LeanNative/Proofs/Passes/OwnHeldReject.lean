import LeanNative.Proofs.Passes.OwnClosure2
import LeanNative.Proofs.Passes.PipelineHeld

/-!
# The ownership step needs more than the laws from `N` (`LeanNative.Proofs.Passes.OwnHeldReject`)

`perceus_modRefinesOn_of_ownClosed` has the ownership check and the law `ExtRename 0`, and nothing like `ExtDeadOn`. With
`ExtRenameFrom A ext N` in its place, and entry states that have allocated the addresses below `N`, it is false.

`is_zero` answers whether its argument is the address 0. It meets the law for `N = 1`: such renamings keep 0 and send nothing
else to it. In `zeroModule` the only cell at entry is at 0. The reference allocates `y` at 1 and answers no; the
optimized code reuses the cell 0 for `y` and answers yes.

`ExtDeadOnFrom` excludes `is_zero` (`isZero_not_dead`), so `optimizeModule_refinesUpFrom` is not concerned.
-/

namespace LeanNative.Proofs.Passes.OwnHeldReject

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse (runDecl fuseModule)
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.PipelineUp

/-- `is_zero x`: is `x` the address 0? The heap does not change. -/
def isZeroExt : ExtOracle := fun fn args h Q =>
  fn = "is_zero" ∧ ∃ a, args = [.ptr a] ∧ Q (.word .i64 (if a = 0 then 1 else 0)) h

/-- One borrowed object, and a result that is no object. -/
def isZeroSig : Sig := fun _ _ => ([{ id := 0, ty := .obj, borrow := true }], true)

/-- `f x := v = x.scalar[0]; dec x; y = ctor0 [] [v]; w = is_zero y; dec y; ret w`. -/
def zeroDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }], retTy := .scalar .i64,
    body := .letOp 2 (.scalar .i64) (.projScalar 0 .i64) [0] <| .rcDec 0 1 <| .alloc 1 0 [] [(2, .i64)] <|
      .call 3 (.scalar .i64) "is_zero" [1] <| .rcDec 1 1 (.ret 3) }

def zeroModule : Module := { moduleName := "zero", decls := [zeroDecl] }

theorem isZero_rename (A : String → Bool) : ExtRenameFrom A isZeroExt 1 := by
  rintro n₀ hn fn args args' hR hO ρ Q - ⟨rfl, a, rfl, hq⟩ H hv
  obtain _ | ⟨w, _ | _⟩ := args'
  · cases hv
  · obtain ⟨⟨b, hb, rfl⟩, -⟩ := hv
    refine ⟨rfl, b, rfl, ρ, aext_refl ρ, _, hR, hq, ?_, H⟩
    have h0 : a = 0 ↔ b = 0 := by
      constructor <;> intro h
      · have : a < n₀ := by rw [h]; exact hn
        exact (H.2.1 a b hb (.inl this)).symm.trans h
      · have : b < n₀ := by rw [h]; exact hn
        exact (H.2.1 a b hb (.inr this)).trans h
    simp only [h0, ValRel]
  · cases hv.2

theorem isZero_own : ExtOwnSig isZeroSig isZeroExt := by
  rintro fn args h Q R ⟨rfl, a, rfl, hq⟩ hC
  have hI : RcInv h R := rcInv_sub hC.2.1 (fun a => by simp only [pc_append]; omega)
  refine ⟨rfl, a, rfl, hq, rcInv_sub hC.2.1 (fun a => ?_), pres_refl hI, hC.2.2.1,
    fun _ _ e => Val.noConfusion e, fun e => Bool.noConfusion e⟩
  simp only [pc_append, pc]; omega

theorem zero_ownClosed : ownClosed isZeroSig zeroModule ["f"] = true := by decide +kernel

theorem zero_reuses : (runDecl zeroDecl).body =
    (.letOp 2 (.scalar .i64) (.projScalar 0 .i64) [0] <| .reuse 1 0 0 [] [(2, .i64)] <|
      .call 3 (.scalar .i64) "is_zero" [1] <| .rcDec 1 1 (.ret 3)) := by rfl

/-- One cell, at the address 0. -/
def zeroHeap : Heap := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := layoutScalars [(.i64, 5)] })], nextAddr := 1 }

theorem zero_adm : startsFrom 1 callAdm "f" zeroDecl.params [] [(0, .ptr 0)] zeroHeap := by
  have hl {a o} (h : zeroHeap.lookup? a = some o) : a = 0 ∧ o.objs = [] := by
    have := ValNorm.lookup_mem h
    simp only [zeroHeap, List.mem_singleton, Prod.mk.injEq] at this
    exact ⟨this.1, by rw [this.2]⟩
  have hx {x v} (h : VarEnv.lookup? [(0, Val.ptr 0)] x = some v) : x = 0 ∧ v = .ptr 0 := by
    by_cases h0 : x = 0
    · subst h0; simp [VarEnv.lookup?] at h; exact ⟨rfl, h.symm⟩
    · have hb : (0 == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm h0)
      simp [VarEnv.lookup?, List.find?, hb] at h
  have hP : CellsPos zeroHeap := by unfold CellsPos; decide
  have hN : KeysNodup zeroHeap := by unfold KeysNodup; decide
  refine ⟨⟨⟨⟨hP, hN, fun a ha => ?_, fun a o ho b hb => ?_⟩, fun x a h => ?_, by simp, [],
    ⟨hP, hN, fun a => ?_⟩, by simp, by simp [zeroDecl], by simp [zeroDecl], ?_⟩,
    fun c o ho v hv => ?_, fun x h => ?_, ?_⟩, Nat.le_refl 1⟩
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
    rw [(hl ho).1]; decide
  · rw [(hl ho).2] at hb; cases hb
  · cases (hx h).2; decide
  · by_cases h0 : a = 0
    · subst h0; decide
    · simp [ownedVals, zeroDecl, VarEnv.lookup?, pc, refs, refsL, rcOf, zeroHeap, Heap.lookup?, List.find?, Ne.symm h0]
  · simp [zeroDecl, VarEnv.lookup?, ObjShaped]
  · rw [(hl ho).2] at hv; cases hv
  · simp only [zeroDecl, List.map_cons, List.map_nil, List.mem_singleton] at h
    have hb : (0 == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp [VarEnv.lookup?, List.find?, hb]
  · simp [zeroDecl, VarEnv.lookup?]

/-- The reference answers no. -/
theorem zero_ref : OmniEval (progOf isZeroExt zeroModule) [(0, .ptr 0)] [] zeroHeap zeroDecl.body
    (fun v _ => v = .word .i64 0) := by
  refine .letOp rfl rfl (.rcDec rfl (by
    simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, zeroHeap]
    rfl) ?_)
  refine .alloc rfl rfl rfl (.callExtern rfl rfl
    (Qmid := fun v h => v = .word .i64 0 ∧
      h = { cells := [(1, { rc := 1, tag := 0, objs := [], scalars := layoutScalars [(.i64, 5)] })], nextAddr := 2 })
    ⟨rfl, 1, rfl, rfl, rfl⟩ ?_)
  rintro _ h ⟨rfl, rfl⟩
  exact .rcDec rfl (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell]; rfl) (.ret rfl rfl rfl)

/-- **The counterexample.** The law for the renamings from 1, the ownership contract and the ownership check hold, and
    the Perceus step is no refinement for the entry states that have allocated the address 0. -/
theorem perceus_own_needs_more :
    ExtRenameFrom (fun _ => true) isZeroExt 1 ∧ ExtOwnSig isZeroSig isZeroExt ∧
    ownClosed isZeroSig zeroModule ["f"] = true ∧
    ¬ ModRefinesOn (· ∈ ["f"]) isZeroExt (startsFrom 1 callAdm) zeroModule (fuseModule zeroModule) := by
  refine ⟨isZero_rename _, isZero_own, zero_ownClosed, fun hM => ?_⟩
  obtain ⟨d', hd', -, hRef⟩ := hM "f" zeroDecl rfl (List.mem_singleton_self _)
  cases (show (fuseModule zeroModule).decls.find? (·.name == "f") = some (runDecl zeroDecl) from rfl).symm.trans hd'
  have h := hRef [] _ _ _ zero_adm (AiPccJoinProofs.obsClosed_word 0) zero_ref
  rw [zero_reuses] at h
  cases h with
  | letOp ha hp hk =>
  cases ha; cases hp
  cases hk with
  | reuse hs ho hsc hr hk =>
  cases hs; cases ho; cases hsc
  simp [heapReuse, Heap.lookup?, heapRcDecList, Heap.eraseCell, Heap.writeCell, zeroHeap] at hr
  obtain ⟨rfl, rfl⟩ := hr
  cases hk with
  | callInternal _ hf => exact absurd (Option.isSome_iff_exists.mpr ⟨_, hf⟩) (by decide)
  | callExtern ha _ hx hk =>
  cases ha
  obtain ⟨-, a, ha, hq⟩ := hx
  cases ha
  cases hk _ _ hq with
  | rcDec hl hd hk =>
  cases hk with
  | ret hl _ hQ => cases hl; simp at hQ

/-- The second law excludes `is_zero`. -/
theorem isZero_not_dead {A : String → Bool} (hA : A "is_zero" = true) : ¬ ExtDeadOnFrom A isZeroExt 1 := by
  intro h
  let o : HeapObj := { rc := 1, tag := 0, objs := [], scalars := layoutScalars [(.i64, 5)] }
  let ρ : AMap := fun x => if x < 2 then some 0 else none
  have live {c n x o'} (hx : Heap.lookup? { cells := [(c, o)], nextAddr := n } x = some o') : x = c ∧ o' = o := by
    simpa using ValNorm.lookup_mem hx
  have H : DRel ρ { cells := [(1, o)], nextAddr := 2 } zeroHeap := by
    refine ⟨fun a b hab => ?_, fun a o' ho => ?_, fun a₁ a₂ _ h₁ h₂ _ _ => ?_, fun b hb => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ρ] at hab
      split at hab <;> cases hab
      exact ⟨‹_›, Nat.one_pos⟩
    · obtain ⟨rfl, rfl⟩ := live ho
      exact ⟨0, _, rfl, rfl, rfl, rfl, rfl, trivial, rfl⟩
    · obtain ⟨o₁, h₁⟩ := Option.isSome_iff_exists.mp h₁
      obtain ⟨o₂, h₂⟩ := Option.isSome_iff_exists.mp h₂
      exact (live h₁).1.trans (live h₂).1.symm
    · obtain ⟨o', hb⟩ := Option.isSome_iff_exists.mp hb
      obtain ⟨rfl, -⟩ := live hb
      exact ⟨1, rfl, rfl⟩
    all_goals first | (unfold CellsPos; decide) | (unfold KeysNodup; decide)
  have hk : Keeps 1 ρ := fun a ha => by obtain rfl := Nat.lt_one_iff.mp ha; rfl
  obtain ⟨-, a, ha, ρ', -, v, _, hv, hr, -⟩ := h "is_zero" [.ptr 1] [.ptr 0] _ _ ρ
    (fun v _ => v = .word .i64 0) hA ⟨rfl, 1, rfl, rfl⟩ H hk ⟨⟨_, rfl, rfl⟩, trivial⟩
  subst hv
  cases ha
  simp [ValRel] at hr

end LeanNative.Proofs.Passes.OwnHeldReject
