import LeanNative.Proofs.Continuity.JointRt
import LeanNative.Proofs.Continuity.RtUnbox
import LeanNative.Proofs.Continuity.RtCount

/-!
# `RtLaws` for the joint model (`LeanNative.Proofs.Continuity.JointLaws`)

`RtUnbox` adds an `unbox` that shifts the word of a pointer to one fixed oracle. Here the same step is made for any oracle
(`shift_laws`), and `joint_laws` applies it to the memory of `JointRt`. The result is the law structure of the emitted code for
`joint` and one table with `is_scalar`, `box`, `unbox`, the array functions and the integer functions.

This is a witness: it shows that the laws do not contradict each other. It does not show that the C runtime obeys them.
-/

namespace LeanNative.Proofs.Continuity.Joint

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.RuntimeAbi
open LeanNative.Proofs.Lowering.RtSim LeanNative.Proofs.Continuity.RtModel
open LeanNative.Proofs.Lowering.ObjRel (VRel TysO Oracle)
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Continuity.RtUnbox (sym scWrites_ne ctorWrites_ne shift_word)

variable {o : Oracle} {Stops : StopsAt} {Pre Rel : MemRel}

/-- `o`, with an `unbox` that shifts the word of a pointer, as C does. -/
def shiftOn (o : Oracle) : Oracle := fun f lvs m => if f = sym then RtUnbox.shifts f lvs m else o f lvs m

theorem shiftOn_ne {f} (h : f ≠ sym) : shiftOn o f = o f := by funext _ _; simp [shiftOn, h]

theorem shiftOn_obeys {f ltys rty sem} (hf : f ≠ sym) (H : ObeysOn o Stops Pre Rel f ltys rty sem) :
    ObeysOn (shiftOn o) Stops Pre Rel f ltys rty sem := by
  unfold ObeysOn Answers at H ⊢; rw [shiftOn_ne hf]; exact H

theorem shiftOn_calls : ∀ {ws : List (GlobalSym × List LLVMVal)} {m : ByteMem} {P : ByteMem → Prop},
    (∀ w ∈ ws, w.1 ≠ sym) → CallsThen o Stops ws m P → CallsThen (shiftOn o) Stops ws m P
  | [], _, _, _, H => H
  | (f, lvs) :: ws, m, P, hw, H => by
    unfold CallsThen Answers at H ⊢
    rw [shiftOn_ne (hw (f, lvs) (by simp))]
    exact H.imp (fun ⟨er, h1, h2⟩ => ⟨er, h1, shiftOn_calls (fun w h => hw w (by simp [h])) h2⟩) id

theorem shiftOn_unbox {sem : List Val → Heap → (Val → Heap → Prop) → Prop} (hPR : ∀ φ h m, Pre φ h m → Rel φ h m)
    (hs : ∀ vs h Q, sem vs h Q → ∃ v, vs = [v] ∧ ∀ w, (∀ n, v = .imm n → w = BitVec.ofNat 64 n) → Q (.word .i64 w) h) :
    ObeysOn (shiftOn o) Stops Pre Rel sym [.ptr 0] (.scalar .i64) sem := by
  have H := RtUnbox.unbox_obeys (Stops := Stops) (sem := sem) hPR hs
  unfold ObeysOn Answers at H ⊢
  rw [show shiftOn o sym = RtUnbox.shifts sym from by funext _ _; simp [shiftOn]]; exact H

/-- **`unbox` comes to any oracle that obeys the laws**, and with it its entry in the table. -/
theorem shift_laws {Safe : SafeHeap} {t : RtTable} {e : ExtOracle} (L : RtLaws o Stops Safe Rel (rtTable t) e)
    (hU : ∀ vs h Q, e sym vs h Q → ∃ v, vs = [v] ∧ ∀ w, (∀ n, v = .imm n → w = BitVec.ofNat 64 n) → Q (.word .i64 w) h) :
    RtLaws (shiftOn o) Stops Safe Rel (rtTable ((sym, [.ptr 0], .scalar .i64) :: t)) e :=
  { wf := L.wf
    inj := L.inj
    ext := fun f l r hf => by
      by_cases h : f = sym
      · subst h
        cases show some ([LLVMType.ptr 0], LNIRType.scalar .i64) = some (l, r) from hf
        exact shiftOn_unbox (fun _ _ _ h => h) fun vs h Q hq => hU vs h Q hq.1
      · exact shiftOn_obeys h (L.ext f l r (by simpa only [rtTable, List.lookup, beq_eq_false_iff_ne.2 h] using hf))
    inc := shiftOn_obeys (by decide) L.inc
    dec := shiftOn_obeys (by decide) L.dec
    get := shiftOn_obeys (by decide) L.get
    getScalar := fun s f w hs => shiftOn_obeys (by cases s <;> cases hs <;> decide) (L.getScalar s f w hs)
    tag := shiftOn_obeys (by decide) L.tag
    exclusive := shiftOn_obeys (by decide) L.exclusive
    isScalar := shiftOn_obeys (by decide) L.isScalar
    box := shiftOn_obeys (by decide) L.box
    unbox := shiftOn_unbox (fun _ _ _ h => h) fun _ _ _ ⟨n, e, hq⟩ => ⟨_, e, fun w hw => by rw [hw n rfl]; exact hq⟩
    box32 := shiftOn_obeys (by decide) L.box32
    unbox32 := shiftOn_obeys (by decide) L.unbox32
    ctor := fun φ h m slot? tag objs lvs scs v h' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
      have H := L.ctor φ h m slot? tag objs lvs scs v h' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      unfold Answers at H ⊢
      rw [shiftOn_ne (by cases slot? <;> simp [ctorFirst, sym])]
      exact H.imp (fun ⟨er, h1, p, h2, h3⟩ => ⟨er, h1, p, h2, shiftOn_calls ctorWrites_ne h3⟩) id }

/-- A further declared function whose law is known. -/
theorem cons_laws {Safe : SafeHeap} {t : RtTable} {e : ExtOracle} {f ltys rty} (L : RtLaws o Stops Safe Rel (rtTable t) e)
    (H : ObeysOn o Stops Rel Rel f ltys rty fun vs h Q => e f vs h Q ∧ ∀ v h', Q v h' → Safe h') :
    RtLaws o Stops Safe Rel (rtTable ((f, ltys, rty) :: t)) e :=
  { L with
    ext := fun g l r hg => by
      by_cases h : g = f
      · subst h
        have : (ltys, rty) = (l, r) := by simpa [rtTable, List.lookup] using hg
        cases this; exact H
      · exact L.ext g l r (by simpa only [rtTable, List.lookup, beq_eq_false_iff_ne.2 h] using hg) }

/-- All declared functions: 3 of the box format, 7 of arrays, 14 of integers. -/
def table : RtTable :=
  (sym, [.ptr 0], .scalar .i64) :: ("lean_native_rt_is_scalar", [.ptr 0], .scalar .i8) ::
    ("lean_native_rt_box", [.int .i64], .obj) :: base

/-- The external functions in memory. -/
def jointC : Oracle := shiftOn (model (rtTable base) pick)

/-- The laws for every condition on heaps and stops that the memory model allows. -/
theorem laws_of_allows {Stops : StopsAt} {Safe : SafeHeap} (G : Admits Stops Safe) :
    RtLaws jointC Stops Safe (Holds 0) (rtTable table) joint :=
  shift_laws (cons_laws (cons_laws (base_laws G) (box_obeys G)) (isScalar_obeys G)) fun vs h Q hq => by
    rcases hq with ⟨-, v, rfl, hq⟩ | hc | ⟨h', hs, -⟩ | ⟨r, hn, -⟩
    · exact ⟨v, rfl, fun w hw => hq w fun n e _ => hw n e⟩
    · exact absurd rfl (names_apart.1 _ (arrayModel_name hc)).2.2
    · exact absurd rfl (names_apart.2.1 _ (store_mem hs)).2
    · exact absurd (nat_mem hn) names_apart.2.2

/-- **The emitted code has all its laws for `joint`**, with every function of `table` declared, for the heaps in `Small` and
the relation `Holds 0` between heap and memory. No call may stop. `Small` bounds the next free address and every count: if all
heaps were safe, a model with these laws could not relate any memory to a heap (`RtModel.no_laws_without_stop`). -/
theorem joint_laws : RtLaws jointC Never Small (Holds 0) (rtTable table) joint := laws_of_allows allows

/-- The same laws for the heaps in which every count is one that C holds too (`RtCount`). That condition does not bound the
number of addresses, so a call may stop, but only if the model has no memory left. -/
theorem joint_laws_counts (Pers : Addr → Prop) :
    RtLaws jointC (Full (rtTable base) pick) (CountsAgree Pers) (Holds 0) (rtTable table) joint :=
  laws_of_allows (allows_full _ _ _ _)

end LeanNative.Proofs.Continuity.Joint
