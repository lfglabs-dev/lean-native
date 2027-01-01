import LeanNative.Proofs.Continuity.JointModel
import LeanNative.Proofs.Lowering.RtLaws
import LeanNative.Proofs.Passes.OwnTable

/-!
# The model of the runtime answers (`LeanNative.Proofs.Continuity.JointCalls`)

A law of the form "if the call has a result, then …" holds for a function that never answers. So each function that the
laws of the stages name gets one call with a result here (`array_calls`, `store_calls`, `nat_calls`), except `byte_array_size` and
`string_utf8_byte_size`: `joint` has no byte arrays and no strings, so `RangeShimSpec.size` asks nothing for these two.

* `joint_det`, `joint_serial`: a call of the model has one meaning, and a call that answers has a result.
* `isScalar_unit`: the emitted code holds the unit value and the number 0 in the same pointer. If `is_scalar` is declared and the
  model answers 1 for the number 0 and 0 for unit, it does not meet `RtLaws`, provided that `Rel` relates the heap to some
  memory, `Safe` admits the heap, and the call may not stop there.
-/

namespace LeanNative.Proofs.Continuity.Joint

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.ArrayShim
open LeanNative.Transform.UnpackLoops (setter)

/-! ## One meaning for each call -/

theorem arr_det {f : String} {vs : List Val} {h : Heap} {P Q : Val → Heap → Prop} (h1 : arr f vs h P)
    (h2 : arr f vs h Q) : arr f vs h fun v h' => P v h' ∧ Q v h' := by
  rcases h1 with ⟨rfl, a, rfl, p⟩ | ⟨rfl, a, b, rfl, p⟩ | ⟨rfl, a, b, c, rfl, d, e, p⟩ |
    ⟨rfl | rfl, a, b, c, d, e, g, rfl, i, j, p⟩ | ⟨rfl | rfl, a, b, c, d, e, g, rfl, i, j, p⟩ |
    ⟨rfl, a, b, c, d, e, rfl, g, i, p⟩ | ⟨rfl, a, b, c, d, e, rfl, g, i, j, p⟩ | ⟨rfl, a, b, c, d, rfl, e, g, p⟩ |
    ⟨rfl, a, b, c, d, rfl, e, g, p⟩ <;>
  simp_all [arr, arrayModel] <;> try grind
  all_goals
    obtain ⟨_, _, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩, -, q, -⟩ := h2 <;> exact ⟨b, c, by simp, g, ⟨p.1, q⟩, p.2⟩

theorem arr_serial {f : String} {vs : List Val} {h : Heap} {Q : Val → Heap → Prop} (hc : arr f vs h Q) :
    ∃ v h', Q v h' := by
  rcases hc with ⟨n, a, b, q⟩ | ⟨n, a, b, c, q⟩ | ⟨n, a, b, c, d, e, g, q⟩ | ⟨n, a, b, c, d, e, g, i, j, k, q⟩ |
    ⟨n, a, b, c, d, e, g, i, j, k, q⟩ | ⟨n, a, b, c, d, e, g, i, j, q⟩ | ⟨n, a, b, c, d, e, g, i, j, k, q⟩ |
    ⟨n, a, b, c, d, e, g, i, q⟩ | ⟨n, a, b, c, d, e, g, i, q⟩
  · exact ⟨_, _, q.1⟩
  · exact ⟨_, _, q.1⟩
  · exact ⟨_, _, (q _ _ (.inl ⟨rfl, rfl⟩)).1⟩
  all_goals exact ⟨_, _, q.1⟩

theorem joint_det (m : Module) : ExternDet (progOf joint m) := by
  intro f vs h P Q h1 h2
  simp only [progOf] at h1 h2 ⊢
  rcases h1 with ⟨rfl, v, rfl, p⟩ | p | ⟨h', hs, p⟩ | ⟨r, hn, p⟩
  · rcases h2 with ⟨-, w, e, q⟩ | q | ⟨_, hs, -⟩ | ⟨_, hn, -⟩
    · cases e; exact .inl ⟨rfl, v, rfl, fun w hw => ⟨p w hw, q w hw⟩⟩
    · exact absurd rfl (names_apart.1 _ (arrayModel_name q)).2.2
    · exact absurd rfl (names_apart.2.1 _ (store_mem hs)).2
    · exact absurd (nat_mem hn) names_apart.2.2
  · rw [arr_only (arrayModel_name p)] at h2 ⊢; exact arr_det p h2
  · rw [store_only (store_mem hs)] at h2 ⊢
    obtain ⟨_, e, q⟩ := h2; rw [hs] at e; cases e; exact ⟨h', hs, p, q⟩
  · rw [nat_only (nat_mem hn)] at h2 ⊢
    obtain ⟨_, e, q⟩ := h2; rw [hn] at e; cases e; exact ⟨r, hn, p, q⟩

theorem joint_serial (m : Module) : ExternSerial (progOf joint m) := by
  intro f vs h Q hc
  rcases hc with ⟨-, v, -, q⟩ | q | ⟨h', -, q⟩ | ⟨r, -, q⟩
  · cases v with
    | imm n => exact ⟨_, _, q (BitVec.ofNat 64 n) fun m e _ => by cases e; rfl⟩
    | _ => exact ⟨_, _, q 0 fun m e => by cases e⟩
  · exact arr_serial q
  · exact ⟨_, _, q⟩
  · exact ⟨_, _, q⟩

/-! ## One call with a result for each function -/

/-- An array of the numbers 7 and 9 that nobody shares, at address 0. -/
def cell : Heap := { cells := [(0, ⟨1, arrTag, [.imm 7, .imm 9], [], false⟩)], nextAddr := 1 }

/-- The same address after a write. -/
def cellOf (xs : List Val) : Heap := { cell with cells := [(0, ⟨1, arrTag, xs, [], false⟩)] }

/-- The call gives `v` and the heap `h'`, and nothing else. -/
def Gives (f : String) (vs : List Val) (h : Heap) (v : Val) (h' : Heap) : Prop :=
  joint f vs h fun w h1 => w = v ∧ h1 = h'

/-- **Every array function answers**: make, push, read, write and size, with a boxed and with a machine index. -/
theorem array_calls :
    Gives "lean_native_rt_mk_empty_array_with_capacity" [.imm 2] {} (.ptr 0) (cellOf []) ∧
    Gives "lean_native_rt_mk_array" [.imm 2, .imm 7] {} (.ptr 0) (cellOf [.imm 7, .imm 7]) ∧
    joint "lean_native_rt_array_push" [.ptr 0, .imm 5] cell (fun v h => h.lookup? 0 = some ⟨1, arrTag, [.imm 7, .imm 9, .imm 5], [], false⟩ ∧ v = .ptr 0 ∨
      h.lookup? 0 = none ∧ h.lookup? 1 = some ⟨1, arrTag, [.imm 7, .imm 9, .imm 5], [], false⟩ ∧ v = .ptr 1) ∧
    Gives "lean_native_rt_array_fget" [.ptr 0, .imm 1] cell (.imm 9) cell ∧
    Gives "lean_native_rt_array_fget_borrowed" [.ptr 0, .imm 1] cell (.imm 9) cell ∧
    Gives "lean_native_rt_array_uget" [.ptr 0, .word .usize 1] cell (.imm 9) cell ∧
    Gives "lean_native_rt_array_uget_borrowed" [.ptr 0, .word .usize 1] cell (.imm 9) cell ∧
    Gives "lean_native_rt_array_fset" [.ptr 0, .imm 1, .imm 5] cell (.ptr 0) (cellOf [.imm 7, .imm 5]) ∧
    Gives "lean_native_rt_array_uset" [.ptr 0, .word .usize 1, .imm 5] cell (.ptr 0) (cellOf [.imm 7, .imm 5]) ∧
    Gives "lean_native_rt_array_size" [.ptr 0] cell (.word .usize 2) cell ∧
    Gives "lean_native_rt_array_get_size" [.ptr 0] cell (.imm 2) cell := by
  have hi : AllImm [.imm 7, .imm 9] := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, rfl⟩
    · exact ⟨_, List.mem_singleton.1 hx⟩
  have hl : cell.lookup? 0 = some ⟨1, arrTag, [.imm 7, .imm 9], [], false⟩ := rfl
  have nb : ∀ {f}, f ≠ "lean_native_rt_array_get_size" → ∀ {v}, Bound f v := fun h => unbound h _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try unfold Gives
  all_goals rw [arr_only (by decide)]
  · exact .inl ⟨rfl, 2, rfl, ⟨rfl, rfl⟩, nb (by decide)⟩
  · exact .inr (.inl ⟨rfl, 2, 7, rfl, ⟨rfl, rfl⟩, nb (by decide)⟩)
  · refine .inr (.inr (.inl ⟨rfl, 0, 5, _, rfl, hi, hl, ?_⟩))
    rintro v h (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨.inl ⟨rfl, rfl⟩, nb (by decide)⟩
    · exact ⟨.inr ⟨rfl, rfl, rfl⟩, nb (by decide)⟩
  · exact .inr (.inr (.inr (.inl ⟨.inr rfl, 0, 1, 1, _, 9, false, rfl, hl, rfl, ⟨rfl, rfl⟩, nb (by decide)⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.inl rfl, 0, 1, 1, _, 9, false, rfl, hl, rfl, ⟨rfl, rfl⟩, nb (by decide)⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨.inr rfl, 0, 1, 1, _, 9, false, rfl, hl, rfl, ⟨rfl, rfl⟩, nb (by decide)⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨.inl rfl, 0, 1, 1, _, 9, false, rfl, hl, rfl, ⟨rfl, rfl⟩, nb (by decide)⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, 0, 1, 5, _, 9, rfl, hl, rfl, ⟨rfl, rfl⟩, nb (by decide)⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, 0, 1, 5, _, 9, rfl, hi, hl, rfl, ⟨rfl, rfl⟩, nb (by decide)⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨rfl, 0, 1, _, false, rfl, hl, by decide, ⟨rfl, rfl⟩, nb (by decide)⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨rfl, 0, 1, _, false, rfl, hl, by decide, ⟨rfl, rfl⟩, fun _ => ⟨2, by decide, rfl⟩⟩)))))))

theorem gives_nat {f vs h v} (hn : nat f vs = some v) : Gives f vs h v h := .inr (.inr (.inr ⟨v, hn, rfl, rfl⟩))

/-- **`is_scalar`, `box`, `unbox` and the integer functions answer.** `unbox` gives any word for a pointer. -/
theorem nat_calls (h : Heap) :
    Gives "lean_native_rt_is_scalar" [.imm 3] h (.word .i8 1) h ∧
    Gives "lean_native_rt_is_scalar" [.ptr 0] h (.word .i8 0) h ∧
    Gives "lean_native_rt_box" [.word .i64 3] h (.imm 3) h ∧
    Gives "lean_native_rt_unbox" [.imm 3] h (.word .i64 3) h ∧
    (∀ w, ¬ joint "lean_native_rt_unbox" [.ptr 0] h fun v _ => v ≠ .word .i64 w) ∧
    Gives "lean_native_rt_nat_add" [.imm 7, .imm 2] h (.imm 9) h ∧
    Gives "lean_native_rt_nat_sub" [.imm 7, .imm 2] h (.imm 5) h ∧
    Gives "lean_native_rt_nat_mul" [.imm 7, .imm 2] h (.imm 14) h ∧
    Gives "lean_native_rt_nat_div" [.imm 7, .imm 2] h (.imm 3) h ∧
    Gives "lean_native_rt_nat_mod" [.imm 7, .imm 2] h (.imm 1) h ∧
    Gives "lean_native_rt_nat_dec_lt" [.imm 7, .imm 2] h (.word .i8 0) h ∧
    Gives "lean_native_rt_nat_dec_le" [.imm 2, .imm 7] h (.word .i8 1) h ∧
    Gives "lean_native_rt_nat_dec_eq" [.imm 7, .imm 7] h (.word .i8 1) h ∧
    (∀ p ∈ LeanNative.Transform.RangeSpec.ofNat, Gives p.1 [.imm 7] h (.word p.2 7) h) ∧
    (∀ p ∈ LeanNative.Transform.RangeSpec.toNat, Gives p.1 [.word p.2 7] h (.imm 7) h) := by
  refine ⟨gives_nat (by decide +kernel), gives_nat (by decide +kernel), gives_nat (by decide +kernel),
    .inl ⟨rfl, _, rfl, fun w hw => ⟨by rw [hw 3 rfl (by decide)]; rfl, rfl⟩⟩, fun w hc => ?_, gives_nat (by decide +kernel),
    gives_nat (by decide +kernel), gives_nat (by decide +kernel), gives_nat (by decide +kernel), gives_nat (by decide +kernel),
    gives_nat (by decide +kernel), gives_nat (by decide +kernel), gives_nat (by decide +kernel),
    fun p hp => gives_nat (by revert p; decide +kernel), fun p hp => gives_nat (by revert p; decide +kernel)⟩
  rcases hc with ⟨-, v, e, hq⟩ | hq | ⟨_, hs, -⟩ | ⟨_, hn, -⟩
  · cases e; exact hq w (fun n e => by cases e) rfl
  · exact absurd rfl (names_apart.1 _ (arrayModel_name hq)).2.2
  · exact absurd rfl (names_apart.2.1 _ (store_mem hs)).2
  · exact absurd (nat_mem hn) names_apart.2.2

/-- A constructor with one object field and eight bytes of scalars. -/
def pair (v : Val) (b : BitVec 64) : Heap := { cells := [(0, ⟨1, 0, [v], [(.i64, b)], false⟩)], nextAddr := 1 }

/-- The same with one scalar of the type `s`. -/
def cellS (s : ScalarTy) (b : BitVec 64 := 0) (tag : Nat := 0) : Heap :=
  { cells := [(0, ⟨1, tag, [.imm 1], [(s, b)], false⟩)], nextAddr := 1 }

theorem gives_store {f vs h h'} (hs : store f vs h = some h') : Gives f vs h .unit h' :=
  .inr (.inr (.inl ⟨h', hs, rfl, rfl⟩))

/-- **The functions that write a constructor answer**, and so does `del_object`. -/
theorem store_calls :
    Gives setter [.ptr 0, .word .i32 0, .imm 5] (pair (.imm 1) 2) .unit (pair (.imm 5) 2) ∧
    Gives "lean_native_rt_ctor_set_uint64" [.ptr 0, .word .i32 8, .word .i64 5] (pair (.imm 1) 2) .unit (pair (.imm 1) 5) ∧
    Gives "lean_native_rt_ctor_set_uint32" [.ptr 0, .word .i32 8, .word .i32 5] (cellS .i32) .unit (cellS .i32 5) ∧
    Gives "lean_native_rt_ctor_set_uint16" [.ptr 0, .word .i32 8, .word .i16 5] (cellS .i16) .unit (cellS .i16 5) ∧
    Gives "lean_native_rt_ctor_set_uint8" [.ptr 0, .word .i32 8, .word .i8 5] (cellS .i8) .unit (cellS .i8 5) ∧
    Gives "lean_native_rt_ctor_set_usize" [.ptr 0, .word .i32 1, .word .usize 5] (cellS .usize) .unit (cellS .usize 5) ∧
    Gives "lean_native_rt_ctor_set_tag" [.ptr 0, .word .i8 3] (cellS .i8) .unit (cellS .i8 0 3) ∧
    Gives "lean_native_rt_del_object" [.ptr 0] (pair (.imm 1) 2) .unit { nextAddr := 1 } :=
  ⟨gives_store (by decide +kernel), gives_store (by decide +kernel), gives_store (by decide +kernel),
    gives_store (by decide +kernel), gives_store (by decide +kernel), gives_store (by decide +kernel),
    gives_store (by decide +kernel), gives_store (by decide +kernel)⟩

/-! ## The unit value -/

/-- In `ext`, `is_scalar` answers the byte `b` for `v` and leaves the heap alone. -/
def SaysScalar (ext : ExtOracle) (h : Heap) (v : Val) (b : BitVec 64) : Prop :=
  ext "lean_native_rt_is_scalar" [v] h fun w h' => w = .word .i8 b ∧ h' = h

open LeanNative.Proofs.Lowering.RtSim LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower in
/-- **A model that answers 1 for the number 0 and 0 for the unit value is not the meaning of a declared `is_scalar`**, if some memory
is related to the heap (`hR`), the heap is safe (`hS`) and the call may not stop (`ht`). The emitted code holds both values in the
same pointer, 1. `joint` gives no answer for the unit value. -/
theorem isScalar_unit {oracle : LeanNative.Proofs.Lowering.ObjRel.Oracle} {Stops Safe Rel sig φ m} {ext : ExtOracle} {h : Heap}
    (L : RtLaws oracle Stops Safe Rel sig ext) (hd : sig "lean_native_rt_is_scalar" = some ([.ptr 0], .scalar .i8))
    (hR : Rel φ h m) (hS : Safe h) (ht : ¬ Stops "lean_native_rt_is_scalar" [.ptr 1#64] m)
    (h1 : SaysScalar ext h (.imm 0) 1) : ¬ SaysScalar ext h .unit 0 := fun h0 => by
  have key : ∀ {v : Val} {b : BitVec 64}, LeanNative.Proofs.Lowering.ObjRel.ValRel φ v (.ptr 1#64) → (∀ a, v ≠ .ptr a) →
      SaysScalar ext h v b →
      ∃ er, oracle "lean_native_rt_is_scalar" [.ptr 1#64] m = some er ∧ er.dst = some (.bits .i8 (BitVec.ofNat 8 b.toNat)) := by
    intro v b hv hp hq
    rcases L.ext _ _ _ hd φ h m [.obj] [v] [.ptr 1#64] _ rfl hR ⟨hv, trivial⟩
      (fun w hw a e => by rw [List.mem_singleton] at hw; subst hw; exact absurd e (hp a))
      ⟨hq, by rintro _ _ ⟨-, rfl⟩; exact hS⟩ with ⟨er, he, w, h', φ', ⟨rfl, -⟩, -, -, ⟨-, e⟩ | ⟨lv, e, hr⟩⟩ | ⟨-, hst⟩
    · cases e
    · exact ⟨er, he, e.trans (congrArg some hr.1.2)⟩
    · exact absurd hst ht
  obtain ⟨e1, he1, d1⟩ := key (v := .imm 0) (b := 1) ⟨_, ⟨rfl, by decide⟩, rfl⟩ (by simp) h1
  obtain ⟨e0, he0, d0⟩ := key (v := .unit) (b := 0) ⟨_, rfl, rfl⟩ (by simp) h0
  rw [he1] at he0; cases he0
  rw [d1] at d0
  exact absurd d0 (by decide)

end LeanNative.Proofs.Continuity.Joint
