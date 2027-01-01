import LeanNative.Proofs.Continuity.RtWitness

/-!
# `unbox` of a pointer: one law of the optimizer and one of the emitted code (`LeanNative.Proofs.Continuity.RtUnbox`)

`lean_unbox` shifts its argument, so for a pointer it returns a word that comes from the address. An LNIR0 heap has no
machine addresses, and the same heap stands for memories with different ones (`two_maps`). `RangeShimSpec.unbox` therefore lets the
word be any; the range pass asks for the word of a value before it tests the value.

The law was once that some word `w` is the answer for a value and a heap (`FixedUnbox`). `fixed_refused`: that law and
`RtLawsOn.ext` contradict each other for the oracle `shifts`, the relation `Holds 2`, a table that declares `lean_unbox`, and
a `Safe` that admits the heap of the example. A relation with one address map for each heap would allow both. With the law of
today both hold together for this oracle and this relation (`unbox_laws`). The other laws of the final theorems are not
shown here for the meaning `anyWord`. Another model, in which `unbox` of a pointer is any word too, meets them together with
these two (`Joint.joint_together` in `JointTogether.lean`).
-/

namespace LeanNative.Proofs.Continuity.RtUnbox

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.RuntimeAbi
open LeanNative.Proofs.Lowering.RtSim LeanNative.Proofs.Continuity.RtModel LeanNative.Proofs.Continuity.RtWitness
open LeanNative.Proofs.Lowering.ObjRel (VRel TysO Oracle)
open LeanNative.Proofs.Passes LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.RangeSpecRules

/-- The C symbol of `lean_unbox`. -/
abbrev sym : String := "lean_native_rt_unbox"

/-- `oracle`, with `lean_unbox` as in `lean.h`: a shift of the pointer or of the boxed number. The word 0 is for the value
of type `unit`, which the emitted code does not hold in a pointer. -/
def shifts : Oracle := fun f lvs m =>
  if f = sym then match lvs with
    | [.ptr p] => some { dst := some (.bits .i64 (p >>> 1)), mem := m }
    | [_] => some { dst := some (.bits .i64 0), mem := m }
    | _ => none
  else oracle f lvs m

/-- The declared functions of `RtWitness`, and `unbox`. -/
def table' : RtTable := (sym, [.ptr 0], .scalar .i64) :: table

/-- `ext`, with an `unbox` that may answer any word for a value that is not a small immediate. -/
def anyWord : ExtOracle := fun f vs h Q =>
  if f = sym then match vs with
    | [v] => ∀ w, (∀ n, v = .imm n → n < 2 ^ 63 → w = BitVec.ofNat 64 n) → Q (.word .i64 w) h
    | _ => False
  else ext f vs h Q

theorem anyWord_ne {f} (h : f ≠ sym) : anyWord f = ext f := by funext _ _ _; simp [anyWord, h]
theorem shifts_ne {f} (h : f ≠ sym) : shifts f = oracle f := by funext _ _; simp [shifts, h]

/-- **The contract of the range pass** holds. -/
theorem anyWord_range : RangeShimSpec anyWord :=
  have R := (ext_laws sayModule).range
  { test := R.test
    unbox := fun _ _ _ hq => hq
    box := R.box
    arith := fun op n m hn hm ho h Q hc => by cases op <;> exact R.arith _ n m hn hm ho h Q hc
    cmp := fun op n m hn hm h Q hc => by cases op <;> exact R.cmp _ n m hn hm h Q hc
    ofNat := fun f s hf n hn h Q hc => by
      rw [anyWord_ne (by rintro rfl; revert hf; cases s <;> decide)] at hc
      exact R.ofNat f s hf n hn h Q hc
    toNat := fun f s hf v h Q hc => by
      rw [anyWord_ne (by rintro rfl; revert hf; cases s <;> decide)] at hc
      exact R.toNat f s hf v h Q hc
    size := fun f hi hf v h Q hc => by
      have hn : f ≠ sym := by rintro rfl; revert hf; simp [LeanNative.Transform.RangeSpec.sizes, sym]
      rw [anyWord_ne hn] at hc ⊢
      exact R.size f hi hf v h Q hc }

/-! ## The laws of the emitted code -/

variable {Stops : StopsAt} {Pre Rel : MemRel}

theorem obeys_ne {f ltys rty sem} (hf : f ≠ sym) (H : ObeysOn oracle Stops Pre Rel f ltys rty sem) :
    ObeysOn shifts Stops Pre Rel f ltys rty sem := by
  unfold ObeysOn Answers at H ⊢; rw [shifts_ne hf]; exact H

theorem calls_ne : ∀ {ws : List (GlobalSym × List LLVMVal)} {m : ByteMem} {P : ByteMem → Prop},
    (∀ w ∈ ws, w.1 ≠ sym) → CallsThen oracle Stops ws m P → CallsThen shifts Stops ws m P
  | [], _, _, _, H => H
  | (f, lvs) :: ws, m, P, hw, H => by
    unfold CallsThen Answers at H ⊢
    rw [shifts_ne (hw (f, lvs) (by simp))]
    exact H.imp (fun ⟨er, h1, h2⟩ => ⟨er, h1, calls_ne (fun w h => hw w (by simp [h])) h2⟩) id

theorem scWrites_ne {p : BitVec 64} : ∀ {scs : List (ScalarTy × BitVec 64)} {c : Nat}, ∀ w ∈ scWrites p c scs, w.1 ≠ sym
  | [], _, w, hw => by simp [scWrites] at hw
  | (s, bv) :: r, c, w, hw => by
    rcases List.mem_append.1 hw with hw | hw
    · cases s <;> simp [ctorSetScalarShim?] at hw <;> subst hw <;> simp [sym]
    · exact scWrites_ne w hw

theorem ctorWrites_ne {p lvs scs} : ∀ w ∈ ctorWrites p lvs scs, w.1 ≠ sym := by
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; simp [sym]
  · exact scWrites_ne w hw

/-- The word that `shifts` gives for a value of the emitted code. -/
theorem shift_word {φ} {ty : LNIRType} {v : Val} {lv : LLVMVal} (ht : llvmTypeOfLNIR ty = .ptr 0) (h : VRel φ ty v lv)
    (m : ByteMem) : ∃ w, shifts sym [lv] m = some { dst := some (.bits .i64 w), mem := m } ∧
      ∀ n, v = .imm n → w = BitVec.ofNat 64 n := by
  cases ty with
  | scalar s => cases s <;> simp [llvmTypeOfLNIR] at ht
  | unit =>
    refine ⟨match lv with | .ptr p => p >>> 1 | _ => 0, by cases lv <;> rfl, ?_⟩
    rintro n rfl; simp [VRel, LeanNative.Proofs.Lowering.LowerSim.ValLL] at h
  | obj =>
    obtain ⟨p, hp, rfl⟩ := h
    refine ⟨_, rfl, ?_⟩
    rintro n rfl
    obtain ⟨rfl, hn⟩ := hp
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega

/-- `unbox` obeys each meaning that allows the shifted word. -/
theorem unbox_obeys {sem : List Val → Heap → (Val → Heap → Prop) → Prop} (hPR : ∀ φ h m, Pre φ h m → Rel φ h m)
    (hs : ∀ vs h Q, sem vs h Q → ∃ v, vs = [v] ∧
      ∀ w, (∀ n, v = .imm n → w = BitVec.ofNat 64 n) → Q (.word .i64 w) h) :
    ObeysOn shifts Stops Pre Rel sym [.ptr 0] (.scalar .i64) sem := by
  intro φ h m tys vals lvs Q ht hP hT _ hq
  obtain ⟨v, rfl, hv⟩ := hs _ _ _ hq
  rcases tys with _ | ⟨ty, _ | ⟨_, _⟩⟩ <;> rcases lvs with _ | ⟨lv, _ | ⟨_, _⟩⟩ <;> try simp [TysO] at hT
  obtain ⟨w, hw, hn⟩ := shift_word (List.cons.inj ht).1 hT m
  refine .inl ⟨_, hw, .word .i64 w, h, φ, hv _ hn, ⟨hPR _ _ _ hP, Nat.le_refl _, fun _ _ => rfl⟩,
    (fun _ e => by cases e), .inr ⟨_, rfl, ⟨rfl, ?_⟩, ?_⟩⟩
  · refine congrArg (LLVMVal.bits .i64) (BitVec.eq_of_toNat_eq ?_)
    simpa [intWidthOfScalar, IntWidth.bits] using (Nat.mod_eq_of_lt w.isLt).symm
  · exact AiPccJoinProofs.i64_clamp _

theorem table_ne {f} (h : f ≠ sym) : rtTable table' f = rtTable table f := by
  simp only [rtTable, table', List.lookup, beq_eq_false_iff_ne.2 h]

/-- **Both laws hold together**: `anyWord` meets the contract of the range pass, and the emitted code with `unbox` as a
declared function obeys it, for all heaps and address maps. No call may stop. -/
theorem unbox_laws : RangeShimSpec anyWord ∧
    RtLaws shifts (fun _ _ _ => False) Counts (Holds 2) (rtTable table') anyWord :=
  have L := say_laws
  ⟨anyWord_range,
  { wf := L.wf
    inj := L.inj
    ext := fun f l r hf => by
      by_cases h : f = sym
      · subst h
        cases show some ([LLVMType.ptr 0], LNIRType.scalar .i64) = some (l, r) from hf
        refine unbox_obeys (fun _ _ _ h => h) fun vs h Q hq => ?_
        match vs, hq.1 with
        | [v], hq => exact ⟨v, rfl, fun w hw => hq w fun n e _ => hw n e⟩
      · rw [anyWord_ne h]; exact obeys_ne h (L.ext f l r (table_ne h ▸ hf))
    inc := obeys_ne (by decide) L.inc
    dec := obeys_ne (by decide) L.dec
    get := obeys_ne (by decide) L.get
    getScalar := fun s f w hs => obeys_ne (by cases s <;> cases hs <;> decide) (L.getScalar s f w hs)
    tag := obeys_ne (by decide) L.tag
    exclusive := obeys_ne (by decide) L.exclusive
    isScalar := obeys_ne (by decide) L.isScalar
    box := obeys_ne (by decide) L.box
    unbox := unbox_obeys (fun _ _ _ h => h) fun _ _ _ ⟨n, e, hq⟩ => ⟨_, e, fun w hw => by rw [hw n rfl]; exact hq⟩
    box32 := obeys_ne (by decide) L.box32
    unbox32 := obeys_ne (by decide) L.unbox32
    ctor := fun φ h m slot? tag objs lvs scs v h' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
      have H := L.ctor φ h m slot? tag objs lvs scs v h' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      unfold Answers at H ⊢
      rw [shifts_ne (by cases slot? <;> simp [ctorFirst, sym])]
      exact H.imp (fun ⟨er, h1, p, h2, h3⟩ => ⟨er, h1, p, h2, calls_ne ctorWrites_ne h3⟩) id }⟩

/-! ## The former law -/

/-- What `RangeShimSpec.unbox` said before: for each value and heap one word is an answer. -/
def FixedUnbox (ext : ExtOracle) : Prop :=
  ∀ v h, ∃ w, (∀ n, v = .imm n → n < 2 ^ 63 → w = BitVec.ofNat 64 n) ∧ ∀ Q, Q (.word .i64 w) h → ext sym [v] h Q

/-- Blocks 2 and 3 change places. -/
def swap : Ren := fun a => if a = 2 then 3 else if a = 3 then 2 else a

theorem swap_swap (a : Addr) : swap (swap a) = a := by unfold swap; repeat' split <;> simp_all

/-- The heap of `RtWitness`, with its two strings in the opposite order in memory. -/
theorem swap_at (xs ys : List (BitVec 8)) : At 2 swap 4 (blk swap) (heap xs ys) (enc (nh swap 4 (heap xs ys))) where
  map := rfl
  mem := rfl
  inv := ⟨(say_at xs ys).inv.keys, (say_at xs ys).inv.cells,
    fun c _ d _ e => by rw [← swap_swap d.1, e, swap_swap],
    fun a (ha : a < 4) => match a, ha with | 0, _ | 1, _ | 2, _ | 3, _ => by show (_ : Nat) < _; decide⟩
  room := by decide
  size := Nat.le_refl 4
  fixed := ⟨show 2 ≤ 4 by decide, fun a (ha : a < 2) => match a, ha with | 0, _ | 1, _ => rfl⟩

/-- **One heap, two address maps, two words for one pointer.** Both maps relate the heap to a memory. -/
theorem two_maps (xs ys : List (BitVec 8)) :
    Holds 2 at8 (heap xs ys) (mem xs ys) ∧ Holds 2 (blk swap) (heap xs ys) (enc (nh swap 4 (heap xs ys))) ∧
    (BitVec.ofNat 64 (at8 2)) >>> 1 = 12#64 ∧ (BitVec.ofNat 64 (blk swap 2)) >>> 1 = 16#64 :=
  ⟨say_mem xs ys, ⟨_, _, swap_at xs ys⟩, by decide, by decide⟩

/-- **The former law is refused**: if `Safe` admits the heap of `two_maps`, no meaning `ext'` with that law has `RtLaws` for
the oracle that shifts, the relation `Holds 2` and this table, whatever the calls that may stop. -/
theorem fixed_refused {ext' : ExtOracle} {Safe : SafeHeap} (hS : Safe (heap [] [])) (hF : FixedUnbox ext') :
    ¬ RtLaws shifts Stops Safe (Holds 2) (rtTable table') ext' := fun L => by
  obtain ⟨w, -, hw⟩ := hF (.ptr 2) (heap [] [])
  have key : ∀ {φ m}, Holds 2 φ (heap [] []) m → w = (BitVec.ofNat 64 (φ 2)) >>> 1 := by
    intro φ m hR
    rcases L.ext sym _ _ rfl φ _ m [.obj] [.ptr 2] [.ptr (BitVec.ofNat 64 (φ 2))]
        (fun v h => v = .word .i64 w ∧ h = heap [] []) rfl hR ⟨⟨_, rfl, rfl⟩, trivial⟩
        (fun v hv a e => by simp only [List.mem_singleton] at hv; subst hv; cases e; show 2 < 4; decide)
        ⟨hw _ ⟨rfl, rfl⟩, by rintro _ _ ⟨-, rfl⟩; exact hS⟩ with ⟨er, he, v, h', φ', ⟨rfl, -⟩, -, -, hr⟩ | ⟨h, -⟩
    · cases he
      rcases hr with ⟨-, h⟩ | ⟨lv, e, h⟩
      · cases h
      · cases e
        have h := h.1.2
        exact (by simpa [intWidthOfScalar, IntWidth.bits] using (LLVMVal.bits.inj h).2 : _ = _).symm
    · cases h
  have := (key (two_maps [] []).1).symm.trans (key (two_maps [] []).2.1)
  rw [(two_maps [] []).2.2.1, (two_maps [] []).2.2.2] at this
  exact absurd this (by decide)

end LeanNative.Proofs.Continuity.RtUnbox
