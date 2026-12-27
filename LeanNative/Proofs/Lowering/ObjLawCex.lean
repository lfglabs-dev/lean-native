import LeanNative.Proofs.Lowering.ObjWitness

/-!
# Track B: runtime laws that were too strong

`strictRt` is `rtOracleC` with the asserts of `<lean/lean.h>` (Lean 4.37.1) put back: a call that the C function
does not accept has no result (`none` is undefined behaviour). For each repaired law this file shows that
`strictRt` satisfies the law as it is stated now, and that it refutes the law as it was stated before.

* `lean_alloc_ctor` accepts tag ≤ 243, at most 255 fields and at most 1023 scalar bytes, and needs memory.
  `FreeAllocLaw` promised a cell for every count and every size.
* `lean_ctor_set` needs a constructor with more than `i` fields; the scalar setters need an offset past the
  fields, and store through a typed pointer, so the address is aligned. `FreeCSetLaw` and `FreeSSetLaw` promised a
  write for every pointer. The size of the block is not in the header, so `strictRt` does not check it.
* `m_rc` is an `int`: `lean_inc` may raise it to 2^31 - 1 and no further. `FreeIncLaw` had no bound. `strictRt`
  checks the cell the call names, not the children a freeing `lean_dec` reaches.
* The allocator writes its own records when it hands out a block and when it takes one back. `strictRt` keeps one
  record, at address 8. `FreeDecFrame` and `FreeAllocFrame` promised that no such byte changes.

`strictRt_objShims`: with the allocator state `strictAlloc`, `strictRt` satisfies every clause of `ObjShims`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.RcSplit

/-- The header word of the constructor at `p`, if the bytes there are one. -/
def ctorWord (σ : ByteMem) (p : BitVec 64) : Option (BitVec 64) :=
  match decode8 (σ.readBytesAt p.toNat 8) with
  | some w => if 0 < p.toNat ∧ p.toNat % 8 = 0 ∧ hdrTag w < 244 then some w else none
  | none => none

/-- The number of object fields of the constructor at `p`. -/
def ctorAt (σ : ByteMem) (p : BitVec 64) : Option Nat := (ctorWord σ p).map hdrOther

/-- The allocator writes its own record, the 8 bytes at address 8. -/
def noteAlloc (σ : ByteMem) : ByteMem := σ.writeBytesAt 8 (bytes8 1#64)

/-- A result after which the allocator has written its record. -/
def noted (r : ExtResult) : ExtResult := { r with mem := noteAlloc r.mem }

/-- The state of the allocator of `strictRt`: free addresses, and every block lies above the record. -/
def strictAlloc : AllocState := fun σ B n =>
  σ.nextAlloc + n < 2 ^ 63 ∧ 8 ≤ σ.nextAlloc ∧ ∀ a s, B a s → 16 ≤ a

/-- `rtOracleC` with the asserts of `<lean/lean.h>`. -/
def strictRt : Oracle := fun f args σ =>
  if f = "lean_native_rt_alloc_ctor" then
    match args with
    | [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] =>
      if tag.toNat < 244 ∧ k.toNat < 256 ∧ sz.toNat < 1024 ∧
          σ.nextAlloc + (16 + 8 * k.toNat + sz.toNat) < 2 ^ 63 then (rtOracleC f args σ).map noted else none
    | _ => none
  else if f = "lean_native_rt_inc" then
    match args with
    | [.ptr p] =>
      if p.toNat % 2 = 1 then rtOracleC f args σ
      else match ctorWord σ p with
        | some w => if 1 ≤ hdrRc w ∧ hdrRc w + 1 < 2 ^ 31 then rtOracleC f args σ else none
        | none => none
    | _ => none
  else if f = "lean_native_rt_dec" then
    match args with
    | [.ptr p] =>
      if p.toNat % 2 = 1 then rtOracleC f args σ
      else match ctorWord σ p with
        | some w => if 1 ≤ hdrRc w ∧ hdrRc w < 2 ^ 31 then (rtOracleC f args σ).map noted else none
        | none => none
    | _ => none
  else if f = "lean_native_rt_ctor_set" then
    match args with
    | [.ptr p, .bits .i32 i, .ptr _] =>
      match ctorAt σ p with
      | some k => if i.toNat < k then rtOracleC f args σ else none
      | none => none
    | _ => none
  else match scSet? f with
    | some (_, width) =>
      match args with
      | [.ptr p, .bits .i32 off, .bits _ _] =>
        match ctorAt σ p with
        | some k => if 8 * k ≤ off.toNat ∧ off.toNat % width = 0 then rtOracleC f args σ else none
        | none => none
      | _ => none
    | none => rtOracleC f args σ

theorem heapMemS_empty (φ : AddrMap) (σ : ByteMem) : HeapMemS φ {} σ := by
  have hn : ∀ a, ({} : Heap).lookup? a = none := fun a => rfl
  refine ⟨⟨fun a o h => ?_, fun a b oa ob h => ?_, fun a o h => ?_, fun a o h => ?_⟩, fun a o h => ?_,
    fun a b oa ob h => ?_⟩ <;> simp [hn] at h

/-! ## The record of the allocator -/

theorem noteAlloc_read (σ : ByteMem) {x n : Nat} (hx : 16 ≤ x) :
    (noteAlloc σ).readBytesAt x n = σ.readBytesAt x n := by
  unfold noteAlloc
  exact ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _
    (by rw [bytes8_length]; unfold rangesDisjoint; simp only [decide_eq_true_eq]; omega)

theorem noteAlloc_nextAlloc (σ : ByteMem) : (noteAlloc σ).nextAlloc = σ.nextAlloc := writeBytesAt_nextAlloc _ _ _

/-- The record is no part of a live cell. -/
theorem heapMemS_noteAlloc {φ : AddrMap} {h : Heap} {σ : ByteMem} (HS : HeapMemS φ h σ)
    (hlo : ∀ a o, h.lookup? a = some o → 16 ≤ φ a) : HeapMemS φ h (noteAlloc σ) := by
  obtain ⟨⟨H1, H2, H3, H4⟩, HS2, HS3⟩ := HS
  refine ⟨⟨H1, H2, fun a o hl => ?_, fun a o hl => ?_⟩, fun a o hl => ?_, HS3⟩
  · have h16 := hlo a o hl
    obtain ⟨w, R1, Rc, Ro, Rt, R3⟩ := H3 a o hl
    refine ⟨w, by rw [noteAlloc_read σ h16]; exact R1, Rc, Ro, Rt, fun i v hv => ?_⟩
    obtain ⟨p, hp, hr⟩ := R3 i v hv
    exact ⟨p, hp, by rw [noteAlloc_read σ (by omega)]; exact hr⟩
  · rw [noteAlloc_nextAlloc]; exact H4 a o hl
  · have h16 := hlo a o hl
    obtain ⟨h1, h2, h3⟩ := HS2 a o hl
    exact ⟨h1, by rw [noteAlloc_nextAlloc]; exact h2,
      scalarsAt_transfer _ _ h3 (fun x n hx _ => noteAlloc_read σ (by omega))⟩

theorem strictAlloc_live {φ : AddrMap} {h : Heap} {σ : ByteMem} {n : Nat} (hR : strictAlloc σ (blocksOf φ h) n) :
    ∀ a o, h.lookup? a = some o → 16 ≤ φ a :=
  fun a o hl => hR.2.2 _ _ ⟨a, o, hl, rfl, rfl⟩

/-- Steps that only drop cells and keep `nextAlloc` keep the allocator state. -/
theorem strictAlloc_sub {φ : AddrMap} {h h' : Heap} {σ σ' : ByteMem} {n : Nat} (hR : strictAlloc σ (blocksOf φ h) n)
    (hs : SubS h' h) (hna : σ'.nextAlloc = σ.nextAlloc) : strictAlloc σ' (blocksOf φ h') n := by
  refine ⟨by rw [hna]; exact hR.1, by rw [hna]; exact hR.2.1, ?_⟩
  rintro a s ⟨b, o', hl, rfl, -⟩
  obtain ⟨o, hl', -⟩ := hs b o' hl
  exact strictAlloc_live hR b o hl'

/-! ## `alloc_ctor` -/

theorem strictRt_shimAllocS : ShimAllocS strictRt strictAlloc := by
  intro φ h σ tag k sz n H hroom ht hk hsz
  obtain ⟨σ', a, ho, H', h8, hpos, hlt, hna, hdis, ⟨mid, hh⟩, hR'⟩ :=
    rtOracleC_all.2.2.1 φ h σ tag k sz n H hroom.1 ht hk hsz
  have hr : σ.nextAlloc + (16 + 8 * k.toNat + sz.toNat) < 2 ^ 63 := by have := hroom.1; omega
  have hlow := hroom.2.1
  have hlo := strictAlloc_live hroom
  -- the block is the next one of the bump allocator
  have he : a = allocBase σ ∧ σ.nextAlloc ≤ σ'.nextAlloc := by
    have e : rtOracleC "lean_native_rt_alloc_ctor" [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] σ =
        some { dst := some (.ptr (BitVec.ofNat 64 (allocBase σ))),
               mem := allocMemS σ k.toNat tag.toNat sz.toNat } := rfl
    rw [e] at ho
    simp only [Option.some.injEq, ExtResult.mk.injEq, LLVMVal.ptr.injEq] at ho
    obtain ⟨hp, rfl⟩ := ho
    have hb : allocBase σ ≤ σ.nextAlloc + 8 ∧ σ.nextAlloc < allocBase σ := by unfold allocBase; omega
    have ht := congrArg BitVec.toNat hp
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    exact ⟨ht.symm, by simp only [allocMemS]; omega⟩
  have h16 : 16 ≤ a := by rw [he.1]; unfold allocBase; omega
  refine ⟨noteAlloc σ', a, ?_, heapMemS_noteAlloc H' hlo, h8, hpos, hlt, by rw [noteAlloc_nextAlloc]; exact hna,
    hdis, ⟨mid, by rw [noteAlloc_read σ' h16]; exact hh⟩, by rw [noteAlloc_nextAlloc]; exact hR',
    by rw [noteAlloc_nextAlloc]; omega, ?_⟩
  rotate_left
  · rintro x s (hx | ⟨rfl, -⟩)
    · exact hroom.2.2 x s hx
    · exact h16
  simp only [strictRt, ite_true]
  rw [if_pos ⟨ht, hk, hsz, hr⟩, ho]
  rfl

/-- The success part of `ShimAlloc` and `ShimAllocS` before the repair (both had these premises, or weaker ones). -/
def FreeAllocLaw (oracle : Oracle) : Prop :=
  ∀ φ h σ (tag k sz : BitVec 32), HeapMemS φ h σ → tag.toNat < 2 ^ 8 →
    σ.nextAlloc + 16 + 8 * k.toNat + sz.toNat < 2 ^ 63 →
    ∃ σ' a, oracle "lean_native_rt_alloc_ctor" [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] σ =
        some { dst := some (.ptr (BitVec.ofNat 64 a)), mem := σ' }

/-- 256 fields: the header has 8 bits for the count, and `lean_alloc_ctor` asserts `num_objs ≤ 255`. -/
theorem strictRt_not_freeAlloc : ¬ FreeAllocLaw strictRt := by
  intro H
  obtain ⟨σ', a, h⟩ := H (fun _ => 0) {} .empty 0#32 256#32 0#32 (heapMemS_empty _ _) (by decide) (by decide)
  simp [strictRt] at h

/-! ## `ctor_set` and the scalar setters -/

theorem ctorAt_block {R : AllocState} {B : Blocks} {n k sz : Nat} {σ : ByteMem} {p : BitVec 64}
    (H : CtorBlock R B n p.toNat k sz σ) : ctorAt σ p = some k := by
  obtain ⟨-, -, hpos, h8, -, rc, tag, mid, ht, hk, hh⟩ := H
  have ht' : tag % 2 ^ 8 = tag := by omega
  have hk' : k % 2 ^ 8 = k := by omega
  simp only [ctorAt, ctorWord, hh, decode8_bytes8, hdrTag_hdrWord, ht']
  rw [if_pos ⟨hpos, h8, ht⟩, Option.map_some, hdrOther_hdrWord, hk']

/-- A field write leaves the allocator state alone. -/
theorem CtorBlock.model {B : Blocks} {n a k sz : Nat} {σ : ByteMem} (H : CtorBlock strictAlloc B n a k sz σ) :
    CtorBlock modelAlloc B n a k sz σ := ⟨H.1.1, H.2⟩

theorem strictRt_shimCSet : ShimCSet strictRt strictAlloc := by
  intro σ B n k sz p q i hb hi hsz
  obtain ⟨σ', ho, hrd, hna, hR', rest⟩ := rtOracleC_all.2.2.2.1 σ B n k sz p q i hb.model hi hsz
  refine ⟨σ', ?_, hrd, hna, ⟨hR', by rw [hna]; exact hb.1.2.1, hb.1.2.2⟩, rest⟩
  have hk : k < 256 := by obtain ⟨-, -, -, -, -, _, _, _, -, hk, -⟩ := hb; exact hk
  have hit : @BitVec.toNat IntWidth.i32.bits (BitVec.ofNat 32 i) = i := by
    show (BitVec.ofNat 32 i).toNat = i
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  rw [← ho]
  simp only [strictRt, ctorAt_block hb, hit, hi, ite_true]
  rfl

theorem strictRt_shimSSet : ShimSSet strictRt strictAlloc := by
  intro σ B n k sz p off s sym w v hsh hb hoff hk hal hsz
  obtain ⟨σ', ho, hrd, hna, hR', rest⟩ :=
    rtOracleC_all.2.2.2.2.2.1 σ B n k sz p off s sym w v hsh hb.model hoff hk hal hsz
  refine ⟨σ', ?_, hrd, hna, ⟨hR', by rw [hna]; exact hb.1.2.1, hb.1.2.2⟩, rest⟩
  have hot : @BitVec.toNat IntWidth.i32.bits (BitVec.ofNat 32 off) = off := by
    show (BitVec.ofNat 32 off).toNat = off
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have h1 : sym ≠ "lean_native_rt_alloc_ctor" ∧ sym ≠ "lean_native_rt_inc" ∧ sym ≠ "lean_native_rt_dec" ∧
      sym ≠ "lean_native_rt_ctor_set" := by
    cases s <;> simp [ctorSetScalarShim?] at hsh <;> obtain ⟨rfl, -⟩ := hsh <;> decide
  rw [← ho]
  simp only [strictRt, if_neg h1.1, if_neg h1.2.1, if_neg h1.2.2.1, if_neg h1.2.2.2, (set_info hsh).1, ctorAt_block hb, hot]
  rw [if_pos ⟨hk, hal⟩]

/-- The success part of `ShimCSet` before the repair. -/
def FreeCSetLaw (oracle : Oracle) : Prop :=
  ∀ σ (p q : BitVec 64) (i : Nat), i < 2 ^ 31 →
    ∃ σ', oracle "lean_native_rt_ctor_set" [.ptr p, .bits .i32 (BitVec.ofNat 32 i), .ptr q] σ =
        some { dst := none, mem := σ' }

/-- The success part of `ShimSSet` before the repair. -/
def FreeSSetLaw (oracle : Oracle) : Prop :=
  ∀ σ (p : BitVec 64) off s sym w (v : BitVec w.bits), ctorSetScalarShim? s = some (sym, w) → off < 2 ^ 31 →
    ∃ σ', oracle sym [.ptr p, .bits .i32 (BitVec.ofNat 32 off), .bits w v] σ = some { dst := none, mem := σ' }

/-- A field write through the null pointer. -/
theorem strictRt_not_freeCSet : ¬ FreeCSetLaw strictRt := by
  intro H
  obtain ⟨σ', h⟩ := H .empty 0#64 0#64 0 (by decide)
  have hc : ctorAt .empty 0#64 = none := by decide
  simp [strictRt, hc] at h

/-- A scalar write through the null pointer. -/
theorem strictRt_not_freeSSet : ¬ FreeSSetLaw strictRt := by
  intro H
  obtain ⟨σ', h⟩ := H .empty 0#64 0 .i8 _ .i8 0#8 rfl (by decide)
  have hc : ctorAt .empty 0#64 = none := by decide
  simp [strictRt, scSet?, hc] at h

/-! ## `inc` and `dec` -/

/-- A live cell is a constructor with a positive count. -/
theorem ctorWord_live {φ : AddrMap} {h : Heap} {σ : ByteMem} {a : Addr} {o : HeapObj} (H : HeapMem φ h σ)
    (hl : h.lookup? a = some o) :
    ∃ w, ctorWord σ (BitVec.ofNat 64 (φ a)) = some w ∧ hdrRc w = o.rc % 2 ^ 32 ∧ 1 ≤ o.rc := by
  obtain ⟨ht, -⟩ := toNat_ptr H hl
  obtain ⟨h8, hpos, -, -, htag⟩ := H.1 a o hl
  obtain ⟨w, hr, hrc, -, hw⟩ := heapMem_hdr H hl
  refine ⟨w, ?_, hrc, ?_⟩
  · simp only [ctorWord, ht, hr, decode8_bytes8]
    rw [if_pos ⟨hpos, h8, by omega⟩]
  · unfold Heap.lookup? at hl
    split at hl
    · split at hl
      · rename_i h1; cases hl; exact h1
      · cases hl
    · cases hl

theorem strictRt_odd {f : String} (hf : f = "lean_native_rt_inc" ∨ f = "lean_native_rt_dec") {p : BitVec 64}
    (hp : p.toNat % 2 = 1) (σ : ByteMem) : strictRt f [.ptr p] σ = rtOracleC f [.ptr p] σ := by
  rcases hf with rfl | rfl <;> simp [strictRt, hp]

theorem scalar_odd {φ : AddrMap} {v : Val} {p : BitVec 64} (hv : ValBits φ v p) (hn : ∀ a, v ≠ .ptr a) :
    p.toNat % 2 = 1 := by
  cases v with
  | ptr a => exact absurd rfl (hn a)
  | imm n =>
    obtain ⟨rfl, hb⟩ := hv
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega
  | unit => subst hv; rfl
  | word => exact absurd hv id

theorem heapRcDec_live {h h' : Heap} {a : Addr} (hd : heapRcDec h (.ptr a) 1 = some h') :
    ∃ o, h.lookup? a = some o := by
  cases hl : h.lookup? a with
  | some o => exact ⟨o, rfl⟩
  | none => simp [heapRcDec, heapRcDecAux, hl] at hd

theorem rtOracleC_inc (args : List LLVMVal) (σ : ByteMem) :
    rtOracleC "lean_native_rt_inc" args σ = rtOracle "lean_native_rt_inc" args σ := by
  rw [rtOracleC_eq (by decide) (by decide), rtOracleB_eq (by decide)]; rfl

theorem rtOracleC_dec (args : List LLVMVal) (σ : ByteMem) :
    rtOracleC "lean_native_rt_dec" args σ = rtOracle "lean_native_rt_dec" args σ := by
  rw [rtOracleC_eq (by decide) (by decide), rtOracleB_eq (by decide)]; rfl

theorem strictRt_shimOwn : ShimOwn strictRt strictAlloc := by
  refine ⟨fun φ h σ v lv h' n HS hR hb hv hi => ?_, fun φ h σ v lv h' n HS hR hb hlen hv hd => ?_⟩
  · obtain ⟨σ', ho, H', -⟩ := rtOracleC_all.1.1 φ h σ v lv h' n HS hR.1 hb hv hi
    have hna : σ'.nextAlloc = σ.nextAlloc := rtOracle_rc_nextAlloc.1 σ lv _ (by rw [← rtOracleC_inc]; exact ho)
    refine ⟨σ', ?_, H', strictAlloc_sub hR (heapRcInc_subS hi) hna⟩
    obtain ⟨p, hp, rfl⟩ := hv
    by_cases hptr : ∃ a, v = .ptr a
    · obtain ⟨a, rfl⟩ := hptr
      subst hp
      obtain ⟨o, hl, rfl⟩ := heapRcInc_ptr_one hi
      obtain ⟨w, hw, hrc, h1⟩ := ctorWord_live HS.1 hl
      obtain ⟨ht, he⟩ := toNat_ptr HS.1 hl
      have hlt : o.rc + 1 < 2 ^ 31 :=
        hb a _ ((lookup_writeCell_iff h a a { o with rc := o.rc + 1 } _ (Nat.le_add_left 1 o.rc)).2 (.inl ⟨rfl, rfl⟩))
      have hodd : ¬ (BitVec.ofNat 64 (φ a)).toNat % 2 = 1 := by rw [ht]; omega
      rw [← ho]
      simp only [strictRt, String.reduceEq, ite_false, ite_true, if_neg hodd, hw]
      rw [if_pos (by omega)]
    · rw [strictRt_odd (.inl rfl) (scalar_odd hp (fun a h => hptr ⟨a, h⟩))]; exact ho
  · obtain ⟨σ', ho, H', -⟩ := rtOracleC_all.1.2 φ h σ v lv h' n HS hR.1 hb hlen hv hd
    have hna : σ'.nextAlloc = σ.nextAlloc := rtOracle_rc_nextAlloc.2 σ lv _ (by rw [← rtOracleC_dec]; exact ho)
    have hR' := strictAlloc_sub hR ((heapRcDec_subS _).1 h v 1 h' hd) hna
    obtain ⟨p, hp, rfl⟩ := hv
    by_cases hptr : ∃ a, v = .ptr a
    · obtain ⟨a, rfl⟩ := hptr
      subst hp
      obtain ⟨o, hl⟩ := heapRcDec_live hd
      obtain ⟨w, hw, hrc, h1⟩ := ctorWord_live HS.1 hl
      obtain ⟨ht, he⟩ := toNat_ptr HS.1 hl
      have hlt := hb a o hl
      have hodd : ¬ (BitVec.ofNat 64 (φ a)).toNat % 2 = 1 := by rw [ht]; omega
      refine ⟨noteAlloc σ', ?_, heapMemS_noteAlloc H' (strictAlloc_live hR'),
        by rw [noteAlloc_nextAlloc]; exact hR'.1, by rw [noteAlloc_nextAlloc]; exact hR'.2.1, hR'.2.2⟩
      simp only [strictRt, String.reduceEq, ite_false, ite_true, if_neg hodd, hw]
      rw [if_pos (by omega), ho, Option.map_some, noted]
    · exact ⟨σ', by rw [strictRt_odd (.inr rfl) (scalar_odd hp (fun a h => hptr ⟨a, h⟩))]; exact ho, H', hR'⟩

/-- **`strictRt` satisfies every clause** the object theorems assume. -/
theorem strictRt_objShims : ObjShims strictRt strictAlloc := by
  obtain ⟨-, hb, hp, hg, hb32, -⟩ := rtOracleC_objShims
  refine ⟨strictRt_shimOwn, ?_, ?_, ?_, ?_, strictRt_shimAllocS, strictRt_shimCSet, strictRt_shimSSet⟩
  · exact hb
  · exact hp
  · intro φ h σ a o lv off s r sym w H hv hl hoff hr hoff31 hsh
    have e : strictRt sym = rtOracleC sym := by
      cases s <;> simp [ctorGetScalarShim?] at hsh <;> obtain ⟨rfl, rfl⟩ := hsh <;> rfl
    rw [e]; exact hg φ h σ a o lv off s r sym w H hv hl hoff hr hoff31 hsh
  · exact hb32

/-- The `inc` clause of `ShimOwn` before the repair: no bound on the count. -/
def FreeIncLaw (oracle : Oracle) : Prop :=
  ∀ φ h σ v lv h', HeapMemS φ h σ → ValRel φ v lv → heapRcInc h v 1 = some h' →
    ∃ σ', oracle "lean_native_rt_inc" [lv] σ = some { dst := none, mem := σ' }

/-- The `dec` frame clause of `ShimOwn` before the repair. -/
def FreeDecFrame (oracle : Oracle) : Prop :=
  ∀ φ h σ v lv h' r, HeapMemS φ h σ → RcBound h → h.cells.length ≤ decFuel → ValRel φ v lv →
    heapRcDec h v 1 = some h' → oracle "lean_native_rt_dec" [lv] σ = some r →
    ∀ x n, Outside φ h x n → r.mem.readBytesAt x n = σ.readBytesAt x n

/-- The `alloc_ctor` frame clause of `ShimOwn` before the repair. -/
def FreeAllocFrame (oracle : Oracle) : Prop :=
  ∀ φ h σ (tag k sz : BitVec 32) r, HeapMemS φ h σ →
    oracle "lean_native_rt_alloc_ctor" [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] σ = some r →
    ∀ x n, x + n ≤ σ.nextAlloc → r.mem.readBytesAt x n = σ.readBytesAt x n

/-- One field-less cell with count `rc`, at address 16. -/
def oneHeap (rc : Nat) : Heap := { cells := [(0, { rc := rc, tag := 0, objs := [], scalars := [] })], nextAddr := 1 }
def oneMem (rc : Nat) : ByteMem :=
  { (ByteMem.empty.writeBytesAt 16 (bytes8 (hdrWord rc 0 0 0))) with nextAlloc := 24 }

theorem oneHeap_lookup {rc : Nat} {a : Addr} {o : HeapObj} (h : (oneHeap rc).lookup? a = some o) :
    a = 0 ∧ o = { rc := rc, tag := 0, objs := [], scalars := [] } := by
  unfold Heap.lookup? oneHeap at h
  by_cases ha : a = 0
  · subst ha; simp at h; exact ⟨rfl, h.2.symm⟩
  · have hb : (0 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm ha)
    simp [List.find?, hb] at h

theorem one_heapMemS (rc : Nat) : HeapMemS (fun _ => 16) (oneHeap rc) (oneMem rc) := by
  refine ⟨⟨fun a o ho => ?_, fun a b oa ob ha hb hab => ?_, fun a o ho => ?_, fun a o ho => ?_⟩,
    fun a o ho => ?_, fun a b oa ob ha hb hab => ?_⟩
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := oneHeap_lookup ha; obtain ⟨rfl, rfl⟩ := oneHeap_lookup hb; exact absurd rfl hab)
    | obtain ⟨rfl, rfl⟩ := oneHeap_lookup ho
  · exact ⟨rfl, by show 0 < 16; decide, by show 16 + 8 < 2 ^ 63; decide, by show 0 < 2 ^ 8; decide,
      by show 0 < 244; decide⟩
  · refine ⟨hdrWord rc 0 0 0, ?_, hdrRc_hdrWord, hdrOther_hdrWord, hdrTag_hdrWord, fun i v hv => by simp at hv⟩
    exact ByteMem.readBytesAt_writeBytesAt_same ByteMem.empty 16 (bytes8 (hdrWord rc 0 0 0))
  · exact Nat.le_refl 24
  · exact ⟨by show 16 + 8 < 2 ^ 63; decide, Nat.le_refl 24, trivial⟩

/-- A count of 2^31 - 1: one more is no `int`. -/
theorem strictRt_not_freeInc : ¬ FreeIncLaw strictRt := by
  intro H
  obtain ⟨σ', h⟩ := H (fun _ => 16) (oneHeap (2 ^ 31 - 1)) (oneMem (2 ^ 31 - 1)) (.ptr 0) (.ptr 16#64) _
    (one_heapMemS _) ⟨16#64, rfl, rfl⟩ rfl
  have hw : ctorWord (oneMem (2 ^ 31 - 1)) 16#64 = some (hdrWord (2 ^ 31 - 1) 0 0 0) := by decide
  have hc : ¬ (1 ≤ hdrRc (hdrWord (2 ^ 31 - 1) 0 0 0) ∧ hdrRc (hdrWord (2 ^ 31 - 1) 0 0 0) + 1 < 2 ^ 31) := by decide
  have hp : ¬ (16#64 : BitVec 64).toNat % 2 = 1 := by decide
  simp only [strictRt, String.reduceEq, ite_false, ite_true, if_neg hp, hw, if_neg hc] at h
  cases h

/-- Freeing a cell changes the allocator's record. -/
theorem strictRt_not_freeDecFrame : ¬ FreeDecFrame strictRt := by
  intro H
  have hd : heapRcDec (oneHeap 1) (.ptr 0) 1 = some { nextAddr := 1 } := by
    simp [heapRcDec, oneHeap, Heap.lookup?, heapRcDecAux, heapRcDecList, Heap.eraseCell]
  have hb : RcBound (oneHeap 1) := fun a o ho => by obtain ⟨-, rfl⟩ := oneHeap_lookup ho; show 1 < 2 ^ 31; decide
  have hlen : (oneHeap 1).cells.length ≤ decFuel := by simp [oneHeap, decFuel]
  have hv : ValRel (fun _ => 16) (.ptr 0) (.ptr 16#64) := ⟨16#64, rfl, rfl⟩
  have hR : strictAlloc (oneMem 1) (blocksOf (fun _ => 16) (oneHeap 1)) 0 :=
    ⟨by decide, by decide, by rintro a s ⟨b, o, -, rfl, -⟩; exact Nat.le_refl 16⟩
  obtain ⟨σ', ho, -⟩ := strictRt_shimOwn.2 _ _ _ _ _ _ 0 (one_heapMemS 1) hR hb hlen hv hd
  have hf := H _ _ _ _ _ _ _ (one_heapMemS 1) hb hlen hv hd ho 8 8
    (fun a o ho => by obtain ⟨-, rfl⟩ := oneHeap_lookup ho; show rangesDisjoint 16 8 8 8 = true; decide)
  have hw : ctorWord (oneMem 1) 16#64 = some (hdrWord 1 0 0 0) := by decide
  have hc : 1 ≤ hdrRc (hdrWord 1 0 0 0) ∧ hdrRc (hdrWord 1 0 0 0) < 2 ^ 31 := by decide
  have hp : ¬ (16#64 : BitVec 64).toNat % 2 = 1 := by decide
  simp only [strictRt, String.reduceEq, ite_false, ite_true, if_neg hp, hw, if_pos hc, Option.map_eq_some_iff] at ho
  obtain ⟨r, -, hr⟩ := ho
  have hm : noteAlloc r.mem = σ' := congrArg ExtResult.mem hr
  have hs : σ'.readBytesAt 8 8 = bytes8 1#64 := by
    rw [← hm]; exact ByteMem.readBytesAt_writeBytesAt_same r.mem 8 (bytes8 1#64)
  rw [hs] at hf
  revert hf; decide

/-- So does an allocation. -/
theorem strictRt_not_freeAllocFrame : ¬ FreeAllocFrame strictRt := by
  intro H
  have hR : strictAlloc (oneMem 1) (blocksOf (fun _ => 0) {}) (16 + 8 * (0#32).toNat + (0#32).toNat + 0) :=
    ⟨by decide, by decide, by rintro a s ⟨b, o, hl, -⟩; cases hl⟩
  obtain ⟨σ', a, ho, -⟩ := strictRt_shimAllocS _ {} _ 0#32 0#32 0#32 0 (heapMemS_empty _ _) hR (by decide)
    (by decide) (by decide)
  have hf := H _ _ _ _ _ _ _ (heapMemS_empty (fun _ => 0) _) ho 8 8 (by decide)
  simp only [strictRt, ite_true] at ho
  split at ho
  · obtain ⟨r, -, hr⟩ := Option.map_eq_some_iff.1 ho
    have hm : noteAlloc r.mem = σ' := congrArg ExtResult.mem hr
    have hs : σ'.readBytesAt 8 8 = bytes8 1#64 := by
      rw [← hm]; exact ByteMem.readBytesAt_writeBytesAt_same r.mem 8 (bytes8 1#64)
    rw [hs] at hf
    revert hf; decide
  · cases ho

end LeanNative.Proofs.Lowering.ObjRel
