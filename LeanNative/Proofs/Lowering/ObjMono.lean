import LeanNative.Proofs.Lowering.ObjInit

/-!
# Track B (object lowering 12/n): the `inc` / `dec` clauses

`ShimOwn oracle R` says that the two calls implement `heapRcInc` / `heapRcDec` up to `HeapMemS`, and keep the
allocator state `R` for the blocks that stay live. Nothing is said about other bytes: `free` writes its own
records, and the allocator hands a freed block out again.

`rtOracle` satisfies it (`rtOracle_shimOwn`). `heapMemS_frame` (#198) needs three things for that:
1. surviving cells keep their field count and scalars, a property of the source semantics: `heapRcInc` and
   `heapRcDec` only rewrite `rc` or erase cells (`heapRcInc_subS`, `heapRcDec_subS`);
2. the model leaves bytes outside live regions unchanged (`rtOracle_inc_frame`, `rtOracle_dec_frame`);
3. the model does not lower `nextAlloc` (`rtOracle_rc_nextAlloc`).
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.RcSplit

/-- Every live cell of `h'` is live in `h` with the same field count and scalars. -/
def SubS (h' h : Heap) : Prop :=
  ∀ b o', h'.lookup? b = some o' → ∃ o, h.lookup? b = some o ∧ o'.objs.length = o.objs.length ∧ o'.scalars = o.scalars

theorem subS_refl (h : Heap) : SubS h h := fun _ o hb => ⟨o, hb, rfl, rfl⟩

theorem subS_trans {h1 h2 h3 : Heap} (h12 : SubS h1 h2) (h23 : SubS h2 h3) : SubS h1 h3 := by
  intro b o1 hb
  obtain ⟨o2, hb2, e1, e2⟩ := h12 b o1 hb
  obtain ⟨o3, hb3, e3, e4⟩ := h23 b o2 hb2
  exact ⟨o3, hb3, e1.trans e3, e2.trans e4⟩

theorem subS_setRc {h : Heap} {a : Addr} {o : HeapObj} (k : Nat) (hk : o.minRc ≤ k) (hl : h.lookup? a = some o) :
    SubS (h.writeCell a { o with rc := k }) h := by
  intro b o' hb
  rcases (lookup_writeCell_iff h a b _ o' hk).1 hb with ⟨rfl, rfl⟩ | ⟨_, hb'⟩
  · exact ⟨o, hl, rfl, rfl⟩
  · exact ⟨o', hb', rfl, rfl⟩

theorem subS_erase (h : Heap) (a : Addr) : SubS (h.eraseCell a) h := fun _ o hb =>
  ⟨o, (lookup_erase_some hb).1, rfl, rfl⟩

theorem heapRcInc_subS {h h' : Heap} {v : Val} (hi : heapRcInc h v 1 = some h') : SubS h' h := by
  cases v with
  | ptr a =>
    simp only [heapRcInc, Nat.one_ne_zero, beq_iff_eq, ite_false] at hi
    cases hl : h.lookup? a with
    | none => simp [hl] at hi
    | some o =>
      simp only [hl] at hi
      split at hi <;> cases hi
      · exact subS_refl _
      · exact subS_setRc _ (Nat.le_trans (Heap.lookup?_minRc hl) (Nat.le_add_right _ _)) hl
  | _ => simp [heapRcInc] at hi; subst hi; exact subS_refl _

theorem heapRcDec_subS : ∀ f : Nat,
    (∀ h v n r, heapRcDecAux f h v n = some r → SubS r h) ∧
    (∀ vs h r, heapRcDecList f h vs = some r → SubS r h) := by
  have hL : ∀ f, (∀ h v n r, heapRcDecAux f h v n = some r → SubS r h) →
      ∀ vs h r, heapRcDecList f h vs = some r → SubS r h := by
    intro f hA vs
    induction vs with
    | nil => intro h r H; rw [decList_nil] at H; cases H; exact subS_refl _
    | cons v vs ih =>
      intro h r H
      rw [decList_cons] at H
      cases hx : heapRcDecAux f h v 1 with
      | none => simp [hx] at H
      | some h1 =>
        simp only [hx, Option.bind_some] at H
        exact subS_trans (ih h1 r H) (hA h v 1 h1 hx)
  intro f
  induction f with
  | zero =>
    have hA : ∀ h v n r, heapRcDecAux 0 h v n = some r → SubS r h := by
      intro h v n r H
      cases n with
      | zero =>
        simp only [heapRcDecAux] at H
        split at H <;> simp_all [subS_refl]
      | succ n =>
        cases v with
        | ptr a =>
          simp only [heapRcDecAux] at H
          cases hl : h.lookup? a with
          | none => simp [hl] at H
          | some o =>
            simp only [hl, bind, Option.bind] at H
            split at H
            · cases H; exact subS_refl _
            rename_i hp
            split at H
            · cases H
            · split at H
              · cases H; exact subS_setRc _ (by simp [HeapObj.minRc, hp]; omega) hl
              · cases H
        | _ => simp only [heapRcDecAux, Option.some.injEq] at H; subst H; exact subS_refl _
    exact ⟨hA, hL 0 hA⟩
  | succ f ih =>
    have hA : ∀ h v n r, heapRcDecAux (f + 1) h v n = some r → SubS r h := by
      intro h v n r H
      cases n with
      | zero =>
        simp only [heapRcDecAux] at H
        split at H <;> simp_all [subS_refl]
      | succ n =>
        cases v with
        | ptr a =>
          simp only [heapRcDecAux] at H
          cases hl : h.lookup? a with
          | none => simp [hl] at H
          | some o =>
            simp only [hl, bind, Option.bind] at H
            split at H
            · cases H; exact subS_refl _
            rename_i hp
            split at H
            · cases H
            · split at H
              · cases H; exact subS_setRc _ (by simp [HeapObj.minRc, hp]; omega) hl
              · exact subS_trans (ih.2 _ _ _ H) (subS_erase h a)
        | _ => simp only [heapRcDecAux, Option.some.injEq] at H; subst H; exact subS_refl _
    exact ⟨hA, hL (f + 1) hA⟩

theorem memDec_nextAlloc : ∀ f : Nat,
    (∀ σ p σ', memDecAux f σ p = some σ' → σ'.nextAlloc = σ.nextAlloc) ∧
    (∀ ws σ σ', memDecList f σ ws = some σ' → σ'.nextAlloc = σ.nextAlloc) := by
  have hL : ∀ f, (∀ σ p σ', memDecAux f σ p = some σ' → σ'.nextAlloc = σ.nextAlloc) →
      ∀ ws σ σ', memDecList f σ ws = some σ' → σ'.nextAlloc = σ.nextAlloc := by
    intro f hA ws
    induction ws with
    | nil => intro σ σ' H; rw [memDecList] at H; cases H; rfl
    | cons w ws ih =>
      intro σ σ' H
      rw [memDecList] at H
      split at H
      · cases H
      · rename_i σ1 h1; rw [ih σ1 σ' H, hA σ w σ1 h1]
  intro f
  induction f with
  | zero =>
    have hA : ∀ σ p σ', memDecAux 0 σ p = some σ' → σ'.nextAlloc = σ.nextAlloc := by
      intro σ p σ' H
      rw [memDecAux] at H
      split at H
      · cases H; rfl
      · split at H
        · cases H
        · split at H
          · cases H; rfl
          · split at H
            · cases H; exact writeBytesAt_nextAlloc _ _ _
            · cases H
    exact ⟨hA, hL 0 hA⟩
  | succ f ih =>
    have hA : ∀ σ p σ', memDecAux (f + 1) σ p = some σ' → σ'.nextAlloc = σ.nextAlloc := by
      intro σ p σ' H
      rw [memDecAux] at H
      split at H
      · cases H; rfl
      · split at H
        · cases H
        · split at H
          · cases H; rfl
          · split at H
            · cases H; exact writeBytesAt_nextAlloc _ _ _
            · split at H
              · cases H
              · split at H
                · cases H
                · rename_i heq _ _ _
                  cases Nat.succ.inj heq
                  exact ih.2 _ _ _ H
    exact ⟨hA, hL (f + 1) hA⟩

/-- **`ShimOwn oracle R`**: `inc` and `dec` implement the heap steps of the source, for counts that fit the C
`int`, and keep the allocator state for the blocks that stay live. -/
def ShimOwn (oracle : Oracle) (R : AllocState) : Prop :=
  -- `lean_native_rt_inc x` is `heapRcInc h v 1`
  (∀ φ h σ v lv h' n, HeapMemS φ h σ → R σ (blocksOf φ h) n → RcBound h' → ValRel φ v lv →
      heapRcInc h v 1 = some h' →
      ∃ σ', oracle "lean_native_rt_inc" [lv] σ = some { dst := none, mem := σ' } ∧ HeapMemS φ h' σ' ∧
        R σ' (blocksOf φ h') n) ∧
  -- `lean_native_rt_dec x` is `heapRcDec h v 1` (including erase + recursive child decrements)
  (∀ φ h σ v lv h' n, HeapMemS φ h σ → R σ (blocksOf φ h) n → RcBound h → h.cells.length ≤ decFuel →
      ValRel φ v lv → heapRcDec h v 1 = some h' →
      ∃ σ', oracle "lean_native_rt_dec" [lv] σ = some { dst := none, mem := σ' } ∧ HeapMemS φ h' σ' ∧
        R σ' (blocksOf φ h') n)

/-- `inc` only raises counts, so a bound after it held before. -/
theorem rcBound_of_inc {h h' : Heap} {v : Val} (hi : heapRcInc h v 1 = some h') (hb : RcBound h') : RcBound h := by
  cases v with
  | ptr a =>
    obtain ⟨o, hl, ⟨-, rfl⟩ | ⟨hp, rfl⟩⟩ := heapRcInc_ptr_one hi
    · exact hb
    have hw := fun b ob => lookup_writeCell_iff h a b { o with rc := o.rc + 1 } ob (by simp [HeapObj.minRc, hp])
    intro b ob hlb hpb
    by_cases hba : b = a
    · subst hba
      rw [hl] at hlb; cases hlb
      have : o.rc + 1 < 2 ^ 31 := hb b _ ((hw b _).2 (.inl ⟨rfl, rfl⟩)) hp
      omega
    · exact hb b ob ((hw b ob).2 (.inr ⟨hba, hlb⟩)) hpb
  | _ => simp [heapRcInc] at hi; subst hi; exact hb

theorem rcBound_of_incSteps {v : Val} : ∀ (n : Nat) {h h' : Heap}, incSteps v n h = some h' → RcBound h' → RcBound h
  | 0, h, h', hi, hb => by simp only [incSteps, Option.some.injEq] at hi; subst hi; exact hb
  | n + 1, h, h', hi, hb => by
    simp only [incSteps] at hi
    cases h1 : heapRcInc h v 1 with
    | none => simp [h1] at hi
    | some hm =>
      simp only [h1, Option.bind_some] at hi
      exact rcBound_of_inc h1 (rcBound_of_incSteps n hi hb)

theorem rtOracle_rc_nextAlloc :
    (∀ σ lv r, rtOracle "lean_native_rt_inc" [lv] σ = some r → r.mem.nextAlloc = σ.nextAlloc) ∧
    (∀ σ lv r, rtOracle "lean_native_rt_dec" [lv] σ = some r → r.mem.nextAlloc = σ.nextAlloc) := by
  refine ⟨fun σ lv r H => ?_, fun σ lv r H => ?_⟩
  · cases lv with
    | ptr p =>
      by_cases hp : p.toNat % 2 = 1
      · simp [rtOracle, hp] at H; subst H; rfl
      · cases hd : decode8 (σ.readBytesAt p.toNat 8) with
        | none => simp [rtOracle, hp, hd] at H
        | some w =>
          by_cases h0 : hdrRc w = 0
          · simp [rtOracle, hp, hd, h0] at H; subst H; rfl
          · simp [rtOracle, hp, hd, h0] at H; subst H; simp [writeBytesAt_nextAlloc]
    | _ => simp [rtOracle] at H
  · cases lv with
    | ptr p =>
      rw [rtOracle_dec_eq] at H
      cases hm : memDecAux decFuel σ p with
      | none => simp [hm] at H
      | some σ' =>
        simp only [hm, Option.map_some, Option.some.injEq] at H; subst H
        exact (memDec_nextAlloc decFuel).1 σ p σ' hm
    | _ => simp [rtOracle] at H

/-- **`ShimOwn` is non-vacuous**: the concrete oracle `rtOracle` satisfies both clauses. -/
theorem rtOracle_shimOwn : ShimOwn rtOracle modelAlloc := by
  refine ⟨fun φ h σ v lv h' n HS hR hb hv hi => ?_, fun φ h σ v lv h' n HS hR hb hlen hv hd => ?_⟩
  · obtain ⟨σ', ho, H'⟩ := rtOracle_inc φ h σ v lv h' HS.1 hb hv hi
    have hna : σ'.nextAlloc = σ.nextAlloc := rtOracle_rc_nextAlloc.1 σ lv _ ho
    exact ⟨σ', ho, heapMemS_frame HS H' (heapRcInc_subS hi) (rtOracle_inc_frame φ h σ v lv h' _ HS.1 hv hi ho)
      (Nat.le_of_eq hna.symm), by unfold modelAlloc at hR ⊢; rw [hna]; exact hR⟩
  · obtain ⟨σ', ho, H'⟩ := rtOracle_dec φ h σ v lv h' HS.1 hb hlen hv hd
    have hna : σ'.nextAlloc = σ.nextAlloc := rtOracle_rc_nextAlloc.2 σ lv _ ho
    exact ⟨σ', ho, heapMemS_frame HS H' ((heapRcDec_subS _).1 h v 1 h' hd)
      (rtOracle_dec_frame φ h σ v lv h' _ HS.1 hb hlen hv hd ho) (Nat.le_of_eq hna.symm),
      by unfold modelAlloc at hR ⊢; rw [hna]; exact hR⟩

/-! ## 32-bit box shims

For `s = .i32`, `box` / `unbox` lower to `lean_native_rt_box_uint32` / `lean_native_rt_unbox_uint32`
(no `zext` / `trunc`). -/

/-- **32-bit box clause.** `box_uint32 n` is `imm n`, and `unbox_uint32 (imm n)` returns the low 32 bits of
`n` (which is what the source `unbox .i32` clamps to, `unbox32_bridge`). Memory is unchanged. -/
def ShimBox32 (oracle : Oracle) : Prop :=
  (∀ φ σ (n : BitVec 32), ∃ lv, oracle "lean_native_rt_box_uint32" [.bits .i32 n] σ = some { dst := some lv, mem := σ } ∧
      ValRel φ (.imm n.toNat) lv) ∧
  (∀ φ σ n lv, ValRel φ (.imm n) lv →
      oracle "lean_native_rt_unbox_uint32" [lv] σ = some { dst := some (.bits .i32 (BitVec.ofNat 32 n)), mem := σ })

/-- `rtOracleB` plus the 32-bit box shims. -/
def rtOracleC : Oracle := fun f args σ =>
  if f = "lean_native_rt_box_uint32" then
    match args with
    | [.bits .i32 n] => some { dst := some (.ptr (BitVec.ofNat 64 (2 * n.toNat + 1))), mem := σ }
    | _ => none
  else if f = "lean_native_rt_unbox_uint32" then
    match args with
    | [.ptr p] => some { dst := some (.bits .i32 (BitVec.ofNat 32 (p.toNat / 2))), mem := σ }
    | _ => none
  else rtOracleB f args σ

theorem rtOracleC_shimBox32 : ShimBox32 rtOracleC := by
  refine ⟨fun φ σ n => ⟨_, by simp [rtOracleC]; rfl, _, ⟨rfl, ?_⟩, rfl⟩, fun φ σ n lv hv => ?_⟩
  · have := n.isLt; omega
  · obtain ⟨p, ⟨rfl, hb⟩, rfl⟩ := hv
    have : (BitVec.ofNat 64 (2 * n + 1)).toNat = 2 * n + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
    simp only [rtOracleC, this]
    simp
    rw [show (2 * n + 1) / 2 = n by omega]

theorem rtOracleC_eq {f : String} (h1 : f ≠ "lean_native_rt_box_uint32") (h2 : f ≠ "lean_native_rt_unbox_uint32")
    (args : List LLVMVal) (σ : ByteMem) : rtOracleC f args σ = rtOracleB f args σ := by
  simp only [rtOracleC, h1, h2, ite_false]

theorem rtOracleC_fun {f : String} (h1 : f ≠ "lean_native_rt_box_uint32") (h2 : f ≠ "lean_native_rt_unbox_uint32") :
    rtOracleC f = rtOracleB f := funext fun args => funext fun σ => rtOracleC_eq h1 h2 args σ

/-- One oracle satisfies every Track B clause. -/
theorem rtOracleC_all : ShimOwn rtOracleC modelAlloc ∧ ShimBox64 rtOracleC ∧ ShimAllocS rtOracleC modelAlloc ∧
    ShimCSet rtOracleC modelAlloc ∧ ShimSGet rtOracleC modelAlloc ∧ ShimSSet rtOracleC modelAlloc ∧ ShimBox32 rtOracleC := by
  have e1 := rtOracleC_fun (f := "lean_native_rt_inc") (by decide) (by decide)
  have e2 := rtOracleC_fun (f := "lean_native_rt_dec") (by decide) (by decide)
  have e3 := rtOracleC_fun (f := "lean_native_rt_alloc_ctor") (by decide) (by decide)
  have e4 := rtOracleC_fun (f := "lean_native_rt_box") (by decide) (by decide)
  have e5 := rtOracleC_fun (f := "lean_native_rt_unbox") (by decide) (by decide)
  have e6 := rtOracleC_fun (f := "lean_native_rt_ctor_set") (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rtOracleC_shimBox32⟩
  · simp only [ShimOwn, e1, e2]; exact rtOracle_shimOwn
  · simp only [ShimBox64, e4, e5]; exact ⟨rtOracle_box, rtOracle_unbox⟩
  · simp only [ShimAllocS, e3]; exact rtOracleB_shimAllocS
  · simp only [ShimCSet, e6]; exact rtOracleB_shimCSet
  · intro φ h σ n a o lv off s r sym w H hR hv hl hoff hal hr hoff31 hsh
    have e : rtOracleC sym = rtOracleB sym := by
      apply rtOracleC_fun <;>
        cases s <;> simp [ctorGetScalarShim?] at hsh <;> obtain ⟨rfl, rfl⟩ := hsh <;> decide
    rw [e]; exact rtOracleB_shimSGet φ h σ n a o lv off s r sym w H hR hv hl hoff hal hr hoff31 hsh
  · intro σ B n k sz p off s sym w v hsh
    have e : rtOracleC sym = rtOracleB sym := by
      apply rtOracleC_fun <;>
        cases s <;> simp [ctorSetScalarShim?] at hsh <;> obtain ⟨rfl, rfl⟩ := hsh <;> decide
    rw [e]; exact rtOracleB_shimSSet σ B n k sz p off s sym w v hsh

/-- The source `box .i32` value of `ValLL (.scalar .i32) (.word .i32 a)`'s LLVM word: the `imm` payloads agree. -/
theorem box32_bridge (a : BitVec 64) : (BitVec.ofNat 32 a.toNat).toNat = (ScalarTy.i32.clamp a).toNat := by
  have h := Nat.and_two_pow_sub_one_eq_mod a.toNat 32
  simp only [Nat.reducePow, Nat.reduceSub] at h
  simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.toNat_and, h]

/-- The `unbox_uint32` result is `ValLL`-related to the source `unbox .i32` value. -/
theorem unbox32_bridge (n : Nat) :
    BitVec.ofNat 32 n = BitVec.ofNat 32 (ScalarTy.i32.clamp (BitVec.ofNat 64 n)).toNat := by
  have h := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 64) 32
  simp only [Nat.reducePow, Nat.reduceSub] at h
  apply BitVec.eq_of_toNat_eq
  simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.toNat_and, h]

end LeanNative.Proofs.Lowering.ObjRel
