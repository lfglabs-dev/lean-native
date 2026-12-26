import ArmLower.VecOp
import ArmLower.Forms

/-!
# The list of forms is complete

Every instruction of an accepted program, and the return after it, has a form in `forms`.
-/

namespace ArmLower

open Arm64 LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

theorem reg_x (n : Nat) : Forms.reg (x n) = .gpr 0 := rfl

/-- All forms of `l` are in the list. -/
def Listed (l : Arm) : Prop := ∀ i ∈ l, form i ∈ forms

theorem listed_nil : Listed [] := fun _ h => by cases h

theorem listed_append {a b : Arm} (ha : Listed a) (hb : Listed b) : Listed (a ++ b) :=
  fun i h => (List.mem_append.1 h).elim (ha i) (hb i)

theorem listed_cons {i : Arm64.Instr} {l : Arm} (hi : form i ∈ forms) (hl : Listed l) : Listed (i :: l) :=
  fun _ h => (List.mem_cons.1 h).elim (· ▸ hi) (hl _)

/-- An instruction is listed if an example contains its form. -/
theorem listed_of {c : Code Nat} (hc : c ∈ Forms.codes) {l : Arm} (h : l.map form ⊆ (emit c).map form) : Listed l := by
  intro i hi
  rw [forms, List.mem_eraseDups, List.map_append]
  obtain ⟨j, hj, e⟩ := List.mem_map.1 (h (List.mem_map.2 ⟨i, hi, rfl⟩))
  exact List.mem_append_left _ (e ▸ List.mem_map.2 ⟨j, List.mem_flatMap.2 ⟨c, hc, hj⟩, rfl⟩)

theorem listed_ins {j : Mach.Instr Nat} (hj : j ∈ Forms.instrs) {l : Arm} (h : l.map form ⊆ (ins j).map form) :
    Listed l :=
  listed_of (c := .ins j) (List.mem_append_left _ (List.mem_map.2 ⟨j, hj, rfl⟩)) h

/-! ## Operands -/

/-- The example for an operand. -/
def rep : Opd Nat → Opd Nat
  | .reg _ => .reg 1
  | .imm v => if v = 0 then .imm 0 else .imm 1

theorem rep_mem (a : Opd Nat) : rep a ∈ Forms.opds := by
  cases a with
  | reg n => simp [rep, Forms.opds]
  | imm v => simp only [rep]; split <;> simp [Forms.opds]

theorem set_mem {r : Rhs Nat} (h : r ∈ Forms.rhs) : .set 0 r ∈ Forms.instrs := by
  simp only [Forms.instrs, List.mem_append, List.mem_map]; exact .inl (.inl (.inl (.inl ⟨r, h, rfl⟩)))

theorem vset_mem {r : VRhs Nat} (h : r ∈ Forms.vrhs) : .vset 0 r ∈ Forms.instrs := by
  simp only [Forms.instrs, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨r, h, rfl⟩))

theorem more_mem {i : Mach.Instr Nat} (h : i ∈ Forms.more) : i ∈ Forms.instrs := List.mem_append_right _ h

theorem opd_mem {a : Opd Nat} (h : a ∈ Forms.opds) : .opd a ∈ Forms.rhs := by
  simp only [Forms.rhs, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨a, h, rfl⟩))))))

theorem listed_movk (d : Nat) (v : BitVec 64) {i : Nat} (hi : i = 1 ∨ i = 2 ∨ i = 3) : Listed (movk d v i) := by
  rw [movk]
  split
  · exact listed_nil
  · refine listed_ins (set_mem (opd_mem (a := .imm 0x4444333322221111) (by simp [Forms.opds]))) ?_
    rcases hi with rfl | rfl | rfl <;> simp only [List.map, form, reg_x] <;> decide

theorem listed_movImm (d : Nat) (v : BitVec 64) : Listed (movImm d v) := by
  rw [movImm]
  split
  · exact listed_ins (set_mem (opd_mem (a := .imm 0xfffffffffffffffe) (by simp [Forms.opds])))
      (by simp only [List.map, form, reg_x]; decide)
  · refine listed_cons ?_ (listed_append (listed_movk _ _ (by simp))
      (listed_append (listed_movk _ _ (by simp)) (listed_movk _ _ (by simp))))
    exact listed_ins (set_mem (opd_mem (a := .imm 1) (by simp [Forms.opds])))
      (l := [.moveWide .W64 .MOVZ (x d) (part v 0) 0]) (by simp only [List.map, form, reg_x]; decide) _ (by simp)

theorem listed_opR (k : Nat) (a : Opd Nat) : Listed (opR k a).1 := by
  cases a with
  | reg n => exact listed_nil
  | imm v => 
    rw [opR]
    split
    · exact listed_nil
    · exact listed_movImm _ _

/-- The class of the register that holds an operand. -/
theorem reg_opR (k : Nat) (a : Opd Nat) : Forms.reg (opR k a).2 = Forms.reg (opR k (rep a)).2 := by
  cases a with
  | reg n => rfl
  | imm v =>
    simp only [opR, rep]
    by_cases h : v = 0#64 <;> simp [h, reg_x]

theorem fld_opR {k : Nat} (hk : k < 31) {a : Opd Nat} (ha : okO a = true) :
    Forms.fld (field (opR k a).2) = Forms.fld (field (opR k (rep a)).2) := by
  have hx : ∀ n, n < 31 → Forms.fld (field (x n)) = 0 := by
    intro n hn
    rw [Forms.fld, ite_eq_right]
    intro e
    have := congrArg BitVec.toNat e
    simp only [field, x, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by rw [show (31 : BitVec 5).toNat = 31 from rfl]; omega)
  cases a with
  | reg n =>
    have : n < 16 := by simpa [okO] using ha
    rw [opR, hx n (by omega)]; rfl
  | imm v =>
    simp only [opR, rep]
    by_cases h : v = 0#64
    · simp [h]
    · simp [h, hx k hk]

theorem listed_two (a b : Opd Nat) {f : Reg → Reg → Arm} (h : Listed (f (opR 16 a).2 (opR 17 b).2)) :
    Listed (two a b f) :=
  listed_append (listed_opR _ _) (listed_append (listed_opR _ _) h)

theorem rep_cases (a : Opd Nat) : rep a = .reg 1 ∨ rep a = .imm 0 ∨ rep a = .imm 1 := by
  cases a with
  | reg n => exact .inl rfl
  | imm v => simp only [rep]; split <;> simp

/-! ## Operations -/

theorem bin_mem (op : LeanNative.Loop.BinOp) {a b : Opd Nat} (ha : a ∈ Forms.opds) (hb : b ∈ Forms.opds) :
    .set 0 (.bin op a b) ∈ Forms.instrs := by
  refine set_mem ?_
  simp only [Forms.rhs, List.mem_append, List.mem_map, Forms.pairs, List.mem_flatMap]
  refine .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨(op, a, b), ⟨op, ?_, (a, b), ⟨a, ha, b, hb, rfl⟩, rfl⟩, rfl⟩))))))
  cases op <;> simp [Forms.binOps]

/-- Close a goal about one instruction whose operands are given by `rep`. -/
macro "by_rep" a:term "," b:term : tactic =>
  `(tactic| (rcases rep_cases $a with h | h | h <;> rcases rep_cases $b with h' | h' | h' <;> rw [h, h'] <;> decide))

theorem listed_logic (d : Nat) (a b : Opd Nat) {op : LogicalOp} {o : LeanNative.Loop.BinOp}
    (h : (op, o) = (.AND, .and_) ∨ (op, o) = (.ORR, .or_) ∨ (op, o) = (.EOR, .xor)) : Listed (logic op d a b) := by
  refine listed_two _ _ (listed_ins (bin_mem o (rep_mem a) (rep_mem b)) ?_)
  simp only [List.map, form, reg_x, reg_opR _ a, reg_opR _ b]
  rcases h with h | h | h <;> cases h <;> by_rep a, b

theorem cset_mem (op : LeanNative.Loop.CmpOp) {a b : Opd Nat} (ha : a ∈ Forms.opds) (hb : b ∈ Forms.opds) :
    .set 0 (.cset ⟨op, a, b⟩) ∈ Forms.instrs ∧ .set 0 (.csel ⟨op, a, b⟩ a b) ∈ Forms.instrs := by
  have h : ∀ r ∈ [Rhs.cset ⟨op, a, b⟩, .csel ⟨op, a, b⟩ a b], r ∈ Forms.rhs := by
    intro r hr
    simp only [Forms.rhs, List.mem_append, List.mem_map, Forms.pairs, List.mem_flatMap]
    refine .inl (.inl (.inl (.inl (.inr ⟨(op, a, b), ⟨op, ?_, (a, b), ⟨a, ha, b, hb, rfl⟩, rfl⟩, hr⟩))))
    cases op <;> simp [Forms.cmpOps]
  exact ⟨set_mem (h _ (by simp)), set_mem (h _ (by simp))⟩

theorem listed_addSub (a b : Opd Nat) {op : AddSubOp} {d : Reg}
    (h : (op = .ADD ∨ op = .SUB) ∧ (∃ n, d = x n) ∨ op = .SUBS ∧ d = .xzr) : Listed (addSub op d a b) := by
  have key : ∀ (a' b' : Opd Nat), a' ∈ Forms.opds → b' ∈ Forms.opds → ∀ l : Arm,
      (op = .ADD → l.map form ⊆ (ins (.set 0 (.bin .add a' b'))).map form) →
      (op = .SUB → l.map form ⊆ (ins (.set 0 (.bin .sub a' b'))).map form) →
      (op = .SUBS → l.map form ⊆ (ins (.set 0 (.cset ⟨.eq, a', b'⟩))).map form) → Listed l := by
    intro a' b' ha hb l h1 h2 h3
    rcases h with ⟨h | h, _⟩ | ⟨h, _⟩
    · exact listed_ins (bin_mem _ ha hb) (h1 h)
    · exact listed_ins (bin_mem _ ha hb) (h2 h)
    · exact listed_ins (cset_mem _ ha hb).1 (h3 h)
  have hd : (op = .ADD ∨ op = .SUB → Forms.reg d = .gpr 0) ∧ (op = .SUBS → Forms.reg d = .xzr) := by
    rcases h with ⟨h, n, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => rfl, fun e => by subst e; simp at h⟩
    · exact ⟨by simp, fun _ => rfl⟩
  have big : Opd.imm 0xfffffffffffffffe ∈ Forms.opds := by simp [Forms.opds]
  unfold addSub
  split
  · refine key (.reg 1) (.imm 0) (rep_mem (.reg 0)) (rep_mem (.imm 0)) _ ?_ ?_ ?_ <;> intro e <;>
      simp only [List.map, form, reg_x, hd.1, hd.2, e, true_or, or_true] <;> decide
  · rename_i a _ _ hn
    refine listed_two _ _ ?_
    cases b with
    | reg m =>
      have hb : Forms.reg (opR 17 (.reg m)).2 = .gpr 0 := rfl
      refine key (rep a) (.reg 1) (rep_mem a) (rep_mem (.reg 0)) _ ?_ ?_ ?_ <;> intro e <;>
        simp only [List.map, form, reg_opR _ a, hb, hd.1, hd.2, e, true_or, or_true] <;>
        rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> decide
    | imm v =>
      by_cases hv : v = 0#64
      · subst hv
        cases a with
        | reg n => exact absurd rfl (hn n 0 rfl)
        | imm w =>
          refine key (rep (.imm w)) (.imm 0) (rep_mem _) (rep_mem (.imm 0)) _ ?_ ?_ ?_ <;> intro e <;>
            simp only [List.map, form, reg_opR _ (.imm w), hd.1, hd.2, e, true_or, or_true] <;>
            simp only [rep] <;> split <;> decide
      · have hb : Forms.reg (opR 17 (.imm v)).2 = .gpr 0 := by simp [opR, hv, reg_x]
        refine key (rep a) (.imm 0xfffffffffffffffe) (rep_mem a) big _ ?_ ?_ ?_ <;> intro e <;>
          simp only [List.map, form, reg_opR _ a, hb, hd.1, hd.2, e, true_or, or_true] <;>
          rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> decide

theorem listed_shift (d : Nat) (a b : Opd Nat) :
    Listed (bin d .shl a b) ∧ Listed (bin d .lshr a b) ∧ Listed (bin d .ashr a b) := by
  cases b with
  | reg n =>
    refine ⟨?_, ?_, ?_⟩ <;>
      refine listed_append (listed_opR _ _) (listed_ins (bin_mem ?_ (rep_mem a) (rep_mem (.reg 0))) ?_)
    · exact .shl
    · simp only [List.map, form, reg_x, reg_opR _ a]
      rcases rep_cases a with h | h | h <;> rw [h] <;> decide
    · exact .lshr
    · simp only [List.map, form, reg_x, reg_opR _ a]
      rcases rep_cases a with h | h | h <;> rw [h] <;> decide
    · exact .ashr
    · simp only [List.map, form, reg_x, reg_opR _ a]
      rcases rep_cases a with h | h | h <;> rw [h] <;> decide
  | imm v =>
    have hk : v.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
    refine ⟨?_, ?_, ?_⟩
    · by_cases h0 : v.toNat % 64 = 0
      · refine listed_append (listed_opR _ _) (listed_ins (bin_mem .shl (rep_mem a) (rep_mem (.imm 0))) ?_)
        simp only [List.map, form, reg_x, reg_opR _ a, h0]
        rcases rep_cases a with h | h | h <;> rw [h] <;> decide
      · have e : Forms.shift ((64 - v.toNat % 64) % 64) (63 - v.toNat % 64) = (63, 62) := by
          rw [Forms.shift, ite_eq_right (by omega), ite_eq_left (by omega)]
        refine listed_append (listed_opR _ _)
          (listed_ins (bin_mem .shl (rep_mem a) (b := .imm 1) (by simp [Forms.opds])) ?_)
        simp only [List.map, form, reg_x, reg_opR _ a, e]
        rcases rep_cases a with h | h | h <;> rw [h] <;> decide
    · refine listed_append (listed_opR _ _) (listed_ins (bin_mem .lshr (rep_mem a) (rep_mem (.imm 0))) ?_)
      simp only [List.map, form, reg_x, reg_opR _ a, Forms.shift, ite_true]
      rcases rep_cases a with h | h | h <;> rw [h] <;> decide
    · refine listed_append (listed_opR _ _) (listed_ins (bin_mem .ashr (rep_mem a) (rep_mem (.imm 0))) ?_)
      simp only [List.map, form, reg_x, reg_opR _ a, Forms.shift, ite_true]
      rcases rep_cases a with h | h | h <;> rw [h] <;> decide

theorem listed_bin (d : Nat) (op : LeanNative.Loop.BinOp) (a b : Opd Nat) : Listed (bin d op a b) := by
  cases op with
  | add => exact listed_addSub _ _ (.inl ⟨.inl rfl, _, rfl⟩)
  | sub => exact listed_addSub _ _ (.inl ⟨.inr rfl, _, rfl⟩)
  | mul =>
    rw [bin]
    refine listed_two _ _ (listed_ins (bin_mem .mul (rep_mem a) (rep_mem b)) ?_)
    simp only [List.map, form, reg_x, reg_opR _ a, reg_opR _ b]
    by_rep a, b
  | udiv =>
    rw [bin]
    refine listed_two _ _ (listed_ins (bin_mem .udiv (rep_mem a) (rep_mem b)) ?_)
    simp only [List.map, form, reg_x, reg_opR _ a, reg_opR _ b]
    by_rep a, b
  | urem =>
    cases a with
    | reg n =>
      have : bin d .urem (.reg n) b = (opR 17 b).1 ++ [.dataProc2 .W64 .UDIV (x 16) (x n) (opR 17 b).2,
          .dataProc3 .W64 .MSUB (x d) (x 16) (opR 17 b).2 (x n)] := by cases b <;> rfl
      rw [this]
      refine listed_append (listed_opR _ _) (listed_ins (bin_mem .urem (rep_mem (.reg 0)) (rep_mem b)) ?_)
      simp only [List.map, form, reg_x, reg_opR _ b]
      rcases rep_cases b with h | h | h <;> rw [h] <;> decide
    | imm v =>
      cases b with
      | imm w => exact listed_movImm _ _
      | reg n =>
        refine listed_append (listed_movImm _ _) (listed_ins (bin_mem .urem (rep_mem (.imm 0)) (rep_mem (.reg 0))) ?_)
        simp only [List.map, form, reg_x]
        decide
  | and_ => exact listed_logic _ _ _ (.inl rfl)
  | or_ => exact listed_logic _ _ _ (.inr (.inl rfl))
  | xor => exact listed_logic _ _ _ (.inr (.inr rfl))
  | shl => exact (listed_shift d a b).1
  | lshr => exact (listed_shift d a b).2.1
  | ashr => exact (listed_shift d a b).2.2

theorem listed_cmp (c : Cond Nat) : Listed (cmp c) := listed_addSub _ _ (.inr ⟨rfl, rfl⟩)

/-! ## Memory -/

theorem listed_address (n b : Nat) (o : Off Nat) : Listed (address n b o).1 := by
  cases o with | idx => exact listed_nil | opd o =>
  cases o with
  | reg i => exact listed_nil
  | imm v =>
    rw [address]
    split
    · exact listed_nil
    · exact listed_movImm _ _

theorem form_address (n b : Nat) (o : Off Nat) :
    Forms.addr (address n b o).2 = .Offset (.gpr 0) 0 ∨ Forms.addr (address n b o).2 = .RegOffset (.gpr 0) (.gpr 0) .UXTX 0 := by
  cases o with | idx => exact .inl rfl | opd o =>
  cases o with
  | reg i => exact .inr rfl
  | imm v =>
    rw [address]
    split
    · exact .inl rfl
    · exact .inr rfl

theorem load_mem {w : IntWidth} (h : okW w = true) {o : Opd Nat} (ho : o ∈ Forms.opds) :
    .set 0 (.load w 0 o) ∈ Forms.instrs := by
  refine set_mem ?_
  simp only [Forms.rhs, List.mem_append, List.mem_map, Forms.pairs, List.mem_flatMap]
  refine .inl (.inl (.inr ⟨(w, o), ⟨w, ?_, o, ho, rfl⟩, rfl⟩))
  cases w <;> first | (simp [Forms.widths]; done) | cases h

theorem store_mem {w : IntWidth} (h : okW w = true) {o a : Opd Nat} (ho : o ∈ Forms.opds) (ha : a ∈ Forms.opds) :
    .store w 0 o a ∈ Forms.instrs := by
  simp only [Forms.instrs, List.mem_append, List.mem_map, Forms.pairs, List.mem_flatMap]
  refine .inl (.inl (.inl (.inr ⟨(w, o, a), ⟨w, ?_, (o, a), ⟨o, ho, a, ha, rfl⟩, rfl⟩, rfl⟩)))
  cases w <;> first | (simp [Forms.widths]; done) | cases h

theorem listed_load (d b : Nat) (o : Off Nat) {w : IntWidth} (h : okW w = true) : Listed (ins (.set d (.load w b o))) := by
  refine listed_append (listed_address _ _ _) ?_
  rcases form_address w.byteSize b o with e | e
  · refine listed_ins (load_mem h (rep_mem (.imm 0))) ?_
    simp only [List.map, form, reg_x, e]
    cases w <;> first | decide | exact absurd h (by decide)
  · refine listed_ins (load_mem h (rep_mem (.reg 0))) ?_
    simp only [List.map, form, reg_x, e]
    cases w <;> first | decide | exact absurd h (by decide)

theorem listed_store (b : Nat) (o : Off Nat) (a : Opd Nat) {w : IntWidth} (h : okW w = true) : Listed (ins (.store w b o a)) := by
  refine listed_append (listed_opR _ _) (listed_append (listed_address _ _ _) ?_)
  rcases form_address w.byteSize b o with e | e
  · refine listed_ins (store_mem h (rep_mem (.imm 0)) (rep_mem a)) ?_
    simp only [List.map, form, e, reg_opR _ a]
    rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> cases w <;> first | decide | exact absurd h (by decide)
  · refine listed_ins (store_mem h (rep_mem (.reg 0)) (rep_mem a)) ?_
    simp only [List.map, form, e, reg_opR _ a]
    rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> cases w <;> first | decide | exact absurd h (by decide)

/-! ## Vectors -/

theorem vk_mem {k : Nat} (h : okK k = true) {r : VRhs Nat}
    (hr : r ∈ Forms.opds.map (.splat k) ++ [VBin.and_, .or_, .xor, .add, .sub].map (.bin k · 0 1) ++
      Forms.cmpOps.map (.cmp k · 0 1) ++ [.compress k 0 1, .shift k .lshr 0 1, .zip k false 0 1, .zip k true 0 1]) : .vset 0 r ∈ Forms.instrs := by
  refine vset_mem ?_
  rw [Forms.vrhs, List.mem_append, List.mem_flatMap]
  exact .inr ⟨k, by simpa using okK_iff.1 h, hr⟩

theorem fld_v (n : Nat) (h : n < 16) : Forms.fld (BitVec.ofNat 5 n) = 0 := by
  have : ∀ n : Fin 16, Forms.fld (BitVec.ofNat 5 n) = 0 := by decide
  exact this ⟨n, h⟩

theorem form_ushr {k n : Nat} (h : okK k = true) (h0 : 0 < n) (hn : n < k) (d a : Nat) :
    form (ushr k d a n) = form (ushr k 0 0 1) := by
  have h32 : ∀ n : Fin 32, 0 < n.val → ((BitVec.ofNat 7 (2 * 32 - n)).extractLsb' 3 4).toNat < 8 := by decide
  have h64 : ∀ n : Fin 64, 0 < n.val → ¬ ((BitVec.ofNat 7 (2 * 64 - n)).extractLsb' 3 4).toNat < 8 := by decide
  rcases okK_iff.1 h with rfl | rfl
  · simp only [form, ushr, ite_eq_left (h32 ⟨n, hn⟩ h0)]
    rfl
  · simp only [form, ushr, ite_eq_right (h64 ⟨n, hn⟩ h0)]
    rfl

theorem listed_vset (d : Nat) {P : List Nat} {r : VRhs Nat} (h : okVR P r = true) : Listed (vset d r) := by
  cases r with
  | mov a =>
    refine listed_ins (vset_mem (r := .mov 0) (by simp [Forms.vrhs])) ?_
    simp only [vset, List.map, form, same]; decide
  | splat k a =>
    simp only [okVR, Bool.and_eq_true] at h
    refine listed_append (listed_opR _ _) (listed_ins (vk_mem h.1 (r := .splat k (rep a)) ?_) ?_)
    · simp only [List.mem_append, List.mem_map]; exact .inl (.inl (.inl ⟨_, rep_mem a, rfl⟩))
    · simp only [List.map, form, fld_opR (by omega : 16 < 31) h.2]
      rcases okK_iff.1 h.1 with rfl | rfl <;> rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> decide
  | bin k op a b =>
    simp only [okVR, Bool.and_eq_true] at h
    by_cases hm : op = .mul
    · subst hm
      obtain rfl : k = 32 := by simpa using h.1.1.1
      refine listed_ins (vset_mem (r := .bin 32 .mul 0 1) (by simp [Forms.vrhs])) ?_
      simp only [vset, vbin, List.map, form, same]; decide
    refine listed_ins (vk_mem h.1.1.2 (r := .bin k op 0 1) ?_) ?_
    · simp only [List.mem_append, List.mem_map]
      refine .inl (.inl (.inr ⟨op, ?_, rfl⟩))
      cases op <;> first | (simp; done) | exact absurd rfl hm | simp at h
    · rcases okK_iff.1 h.1.1.2 with rfl | rfl <;> cases op <;>
        first | exact absurd rfl hm | (simp only [vset, vbin, List.map, form, same]; decide) | simp at h
  | cmp k op a b =>
    simp only [okVR, Bool.and_eq_true] at h
    refine listed_ins (vk_mem h.1.1 (r := .cmp k op 0 1) ?_) ?_
    · simp only [List.mem_append, List.mem_map]
      refine .inl (.inr ⟨op, ?_, rfl⟩)
      cases op <;> simp [Forms.cmpOps]
    · rcases okK_iff.1 h.1.1 with rfl | rfl <;> cases op <;> (simp only [vset, vcmp, List.map, form, same]; decide)
  | blend c a b =>
    refine listed_ins (vset_mem (r := .blend 0 1 2) (by simp [Forms.vrhs])) ?_
    simp only [vset, List.map, form, same]; decide
  | ext n a b =>
    refine listed_ins (vset_mem (r := .ext 4 0 1) (by simp [Forms.vrhs])) ?_
    simp only [vset, List.map, form]; decide
  | compress k c a =>
    simp only [okVR, Bool.and_eq_true] at h
    refine listed_ins (vk_mem h.1.1 (r := .compress k 0 1) (by simp)) ?_
    rw [vset]
    split <;> rcases okK_iff.1 h.1.1 with rfl | rfl <;> (simp only [List.map, form]; decide)
  | sel => exact absurd h (by simp [okVR])
  | shift k op a n =>
    simp only [okVR, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨-, hk⟩, h0⟩, -⟩ := h
    refine listed_ins (vk_mem hk (r := .shift k .lshr 0 1) (by simp)) ?_
    simp only [vset, List.map, form_ushr hk h0.1 h0.2]
    rcases okK_iff.1 hk with rfl | rfl <;> decide
  | zip k hi a b =>
    simp only [okVR, Bool.and_eq_true] at h
    refine listed_ins (vk_mem h.1.1 (r := .zip k hi 0 1) (by cases hi <;> simp)) ?_
    rcases okK_iff.1 h.1.1 with rfl | rfl <;> cases hi <;> (simp only [vset, List.map, form]; decide)
  | load b o =>
    refine listed_append (listed_address _ _ _) ?_
    have hm : ∀ o ∈ Forms.opds, .vset 0 (.load 0 o) ∈ Forms.instrs := fun o ho => vset_mem (by
      simp only [Forms.vrhs, List.mem_append, List.mem_map]; exact .inl (.inr ⟨o, ho, rfl⟩))
    rcases form_address 16 b o with e | e
    · refine listed_ins (hm _ (rep_mem (.imm 0))) ?_
      simp only [List.map, form, e]; decide
    · refine listed_ins (hm _ (rep_mem (.reg 0))) ?_
      simp only [List.map, form, e]; decide
  | test => cases h
  | nz => cases h

/-! ## Predicates -/

theorem okP_k {P : List Nat} {k n : Nat} (h : okP P k n = true) : okK k = true := by
  simp only [okP, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2, laneOf]
  split <;> rfl

theorem listed_test (d : Nat) {P : List Nat} {r : VRhs Nat} (h : okT P d r = true) : Listed (vset d r) := by
  cases r with
  | test k op a b =>
    simp only [okT, Bool.and_eq_true] at h
    rcases okK_iff.1 (okP_k h.1.1) with rfl | rfl
    · refine listed_ins (j := .vset 16 (.test 32 op 0 1)) (more_mem ?_) ?_
      · cases op <;> simp [Forms.more, Forms.pairs, Forms.cmpOps]
      · cases op <;> (simp only [vset, vtest, List.map, form]; decide)
    · refine listed_ins (j := .vset 18 (.test 64 op 0 1)) (more_mem ?_) ?_
      · cases op <;> simp [Forms.more, Forms.pairs, Forms.cmpOps]
      · cases op <;> (simp only [vset, vtest, List.map, form]; decide)
  | nz k a =>
    simp only [okT, Bool.and_eq_true] at h
    rcases okK_iff.1 (okP_k h.1) with rfl | rfl
    · refine listed_ins (j := .vset 16 (.nz 32 0)) (more_mem (by simp [Forms.more])) ?_
      simp only [vset, List.map, form]; decide
    · refine listed_ins (j := .vset 18 (.nz 64 0)) (more_mem (by simp [Forms.more])) ?_
      simp only [vset, List.map, form]; decide
  | _ => cases h

theorem listed_ptrue {k : Nat} (h : okK k = true) (p : BitVec 4) : Listed [ptrue k p] := by
  refine listed_ins (vk_mem h (r := .compress k 0 1) (by simp)) ?_
  rcases okK_iff.1 h with rfl | rfl <;> (simp only [ptrue, List.map, form]; decide)

theorem listed_start (P : List Nat) : Listed (start P) := by
  intro i hi
  obtain ⟨⟨p, k, l⟩, hp, hi⟩ := List.mem_flatMap.1 hi
  dsimp only at hi
  split at hi
  · refine listed_ptrue ?_ _ i hi
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h <;> rw [h.2.1] <;> rfl
  · cases hi

/-! ## All operations -/

theorem listed_op {P : List Nat} {i : Mach.Instr Nat} (h : okI P i = true) : Listed (ins i) := by
  cases i with
  | store w b o a =>
    simp only [okI, Bool.and_eq_true] at h
    exact listed_store b o a h.1.1.1
  | vset d r =>
    simp only [okI, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => listed_vset d h.2) (listed_test d)
  | vstore b o a =>
    refine listed_append (listed_address _ _ _) ?_
    have hm : ∀ o ∈ Forms.opds, .vstore 0 o 0 ∈ Forms.instrs := fun o ho => by
      simp only [Forms.instrs, List.mem_append, List.mem_map]; exact .inl (.inr ⟨o, ho, rfl⟩)
    rcases form_address 16 b o with e | e
    · refine listed_ins (hm _ (rep_mem (.imm 0))) ?_
      simp only [List.map, form, e]; decide
    · refine listed_ins (hm _ (rep_mem (.reg 0))) ?_
      simp only [List.map, form, e]; decide
  | set d r =>
    simp only [okI, Bool.and_eq_true] at h
    have h := h.2
    cases r with
    | opd a =>
      cases a with
      | reg n =>
        refine listed_ins (set_mem (opd_mem (rep_mem (.reg 0)))) ?_
        change [form (.logicalShift .W64 .ORR (x 0) .xzr (x 0) .LSL 0)] ⊆ _
        decide
      | imm v => exact listed_movImm _ _
    | bin op a b => exact listed_bin _ _ _ _
    | ext s w a =>
      simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at h
      refine listed_append (listed_opR _ _) (listed_ins (j := .set 0 (.ext s w (rep a))) (set_mem ?_) ?_)
      · simp only [Forms.rhs, List.mem_append, List.mem_map, Forms.pairs, List.mem_flatMap]
        refine .inl (.inl (.inl (.inl (.inl (.inr
          ⟨(s, w, rep a), ⟨s, by cases s <;> simp, (w, rep a), ⟨w, ?_, _, rep_mem a, rfl⟩, rfl⟩, rfl⟩)))))
        cases w <;> first | (simp [Forms.widths]; done) | (exact absurd h.1 (by decide))
      · simp only [List.map, form, reg_x, reg_opR _ a]
        rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> cases s <;> cases w <;>
          first | decide | (exact absurd h.1 (by decide))
    | cset c =>
      refine listed_append (listed_cmp c) (listed_ins (cset_mem c.op (rep_mem (.reg 0)) (rep_mem (.reg 0))).1 ?_)
      simp only [List.map, form, reg_x]
      cases c.op <;> decide
    | csel c a b =>
      refine listed_append (listed_cmp c) (listed_two _ _ (listed_ins (cset_mem c.op (rep_mem a) (rep_mem b)).2 ?_))
      simp only [List.map, form, reg_x, reg_opR _ a, reg_opR _ b]
      cases c.op <;> by_rep a, b
    | pop a =>
      simp only [okR] at h
      refine listed_append (listed_opR _ _) (listed_ins (j := .set 0 (.pop (rep a))) (set_mem ?_) ?_)
      · simp only [Forms.rhs, List.mem_append, List.mem_map]
        exact .inl (.inl (.inl (.inr ⟨_, rep_mem a, rfl⟩)))
      · simp only [pop, List.map, form, fld_opR (by omega : 16 < 31) h]
        rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> decide
    | load w b o =>
      simp only [okR, Bool.and_eq_true] at h
      exact listed_load d b o h.1.1
    | sha n a b =>
      simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at h
      have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rw [ins]
      refine listed_two _ _ (listed_ins (j := .set 0 (.sha n (rep a) (rep b))) (more_mem ?_) ?_)
      · simp only [Forms.more, List.mem_append, List.mem_map, Forms.pairs, List.mem_flatMap]
        exact .inl (.inl ⟨(n, rep a, rep b), ⟨n, by simpa using hn, _, ⟨_, rep_mem a, _, rep_mem b, rfl⟩, rfl⟩, rfl⟩)
      · simp only [List.map, form, reg_x, reg_opR _ a, reg_opR _ b]
        rcases hn with rfl | rfl | rfl | rfl <;> by_rep a, b
    | count k c =>
      rcases okK_iff.1 (okP_k h) with rfl | rfl
      · refine listed_ins (j := .set 0 (.count 32 16)) (more_mem (by simp [Forms.more])) ?_
        simp only [ins, List.map, form]; decide
      · refine listed_ins (j := .set 0 (.count 64 18)) (more_mem (by simp [Forms.more])) ?_
        simp only [ins, List.map, form]; decide
    | lane k i a =>
      simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hk, hi⟩, _⟩ := h
      refine listed_ins (j := .set 0 (.lane k i 0)) (set_mem ?_) ?_
      · simp only [Forms.rhs, List.mem_append, List.mem_map, List.mem_range]
        rcases okK_iff.1 hk with rfl | rfl
        · exact .inl (.inr ⟨i, by omega, rfl⟩)
        · exact .inr ⟨i, by omega, rfl⟩
      · have e : ((7 : BitVec 4) = 1) = False := by decide
        simp only [ins, List.map, form, e, ite_false]
        rcases okK_iff.1 hk with rfl | rfl
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
        · have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> decide

/-! ## Programs -/

theorem cond_mem (op : LeanNative.Loop.CmpOp) : ∀ c ∈
    [Code.ite ⟨op, .reg 1, .reg 1⟩ (.ins (.set 0 (.opd (.reg 1)))) .skip,
      .ite ⟨op, .reg 1, .reg 1⟩ .skip (.ins (.set 0 (.opd (.reg 1)))), .loop .skip ⟨op, .reg 1, .reg 1⟩ .skip],
    c ∈ Forms.codes := by
  intro c hc
  have h1 : Opd.reg 1 ∈ Forms.opds := rep_mem (.reg 0)
  simp only [Forms.codes, List.mem_append, List.mem_flatMap, Forms.pairs, List.mem_map]
  refine .inr ⟨(op, .reg 1, .reg 1), ⟨op, ?_, _, ⟨_, h1, _, h1, rfl⟩, rfl⟩, hc⟩
  cases op <;> simp [Forms.cmpOps]

theorem listed_b (t : BitVec 64) : Listed [.b t] := by
  refine listed_of (cond_mem .eq _ (.tail _ (.head _))) ?_
  simp only [List.map, form]; decide

theorem listed_skip (op : LeanNative.Loop.CmpOp) (t : BitVec 64) : Listed [.bCond (code op).2 t] := by
  refine listed_of (cond_mem op _ (.head _)) ?_
  simp only [List.map, form]; cases op <;> decide

theorem listed_back (op : LeanNative.Loop.CmpOp) (t : BitVec 64) : Listed [.bCond (code op).1 t] := by
  refine listed_of (cond_mem op _ (.tail _ (.tail _ (.head _)))) ?_
  simp only [List.map, form]; cases op <;> decide

theorem emit_forms {P : List Nat} : ∀ {c : Code Nat}, fit P c = true → Listed (emit c)
  | .skip, _ => listed_nil
  | .ins _, h => listed_op h
  | .seq _ _, h => by
    simp only [fit, Bool.and_eq_true] at h
    exact listed_append (emit_forms h.1) (emit_forms h.2)
  | .ite c a b, h => by
    simp only [fit, Bool.and_eq_true] at h
    have ha := emit_forms h.1.2
    have hb := emit_forms h.2
    rw [emit]
    dsimp only
    split
    · exact listed_append (listed_cmp c) (listed_append (listed_skip c.op _) ha)
    · exact listed_append (listed_cmp c)
        (listed_append (listed_skip c.op _) (listed_append ha (listed_append (listed_b _) hb)))
  | .loop p c b, h => by
    simp only [fit, Bool.and_eq_true] at h
    exact listed_append (listed_b _) (listed_append (emit_forms h.2)
      (listed_append (listed_append (emit_forms h.1.1) (listed_cmp c)) (listed_back c.op _)))

/-- **The list of forms is complete.** -/
theorem emitAll_forms {P : List Nat} {c : Code Nat} (h : fit P c = true) : Listed (emitAll c) :=
  listed_append (listed_start _) (emit_forms h)

theorem ret_listed : Listed [.ret (x 30)] := by
  intro i hi
  rw [forms, List.mem_eraseDups, List.mem_map]
  exact ⟨i, List.mem_append_right _ hi, rfl⟩

end ArmLower
