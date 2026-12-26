import ArmLower.VecOp
import ArmLower.Forms

/-!
# The list of forms is complete

Every instruction of an accepted program, and the return after it, has a form in `forms`.
-/

namespace ArmLower

open Arm64 LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

theorem reg_x (n : Nat) (h : n < 31) : Forms.reg (x n) = .gpr 0 := by
  have : ∀ n : Fin 31, Forms.reg (x n) = .gpr 0 := by decide
  exact this ⟨n, h⟩

theorem bytes_memSize {w : IntWidth} (h : okW w = true) : Forms.bytes (memSize w) = w.byteSize := by
  cases w <;> first | rfl | exact absurd h (by decide)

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

theorem lt_of_okO {n : Nat} (h : okO (.reg n) = true) : n < 16 := by simpa [okO] using h

/-- The example for an operand. -/
def rep : Opd Nat → Opd Nat
  | .reg _ => .reg 1
  | .imm v => if v = 0 then .imm 0 else .imm 1

theorem rep_mem (a : Opd Nat) : rep a ∈ Forms.opds := by
  cases a with
  | reg n => simp [rep, Forms.opds]
  | imm v => simp only [rep]; split <;> simp [Forms.opds]

theorem set_mem {r : Rhs Nat} (h : r ∈ Forms.rhs) : .set 0 r ∈ Forms.instrs := by
  simp only [Forms.instrs, List.mem_append, List.mem_map]; exact .inl (.inl (.inl ⟨r, h, rfl⟩))

theorem vset_mem {r : VRhs Nat} (h : r ∈ Forms.vrhs) : .vset 0 r ∈ Forms.instrs := by
  simp only [Forms.instrs, List.mem_append, List.mem_map]; exact .inl (.inr ⟨r, h, rfl⟩)

theorem opd_mem {a : Opd Nat} (h : a ∈ Forms.opds) : .opd a ∈ Forms.rhs := by
  simp only [Forms.rhs, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨a, h, rfl⟩))))))

theorem listed_movk {d : Nat} (hd : d < 31) (v : BitVec 64) {i : Nat} (hi : i = 1 ∨ i = 2 ∨ i = 3) : Listed (movk d v i) := by
  rw [movk]
  split
  · exact listed_nil
  · refine listed_ins (set_mem (opd_mem (a := .imm 0x4444333322221111) (by simp [Forms.opds]))) ?_
    rcases hi with rfl | rfl | rfl <;> simp (disch := omega) only [List.map, form, reg_x] <;> decide

theorem listed_movImm {d : Nat} (hd : d < 31) (v : BitVec 64) : Listed (movImm d v) := by
  rw [movImm]
  split
  · exact listed_ins (set_mem (opd_mem (a := .imm 0xfffffffffffffffe) (by simp [Forms.opds])))
      (by simp (disch := omega) only [List.map, form, reg_x]; decide)
  · refine listed_cons ?_ (listed_append (listed_movk hd _ (by simp))
      (listed_append (listed_movk hd _ (by simp)) (listed_movk hd _ (by simp))))
    exact listed_ins (set_mem (opd_mem (a := .imm 1) (by simp [Forms.opds])))
      (l := [.moveWide .W64 .MOVZ (x d) (part v 0) 0]) (by simp (disch := omega) only [List.map, form, reg_x]; decide) _ (by simp)

theorem listed_opR {k : Nat} (hk : k < 31) (a : Opd Nat) : Listed (opR k a).1 := by
  cases a with
  | reg n => exact listed_nil
  | imm v => 
    rw [opR]
    split
    · exact listed_nil
    · exact listed_movImm (by omega) _

/-- The class of the register that holds an operand. -/
theorem reg_opR {a : Opd Nat} (ha : okO a = true) (k : Nat) (hk : k < 31) : Forms.reg (opR k a).2 = Forms.reg (opR k (rep a)).2 := by
  cases a with
  | reg n =>
    have := lt_of_okO ha
    simp (disch := omega) only [opR, rep, reg_x]
  | imm v =>
    simp only [opR, rep]
    by_cases h : v = 0#64 <;> simp [h, reg_x k hk]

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
    have := lt_of_okO ha
    rw [opR, hx n (by omega)]; rfl
  | imm v =>
    simp only [opR, rep]
    by_cases h : v = 0#64
    · simp [h]
    · simp [h, hx k hk]

theorem listed_two (a b : Opd Nat) {f : Reg → Reg → Arm} (h : Listed (f (opR 16 a).2 (opR 17 b).2)) :
    Listed (two a b f) :=
  listed_append (listed_opR (by omega) _) (listed_append (listed_opR (by omega) _) h)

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

theorem listed_logic {d : Nat} (hd : d < 16) {a b : Opd Nat} (ha : okO a = true) (hb : okO b = true) {op : LogicalOp} {o : LeanNative.Loop.BinOp}
    (h : (op, o) = (.AND, .and_) ∨ (op, o) = (.ORR, .or_) ∨ (op, o) = (.EOR, .xor)) : Listed (logic op d a b) := by
  refine listed_two _ _ (listed_ins (bin_mem o (rep_mem a) (rep_mem b)) ?_)
  simp (disch := omega) only [List.map, form, reg_x, reg_opR ha, reg_opR hb]
  rcases h with h | h | h <;> cases h <;> by_rep a, b

theorem cset_mem (op : LeanNative.Loop.CmpOp) {a b : Opd Nat} (ha : a ∈ Forms.opds) (hb : b ∈ Forms.opds) :
    .set 0 (.cset ⟨op, a, b⟩) ∈ Forms.instrs ∧ .set 0 (.csel ⟨op, a, b⟩ a b) ∈ Forms.instrs := by
  have h : ∀ r ∈ [Rhs.cset ⟨op, a, b⟩, .csel ⟨op, a, b⟩ a b], r ∈ Forms.rhs := by
    intro r hr
    simp only [Forms.rhs, List.mem_append, List.mem_map, Forms.pairs, List.mem_flatMap]
    refine .inl (.inl (.inl (.inl (.inr ⟨(op, a, b), ⟨op, ?_, (a, b), ⟨a, ha, b, hb, rfl⟩, rfl⟩, hr⟩))))
    cases op <;> simp [Forms.cmpOps]
  exact ⟨set_mem (h _ (by simp)), set_mem (h _ (by simp))⟩

theorem listed_addSub {a b : Opd Nat} (ha : okO a = true) (hb : okO b = true) {op : AddSubOp} {d : Reg}
    (h : (op = .ADD ∨ op = .SUB) ∧ (∃ n, n < 16 ∧ d = x n) ∨ op = .SUBS ∧ d = .xzr) : Listed (addSub op d a b) := by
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
    rcases h with ⟨h, n, hn, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => reg_x n (by omega), fun e => by subst e; simp at h⟩
    · exact ⟨by simp, fun _ => rfl⟩
  have big : Opd.imm 0xfffffffffffffffe ∈ Forms.opds := by simp [Forms.opds]
  unfold addSub
  split
  · rename_i n _ _
    have := lt_of_okO ha
    refine key (.reg 1) (.imm 0) (rep_mem (.reg 0)) (rep_mem (.imm 0)) _ ?_ ?_ ?_ <;> intro e <;>
      simp (disch := first | omega | simp [e]) only [List.map, form, reg_x, hd.1, hd.2, e] <;> decide
  · rename_i a _ _ hn
    refine listed_two _ _ ?_
    cases b with
    | reg m =>
      have := lt_of_okO hb
      have hb : Forms.reg (opR 17 (.reg m)).2 = .gpr 0 := reg_x m (by omega)
      refine key (rep a) (.reg 1) (rep_mem a) (rep_mem (.reg 0)) _ ?_ ?_ ?_ <;> intro e <;>
        simp (disch := first | omega | simp [e]) only [List.map, form, reg_opR ha, hb, hd.1, hd.2, e] <;>
        rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> decide
    | imm v =>
      by_cases hv : v = 0#64
      · subst hv
        cases a with
        | reg n => exact absurd rfl (hn n 0 rfl)
        | imm w =>
          refine key (rep (.imm w)) (.imm 0) (rep_mem _) (rep_mem (.imm 0)) _ ?_ ?_ ?_ <;> intro e <;>
            simp (disch := first | omega | simp [e]) only [List.map, form, reg_opR ha, hd.1, hd.2, e] <;>
            simp only [rep] <;> split <;> decide
      · have hb : Forms.reg (opR 17 (.imm v)).2 = .gpr 0 := by simp [opR, hv, reg_x]
        refine key (rep a) (.imm 0xfffffffffffffffe) (rep_mem a) big _ ?_ ?_ ?_ <;> intro e <;>
          simp (disch := first | omega | simp [e]) only [List.map, form, reg_opR ha, hb, hd.1, hd.2, e] <;>
          rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> decide

theorem listed_shift {d : Nat} (hd : d < 16) {a b : Opd Nat} (ha : okO a = true) (hb : okO b = true) :
    Listed (bin d .shl a b) ∧ Listed (bin d .lshr a b) ∧ Listed (bin d .ashr a b) := by
  cases b with
  | reg n =>
    have hn := lt_of_okO hb
    refine ⟨?_, ?_, ?_⟩ <;>
      refine listed_append (listed_opR (by omega) _) (listed_ins (bin_mem ?_ (rep_mem a) (rep_mem (.reg 0))) ?_)
    · exact .shl
    · simp (disch := omega) only [List.map, form, reg_x, reg_opR ha]
      rcases rep_cases a with h | h | h <;> rw [h] <;> decide
    · exact .lshr
    · simp (disch := omega) only [List.map, form, reg_x, reg_opR ha]
      rcases rep_cases a with h | h | h <;> rw [h] <;> decide
    · exact .ashr
    · simp (disch := omega) only [List.map, form, reg_x, reg_opR ha]
      rcases rep_cases a with h | h | h <;> rw [h] <;> decide
  | imm v =>
    have hk : v.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
    have hr : ∀ op k, op = .UBFM ∨ op = .SBFM → k < 64 → Forms.shift .W64 op k 63 = (1, 63) := by
      intro op k ho hk
      rw [Forms.shift, ite_eq_left ⟨rfl, by rcases ho with rfl | rfl <;> decide, hk, rfl⟩]
    refine ⟨?_, ?_, ?_⟩
    · by_cases h0 : v.toNat % 64 = 0
      · refine listed_append (listed_opR (by omega) _) (listed_ins (bin_mem .shl (rep_mem a) (rep_mem (.imm 0))) ?_)
        simp (disch := omega) only [List.map, form, reg_x, reg_opR ha, h0]
        rcases rep_cases a with h | h | h <;> rw [h] <;> decide
      · have e : Forms.shift .W64 .UBFM ((64 - v.toNat % 64) % 64) (63 - v.toNat % 64) = (63, 62) := by
          rw [Forms.shift, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl, by omega, by omega⟩]
        refine listed_append (listed_opR (by omega) _)
          (listed_ins (bin_mem .shl (rep_mem a) (b := .imm 1) (by simp [Forms.opds])) ?_)
        simp (disch := omega) only [List.map, form, reg_x, reg_opR ha, e]
        rcases rep_cases a with h | h | h <;> rw [h] <;> decide
    · refine listed_append (listed_opR (by omega) _) (listed_ins (bin_mem .lshr (rep_mem a) (rep_mem (.imm 0))) ?_)
      simp (disch := omega) only [List.map, form, reg_x, reg_opR ha, hr _ _ (.inl rfl) hk]
      rcases rep_cases a with h | h | h <;> rw [h] <;> decide
    · refine listed_append (listed_opR (by omega) _) (listed_ins (bin_mem .ashr (rep_mem a) (rep_mem (.imm 0))) ?_)
      simp (disch := omega) only [List.map, form, reg_x, reg_opR ha, hr _ _ (.inr rfl) hk]
      rcases rep_cases a with h | h | h <;> rw [h] <;> decide

theorem listed_bin {d : Nat} (hd : d < 16) (op : LeanNative.Loop.BinOp) {a b : Opd Nat} (ha : okO a = true) (hb : okO b = true) : Listed (bin d op a b) := by
  cases op with
  | add => exact listed_addSub ha hb (.inl ⟨.inl rfl, _, hd, rfl⟩)
  | sub => exact listed_addSub ha hb (.inl ⟨.inr rfl, _, hd, rfl⟩)
  | mul =>
    rw [bin]
    refine listed_two _ _ (listed_ins (bin_mem .mul (rep_mem a) (rep_mem b)) ?_)
    simp (disch := omega) only [List.map, form, reg_x, reg_opR ha, reg_opR hb]
    by_rep a, b
  | udiv =>
    rw [bin]
    refine listed_two _ _ (listed_ins (bin_mem .udiv (rep_mem a) (rep_mem b)) ?_)
    simp (disch := omega) only [List.map, form, reg_x, reg_opR ha, reg_opR hb]
    by_rep a, b
  | urem =>
    cases a with
    | reg n =>
      have hn := lt_of_okO ha
      have : bin d .urem (.reg n) b = (opR 17 b).1 ++ [.dataProc2 .W64 .UDIV (x 16) (x n) (opR 17 b).2,
          .dataProc3 .W64 .MSUB (x d) (x 16) (opR 17 b).2 (x n)] := by cases b <;> rfl
      rw [this]
      refine listed_append (listed_opR (by omega) _) (listed_ins (bin_mem .urem (rep_mem (.reg 0)) (rep_mem b)) ?_)
      simp (disch := omega) only [List.map, form, reg_x, reg_opR hb]
      rcases rep_cases b with h | h | h <;> rw [h] <;> decide
    | imm v =>
      cases b with
      | imm w => exact listed_movImm (by omega) _
      | reg n =>
        have hn := lt_of_okO hb
        refine listed_append (listed_movImm (by omega) _) (listed_ins (bin_mem .urem (rep_mem (.imm 0)) (rep_mem (.reg 0))) ?_)
        simp (disch := omega) only [List.map, form, reg_x]
        decide
  | and_ => exact listed_logic hd ha hb (.inl rfl)
  | or_ => exact listed_logic hd ha hb (.inr (.inl rfl))
  | xor => exact listed_logic hd ha hb (.inr (.inr rfl))
  | shl => exact (listed_shift hd ha hb).1
  | lshr => exact (listed_shift hd ha hb).2.1
  | ashr => exact (listed_shift hd ha hb).2.2

theorem listed_cmp {c : Cond Nat} (h : okC c = true) : Listed (cmp c) := by
  simp only [okC, Bool.and_eq_true] at h
  exact listed_addSub h.1 h.2 (.inr ⟨rfl, rfl⟩)

/-! ## Memory -/

theorem listed_address (n b : Nat) (o : Off Nat) : Listed (address n b o).1 := by
  cases o with | idx => exact listed_nil | opd o =>
  cases o with
  | reg i => exact listed_nil
  | imm v =>
    rw [address]
    split
    · exact listed_nil
    · exact listed_movImm (by omega) _

theorem form_address (n : Nat) {b : Nat} (hb : b < 16) {o : Off Nat} (ho : okF o = true) :
    Forms.addr n (address n b o).2 = .Offset (.gpr 0) 0 ∨ Forms.addr n (address n b o).2 = .RegOffset (.gpr 0) (.gpr 0) .UXTX 0 := by
  cases o with | idx => exact absurd ho (by simp [okF]) | opd o =>
  cases o with
  | reg i =>
    have : i < 16 := by simpa [okF, okO] using ho
    simp (disch := omega) only [address, Forms.addr, reg_x, or_true]
  | imm v =>
    rw [address]
    split
    · rename_i h
      simp (disch := omega) only [Forms.addr, reg_x, h, and_self, ite_true, true_or]
    · simp (disch := omega) only [Forms.addr, reg_x, or_true]

/-- The register that is loaded or stored is erased. -/
theorem data_address {α : Type} (n b : Nat) (o : Off Nat) (t e : α) : Forms.data (address n b o).2 t e = e := by
  cases o with | idx => rfl | opd o =>
  cases o with
  | reg i => rfl
  | imm v => rw [address]; split <;> rfl

theorem load_mem {w : IntWidth} (h : okW w = true) {o : Opd Nat} (ho : o ∈ Forms.opds) :
    .set 0 (.load w 0 o) ∈ Forms.instrs := by
  refine set_mem ?_
  simp only [Forms.rhs, List.mem_append, List.mem_map, Forms.pairs, List.mem_flatMap]
  refine .inl (.inl (.inr ⟨(w, o), ⟨w, ?_, o, ho, rfl⟩, rfl⟩))
  cases w <;> first | (simp [Forms.widths]; done) | cases h

theorem store_mem {w : IntWidth} (h : okW w = true) {o a : Opd Nat} (ho : o ∈ Forms.opds) (ha : a ∈ Forms.opds) :
    .store w 0 o a ∈ Forms.instrs := by
  simp only [Forms.instrs, List.mem_append, List.mem_map, Forms.pairs, List.mem_flatMap]
  refine .inl (.inl (.inr ⟨(w, o, a), ⟨w, ?_, (o, a), ⟨o, ho, a, ha, rfl⟩, rfl⟩, rfl⟩))
  cases w <;> first | (simp [Forms.widths]; done) | cases h

theorem listed_load {d b : Nat} (hd : d < 16) (hb : b < 16) {o : Off Nat} (ho : okF o = true) {w : IntWidth} (h : okW w = true) : Listed (ins (.set d (.load w b o))) := by
  refine listed_append (listed_address _ _ _) ?_
  rcases form_address w.byteSize hb ho with e | e
  · refine listed_ins (load_mem h (rep_mem (.imm 0))) ?_
    simp (disch := omega) only [List.map, form, reg_x, bytes_memSize h, data_address, e]
    cases w <;> first | decide | exact absurd h (by decide)
  · refine listed_ins (load_mem h (rep_mem (.reg 0))) ?_
    simp (disch := omega) only [List.map, form, reg_x, bytes_memSize h, data_address, e]
    cases w <;> first | decide | exact absurd h (by decide)

theorem listed_store {b : Nat} (hb : b < 16) {o : Off Nat} (ho : okF o = true) {a : Opd Nat} (ha : okO a = true) {w : IntWidth} (h : okW w = true) : Listed (ins (.store w b o a)) := by
  refine listed_append (listed_opR (by omega) _) (listed_append (listed_address _ _ _) ?_)
  rcases form_address w.byteSize hb ho with e | e
  · refine listed_ins (store_mem h (rep_mem (.imm 0)) (rep_mem a)) ?_
    simp (disch := omega) only [List.map, form, bytes_memSize h, data_address, e, reg_opR ha]
    rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> cases w <;> first | decide | exact absurd h (by decide)
  · refine listed_ins (store_mem h (rep_mem (.reg 0)) (rep_mem a)) ?_
    simp (disch := omega) only [List.map, form, bytes_memSize h, data_address, e, reg_opR ha]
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
  have z32 : ∀ n : Fin 32, (BitVec.ofNat 7 (2 * 32 - n)).extractLsb' 3 4 ≠ 0 := by decide
  have h32 : ∀ n : Fin 32, 0 < n.val → Forms.amount ((BitVec.ofNat 7 (2 * 32 - n)).extractLsb' 3 4)
      ((BitVec.ofNat 7 (2 * 32 - n)).extractLsb' 0 3) = (4, 0) := by decide
  have z64 : ∀ n : Fin 64, 0 < n.val → (BitVec.ofNat 7 (2 * 64 - n)).extractLsb' 3 4 ≠ 0 := by decide
  have h64 : ∀ n : Fin 64, 0 < n.val → Forms.amount ((BitVec.ofNat 7 (2 * 64 - n)).extractLsb' 3 4)
      ((BitVec.ofNat 7 (2 * 64 - n)).extractLsb' 0 3) = (8, 0) := by decide
  rcases okK_iff.1 h with rfl | rfl
  · simp only [form, ushr, h32 ⟨n, hn⟩ h0, ne_eq, z32 ⟨n, hn⟩, not_false_eq_true, and_self, ite_true]
    rfl
  · simp only [form, ushr, h64 ⟨n, hn⟩ h0, ne_eq, z64 ⟨n, hn⟩ h0, not_false_eq_true, and_self, ite_true]
    rfl

theorem listed_vset (d : Nat) {r : VRhs Nat} (h : okVR r = true) : Listed (vset d r) := by
  cases r with
  | mov a =>
    refine listed_ins (vset_mem (r := .mov 0) (by simp [Forms.vrhs])) ?_
    simp only [vset, List.map, form, same]; decide
  | splat k a =>
    simp only [okVR, Bool.and_eq_true] at h
    refine listed_append (listed_opR (by omega) _) (listed_ins (vk_mem h.1 (r := .splat k (rep a)) ?_) ?_)
    · simp only [List.mem_append, List.mem_map]; exact .inl (.inl (.inl ⟨_, rep_mem a, rfl⟩))
    · simp (disch := omega) only [List.map, form, and_self, ite_true, fld_opR (by omega : 16 < 31) h.2]
      rcases okK_iff.1 h.1 with rfl | rfl <;> rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> decide
  | bin k op a b =>
    simp only [okVR, Bool.and_eq_true] at h
    by_cases hm : op = .mul
    · subst hm
      rcases okK_iff.1 h.1.1.2 with rfl | rfl
      · refine listed_ins (vset_mem (r := .bin 32 .mul 0 1) (by simp [Forms.vrhs])) ?_
        simp only [vset, vbin, Nat.reduceEqDiff, ite_false, List.map, form, same]; decide
      · refine listed_ins (vset_mem (r := .bin 64 .mul 1 2) (by simp [Forms.vrhs])) ?_
        simp only [vset, vbin, wideMul, ite_true]
        split
        · simp only [List.map, form]; decide
        split <;> (simp only [List.map, form, same]; decide)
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
    simp only [vset, blend]
    split
    · refine listed_ins (vset_mem (r := .blend 0 1 2) (by simp [Forms.vrhs])) ?_
      simp only [List.map, form, same]; decide
    split
    · refine listed_ins (vset_mem (r := .blend 1 2 0) (by simp [Forms.vrhs])) ?_
      simp only [List.map, form, same]; decide
    split
    · refine listed_ins (vset_mem (r := .blend 1 0 2) (by simp [Forms.vrhs])) ?_
      simp only [List.map, form, same]; decide
    · refine listed_ins (vset_mem (r := .blend 1 2 3) (by simp [Forms.vrhs])) ?_
      simp only [List.map, form, same]; decide
  | ext n a b =>
    refine listed_ins (vset_mem (r := .ext 4 0 1) (by simp [Forms.vrhs])) ?_
    simp only [vset, List.map, form, ite_true]; decide
  | compress k c a =>
    simp only [okVR, Bool.and_eq_true] at h
    refine listed_ins (vk_mem h.1.1 (r := .compress k 0 1) (by simp)) ?_
    rcases okK_iff.1 h.1.1 with rfl | rfl <;> (simp only [vset, List.map, form]; decide)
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
    simp only [okVR, Bool.and_eq_true, decide_eq_true_eq] at h
    refine listed_append (listed_address _ _ _) ?_
    have hm : ∀ o ∈ Forms.opds, .vset 0 (.load 0 o) ∈ Forms.instrs := fun o ho => vset_mem (by
      simp only [Forms.vrhs, List.mem_append, List.mem_map]; exact .inl (.inr ⟨o, ho, rfl⟩))
    rcases form_address 16 h.1 h.2 with e | e
    · refine listed_ins (hm _ (rep_mem (.imm 0))) ?_
      simp (disch := omega) only [List.map, form, data_address, e]; decide
    · refine listed_ins (hm _ (rep_mem (.reg 0))) ?_
      simp (disch := omega) only [List.map, form, data_address, e]; decide

/-! ## All operations -/

theorem listed_op {i : Mach.Instr Nat} (h : okI i = true) : Listed (ins i) := by
  cases i with
  | store w b o a =>
    simp only [okI, Bool.and_eq_true, decide_eq_true_eq] at h
    exact listed_store h.1.1.2 h.1.2 h.2 h.1.1.1
  | vset d r =>
    simp only [okI, Bool.and_eq_true] at h
    exact listed_vset d h.2
  | vstore b o a =>
    simp only [okI, Bool.and_eq_true, decide_eq_true_eq] at h
    refine listed_append (listed_address _ _ _) ?_
    have hm : ∀ o ∈ Forms.opds, .vstore 0 o 0 ∈ Forms.instrs := fun o ho => by
      simp only [Forms.instrs, List.mem_append, List.mem_map]; exact .inr ⟨o, ho, rfl⟩
    rcases form_address 16 h.1.1 h.1.2 with e | e
    · refine listed_ins (hm _ (rep_mem (.imm 0))) ?_
      simp (disch := omega) only [List.map, form, data_address, e]; decide
    · refine listed_ins (hm _ (rep_mem (.reg 0))) ?_
      simp (disch := omega) only [List.map, form, data_address, e]; decide
  | set d r =>
    simp only [okI, Bool.and_eq_true] at h
    have hd : d < 16 := by simpa using h.1
    have h := h.2
    cases r with
    | opd a =>
      cases a with
      | reg n =>
        refine listed_ins (set_mem (opd_mem (rep_mem (.reg 0)))) ?_
        have hn := lt_of_okO h
        simp (disch := omega) only [ins, mov, List.map, form, reg_x]
        decide
      | imm v => exact listed_movImm (by omega) _
    | bin op a b =>
      simp only [okR, Bool.and_eq_true] at h
      exact listed_bin hd op h.1 h.2
    | ext s w a =>
      simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at h
      have ha := h.2
      refine listed_append (listed_opR (by omega) _) (listed_ins (j := .set 0 (.ext s w (rep a))) (set_mem ?_) ?_)
      · simp only [Forms.rhs, List.mem_append, List.mem_map, Forms.pairs, List.mem_flatMap]
        refine .inl (.inl (.inl (.inl (.inl (.inr
          ⟨(s, w, rep a), ⟨s, by cases s <;> simp, (w, rep a), ⟨w, ?_, _, rep_mem a, rfl⟩, rfl⟩, rfl⟩)))))
        cases w <;> first | (simp [Forms.widths]; done) | (exact absurd h.1 (by decide))
      · simp (disch := omega) only [List.map, form, reg_x, reg_opR ha]
        rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> cases s <;> cases w <;>
          first | decide | (exact absurd h.1 (by decide))
    | cset c =>
      simp only [okR] at h
      refine listed_append (listed_cmp h) (listed_ins (cset_mem c.op (rep_mem (.reg 0)) (rep_mem (.reg 0))).1 ?_)
      simp (disch := omega) only [List.map, form, reg_x]
      cases c.op <;> decide
    | csel c a b =>
      simp only [okR, Bool.and_eq_true] at h
      have ha := h.1.2
      have hb := h.2
      refine listed_append (listed_cmp h.1.1) (listed_two _ _ (listed_ins (cset_mem c.op (rep_mem a) (rep_mem b)).2 ?_))
      simp (disch := omega) only [List.map, form, reg_x, reg_opR ha, reg_opR hb]
      cases c.op <;> by_rep a, b
    | pop a =>
      simp only [okR] at h
      have hd := fld_v d hd
      refine listed_append (listed_opR (by omega) _) (listed_ins (j := .set 0 (.pop (rep a))) (set_mem ?_) ?_)
      · simp only [Forms.rhs, List.mem_append, List.mem_map]
        exact .inl (.inl (.inl (.inr ⟨_, rep_mem a, rfl⟩)))
      · have e : ((6 : BitVec 3) = 7) = False := by decide
        simp only [pop, List.map, form, e, and_true, and_false, ite_true, ite_false, hd, fld_opR (by omega : 16 < 31) h]
        rcases rep_cases a with h' | h' | h' <;> rw [h'] <;> decide
    | load w b o =>
      simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at h
      exact listed_load hd h.1.2 h.2 h.1.1
    | lane k i a =>
      simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hk, hi⟩, _⟩ := h
      refine listed_ins (j := .set 0 (.lane k i 0)) (set_mem ?_) ?_
      · simp only [Forms.rhs, List.mem_append, List.mem_map, List.mem_range]
        rcases okK_iff.1 hk with rfl | rfl
        · exact .inl (.inr ⟨i, by omega, rfl⟩)
        · exact .inr ⟨i, by omega, rfl⟩
      · have e : ((7 : BitVec 4) = 1) = False := by decide
        simp only [ins, List.map, form, e, and_true, and_false, ite_true, ite_false, fld_v d hd]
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
  simp (disch := omega) only [List.map, form]; decide

theorem listed_skip (op : LeanNative.Loop.CmpOp) (t : BitVec 64) : Listed [.bCond (code op).2 t] := by
  refine listed_of (cond_mem op _ (.head _)) ?_
  simp (disch := omega) only [List.map, form]; cases op <;> decide

theorem listed_back (op : LeanNative.Loop.CmpOp) (t : BitVec 64) : Listed [.bCond (code op).1 t] := by
  refine listed_of (cond_mem op _ (.tail _ (.tail _ (.head _)))) ?_
  simp (disch := omega) only [List.map, form]; cases op <;> decide

/-- **The list of forms is complete.** -/
theorem emit_forms : ∀ {c : Code Nat}, fit c = true → Listed (emit c)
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
    · exact listed_append (listed_cmp h.1.1) (listed_append (listed_skip c.op _) ha)
    · exact listed_append (listed_cmp h.1.1)
        (listed_append (listed_skip c.op _) (listed_append ha (listed_append (listed_b _) hb)))
  | .loop p c b, h => by
    simp only [fit, Bool.and_eq_true] at h
    exact listed_append (listed_b _) (listed_append (emit_forms h.2)
      (listed_append (listed_append (emit_forms h.1.1) (listed_cmp h.1.2)) (listed_back c.op _)))

theorem ret_listed : Listed [.ret (x 30)] := by
  intro i hi
  rw [forms, List.mem_eraseDups, List.mem_map]
  exact ⟨i, List.mem_append_right _ hi, rfl⟩

end ArmLower
