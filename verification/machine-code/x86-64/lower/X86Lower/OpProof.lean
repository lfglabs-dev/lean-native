import X86Lower.Bits

/-! # One operation on words -/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {C : Ctx} {K L : List Gpr} {s t u : St} {P Q : St → Prop} {is js : Items} {d g h : Gpr} {a b o : Opd Nat} {n : Nat}

/-! ## Registers -/

/-- The scratch registers. -/
abbrev scr : List Gpr := [.rax, .rcx, .rdx]

theorem R_scr (n : Nat) : R n ∉ scr := by unfold R; split <;> decide

theorem R_inj {n m : Nat} (hn : n < 12) (hm : m < 12) (h : R n = R m) : n = m := by
  have : ∀ n : Fin 12, ∀ m : Fin 12, R n = R m → n = m := by decide
  exact congrArg Fin.val (this ⟨n, hn⟩ ⟨m, hm⟩ h)

theorem R_ne (h : g ∈ scr) (n : Nat) : R n ≠ g := fun e => R_scr n (e ▸ h)

/-- A register is written. -/
abbrev rg (s : St) (n : Nat) : U64 := s.gpr.get (R n)

def ov (s : St) : Opd Nat → U64
  | .reg n => rg s n
  | .imm v => v

theorem Keep.rg {vs} (h : Keep K vs s t) (hK : ∀ g ∈ K, g ∈ scr) (n : Nat) : rg t n = rg s n :=
  h.gpr _ fun m => R_scr n (hK _ m)

def off (s : St) : Off Nat → U64
  | .opd a => ov s a
  | .idx i k d => (rg s i <<< k) + d

theorem Keep.ov {vs} (h : Keep K vs s t) (hK : ∀ g ∈ K, g ∈ scr) (o : Opd Nat) : ov t o = ov s o := by
  cases o with
  | imm v => rfl
  | reg n => exact h.rg hK n

theorem Keep.off {vs} (h : Keep K vs s t) (hK : ∀ g ∈ K, g ∈ scr) (o : Off Nat) : off t o = off s o := by
  cases o with
  | opd a => exact h.ov hK a
  | idx i k d => exact congrArg (fun z : BitVec 64 => (z <<< k) + d) (h.rg hK i)

/-! ## Instructions that change registers only -/

/-- `is` changes no register but `K`, and `P` holds after it. -/
def Sets (C : Ctx) (is : Items) (s : St) (K : List Gpr) (P : St → Prop) : Prop :=
  Do C is s fun t => Keep K [] s t ∧ P t

theorem Sets.nil (h : P s) : Sets C [] s K P := Do.nil ⟨.refl s, h⟩

theorem Sets.after (h : Sets C is s L P) (sub : ∀ g ∈ L, g ∈ K)
    (k : ∀ t, Keep L [] s t → P t → Sets C js t K Q) : Sets C (is ++ js) s K Q :=
  Do.append h fun t p => (k t p.1 p.2).mono fun _ q => ⟨(p.1.weaken sub fun _ h => h).trans q.1, q.2⟩

theorem Sets.imp (h : Sets C is s L P) (sub : ∀ g ∈ L, g ∈ K) (k : ∀ t, Keep L [] s t → P t → Q t) : Sets C is s K Q :=
  h.mono fun t p => ⟨p.1.weaken sub fun _ h => h, k t p.1 p.2⟩

theorem Sets.wr {i : Item} {v : U64} {F : Flags → Prop} (h : Wr i.insn s d v F) (sub : d ∈ K)
    (k : ∀ t, Keep [d] [] s t → t.gpr.get d = v → F t.flags → Sets C js t K Q) : Sets C (i :: js) s K Q :=
  Sets.after (is := [i]) (L := [d]) (P := fun t => t.gpr.get d = v ∧ F t.flags) (Do.one h.ex) (by simpa using sub)
    fun t a b => k t a b.1 b.2

theorem Sets.wr1 {i : Item} {v : U64} {F : Flags → Prop} (h : Wr i.insn s d v F) (sub : d ∈ K)
    (k : ∀ t, Keep [d] [] s t → t.gpr.get d = v → F t.flags → Q t) : Sets C [i] s K Q :=
  .wr h sub fun t a b c => .nil (k t a b c)

theorem Sets.fl {i : Item} {F : Flags → Prop} (h : Fl i.insn s F)
    (k : ∀ t, t.gpr = s.gpr → F t.flags → Sets C js t K Q) : Sets C (i :: js) s K Q :=
  Sets.after (is := [i]) (L := []) (P := fun t => t.gpr = s.gpr ∧ F t.flags) (Do.one h.ex) (by simp)
    fun t _ b => k t b.1 b.2

/-! ## Operands -/

theorem cp_sets : Sets C (cp d g) s [d] fun t => t.flags = s.flags ∧ t.gpr.get d = s.gpr.get g := by
  rw [cp]
  split
  · rename_i e; exact .nil ⟨rfl, e ▸ rfl⟩
  · exact .wr1 movRR_wr (.head _) fun t _ h f => ⟨f, h⟩

theorem movI_sets (v : U64) : Sets C (movI d v) s [d] fun t => t.flags = s.flags ∧ t.gpr.get d = v := by
  rw [movI]
  split
  · rename_i e; exact .wr1 movI32_wr (.head _) fun t _ h f => ⟨f, h.trans e.symm⟩
  · exact .wr1 movI64_wr (.head _) fun t _ h f => ⟨f, h⟩

theorem put_sets (o : Opd Nat) : Sets C (put d o) s [d] fun t => t.flags = s.flags ∧ t.gpr.get d = ov s o := by
  cases o with
  | reg n => exact cp_sets
  | imm v => exact movI_sets v

theorem reg_sets (o : Opd Nat) :
    Sets C (reg g o).1 s [g] fun t => t.flags = s.flags ∧ t.gpr.get (reg g o).2 = ov s o := by
  cases o with
  | reg n => exact .nil ⟨rfl, rfl⟩
  | imm v => exact movI_sets v

/-- `p` is the operand `b`, perhaps in RCX. -/
structure Second (p : Items × Src) (b : Opd Nat) : Prop where
  sets : ∀ C s, Sets C p.1 s [.rcx] fun t => t.flags = s.flags ∧ p.2.val t.gpr = ov s b
  place : (∃ v, p.2 = .i v) ∨ p.2 = .r .rcx ∨ ∃ n, b = .reg n ∧ p.2 = .r (R n)

theorem src_second (o : Opd Nat) : Second (src .rcx o) o := by
  cases o with
  | reg n => exact ⟨fun C s => .nil ⟨rfl, rfl⟩, .inr (.inr ⟨n, rfl, rfl⟩)⟩
  | imm v =>
    rw [src]
    split
    · exact ⟨fun C s => .nil ⟨rfl, rfl⟩, .inl ⟨v, rfl⟩⟩
    · exact ⟨fun C s => movI_sets v, .inr (.inl rfl)⟩

theorem srcR_second (o : Opd Nat) : Second (srcR o) o := by
  cases o with
  | reg n => exact ⟨fun C s => .nil ⟨rfl, rfl⟩, .inr (.inr ⟨n, rfl, rfl⟩)⟩
  | imm v => exact ⟨fun C s => movI_sets v, .inr (.inl rfl)⟩

theorem nmem {k : Gpr} (h : k ≠ g) : k ∉ [g] := by simpa using h

/-- A register that the operand does not use keeps its value. -/
theorem reg_keep {k : Gpr} (hd : g ∈ scr) (hn : k ≠ g) (h : Keep [g] [] s t) (o : Opd Nat) :
    t.gpr.get (reg k o).2 = s.gpr.get (reg k o).2 := by
  cases o with
  | reg n => exact h.gpr _ (nmem (R_ne hd n))
  | imm v => exact h.gpr _ (nmem hn)

/-! ## Arithmetic -/

/-- What an operation on words may change. -/
abbrev may (d : Nat) : List Gpr := [R d, .rax, .rcx, .rdx]

theorem scr_may {d : Nat} : ∀ g ∈ scr, g ∈ may d := fun _ h => .tail _ h

theorem one_scr {g : Gpr} (h : g ∈ scr) : ∀ x ∈ [g], x ∈ scr := by simpa using h

theorem two_sets {d : Nat} {p : Items × Src} {f : Gpr → Src → X86.Instr} {F : U64 → U64 → U64} (hd : d < 12)
    (hb : okO b = true) (hp : Second p b)
    (hf : ∀ (s : St) g, Wr (f g p.2) s g (F (s.gpr.get g) (p.2.val s.gpr)) fun _ => True) :
    Sets C (two d a b p f) s (may d) fun t => rg t d = F (ov s a) (ov s b) := by
  rw [two]
  generalize hg : (if b = .reg d ∧ a ≠ .reg d then Gpr.rax else R d) = g
  have hg' : g = .rax ∨ g = R d := by rw [← hg]; split <;> simp
  have hm : ∀ x ∈ [g], x ∈ may d := by rcases hg' with e | e <;> simp [e]
  refine (hp.sets C s).after (by simp) fun t kt ⟨_, ht⟩ => ?_
  refine (put_sets a).after hm fun u ku ⟨_, hu⟩ => ?_
  have hv : p.2.val u.gpr = ov s b := by
    rw [← ht]
    rcases hp.place with ⟨v, e⟩ | e | ⟨n, e1, e⟩ <;> rw [e]
    · rfl
    · refine ku.gpr _ fun m => ?_
      rcases hg' with e | e <;> simp [e] at m
      exact R_scr d (m ▸ by simp)
    · by_cases m : R n = g
      · have : R d = g := hg'.elim (fun e => absurd (m.trans e) (R_ne (by simp) n)) Eq.symm
        have : n = d := R_inj (of_decide_eq_true (by rw [e1] at hb; exact hb)) hd (m.trans this.symm)
        subst this
        have : a = .reg n := by
          refine Classical.byContradiction fun q => ?_
          rw [ite_eq_left ⟨e1, q⟩] at hg
          exact R_ne (by simp) n (m.trans hg.symm)
        subst this
        show u.gpr.get (R n) = _
        rw [m, hu, ← m]; rfl
      · exact ku.gpr _ (by simpa using m)
  refine .wr (hf u g) (hm g (.head _)) fun w _ hw _ => ?_
  refine cp_sets.imp (by simp) fun x _ hx => ?_
  rw [rg, hx.2, hw, hv, hu, kt.ov (one_scr (by simp))]

theorem comm_sets {d : Nat} {p : Opd Nat → Items × Src} {f : Gpr → Src → X86.Instr} {F : U64 → U64 → U64} (hd : d < 12)
    (ha : okO a = true) (hb : okO b = true) (hp : ∀ o, Second (p o) o) (hc : ∀ x y, F x y = F y x)
    (hf : ∀ (s : St) g o, Wr (f g (p o).2) s g (F (s.gpr.get g) ((p o).2.val s.gpr)) fun _ => True) :
    Sets C (comm d a b p f) s (may d) fun t => rg t d = F (ov s a) (ov s b) := by
  rw [comm]
  split
  · rw [hc]; exact two_sets hd ha (hp a) fun s g => hf s g a
  · exact two_sets hd hb (hp b) fun s g => hf s g b

theorem cut (n : Nat) : n % 64 % 2 ^ 8 % 64 = n % 64 := by omega

theorem shift_sets {d : Nat} {op : ShiftOp} (ho : op = .shl ∨ op = .shr ∨ op = .sar) :
    Sets C (shift op d a b) s (may d) fun t => rg t d = op.apply (ov s a) ((ov s b).toNat % 64) := by
  cases b with
  | reg n =>
    refine (put_sets _).after (by simp) fun t kt ⟨_, ht⟩ => ?_
    refine (put_sets _).after (by simp) fun u ku ⟨_, hu⟩ => ?_
    refine .wr1 (sh_wr ho) (by simp) fun w _ hw _ => hw.trans ?_
    rw [hu, kt.ov (one_scr (by simp)), count, ku.gpr _ (by simpa using (R_ne (g := .rcx) (by simp) d).symm), ht]
  | imm v =>
    refine (put_sets _).after (by simp) fun u ku ⟨_, hu⟩ => ?_
    refine .wr1 (sh_wr ho) (by simp) fun w _ hw _ => hw.trans ?_
    rw [hu, count]
    congr 1
    show v.toNat % 64 % 2 ^ 8 % 64 = _
    exact cut _

/-! ### Division -/

theorem div_sets (h0 : s.gpr.get .rdx = 0#64) (h : s.gpr.get .rcx ≠ 0#64) :
    Sets C [plain div] s [.rax, .rdx] fun t =>
      t.gpr.get .rax = s.gpr.get .rax / s.gpr.get .rcx ∧ t.gpr.get .rdx = s.gpr.get .rax % s.gpr.get .rcx :=
  Do.one (div_rg h0 h).ex

theorem core_sets (h : s.gpr.get .rcx ≠ 0#64) :
    Sets C (cp .rax .rdx ++ (movI .rdx 0 ++ [plain div])) s scr fun t =>
      t.gpr.get .rax = s.gpr.get .rdx / s.gpr.get .rcx ∧ t.gpr.get .rdx = s.gpr.get .rdx % s.gpr.get .rcx := by
  refine cp_sets.after (by simp) fun t kt ⟨_, ht⟩ => ?_
  refine (movI_sets 0).after (by simp) fun u ku ⟨_, hu⟩ => ?_
  have hc : u.gpr.get .rcx = s.gpr.get .rcx := (ku.gpr _ (by simp)).trans (kt.gpr _ (by simp))
  have ha : u.gpr.get .rax = s.gpr.get .rdx := (ku.gpr _ (by simp)).trans ht
  refine (div_sets hu (by rw [hc]; exact h)).imp (by simp) fun x _ hx => ?_
  rwa [hc, ha] at hx

theorem divide_sets : Sets C (divide a b) s scr fun t =>
    t.gpr.get .rax = ov s a / ov s b ∧ t.gpr.get .rdx = ov s a % ov s b := by
  rw [divide]
  refine (put_sets _).after (by simp) fun t kt ⟨_, ht⟩ => ?_
  refine (put_sets _).after (by simp) fun u ku ⟨_, hu⟩ => ?_
  refine (movI_sets 0).after (by simp) fun v kv ⟨_, hv⟩ => ?_
  have hc : v.gpr.get .rcx = ov s b := (kv.gpr _ (by simp)).trans ((ku.gpr _ (by simp)).trans ht)
  have hd : v.gpr.get .rdx = ov s a := (kv.gpr _ (by simp)).trans (hu.trans (kt.ov (one_scr (by simp)) a))
  refine .fl test_fl fun w hw hf => ?_
  rw [← hw] at hc hd hv hf
  refine Do.skip rfl (fun h => .nil ⟨.refl _, ?_⟩) fun h => ?_
  · have h0 : ov s b = 0#64 := by
      have h : w.flags.zf = true := h
      rw [hf, beq_iff_eq, hc, BitVec.and_self] at h; exact h
    show w.gpr.get .rax = _ ∧ w.gpr.get .rdx = _
    rw [hv, hd, h0]
    exact ⟨BitVec.udiv_zero.symm, BitVec.umod_zero.symm⟩
  · refine (core_sets ?_).imp (fun _ h => h) fun x _ hx => by rwa [hc, hd] at hx
    intro h0
    have h : w.flags.zf = false := h
    rw [hf, h0] at h; exact absurd h (by decide)

theorem quot_sets : Sets C (quot a b) s scr fun t =>
    t.gpr.get .rax = ov s a / ov s b ∧ t.gpr.get .rdx = ov s a % ov s b := by
  cases b with
  | reg n => exact divide_sets
  | imm v =>
    rw [quot]
    split
    · exact divide_sets
    rename_i h
    refine (movI_sets v).after (by simp) fun t kt ⟨_, ht⟩ => ?_
    refine (put_sets _).after (by simp) fun u ku ⟨_, hu⟩ => ?_
    refine (movI_sets 0).after (by simp) fun w kw ⟨_, hw⟩ => ?_
    have hc : w.gpr.get .rcx = v := (kw.gpr _ (by simp)).trans ((ku.gpr _ (by simp)).trans ht)
    have ha : w.gpr.get .rax = ov s a := (kw.gpr _ (by simp)).trans (hu.trans (kt.ov (one_scr (by simp)) a))
    refine (div_sets hw (by rw [hc]; exact h)).imp (by simp) fun x _ hx => ?_
    rwa [hc, ha] at hx

/-! ### Extension -/

theorem extW_sets {d : Nat} {sg : Bool} {w : IntWidth} (hw : w.bits ≤ 64) :
    Sets C (extW d sg w a) s (may d) fun t => rg t d = extend sg w.bits (ov s a) := by
  have h0 : 0 < w.bits := by cases w <;> decide
  have gen : Sets C (put (R d) a ++ [plain (sh .shl (R d) (.imm (BitVec.ofNat 8 (64 - w.bits)))),
      plain (sh (if sg then .sar else .shr) (R d) (.imm (BitVec.ofNat 8 (64 - w.bits))))]) s (may d)
      fun t => rg t d = extend sg w.bits (ov s a) := by
    refine (put_sets _).after (by simp) fun t kt ⟨_, ht⟩ => ?_
    refine .wr (sh_wr (by simp)) (by simp) fun u _ hu _ => ?_
    refine .wr1 (sh_wr (by cases sg <;> simp)) (by simp) fun v _ hv _ => hv.trans ?_
    have hk : (BitVec.ofNat 8 (64 - w.bits)).toNat % 64 = 64 - w.bits := by
      rw [BitVec.toNat_ofNat]; omega
    rw [hu, ht]
    simp only [count, hk]
    rw [shl_min _ _ (by omega)]
    exact ext_shift sg _ _ h0 hw
  cases sg with
  | true => exact gen
  | false =>
    cases w with
    | i32 =>
      refine (reg_sets a).after (by simp) fun t kt ⟨_, ht⟩ => ?_
      refine .wr1 mov32_wr (by simp) fun u _ hu _ => hu.trans ?_
      rw [ht]; rfl
    | _ => exact gen

theorem low_half (x : U64) : extend false IntWidth.i32.bits x = x &&& 0xffffffff#64 := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [extend, IntWidth.bits, BitVec.toNat_setWidth, Bool.false_eq_true, ite_false]
  omega

theorem conj_sets {d : Nat} (hd : d < 12) (ha : okO a = true) (hb : okO b = true) :
    Sets C (conj d a b) s (may d) fun t => rg t d = ov s a &&& ov s b := by
  rw [conj]
  split
  · rename_i e; subst e
    exact (extW_sets (by decide)).imp (fun _ h => h) fun _ _ h => h.trans (low_half _)
  split
  · rename_i e; subst e
    exact (extW_sets (by decide)).imp (fun _ h => h) fun _ _ h => (h.trans (low_half _)).trans (BitVec.and_comm ..)
  · exact comm_sets hd ha hb src_second BitVec.and_comm fun _ _ _ => alu_wr

theorem bin_sets {d : Nat} {op : BinOp} (hd : d < 12) (ha : okO a = true) (hb : okO b = true) :
    Sets C (bin d op a b) s (may d) fun t => rg t d = op.eval (ov s a) (ov s b) := by
  have q : ∀ {g}, Sets C (quot a b ++ cp (R d) g) s (may d) fun t => ∃ u : St, (u.gpr.get .rax = ov s a / ov s b ∧
      u.gpr.get .rdx = ov s a % ov s b) ∧ rg t d = u.gpr.get g := fun {g} =>
    quot_sets.after scr_may fun t _ ht => cp_sets.imp (by simp) fun u _ hu => ⟨t, ht, hu.2⟩
  cases op with
  | add => exact comm_sets hd ha hb src_second BitVec.add_comm fun _ _ _ => alu_wr
  | sub => exact two_sets hd hb (src_second b) fun _ _ => alu_wr
  | mul => exact comm_sets hd ha hb srcR_second BitVec.mul_comm fun _ _ _ => imul_wr
  | udiv => exact q.imp (fun _ h => h) fun t _ ⟨u, h, e⟩ => e.trans h.1
  | urem => exact q.imp (fun _ h => h) fun t _ ⟨u, h, e⟩ => e.trans h.2
  | and_ => exact conj_sets hd ha hb
  | or_ => exact comm_sets hd ha hb src_second BitVec.or_comm fun _ _ _ => alu_wr
  | xor => exact comm_sets hd ha hb src_second BitVec.xor_comm fun _ _ _ => alu_wr
  | shl => exact (shift_sets (by simp)).imp (fun _ h => h) fun t _ h => h.trans (shl_min _ _ (Nat.mod_lt _ (by omega)))
  | lshr => exact shift_sets (by simp)
  | ashr => exact shift_sets (by simp)

/-! ## Comparisons -/

theorem cmp_sets (c : Mach.Cond Nat) : Sets C (cmp c) s [.rax, .rcx] fun t =>
    (code c.op).1.holds t.flags = c.op.eval (ov s c.a) (ov s c.b) ∧
      (code c.op).2.holds t.flags = !c.op.eval (ov s c.a) (ov s c.b) := by
  refine (reg_sets _).after (by simp) fun t kt ⟨_, ht⟩ => ?_
  refine ((src_second c.b).sets C t).after (by simp) fun u ku ⟨_, hu⟩ => ?_
  refine .fl cmp_fl fun w _ ⟨f0, hf⟩ => .nil ?_
  rw [hf, hu, reg_keep (by simp) (by simp) ku, ht, kt.ov (one_scr (by simp))]
  exact code_holds ..

theorem choose_sets {d : Nat} {c : Insn.Cond × Insn.Cond} (hd : d < 12) (ha : okO a = true)
    (hc : c.2.holds s.flags = !c.1.holds s.flags) :
    Sets C (choose d c a b) s (may d) fun t => rg t d = if c.1.holds s.flags then ov s a else ov s b := by
  rw [choose]
  split
  · rename_i e
    refine (reg_sets _).after (by simp) fun t kt ⟨ft, ht⟩ => ?_
    refine .wr1 cmov_wr (by simp) fun u _ hu _ => hu.trans ?_
    rw [ft, hc, ht, show t.gpr.get (R d) = s.gpr.get (R d) from kt.rg (one_scr (by simp)) d, e]
    cases c.1.holds s.flags <;> rfl
  · rename_i e
    refine (reg_sets _).after (by simp) fun t kt ⟨ft, ht⟩ => ?_
    refine (put_sets _).after (by simp) fun u ku ⟨fu, hu⟩ => ?_
    refine .wr1 cmov_wr (by simp) fun w _ hw _ => hw.trans ?_
    have : u.gpr.get (reg .rcx a).2 = ov s a := by
      rw [← ht]
      cases a with
      | reg n => exact ku.gpr _ (nmem fun q => e (by rw [R_inj (of_decide_eq_true ha) hd q]))
      | imm v => exact ku.gpr _ (nmem (R_ne (g := .rcx) (by simp) d).symm)
    rw [fu, ft, this, hu, kt.ov (one_scr (by simp))]

/-! ## Counting -/

theorem pop_sets {w : Option Length} {d : Nat} : Sets C (ins w (.set d (.pop a))) s (may d) fun t => rg t d = BitVec.ofNat 64 (ones (ov s a)) := by
  refine (reg_sets _).after (by simp) fun t kt ⟨_, ht⟩ => ?_
  refine .wr1 popcnt_wr (by simp) fun u _ hu _ => hu.trans ?_
  rw [ht, ones_eq]

/-! ## Addresses -/

/-- The address is `b + o`. -/
def Means (s : St) (a : Address) (p : U64) : Prop := ∃ b x d, a = adr b x d ∧ adrOf s.gpr b x d = p

theorem address_sets {b : Nat} (o : Off Nat) (ok : okF o = true) : Sets C (address b o).1 s [.rcx] fun t =>
    Means t (address b o).2 (rg s b + off s o) := by
  cases o with
  | idx i k d =>
    simp only [okF, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine .nil ⟨_, _, _, rfl, ?_⟩
    have : (scale k).shift = k := by
      have := ok.1.2
      match k with
      | 0 | 1 | 2 | 3 => rfl
      | k + 4 => omega
    rw [adrOf]
    simp only [this, BitVec.add_assoc]
    rfl
  | opd o =>
  cases o with
  | reg n => exact .nil ⟨_, _, _, rfl, (BitVec.add_zero _).trans (congrArg _ (BitVec.shiftLeft_zero _))⟩
  | imm v =>
    rw [address]
    split
    · exact .nil ⟨_, _, _, rfl, by rw [adrOf]; simp only [BitVec.add_zero]; rfl⟩
    · refine (movI_sets v).imp (fun _ h => h) fun t kt ⟨_, ht⟩ => ⟨_, _, _, rfl, ?_⟩
      rw [adrOf]
      show t.gpr.get (R b) + t.gpr.get .rcx <<< 0 + 0#64 = _
      rw [ht, BitVec.add_zero, BitVec.shiftLeft_zero, show t.gpr.get (R b) = s.gpr.get (R b) from kt.rg (one_scr (by simp)) b]; rfl

end X86Lower
