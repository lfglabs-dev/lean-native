import X86Lower.Base

/-! # What each instruction does

Each rule names the registers that change. All others, memory and the direction flag stay. -/

namespace X86Lower

open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem Kernels

/-- Only the registers `gs` and `vs`, the masks and the flags without DF differ. -/
structure Keep (gs : List Gpr) (vs : List VReg) (s t : St) : Prop where
  gpr : ∀ g, g ∉ gs → t.gpr.get g = s.gpr.get g
  vec : ∀ v, v ∉ vs → t.vec.get v = s.vec.get v
  df : t.flags.df = s.flags.df
  mem : t.mem = s.mem

variable {gs hs : List Gpr} {vs ws : List VReg} {s t u : St} {d g : Gpr} {Q : St → Prop}

theorem Keep.refl (s : St) : Keep gs vs s s := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem Keep.trans (h : Keep gs vs s t) (k : Keep gs vs t u) : Keep gs vs s u :=
  ⟨fun g m => (k.gpr g m).trans (h.gpr g m), fun g m => (k.vec g m).trans (h.vec g m), k.df.trans h.df,
    k.mem.trans h.mem⟩

theorem Keep.weaken (h : Keep gs vs s t) (a : ∀ g ∈ gs, g ∈ hs) (b : ∀ v ∈ vs, v ∈ ws) : Keep hs ws s t :=
  ⟨fun g m => h.gpr g fun x => m (a g x), fun g m => h.vec g fun x => m (b g x), h.df, h.mem⟩

/-- One register written. -/
def upd (s : St) (g : Gpr) (v : U64) (f : Flags) : St := { s with gpr := s.gpr.set g v, flags := f }

theorem upd_get {v f} : (upd s g v f).gpr.get g = v := by simp [upd, Table.get_set']

theorem upd_keep {v f} (h : f.df = s.flags.df) : Keep [g] [] s (upd s g v f) :=
  ⟨fun g' m => by simp only [List.mem_singleton] at m; simp [upd, Table.get_set', m], fun _ _ => rfl, h, rfl⟩

/-- The instruction writes `v` to `g`; the new flags `f` have `F f`. -/
def Wr (i : X86.Instr) (s : St) (g : Gpr) (v : U64) (F : Flags → Prop) : Prop :=
  Rg i s fun t => Keep [g] [] s t ∧ t.gpr.get g = v ∧ F t.flags

theorem Wr.of {i : X86.Instr} {v : U64} {F : Flags → Prop}
    (h : ∀ (e : WpEnv) (x : InstrState) (a : IntRegs) Q, a.gpr = s.gpr → a.flags = s.flags →
      (∀ f : Flags, f.df = a.flags.df → F f → Q { a.set g v with flags := f } x.mem) → e.Computes i a x Q) :
    Wr i s g v F := fun e x _ hx =>
  .ofInt (h e x _ _ rfl rfl fun f h3 h4 => ⟨upd s g v f, rfl, hx, hx ▸ rfl, upd_keep h3, upd_get, h4⟩)

/-! ## Moves -/

def r64 (g : Gpr) : RegMemImm .b64 := .reg (.low g)

def movRR (d g : Gpr) : X86.Instr := .move (.mov .b64 (.reg (.low d) (r64 g)))
def movI32 (d : Gpr) (v : BitVec 32) : X86.Instr := .move (.mov .b32 (.reg (.low d) (.imm v)))
def movI64 (d : Gpr) (v : U64) : X86.Instr := .move (.mov .b64 (.reg (.low d) (.imm v)))

theorem zext_self64 (v : U64) : Bits.zext 64 v = v := by simp [Bits.zext]

theorem movRR_wr : Wr (movRR d g) s d (s.gpr.get g) (· = s.flags) := by
  refine .of fun e x a Q h1 h2 k => ?_
  rw [← h1] at k
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ rfl h2⟩

theorem movI64_wr {v : U64} : Wr (movI64 d v) s d v (· = s.flags) := by
  refine .of fun e x a Q h1 h2 k => ?_
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ rfl h2⟩

theorem movI32_wr {v : BitVec 32} : Wr (movI32 d v) s d (v.setWidth 64) (· = s.flags) := by
  refine .of fun e x a Q h1 h2 k => ?_
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ rfl h2⟩

/-! ## Arithmetic -/

/-- A register or a constant. -/
inductive Src
  | r (g : Gpr)
  | i (v : U64)

def Src.op : Src → RegMemImm .b64
  | .r g => r64 g
  | .i v => .imm v

def Src.val (t : Table Gpr U64) : Src → U64
  | .r g => t.get g
  | .i v => v

def alu (op : AluOp) (d : Gpr) (b : Src) : X86.Instr := .arithmetic (.alu op .b64 (.inPlace (.reg (.low d) b.op)) .set)

theorem undefine_df {w : WpEnv} {r : Regs} {x : InstrState} {n operands fl} {c : ChipResult}
    {R : Unit → Regs → InstrState → Prop} (k : ∀ f : Flags, f.df = r.flags.df → R () { r with flags := f } x) :
    w.Runs (Sem.undefine c (n := n) operands fl) r x R := by
  have keep : ∀ (f : Flags) l b, (f.set b l).df = f.df := by intro f l b; cases l <;> rfl
  refine .bind ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine .bind (.done rfl (.bind (.done rfl ?_)))
    generalize Flags.ofBits _ = own
    induction fl generalizing r with
    | nil => exact k _ rfl
    | cons _ _ ih => exact ih (r := { r with flags := _ }) fun f h => k f (h.trans (keep ..))
  · show w.Runs (Sem.forM _ fl) r x R
    induction fl generalizing r with
    | nil => exact k _ rfl
    | cons _ _ ih => exact ⟨trivial, fun _ _ => ih (r := { r with flags := _ }) fun f h => k f (h.trans (keep ..))⟩

theorem alu_wr {op : AluOp} {b : Src} : Wr (alu op d b) s d (op.apply (s.gpr.get d) (b.val s.gpr)) fun _ => True := by
  refine .of fun e x a Q h1 h2 k => ?_
  rw [← h1] at k
  rintro r _ rfl
  cases op <;> cases b
  case add.r | sub.r | add.i | sub.i => exact ⟨rfl, _, rfl, k _ (by rfl) trivial⟩
  all_goals
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · exact ⟨rfl, _, rfl, k _ (by rfl) trivial⟩
    · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ (by rfl) trivial⟩⟩

def imul (d g : Gpr) : X86.Instr := .arithmetic (.imul .b64 (.inPlace d) (.reg (.low g)) .set)

theorem imul_wr : Wr (imul d g) s d (s.gpr.get d * s.gpr.get g) fun _ => True := by
  refine .of fun e x a Q h1 h2 k => ?_
  rw [← h1] at k
  rintro r _ rfl
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.bind (.done rfl
    (undefine_df fun _ h => ?_))))))))
  simp only [← low_product] at k
  exact ⟨rfl, _, rfl, k _ h trivial⟩

/-- SHL, SHR or SAR; the count is a constant or CL. -/
def sh (op : ShiftOp) (d : Gpr) (c : ShiftCount) : X86.Instr := .shift (.shift op .b64 (.inPlace (.reg (.low d))) c .set)

def count (t : Table Gpr U64) : ShiftCount → Nat
  | .cl => (t.get .rcx).toNat % 64
  | .imm k => k.toNat % 64

theorem runs_same {w : WpEnv} {α : Type} {m : Sem α} {r : Regs} {x : InstrState} {R} {a : α}
    (h : m w.env r = .ret (a, r)) (k : R a r x) : w.Runs m r x R := .done h k

/-- Writing a change of flags keeps DF, if its exact part does. -/
theorem change_df {w : WpEnv} {c : FlagChange} {r : Regs} {x : InstrState} {R : Unit → Regs → InstrState → Prop}
    (h : ∀ f, (match c with | .exact g => g f | .leaving g _ _ _ => g f).df = f.df)
    (k : ∀ f : Flags, f.df = r.flags.df → R () { r with flags := f } x) : w.Runs c.write r x R := by
  cases c with
  | exact g => exact .done rfl (k _ (h _))
  | leaving g => exact .bind (.done rfl (undefine_df fun f e => k f (e.trans (h _))))

theorem quirk_any {w : WpEnv} {q : Quirk} {r : Regs} {x : InstrState} {R : Bool → Regs → InstrState → Prop}
    (k : ∀ b, R b r x) : w.Runs (quirk q) r x R := by
  refine .bind (.done rfl ?_)
  dsimp only
  cases q.liftedBy with
  | none => exact .done rfl (k _)
  | some d => exact .bind ⟨trivial, fun b _ => .done rfl (k _)⟩

theorem loose_any {w : WpEnv} {op : ShiftOp} {n c : Nat} {r : Regs} {x : InstrState} {R : Bool → Regs → InstrState → Prop}
    (k : ∀ b, R b r x) : w.Runs (op.loose n c) r x R := by
  cases op
  case rol | ror => exact .done rfl (k _)
  case sar => exact ⟨trivial, fun b _ => k b⟩
  all_goals exact .bind (quirk_any fun b => .done rfl (k _))

theorem shiftFlags_df {u : ChipResult} {n : Nat} (a x : Bits n) (k c b1 b2) (f : Flags) :
    (match shiftFlags u a x k c b1 b2 with | .exact g => g f | .leaving g _ _ _ => g f).df = f.df := rfl

theorem count_cl (v : BitVec 64) : ((v.setWidth 8).extractLsb' 0 6).toNat = v.toNat % 64 := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]; omega

theorem count_imm (v : BitVec 8) : (v.extractLsb' 0 6).toNat = v.toNat % 64 := by
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem sh_wr {op : ShiftOp} {c : ShiftCount} (ho : op = .shl ∨ op = .shr ∨ op = .sar) :
    Wr (sh op d c) s d (op.apply (s.gpr.get d) (count s.gpr c)) fun _ => True := by
  refine .of fun e x a Q h1 h2 k => ?_
  rw [← h1] at k
  rintro r _ rfl
  refine .bind (.done rfl ?_)
  refine .bind (.done (a := count r.gpr c) (r' := r) ?_ ?_)
  · cases c
    · refine congrArg (fun n => Prog.ret (n, r)) ?_
      exact count_cl _
    · refine congrArg (fun n => Prog.ret (n, r)) ?_
      exact count_imm _
  refine .bind (.done (a := ()) (r' := r) (when_done rfl) ?_)
  refine .bind (.done rfl ?_)
  refine .when (fun _ => ?_) fun _ => ⟨rfl, _, rfl, k _ (by rfl) trivial⟩
  refine .bind (loose_any fun b => change_df (fun f => ?_) fun f h => ⟨rfl, _, rfl, k _ h trivial⟩)
  rcases ho with rfl | rfl | rfl <;> rfl

def testRR (a b : Gpr) : X86.Instr := .arithmetic (.test .b64 (.reg (.low a)) (.reg (.low b)))
def cmpR (a : Gpr) (b : Src) : X86.Instr := .arithmetic (.cmp .b64 (.reg (.low a) b.op))

/-- Only the flags change. -/
def Fl (i : X86.Instr) (s : St) (F : Flags → Prop) : Prop :=
  Rg i s fun t => Keep [] [] s t ∧ t.gpr = s.gpr ∧ F t.flags

theorem Fl.of {i : X86.Instr} {F : Flags → Prop}
    (h : ∀ (e : WpEnv) (x : InstrState) (a : IntRegs) Q, a.gpr = s.gpr → a.flags = s.flags →
      (∀ f : Flags, f.df = a.flags.df → F f → Q { a with flags := f } x.mem) → e.Computes i a x Q) :
    Fl i s F := fun e x _ hx =>
  .ofInt (h e x _ _ rfl rfl fun f h3 h4 => ⟨{ s with flags := f }, rfl, hx, hx ▸ rfl,
    ⟨fun _ _ => rfl, fun _ _ => rfl, h3, rfl⟩, rfl, h4⟩)

theorem cmp_fl {b : Src} : Fl (cmpR g b) s (fun f => ∃ f0, f = compareFlags (s.gpr.get g) (b.val s.gpr) f0) := by
  refine .of fun e x a Q h1 h2 k => ?_
  rw [← h1] at k
  rintro r _ rfl
  cases b <;> exact ⟨rfl, _, rfl, k _ (by rfl) (by exact ⟨_, rfl⟩)⟩

theorem test_fl {a b : Gpr} : Fl (testRR a b) s (fun f => f.zf = (s.gpr.get a &&& s.gpr.get b == 0#64)) := by
  refine .of fun e x a' Q h1 h2 k => ?_
  rw [← h1] at k
  rintro r _ rfl
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _ (by rfl) (by rfl)⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ (by rfl) (by rfl)⟩⟩

def cmov (c : Insn.Cond) (d g : Gpr) : X86.Instr := .move (.cmovcc c .b64 (.inPlace d) (.reg (.low g)))

theorem cmov_wr {c : Insn.Cond} :
    Wr (cmov c d g) s d (if c.holds s.flags then s.gpr.get g else s.gpr.get d) (· = s.flags) := by
  refine .of fun e x a Q h1 h2 k => ?_
  rw [← h1, ← h2] at k
  rintro r _ rfl
  refine .bind (.done rfl ?_)
  have h : (intRegs r.user).flags = r.flags := rfl
  rw [h] at k
  refine .bind (.done rfl ?_)
  dsimp only
  cases hc : c.holds r.flags
  · rw [hc] at k
    refine .bind ⟨trivial, fun skip _ => ?_⟩
    cases skip <;> exact ⟨rfl, _, rfl, k _ rfl rfl⟩
  · rw [hc] at k
    exact ⟨rfl, _, rfl, k _ rfl rfl⟩

/-- MOVZX and MOVSX between registers, and MOVSXD. -/
def ext (sg : Sign) (w : Size32Down) (d g : Gpr) : X86.Instr := .move (.extend sg .b64 d w (.reg (.low g)))

theorem ext_wr {sg : Sign} {w : Size32Down} :
    Wr (ext sg w d g) s d (sg.extend 64 (Bits.zext w.size.bits (s.gpr.get g))) (· = s.flags) := by
  refine .of fun e x a Q h1 h2 k => ?_
  rw [← h1] at k
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ rfl h2⟩

def mov32 (d g : Gpr) : X86.Instr := .move (.mov .b32 (.reg (.low d) (.reg (.low g))))

theorem mov32_wr : Wr (mov32 d g) s d (((s.gpr.get g).setWidth 32).setWidth 64) (· = s.flags) := by
  refine .of fun e x a Q h1 h2 k => ?_
  rw [← h1] at k
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ rfl h2⟩

def popcnt (d g : Gpr) : X86.Instr := .bitOps (.popcnt .b64 d (.reg (.low g)) .set)

theorem popcnt_wr : Wr (popcnt d g) s d (BitVec.ofNat 64 (Bits.onePositions (s.gpr.get g)).length) fun _ => True := by
  refine .of fun e x a Q h1 h2 k => ?_
  rw [← h1] at k
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ (by rfl) trivial⟩

/-- RDX:RAX divided by RCX. -/
def div : X86.Instr := .arithmetic (.div .unsigned .b64 (.reg (.low .rcx)) .set)

theorem zero_append (p : BitVec 64) : (0#64 ++ p : BitVec 128).setWidth 129 = p.setWidth 129 := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_setWidth]; simp

theorem div_wide (p q : BitVec 64) :
    (p.setWidth 129 / q.setWidth 129).setWidth 64 = p / q ∧ (p.setWidth 129 % q.setWidth 129).setWidth 64 = p % q ∧
      Sign.overflows .unsigned 64 (p.setWidth 129 / q.setWidth 129) = false := by
  have hp := p.isLt
  have hq := q.isLt
  have small : p.toNat / q.toNat ≤ p.toNat := Nat.div_le_self ..
  have small' : p.toNat % q.toNat ≤ p.toNat := Nat.mod_le ..
  have quotient : (p.setWidth 129 / q.setWidth 129).setWidth 64 = p / q := by
    refine BitVec.eq_of_toNat_eq ?_
    simp only [BitVec.toNat_setWidth, BitVec.toNat_udiv]
    rw [Nat.mod_eq_of_lt (show p.toNat < 2 ^ 129 by omega), Nat.mod_eq_of_lt (show q.toNat < 2 ^ 129 by omega)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small hp)
  refine ⟨quotient, ?_, bne_eq_false_iff_eq.2 (BitVec.eq_of_toNat_eq ?_)⟩
  · refine BitVec.eq_of_toNat_eq ?_
    simp only [BitVec.toNat_setWidth, BitVec.toNat_umod]
    rw [Nat.mod_eq_of_lt (show p.toNat < 2 ^ 129 by omega), Nat.mod_eq_of_lt (show q.toNat < 2 ^ 129 by omega)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small' hp)
  · show (BitVec.setWidth 129 (BitVec.setWidth 64 _)).toNat = _
    rw [quotient]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_udiv]
    rw [Nat.mod_eq_of_lt (show p.toNat < 2 ^ 129 by omega), Nat.mod_eq_of_lt (show q.toNat < 2 ^ 129 by omega)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by omega))

theorem div_rg (h0 : s.gpr.get .rdx = 0#64) (h : s.gpr.get .rcx ≠ 0#64) :
    Rg div s fun t => Keep [.rax, .rdx] [] s t ∧ t.gpr.get .rax = s.gpr.get .rax / s.gpr.get .rcx ∧
      t.gpr.get .rdx = s.gpr.get .rax % s.gpr.get .rcx := by
  intro e x next hx
  have hb : 0 < (s.gpr.get .rcx).toNat := Nat.pos_of_ne_zero fun h' => h (BitVec.eq_of_toNat_eq h')
  refine .ofInt (Q := fun b m' => ∃ t : St, b = t.at next ∧ m' = t.mem ∧ t.mem = s.mem ∧ Keep [.rax, .rdx] [] s t ∧
    t.gpr.get .rax = s.gpr.get .rax / s.gpr.get .rcx ∧ t.gpr.get .rdx = s.gpr.get .rax % s.gpr.get .rcx) ?_
  generalize ha : (s.at next).int = a
  have h1 : a.gpr = s.gpr := ha ▸ rfl
  have k : ∀ f : Flags, f.df = a.flags.df → ∃ t : St, ({ s.at next with int :=
      { (a.set .rax (a.gpr.get .rax / a.gpr.get .rcx)).set .rdx (a.gpr.get .rax % a.gpr.get .rcx) with flags := f } } : Vec.Registers) =
      t.at next ∧ x.mem = t.mem ∧ t.mem = s.mem ∧ Keep [.rax, .rdx] [] s t ∧
      t.gpr.get .rax = s.gpr.get .rax / s.gpr.get .rcx ∧ t.gpr.get .rdx = s.gpr.get .rax % s.gpr.get .rcx := by
    intro f hf
    refine ⟨{ s with gpr := (s.gpr.set .rax (s.gpr.get .rax / s.gpr.get .rcx)).set .rdx (s.gpr.get .rax % s.gpr.get .rcx), flags := f },
      by rw [h1]; subst ha; rfl, hx, rfl, ⟨fun g m => ?_, fun _ _ => rfl, by subst ha; exact hf, rfl⟩, ?_, ?_⟩ <;>
      simp_all [Table.get_set']
  rw [← h1] at h0 h hb
  generalize ha' : a.gpr.get .rax = p at k
  generalize hb' : a.gpr.get .rcx = q at k h hb
  obtain ⟨quotient, remainder, fits⟩ := div_wide p q
  have wide : Bits.zext 129 (a.gpr.get .rdx ++ a.gpr.get .rax) = BitVec.setWidth 129 p := by
    rw [h0, ha']; exact zero_append p
  have wide' : Bits.zext 129 (a.gpr.get .rcx) = BitVec.setWidth 129 q := by rw [hb']; rfl
  have zero : ((a.gpr.get .rcx).toNat == 0) = false := by
    rw [hb']; exact beq_eq_false_iff_ne.2 (Nat.ne_of_gt hb)
  rw [← quotient, ← remainder, ← wide, ← wide'] at k
  rw [← wide, ← wide'] at fits
  rintro r _ rfl
  refine .bind (.done rfl ?_)
  exact .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.done (when_false (Bool.or_eq_false_iff.2 ⟨zero, fits⟩))
    (.bind (.done rfl (.bind (.done rfl (undefine_df fun f hf => ⟨rfl, _, rfl, k f hf⟩))))))))))))

end X86Lower
