import X86Lower.Forms
import X86Lower.Search

/-!
# The list of forms is complete
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

def All (is : Items) : Prop := ∀ i ∈ is, Listed i

variable {is js : Items} {i : Item} {d g : Gpr} {L : Length} {k : Nat}

theorem All.nil : All [] := fun _ h => nomatch h
theorem All.cons (h : Listed i) (t : All is) : All (i :: is) := List.forall_mem_cons.2 ⟨h, t⟩
theorem All.one (h : Listed i) : All [i] := .cons h .nil
theorem All.append (h : All is) (t : All js) : All (is ++ js) := List.forall_mem_append.2 ⟨h, t⟩

/-! ## Operands -/

theorem R_word (n : Nat) : R n ∈ words := by unfold R; split <;> decide

theorem V_high {n : Nat} (h : n ≤ 15) : high (V n) = true := by
  have : ∀ n ≤ 15, high (V n) = true := by decide
  exact this n h

theorem okV_high {n : Nat} (h : okV n = true) : high (V n) = true := V_high (by simp [okV] at h; omega)

theorem word_mem {f : Form} (h : f ∈ wordForms) : f ∈ forms :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem vec_mem (L : Length) {f : Form} (h : f ∈ vectorForms L) : f ∈ forms :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨L, by cases L <;> simp, h⟩)

/-- One instance of a form: the form, its operands, its place in the list, the side condition. -/
local macro "listed" f:term:max o:term:max h:term:max ok:term:max : term => `(⟨$f, $h, $o, $ok, rfl⟩)

theorem mem_words (h : g ∈ words) : words.contains g = true := List.contains_iff_mem.2 h

theorem movRR_listed (h : d ∈ words) (a : g ∈ words) : Listed (plain (movRR d g)) :=
  listed .movRR { d := d, a := g } (word_mem (by simp [wordForms])) (by simp [Form.ok, h, a])

theorem cp_all (h : d ∈ words) (a : g ∈ words) : All (cp d g) := by
  unfold cp; split
  · exact .nil
  · exact .one (movRR_listed h a)

theorem movI_all {v : U64} (h : d ∈ words) : All (movI d v) := by
  unfold movI; split
  · exact .one (listed .movI32 { d := d, v := v } (word_mem (by simp [wordForms])) (by simp [Form.ok, h]))
  · exact .one (listed .movI64 { d := d, v := v } (word_mem (by simp [wordForms])) (by simp [Form.ok, h]))

theorem put_all {a : Opd Nat} (h : d ∈ words) : All (put d a) := by
  cases a with
  | reg n => exact cp_all h (R_word n)
  | imm v => exact movI_all h

theorem reg_all {a : Opd Nat} (h : g ∈ words) : All (reg g a).1 ∧ (reg g a).2 ∈ words := by
  cases a with
  | reg n => exact ⟨.nil, R_word n⟩
  | imm v => exact ⟨movI_all h, h⟩

/-- A second operand that the forms have. -/
def Fits : Src → Prop
  | .r g => g ∈ words
  | .i v => small v = true

theorem src_all {a : Opd Nat} (h : g ∈ words) : All (src g a).1 ∧ Fits (src g a).2 := by
  cases a with
  | reg n => exact ⟨.nil, R_word n⟩
  | imm v =>
    unfold src; dsimp only; split
    · next s => exact ⟨.nil, s⟩
    · exact ⟨movI_all h, h⟩

theorem srcR_all {a : Opd Nat} : All (srcR a).1 ∧ Fits (srcR a).2 := reg_all (by decide)

/-! ## Operations -/

theorem alu_listed {f : AluOp} {b : Src} (h : d ∈ words) (hb : Fits b) : Listed (plain (alu f d b)) := by
  cases b with
  | r g =>
    exact listed (.alu f false) { d := d, a := g } (word_mem (by cases f <;> simp [wordForms]))
      (by simp [Form.ok, Ops.okSrc, h, show g ∈ words from hb])
  | i v =>
    exact listed (.alu f true) { d := d, v := v } (word_mem (by cases f <;> simp [wordForms]))
      (by simp [Form.ok, Ops.okSrc, h, show small v = true from hb])

theorem cmp_listed {b : Src} (h : d ∈ words) (hb : Fits b) : Listed (plain (cmpR d b)) := by
  cases b with
  | r g =>
    exact listed (.cmp false) { d := d, a := g } (word_mem (by simp [wordForms]))
      (by simp [Form.ok, Ops.okSrc, h, show g ∈ words from hb])
  | i v =>
    exact listed (.cmp true) { d := d, v := v } (word_mem (by simp [wordForms]))
      (by simp [Form.ok, Ops.okSrc, h, show small v = true from hb])

theorem imul_listed (h : d ∈ words) (a : g ∈ words) : Listed (plain (imul d g)) :=
  listed .imul { d := d, a := g } (word_mem (by simp [wordForms])) (by simp [Form.ok, h, a])

theorem imulS_listed {b : Src} (h : d ∈ words) (hb : Fits b) : Listed (plain (imulS d b)) := by
  cases b with
  | r g => exact imul_listed h hb
  | i v => exact imul_listed h h

theorem two_all {n : Nat} {a b : Opd Nat} {p : Items × Src} {f : Gpr → Src → X86.Instr} (hp : All p.1 ∧ Fits p.2)
    (hf : ∀ g ∈ words, Listed (plain (f g p.2))) : All (two n a b p f) := by
  have g : (if b = .reg n ∧ a ≠ .reg n then Gpr.rax else R n) ∈ words := by
    split
    · decide
    · exact R_word n
  exact .append hp.1 (.append (put_all g) (.cons (hf _ g) (cp_all (R_word n) g)))

theorem comm_all {n : Nat} {a b : Opd Nat} {p : Opd Nat → Items × Src} {f : Gpr → Src → X86.Instr}
    (hp : ∀ o, All (p o).1 ∧ Fits (p o).2) (hf : ∀ g ∈ words, ∀ s, Fits s → Listed (plain (f g s))) :
    All (comm n a b p f) := by
  unfold comm; split
  · exact two_all (hp a) fun g h => hf g h _ (hp a).2
  · exact two_all (hp b) fun g h => hf g h _ (hp b).2

theorem sh_listed {o : ShiftOp} (ho : o = .shl ∨ o = .shr ∨ o = .sar) (h : d ∈ words) {n : Nat} (hn : n < 64) :
    Listed (plain (sh o d (.imm (BitVec.ofNat 8 n)))) :=
  listed (.sh o false) { d := d, n := BitVec.ofNat 8 n }
    (word_mem (by rcases ho with rfl | rfl | rfl <;> simp [wordForms]))
    (by simp [Form.ok, h]; omega)

theorem shift_all {o : ShiftOp} (ho : o = .shl ∨ o = .shr ∨ o = .sar) {n : Nat} {a b : Opd Nat} :
    All (shift o n a b) := by
  cases b with
  | reg m =>
    exact .append (put_all (by decide)) (.append (put_all (R_word n)) (.one (listed (.sh o true) { d := R n }
      (word_mem (by rcases ho with rfl | rfl | rfl <;> simp [wordForms])) (by simp [Form.ok, R_word]))))
  | imm v => exact .append (put_all (R_word n)) (.one (sh_listed ho (R_word n) (Nat.mod_lt _ (by decide))))

theorem div_listed : Listed (plain div) := listed .div {} (word_mem (by simp [wordForms])) rfl
theorem over_listed {n : Nat} : Listed (over n) :=
  listed .jmp { v := BitVec.ofNat 64 n } (word_mem (by simp [wordForms])) rfl

theorem jcc_listed {c : Insn.Cond} {v : U64} (h : c ∈ conds) : Listed (plain (jcc c v)) :=
  listed (.jcc c) { v := v } (word_mem (by simp only [wordForms, List.mem_append, List.mem_flatMap]
                                           exact .inl (.inr ⟨c, h, by simp⟩))) rfl

theorem cmov_listed {c : Insn.Cond} (h : c ∈ conds) (hd : d ∈ words) (hg : g ∈ words) :
    Listed (enc [.cmov] (cmov c d g)) :=
  listed (.cmov c) { d := d, a := g }
    (word_mem (by simp only [wordForms, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨c, h, by simp⟩)))
    (by simp [Form.ok, hd, hg])

theorem divide_all {a b : Opd Nat} : All (divide a b) :=
  .append (put_all (by decide)) (.append (put_all (by decide)) (.append (movI_all (by decide))
    (.cons (listed .test {} (word_mem (by simp [wordForms])) rfl) (.cons (jcc_listed (by simp [conds]))
      (.append (cp_all (by decide) (by decide)) (.append (movI_all (by decide)) (.one div_listed)))))))

theorem quot_all {a b : Opd Nat} : All (quot a b) := by
  cases b with
  | reg n => exact divide_all
  | imm v =>
    unfold quot; split
    · exact divide_all
    · exact .append (movI_all (by decide)) (.append (put_all (by decide)) (.append (movI_all (by decide)) (.one div_listed)))

theorem extW_all {n : Nat} {s : Bool} {w : IntWidth} {a : Opd Nat} : All (extW n s w a) := by
  have r := reg_all (g := .rcx) (a := a) (by decide)
  have hw : 64 - w.bits < 64 := by cases w <;> decide
  unfold extW; split
  · exact .append r.1 (.one (listed .mov32 { d := R n, a := _ } (word_mem (by simp [wordForms]))
      (by simp [Form.ok, R_word, r.2])))
  · refine .append (put_all (R_word n)) (.cons (sh_listed (.inl rfl) (R_word n) hw) (.one (sh_listed ?_ (R_word n) hw)))
    split <;> simp

theorem bin_all {n : Nat} {op : BinOp} {a b : Opd Nat} : All (bin n op a b) := by
  have s := fun o => src_all (g := .rcx) (a := o) (by decide)
  cases op with
  | add | or_ | xor => exact comm_all s fun _ h _ => alu_listed h
  | and_ =>
    show All (conj n a b)
    unfold conj; split
    · exact extW_all
    split
    · exact extW_all
    · exact comm_all s fun _ h _ => alu_listed h
  | sub => exact two_all (s b) fun _ h => alu_listed h (s b).2
  | mul => exact comm_all (fun _ => srcR_all) fun _ h _ => imulS_listed h
  | udiv | urem => exact .append quot_all (cp_all (R_word n) (by decide))
  | shl => exact shift_all (.inl rfl)
  | lshr => exact shift_all (.inr (.inl rfl))
  | ashr => exact shift_all (.inr (.inr rfl))

theorem code_conds (op : CmpOp) : (code op).1 ∈ conds ∧ (code op).2 ∈ conds := by cases op <;> simp [code, conds]

theorem cmp_all {c : Mach.Cond Nat} : All (cmp c) :=
  have a := reg_all (g := .rax) (a := c.a) (by decide)
  have b := src_all (g := .rcx) (a := c.b) (by decide)
  .append a.1 (.append b.1 (.one (cmp_listed a.2 b.2)))

theorem choose_all {n : Nat} {op : CmpOp} {a b : Opd Nat} : All (choose n (code op) a b) := by
  unfold choose; split
  · have r := reg_all (g := .rcx) (a := b) (by decide)
    exact .append r.1 (.one (cmov_listed (code_conds op).2 (R_word n) r.2))
  · have r := reg_all (g := .rcx) (a := a) (by decide)
    exact .append r.1 (.append (put_all (R_word n)) (.one (cmov_listed (code_conds op).1 (R_word n) r.2)))

/-! ## Memory -/

theorem mem_indices (ix : Option Scale) : ix ∈ indices := by
  cases ix with
  | none => simp [indices]
  | some s => cases s <;> simp [indices]

/-- An address of the forms. -/
def Reachable (a : Address) : Prop := ∃ (o : Ops) (ix : Option Scale), o.okAddr ix = true ∧ a = o.addr ix

theorem address_all {b : Nat} {o : Off Nat} (h : okF o = true) : All (address b o).1 ∧ Reachable (address b o).2 := by
  have z : small 0#64 = true := by decide
  cases o with
  | idx i k d =>
    simp only [okF, Bool.and_eq_true] at h
    exact ⟨.nil, { b := R b, a := R i, v := d }, some (scale k), by simp [Ops.okAddr, R_word, h.2], rfl⟩
  | opd o =>
  cases o with
  | reg i => exact ⟨.nil, { b := R b, a := R i }, some .x1, by simp [Ops.okAddr, R_word, z], rfl⟩
  | imm v =>
    unfold address; dsimp only; split
    · next s => exact ⟨.nil, { b := R b, v := v }, none, by simp [Ops.okAddr, R_word, s], rfl⟩
    · exact ⟨movI_all (by decide), { b := R b, a := .rcx }, some .x1, by simp [Ops.okAddr, R_word, z, show Gpr.rcx ∈ words by decide], rfl⟩

theorem load_listed {w : IntWidth} {a : Address} (hw : okW w = true) (h : d ∈ words) (r : Reachable a) :
    Listed (plain (loadIns w d a)) := by
  obtain ⟨o, ix, ok, rfl⟩ := r
  refine listed (.load w ix) { o with d := d } (word_mem ?_) ?_
  · have i := mem_indices ix
    cases w <;> simp_all [wordForms, okW]
  · simp only [Form.ok, mem_words h, Bool.true_and]; exact ok

theorem store_listed {w : IntWidth} {a : Address} (hw : okW w = true) (h : d ∈ words) (r : Reachable a) :
    Listed (plain (storeReg (szOf w) a d)) := by
  obtain ⟨o, ix, ok, rfl⟩ := r
  refine listed (.store w ix) { o with d := d } (word_mem ?_) ?_
  · have i := mem_indices ix
    cases w <;> simp_all [wordForms, okW]
  · simp only [Form.ok, mem_words h, Bool.true_and]; exact ok

/-! ## Vectors -/

variable {x y z : VReg}

theorem okK_cases (h : okK k = true) : k = 32 ∨ k = 64 := by simpa [okK] using h

theorem vbin_listed {op : PackedOp} (h : .vbin L op k ∈ vectorForms L) (hx : high x = true) (hy : high y = true)
    (hz : high z = true) : Listed (enc (needB L op k) (vbinI L op k x y z)) :=
  listed (.vbin L op k) { x := x, y := y, z := z } (vec_mem L h) (by simp [Form.ok, hx, hy, hz])

theorem pred_mem (op : Test) : pred op ∈ predicates := by
  rcases op with (_ | _ | _ | _ | _ | _) | _ | _ <;> simp [pred, predicates]

theorem vcmp_listed {p : IntPredicate} (hk : okK k = true) (hp : p ∈ predicates) (hy : high y = true)
    (hz : high z = true) : Listed (vi L (vcmpI L p k y z)) := by
  refine listed (.vcmp L p k) { y := y, z := z } (vec_mem L ?_) (by simp [Form.ok, hy, hz])
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨k, by simpa using okK_cases hk, ?_⟩)
  exact List.mem_append_right _ (List.mem_map_of_mem hp)

theorem packed_mem {op : VBin} (hk : okK k = true) (h : (packed op).isSome = true) :
    .vbin L ((packed op).getD .pand) k ∈ vectorForms L := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨k, by simpa using okK_cases hk, ?_⟩)
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := (Form.vbin L · k)) ?_)))
  cases op <;> simp_all [packed, packedOps]

theorem vshift_listed {op : ShiftOp} {c : Nat} (hk : okK k = true) (ho : op ∈ [ShiftOp.shl, .shr, .sar]) (hx : high x = true)
    (hy : high y = true) (hc : c < k) : Listed (vi L (vshiftI L op k x y c)) := by
  have : c < 256 := by rcases okK_cases hk with rfl | rfl <;> omega
  have e : (BitVec.ofNat 8 c).toNat = c := Nat.mod_eq_of_lt this
  refine ⟨.vshift L op k, vec_mem L ?_, { x := x, y := y, n := BitVec.ofNat 8 c }, ?_, ?_⟩
  · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨k, by simpa using okK_cases hk, ?_⟩)
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := (Form.vshift L · k)) ho))
  · simp only [Form.ok, hx, hy, e, hc, decide_true, Bool.and_self]
  · simp only [Form.insn, e]; rfl

theorem valign_listed {n : Nat} (hx : high x = true) (hy : high y = true) (hz : high z = true) (hn : n < L.bits / 32) :
    Listed (vi L (valignI L x y z n)) := by
  have : n < 256 := Nat.lt_of_lt_of_le hn (by cases L <;> decide)
  have e : (BitVec.ofNat 8 n).toNat = n := Nat.mod_eq_of_lt this
  refine ⟨.valign L, vec_mem L (by simp [vectorForms]), { x := x, y := y, z := z, n := BitVec.ofNat 8 n }, ?_, ?_⟩
  · simp only [Form.ok, hx, hy, hz, e, hn, decide_true, Bool.and_self]
  · simp only [Form.insn, e]; rfl

theorem vset_all {n : Nat} {r : VRhs Nat} (hd : okV n = true) (h : okVR L r = true) : All (vset L n r) := by
  have d := okV_high hd
  have t : high T = true := by decide
  cases r with
  | mov a =>
    rw [vset]
    split
    · exact .nil
    exact .one (listed (.vmov L) { x := V n, y := V a } (vec_mem L (by simp [vectorForms]))
      (by simp [Form.ok, d, okV_high h]))
  | splat k a =>
    simp only [okVR, Bool.and_eq_true] at h
    have r := reg_all (g := .rcx) (a := a) (by decide)
    rw [vset]
    split
    · exact .one (vbin_listed (by simp [vectorForms, packedOps]) d d d)
    refine .append r.1 (.one (listed (.vsplat L k) { x := V n, d := _ } (vec_mem L ?_) (by simp [Form.ok, d, r.2])))
    rcases okK_cases h.1 with rfl | rfl <;> simp [vectorForms]
  | bin k op a b =>
    simp only [okVR, Bool.and_eq_true] at h
    exact .one (vbin_listed (packed_mem h.1.1.1 h.1.1.2) d (okV_high h.1.2) (okV_high h.2))
  | shift k op a c =>
    simp only [okVR, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .one (vshift_listed h.1.1.1 (by cases op <;> simp_all [shiftOp]) d (okV_high h.2) h.1.2)
  | cmp k op a b =>
    simp only [okVR, Bool.and_eq_true] at h
    refine .cons (vcmp_listed h.1.1 (pred_mem op) (okV_high h.1.2) (okV_high h.2))
      (.one (listed (.vfill L k) { x := V n } (vec_mem L ?_) (by simp [Form.ok, d])))
    rcases okK_cases h.1.1 with rfl | rfl <;> simp [vectorForms]
  | blend c a b =>
    simp only [okVR, Bool.and_eq_true] at h
    have hc := okV_high h.1.1
    exact .cons (vbin_listed (by simp [vectorForms, packedOps]) t (okV_high h.1.2) hc)
      (.cons (vbin_listed (by simp [vectorForms]) d hc (okV_high h.2))
        (.one (vbin_listed (by simp [vectorForms, packedOps]) d t d)))
  | sel k op a b u e =>
    simp only [okVR, Bool.and_eq_true] at h
    have one {o : PackedOp} (ho : o ∈ packedOps) : Listed (enc (needB L o k) (vbinI L o k (V n) (V a) (V b))) := by
      refine vbin_listed (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, by simpa using okK_cases h.1.1.1.1, ?_⟩))
        d (okV_high h.1.1.1.2) (okV_high h.1.1.2)
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (f := (Form.vbin L · k)) ho)))
    rw [vset]
    split
    · exact .one (one (by simp [packedOps]))
    split
    · exact .one (one (by simp [packedOps]))
    refine .cons (vcmp_listed h.1.1.1.1 (pred_mem op) (okV_high h.1.1.1.2) (okV_high h.1.1.2))
      (.one (listed (.vblend L k) { x := V n, y := V e, z := V u } (vec_mem L ?_)
        (by simp [Form.ok, d, okV_high h.1.2, okV_high h.2])))
    rcases okK_cases h.1.1.1.1 with rfl | rfl <;> simp [vectorForms]
  | gate k op x y o a b =>
    simp only [okVR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hk, ho⟩, hx⟩, hy⟩, ha⟩, hb⟩ := h
    have ho : (packed o).getD .pand ∈ packedOps := by cases o <;> simp [packed, packedOps]
    have hk' : k ∈ [32, 64] := by simpa using okK_cases hk
    have part {i : Form} (h : i ∈ [.vsplat L k, .vfill L k, .vblend L k, .vcompress L k] ++ packedOps.map (.vbin L · k) ++
        [ShiftOp.shl, .shr, .sar].map (.vshift L · k) ++ predicates.map (.vcmp L · k)) : i ∈ vectorForms L :=
      List.mem_append_right _ (List.mem_flatMap.2 ⟨k, hk', h⟩)
    refine .cons (vcmp_listed hk (pred_mem op) (okV_high hx) (okV_high hy)) ?_
    split
    · exact .one (listed (.vbinm L _ k) { x := V n, y := V a, z := V b } (vec_mem L (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨k, hk', List.mem_map_of_mem (f := (Form.vbinm L · k)) ho⟩)))) (by simp [Form.ok, d, okV_high ha, okV_high hb]))
    · refine .cons (vbin_listed (part ?_) (by decide) (okV_high ha) (okV_high hb))
        (.one (listed (.vblend L k) { x := V n, y := V a, z := T } (vec_mem L (part (by simp)))
          (by simp [Form.ok, d, okV_high ha]; decide)))
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (f := (Form.vbin L · k)) ho)))
  | ext m a b =>
    simp only [okVR, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .one (valign_listed d (okV_high h.1.2) (okV_high h.2) (by
      have := h.1.1.2; cases L <;> simp only [Length.bits] at this ⊢ <;> omega))
  | compress k c a =>
    simp only [okVR, Bool.and_eq_true] at h
    refine .cons (vcmp_listed h.1.1 (by simp [predicates]) (okV_high h.1.2) (okV_high h.1.2))
      (.one (listed (.vcompress L k) { x := V n, y := V a } (vec_mem L ?_) (by simp [Form.ok, d, okV_high h.2])))
    rcases okK_cases h.1.1 with rfl | rfl <;> simp [vectorForms]
  | pack k op x y a =>
    simp only [okVR, Bool.and_eq_true] at h
    refine .cons (vcmp_listed h.1.1.1 (pred_mem op) (okV_high h.1.1.2) (okV_high h.1.2))
      (.one (listed (.vcompress L k) { x := V n, y := V a } (vec_mem L ?_) (by simp [Form.ok, d, okV_high h.2])))
    rcases okK_cases h.1.1.1 with rfl | rfl <;> simp [vectorForms]
  | load b o =>
    simp only [okVR, Bool.and_eq_true] at h
    obtain ⟨a, q, ix, ok, e⟩ := address_all (b := b) h.2
    refine .append a (.one ⟨.vload L ix, vec_mem L ?_, { q with x := V n }, ?_, by rw [e]; rfl⟩)
    · have i := mem_indices ix; simp [vectorForms, i]
    · simp only [Form.ok, d, Bool.true_and]; exact ok

theorem vlow_listed (hk : okK k = true) (hd : d ∈ words) (hy : high y = true) : Listed (vi .v512 (vlowI k d y)) := by
  refine listed (.vlow k) { d := d, y := y } ?_ (by simp [Form.ok, hd, hy])
  rcases okK_cases hk with rfl | rfl <;> simp [forms]

theorem lane_all {n a : Nat} (hk : okK k = true) (ha : okV a = true) {j : Nat} (hj : (j + 1) * k ≤ L.bits) :
    All (lane L k j (R n) a) := by
  unfold lane; split
  · exact .one (vlow_listed hk (R_word n) (okV_high ha))
  · refine .cons (valign_listed (by decide) (okV_high ha) (okV_high ha) ?_) (.one (vlow_listed hk (R_word n) (by decide)))
    rcases okK_cases hk with rfl | rfl <;> cases L <;> simp only [Length.bits] at hj ⊢ <;> omega

/-! ## Programs -/

theorem ins_all {L : Option Length} {D : List Nat} {i : Mach.Instr Nat} (h : okI L D i = true) : All (ins L i) := by
  cases i with
  | set n r =>
    simp only [okI, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    cases r with
    | opd a => exact put_all (R_word n)
    | bin op a b => exact bin_all
    | ext s w a => exact extW_all
    | cset c => exact .append cmp_all choose_all
    | csel c a b => exact .append cmp_all choose_all
    | pop a =>
      have r := reg_all (g := .rcx) (a := a) (by decide)
      exact .append r.1 (.one (listed .popcnt { d := R n, a := _ } (word_mem (by simp [wordForms]))
        (by simp [Form.ok, R_word, r.2])))
    | load w b o =>
      simp only [okR, Bool.and_eq_true] at h
      have a := address_all (b := b) h.2
      exact .append a.1 (.one (load_listed h.1.1 (R_word n) a.2))
    | count k a =>
      cases L with
      | none => exact .nil
      | some L =>
        simp only [okR, Bool.and_eq_true] at h
        exact .cons (vcmp_listed h.1 (by simp [predicates]) (okV_high h.2) (okV_high h.2))
          (.cons (listed .kmov { d := .rcx } (by simp [forms]) (by simp [Form.ok, words]))
            (.one (listed .popcnt { d := R n, a := .rcx } (word_mem (by simp [wordForms])) ((Bool.and_eq_true _ _).mpr ⟨List.contains_iff_mem.mpr (R_word n), rfl⟩))))
    | tally k op x y =>
      cases L with
      | none => exact .nil
      | some L =>
        simp only [okR, Bool.and_eq_true] at h
        exact .cons (vcmp_listed h.1.1 (pred_mem op) (okV_high h.1.2) (okV_high h.2))
          (.cons (listed .kmov { d := .rcx } (by simp [forms]) (by simp [Form.ok, words]))
            (.one (listed .popcnt { d := R n, a := .rcx } (word_mem (by simp [wordForms])) ((Bool.and_eq_true _ _).mpr ⟨List.contains_iff_mem.mpr (R_word n), rfl⟩))))
    | lane k j a =>
      cases L with
      | none => exact .nil
      | some L =>
        simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at h
        exact lane_all h.1.1 h.1.2 h.2
  | store w b o a =>
    simp only [okI, Bool.and_eq_true] at h
    have r := reg_all (g := .rax) (a := a) (by decide)
    have q := address_all (b := b) h.1.2
    exact .append r.1 (.append q.1 (.one (store_listed h.1.1.1 r.2 q.2)))
  | vset n r =>
    cases L with
    | none => exact .nil
    | some L =>
      simp only [okI, Bool.and_eq_true] at h
      exact vset_all h.1 h.2
  | vstore b o a =>
    cases L with
    | none => exact .nil
    | some L =>
      simp only [okI, Bool.and_eq_true] at h
      obtain ⟨p, q, ix, ok, e⟩ := address_all (b := b) h.1.2
      refine .append p (.one ⟨.vstore L ix, vec_mem L ?_, { q with x := V a }, ?_, by rw [e]; rfl⟩)
      · have i := mem_indices ix; simp [vectorForms, i]
      · simp only [Form.ok, okV_high h.2, Bool.true_and]; exact ok

theorem back_listed {c : Insn.Cond} {n : Nat} (h : c ∈ conds) : Listed (back c n) := by
  unfold back; split <;> exact jcc_listed h

theorem emit_all {L : Option Length} {D : List Nat} {c : Code Nat} (h : fit L D c = true) : All (emit L c) := by
  induction c with
  | skip => exact .nil
  | ins i => exact ins_all h
  | seq a b iha ihb =>
    simp only [fit, Bool.and_eq_true] at h
    rw [emit]
    cases e : both L a b with
    | none => exact .append (iha h.1) (ihb h.2)
    | some is =>
      unfold both at e
      split at e
      · split at e
        · rename_i L d _ _ _ _ n l p _ _ c q
          obtain ⟨rfl, rfl, rfl, rfl⟩ := q
          cases e
          simp only [fit, okI, okR, okVR, Bool.and_eq_true] at h
          refine .cons (vcmp_listed h.1.2.1.1 (pred_mem p) (okV_high h.1.2.1.2) (okV_high h.1.2.2))
            (.cons (listed (.vcompress L l) { x := V n, y := V c } (vec_mem L ?_) (by simp [Form.ok, okV_high h.2.1, okV_high h.2.2.2]))
              (.cons (listed .kmov { d := .rcx } (by simp [forms]) (by simp [Form.ok, words]))
                (.one (listed .popcnt { d := R d, a := .rcx } (word_mem (by simp [wordForms])) ((Bool.and_eq_true _ _).mpr ⟨List.contains_iff_mem.mpr (R_word d), rfl⟩)))))
          rcases okK_cases h.1.2.1.1 with rfl | rfl <;> simp [vectorForms]
        · cases e
      · cases e
  | ite c a b iha ihb =>
    simp only [fit, Bool.and_eq_true] at h
    have j {n} := jcc_listed (v := BitVec.ofNat 64 n) (code_conds c.op).2
    unfold emit; dsimp only; split
    · exact .append cmp_all (.cons j (iha h.1.2))
    · exact .append cmp_all (.cons j (.append (iha h.1.2) (.cons over_listed (ihb h.2))))
  | loop p c b ihp ihb =>
    simp only [fit, Bool.and_eq_true] at h
    exact .cons over_listed (.append (ihb h.1.2) (.append (.append (ihp h.1.1.1) cmp_all)
      (.one (back_listed (code_conds c.op).1))))

theorem X_low {n : Nat} (h : n < 6) : (X n).toNat < 6 := by rwa [X_toNat (by omega)]

theorem saves_all : ∀ {ns : List Nat} {i}, i + ns.length ≤ 6 → All (saves i ns)
  | [], _, _ => .nil
  | n :: ns, i, h => by
    simp only [List.length_cons] at h
    exact .cons (listed .save { d := R n, x := X i } (word_mem (by simp [wordForms]))
      (by simp [Form.ok, R_word, X_low (show i < 6 by omega)])) (saves_all (by omega))

theorem restores_all : ∀ {ns : List Nat} {i}, i + ns.length ≤ 6 → All (restores i ns)
  | [], _, _ => .nil
  | n :: ns, i, h => by
    simp only [List.length_cons] at h
    exact .cons (listed .restore { d := R n, x := X i } (word_mem (by simp [wordForms]))
      (by simp [Form.ok, R_word, X_low (show i < 6 by omega)])) (restores_all (by omega))

theorem moves_all {n : Nat} : All (moves n) := by
  refine .append ?_ ?_ <;> split <;> first | exact .nil | exact .one (movRR_listed (by decide) (by decide))

/-- **The list is complete.** Bytes that the checker accepts, for any program and any hint, are the encodings of
instances of `forms`, one after the other, and none of these encodings is empty. -/
theorem emit_forms {k : K} {f : Found} {bytes : List Byte} (h : check k f bytes = true) :
    ∃ is : Items, bytes = is.flatMap (·.bytes) ∧ ∀ i ∈ is, i.bytes ≠ [] ∧ Listed i := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  refine ⟨items k f, ?_⟩
  unfold items at h ⊢
  split at h
  · next c L e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨fits, -⟩, six⟩, -⟩, full⟩, eq⟩ := h
    refine ⟨eq.symm, fun i hi => ⟨fun h0 => ?_, ?_⟩⟩
    · have := full i hi; simp [h0] at this
    · refine All.append (.append (saves_all (by omega)) (.append moves_all (.append (emit_all fits)
        (.cons (movRR_listed (by decide) (by decide)) (restores_all (by omega)))))) (.one ?_) i hi
      exact listed .ret {} (word_mem (by simp [wordForms])) rfl
  · cases h

/-- The same for the compiler. -/
theorem compile_forms {k : K} {keep : Bool} {bytes : List Byte} (h : compile k keep = some bytes) :
    ∃ is : Items, bytes = is.flatMap (·.bytes) ∧ ∀ i ∈ is, i.bytes ≠ [] ∧ Listed i :=
  emit_forms (compile_check h)

end X86Lower
