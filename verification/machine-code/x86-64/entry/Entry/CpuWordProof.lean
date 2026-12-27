import Entry.Cpuid
import Entry.CpuWord

/-!
# The bytes that make the feature word return a true word

`cpuWord_true`: on a machine as Linux sets it up (`UserConfig.Valid`), a call of the bytes `cpuWordBytes` returns with a word in RAX
for which `FeatureWordTrue` holds, and with memory and the registers of the caller as before. Each CPUID may run on another processor.
The theorem does not say that every feature of the machine gets its bit: the word 0 is true as well.
-/

namespace Entry

open X86 X86.User X86.Insn X86Lower Kernels
open LeanNative.Loop hiding St Item

variable {C : Ctx} {s t : St} {is js tail : Items}

/-! ## Instructions that depend on the processor -/

/-- `i` does this on every processor and leaves memory alone. -/
def ExOn (C : Ctx) (i : X86.Instr) (s : St) (Q : St → Prop) : Prop :=
  ∀ onFault (j : Fin (C.h.lastCore + 1)) saved next, Ordinary C.h saved →
    Vec.Computes ⟨C.h, C.space, C.f, onFault, ⟨C.h.cfg.cpu j, saved⟩⟩ i (s.at next) ⟨saved, s.mem, false⟩ fun b m' =>
      ∃ t : St, b = t.at next ∧ m' = t.mem ∧ t.mem = s.mem ∧ Q t

theorem Ends.on {i : Item} {Q : St → Prop} (h : ExOn C i.insn s Q) (able : Able C [i]) (k : ∀ t, Q t → Ends C tail t) :
    Ends C (i :: tail) s := by
  intro off lies g
  have next : Lies C (off + i.bytes.length) tail := by
    have := lies.right (is := [i])
    rwa [show size [i] = i.bytes.length by simp [size]] at this
  obtain ⟨h1, h2, h3, -⟩ := (lies.left (is := [i])).at able
  have low := C.low
  have rip : (Bits.ofNat 64 (C.base + off)).toNat = C.base + off := Nat.mod_eq_of_lt (by omega)
  refine Vec.Step.reaches (M := (· = s.mem)) rfl ⟨i.bytes, i.insn, Bits.ofNat 64 (C.base + (off + i.bytes.length)), ?_⟩
  rintro m rfl
  refine ⟨⟨?_, ?_, h3, ?_, fun _ _ _ => rfl⟩, fun onFault j saved => ?_⟩
  · have := (g.text.drop off).take i.bytes.length
    rw [h1] at this
    show PointsTo C.space C.f _ .execute (Bits.ofNat 64 (C.base + off)).toNat _
    rw [rip]; exact this
  · show (Bits.ofNat 64 (C.base + off)).toNat + _ ≤ _
    omega
  · show Bits.ofNat 64 (C.base + off) + Bits.ofNat 64 i.bytes.length = _
    rw [← Nat.add_assoc]; exact (BitVec.ofNat_add ..).symm
  · intro e o _ _ r o' e'
    refine (h onFault j saved _ o r o' e').mono ?_
    rintro _ _ _ ⟨g1, b, g2, t, g3, g4, g5, g6⟩
    refine ⟨g1, b, g2, ?_⟩
    rw [g3, g4]; exact k t g6 _ next (g5 ▸ g)

theorem Ends.unless {c : Insn.Cond} (ht : c.holds s.flags = true → Ends C tail s)
    (hf : c.holds s.flags = false → Ends C (is ++ tail) s) : Ends C (unlessCond c is ++ tail) s := by
  intro off hl g
  have h1 : Lies C off [branch c (size is)] := hl.left (is := [_]) (js := is ++ tail)
  have h2 : Lies C (off + (branch c (size is)).bytes.length) (is ++ tail) := by
    have := hl.right (is := [_]) (js := is ++ tail)
    rwa [show ∀ i, size [i] = i.bytes.length by intro i; simp [size]] at this
  have a1 := h1.at (able_plain (by simp [branch, plain, enc]))
  have low := a1.2.1
  refine Reach.jcc rfl a1 g (.over (n := size is) ?_) ?_
  · obtain ⟨⟨rest, e⟩, -⟩ := h2.left
    have := congrArg List.length e
    rw [List.length_drop, List.length_append] at this
    show _ + (branch c (size is)).bytes.length + size is ≤ _
    have : (is.flatMap (·.bytes)).length = size is := rfl
    omega
  · split
    · rename_i h; exact ht h _ h2.right g
    · rename_i h; exact hf (Bool.eq_false_of_ne_true h) _ h2 g

/-! ## CPUID -/

abbrev low32 (v : Bits 32) : U64 := v.setWidth 64

theorem Ends.cpuid {e : Evidence} (valid : C.h.Valid e) {n : Nat} (hn : n = 0 ∨ n = 1 ∨ n = 7)
    (last : ∀ j, n ≤ ((C.h.cfg.cpu j).cpuid 0 0).eax.toNat)
    (k : ∀ j a t, Shown C.h (C.h.cfg.cpu j) n a → Keep [.rax, .rbx, .rcx, .rdx] [] s t → t.gpr.get .rax = low32 a.eax →
      t.gpr.get .rbx = low32 a.ebx → t.gpr.get .rcx = low32 a.ecx → t.gpr.get .rdx = low32 a.edx → Ends C tail t) :
    Ends C (cpuid (BitVec.ofNat 64 n) ++ tail) s := by
  rw [Entry.cpuid, List.append_assoc]
  refine .of_do (movI_sets _) (able_plain need_movI) fun t ⟨kt, _, ht⟩ => ?_
  rw [List.append_assoc]
  refine .of_do (movI_sets _) (able_plain need_movI) fun u ⟨ku, _, hu⟩ => ?_
  refine .on (Q := fun v => ∃ j a, Shown C.h (C.h.cfg.cpu j) n a ∧ v = { u with gpr := cpuidRegs u.gpr a })
    (fun onFault j saved next o => .ofInt ?_) (able_plain (by simp [plain, enc])) ?_
  · exact cpuid_computes valid rfl rfl o.system hn (last j) ((ku.gpr _ (by simp)).trans ht) hu fun a ha =>
      ⟨{ u with gpr := cpuidRegs u.gpr a }, rfl, rfl, rfl, j, a, ha, rfl⟩
  · rintro _ ⟨j, a, ha, rfl⟩
    refine k j a _ ha ?_ ?_ ?_ ?_ ?_
    · refine ⟨fun g m => ?_, fun v m => (ku.vec v m).trans (kt.vec v m), ku.df.trans kt.df, ku.mem.trans kt.mem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at m
      refine Eq.trans ?_ ((ku.gpr g (by simp [m])).trans (kt.gpr g (by simp [m])))
      simp [cpuidRegs, Table.get_set', m]
    all_goals simp [cpuidRegs, Table.get_set', low32]

/-! ## The word -/

/-- `f` may have its bit. -/
def TrueBits (h : UserConfig) (f : Feature) : Prop := (∀ j, (h.cfg.cpu j).has f = true) ∧ (f = .avx512f → Avx512 h)

theorem true_or {h : UserConfig} {a b : U64} (ha : FeatureWordTrue h a) (hb : ∀ f, b &&& bit f ≠ 0 → TrueBits h f) :
    FeatureWordTrue h (a ||| b) := by
  have pick : ∀ f, (a ||| b) &&& bit f ≠ 0 → a &&& bit f ≠ 0 ∨ b &&& bit f ≠ 0 := fun f n => by
    by_cases z : a &&& bit f = 0
    · exact .inr fun y => n (by rw [or_and, z, y]; rfl)
    · exact .inl z
  exact ⟨fun f n => (pick f n).elim (ha.cpu f) fun n => (hb f n).1, fun n => (pick _ n).elim ha.os fun n => (hb _ n).2 rfl⟩

theorem picked {v m : U64} {k : Nat} {f : Feature} (h : v >>> k &&& m &&& bit f ≠ 0) :
    f ∈ table ∧ v.getLsbD (k + table.idxOf f) = true ∧ m.getLsbD (table.idxOf f) = true := by
  by_cases t : f ∈ table
  · refine ⟨t, ?_⟩
    rw [bit, ite_eq_left t] at h
    by_cases z : (v >>> k &&& m).getLsbD (table.idxOf f) = true
    · simpa using z
    · refine absurd ?_ h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases e : i = table.idxOf f
      · subst e; rw [Bool.not_eq_true] at z; rw [BitVec.getLsbD_and, z]; simp
      · have : (1#64 <<< table.idxOf f).getLsbD i = false := by
          simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Bool.and_eq_false_iff]; simp; omega
        rw [BitVec.getLsbD_and]
        erw [this]
        simp
  · rw [bit, ite_eq_right t] at h; exact absurd BitVec.and_zero h

/-- The registers that the code may change. -/
abbrev scratch : List Gpr := [.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11]

/-- RBX of the caller is in R9, and the word so far, in R8, is true. -/
structure Ok (C : Ctx) (s t : St) : Prop where
  keep : Keep scratch [] s t
  rbx : t.gpr.get .r9 = s.gpr.get .rbx
  word : FeatureWordTrue C.h (t.gpr.get .r8)

theorem Ok.next {u : St} {gs : List Gpr} (h : Ok C s t) (k : Keep gs [] t u) (sub : ∀ g ∈ gs, g ∈ scratch) (a : .r9 ∉ gs) (b : .r8 ∉ gs) :
    Ok C s u :=
  ⟨h.keep.trans (k.weaken sub fun _ h => h), (k.gpr _ a).trans h.rbx, k.gpr _ b ▸ h.word⟩

theorem Ends.pick {u : St} {g : Gpr} {k : Nat} {m : U64} {v : Bits 32} (h : Ok C s u) (hg : u.gpr.get g = low32 v) (hk : k < 64)
    (new : ∀ f ∈ table, v.getLsbD (k + table.idxOf f) = true → m.getLsbD (table.idxOf f) = true → TrueBits C.h f)
    (next : ∀ t, Ok C s t → Keep [.rax, .r8] [] u t → Ends C tail t) : Ends C (pickBits g k m ++ tail) u := by
  refine .of_do (P := fun t => Keep [.rax, .r8] [] u t ∧ t.gpr.get .r8 = u.gpr.get .r8 ||| (low32 v >>> k &&& m)) ?_
    (able_plain (by simp [pickBits, plain, enc])) fun t ⟨kt, ht⟩ => next t ⟨h.keep.trans (kt.weaken (by simp) (by simp)),
      (kt.gpr _ (by simp)).trans h.rbx, ?_⟩ kt
  · refine Sets.wr mov32_wr (by simp) fun a ka ha _ => ?_
    refine .wr (sh_wr (by simp)) (by simp) fun b kb hb _ => ?_
    refine .wr alu_wr (by simp) fun c kc hc _ => ?_
    refine .wr1 alu_wr (by simp) fun d _ hd _ => hd.trans ?_
    have e : (BitVec.ofNat 8 k).toNat % 64 = k := by rw [BitVec.toNat_ofNat]; omega
    show c.gpr.get .r8 ||| c.gpr.get .rax = _
    rw [hc, hb, ha, hg, kc.gpr _ (by simp), kb.gpr _ (by simp), ka.gpr _ (by simp)]
    show _ ||| ((((low32 v).setWidth 32).setWidth 64) >>> ((BitVec.ofNat 8 k).toNat % 64) &&& m) = _
    rw [e, show ((low32 v).setWidth 32).setWidth 64 = low32 v by simp [low32]]
  · rw [ht]
    refine true_or h.word fun f n => ?_
    obtain ⟨a, b, c⟩ := picked n
    refine new f a ?_ c
    simp only [low32, BitVec.getLsbD_setWidth, Bool.and_eq_true] at b
    exact b.2

/-- A feature that CPUID reported on some processor works on each. -/
theorem works {h : UserConfig} {e : Evidence} (valid : h.Valid e) {f : Feature} (hf : f ∈ table) {j}
    (r : (h.cfg.cpu j).reports f = true) (k) : (h.cfg.cpu k).has f = true :=
  valid.config.reportedWorks k f (reports_alike valid hf j k ▸ r)

theorem last_same {h : UserConfig} {e : Evidence} (valid : h.Valid e) (j k) :
    ((h.cfg.cpu j).cpuid 0 0).eax = ((h.cfg.cpu k).cpuid 0 0).eax := by
  have s := valid.homogeneous j k 0
  simp only [featureLeaves, List.map_cons, List.cons.injEq] at s
  exact congrArg (·.eax) s.2.2.2.1

theorem Ends.leaf7 {e : Evidence} (valid : C.h.Valid e) {u : St} (h : Ok C s u) (os : Avx512 C.h)
    (last : ∀ j, 7 ≤ ((C.h.cfg.cpu j).cpuid 0 0).eax.toNat) (next : ∀ t, Ok C s t → Ends C tail t) :
    Ends C (Entry.leaf7 ++ tail) u := by
  rw [Entry.leaf7, List.append_assoc]
  refine .cpuid valid (n := 7) (by simp) last fun j a t ha kt _ rbx _ _ => ?_
  have ha : ∀ i, a.ebx.getLsbD i = true → ((C.h.cfg.cpu j).cpuid 7 0).ebx.getLsbD i = true := fun i b => by
    have := ha .ebx i b; simp at this; exact this
  rw [List.append_assoc]
  have good : ∀ f ∈ table, needsOs f = true → (C.h.cfg.cpu j).reports f = true → TrueBits C.h f := fun f m _ r =>
    ⟨works valid m r, fun _ => os⟩
  refine .pick (h.next kt (by simp) (by simp) (by simp)) rbx (by decide) (fun f m b c => ?_) fun x hx kx => ?_
  · simp only [table, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact good _ (by decide) (by decide) (ha 16 b)
    · exact good _ (by decide) (by decide) (ha 17 b)
    · exact absurd c (by decide)
  · refine .pick hx ((kx.gpr _ (by simp)).trans rbx) (by decide) (fun f m b c => ?_) fun y hy _ => next y hy
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact good _ (by decide) (by decide) (ha 31 b)

theorem states_low (v : U64) : (v.setWidth 32).setWidth 64 &&& states = v &&& states := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases l : i < 32
  · simp [l, hi]
  · have : states.getLsbD i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0xe6 < 2 ^ 8 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, this, Bool.and_false, Bool.and_false]

theorem Ends.saved {e : Evidence} (valid : C.h.Valid e) {u : St} (h : Ok C s u) (os : C.h.osxsave = true)
    (last : ∀ j, 7 ≤ ((C.h.cfg.cpu j).cpuid 0 0).eax.toNat) (next : ∀ t, Ok C s t → Ends C tail t) :
    Ends C (Entry.saved ++ tail) u := by
  rw [Entry.saved, List.append_assoc]
  refine .of_do (movI_sets _) (able_plain need_movI) fun t ⟨kt, _, ht⟩ => ?_
  have ot := h.next kt (by simp) (by simp) (by simp)
  refine .on (Q := fun v => ∃ d, v = { t with gpr := (t.gpr.set .rax ((C.h.xcr0.toBits.setWidth 32).setWidth 64)).set .rdx d })
    (fun onFault j saved next o => .ofInt (xgetbv_computes os ht fun d =>
      ⟨{ t with gpr := (t.gpr.set .rax ((C.h.xcr0.toBits.setWidth 32).setWidth 64)).set .rdx d }, rfl, rfl, rfl, d, rfl⟩)) ?_ ?_
  · intro i m x mx j
    rw [List.mem_singleton.1 m] at mx
    exact List.all_eq_true.1 ((valid.osxsave os).1 j) x mx
  rintro _ ⟨d, rfl⟩
  refine .of_do (is := [_, _]) (P := fun v => Keep [.rax, .rdx] [] t v ∧
      Insn.Cond.notEqual.holds v.flags = !((C.h.xcr0.toBits.setWidth 32).setWidth 64 &&& states == states)) ?_
    (able_plain (by simp [plain, enc])) fun v ⟨kv, hv⟩ => ?_
  · let r : St := { t with gpr := (t.gpr.set .rax ((C.h.xcr0.toBits.setWidth 32).setWidth 64)).set .rdx d }
    have kr : Keep [.rax, .rdx] [] t r := ⟨fun g m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at m
      simp [r, Table.get_set', m], fun _ _ => rfl, rfl, rfl⟩
    have now : Sets C [plain (alu .and .rax (.i 0xe6)), plain (cmpR .rax (.i 0xe6))] r [.rax] fun v =>
        Insn.Cond.notEqual.holds v.flags = !((C.h.xcr0.toBits.setWidth 32).setWidth 64 &&& states == states) := by
      refine Sets.wr alu_wr (by simp) fun a _ ha _ => ?_
      refine .fl cmp_fl fun b _ ⟨f0, hf⟩ => .nil ?_
      rw [hf, ha]
      refine (code_holds .eq _ _ f0).2.trans ?_
      simp [r, Table.get_set', AluOp.apply, Src.val, CmpOp.eval, states]
    exact now.mono fun v hv => ⟨kr.trans (hv.1.weaken (by simp) (by simp)), hv.2⟩
  · have ov := ot.next kv (by simp) (by simp) (by simp)
    refine .unless (fun _ => next v ov) fun n => .leaf7 valid ov ⟨os, states_on ?_⟩ last next
    rw [hv, Bool.not_eq_false', beq_iff_eq] at n
    exact (states_low _).symm.trans n

theorem below_iff {t : St} {a b : U64} (h : ∃ f0, t.flags = compareFlags a b f0) : Insn.Cond.below.holds t.flags = a.ult b := by
  obtain ⟨f0, h⟩ := h
  rw [h]; exact (code_holds .ult _ _ f0).1

theorem at_least {t : St} {v : Bits 32} {n : Nat} (hn : n < 2 ^ 32) :
    (∃ f0, t.flags = compareFlags (low32 v) (BitVec.ofNat 64 n) f0) → Insn.Cond.below.holds t.flags = false → n ≤ v.toNat := by
  intro h f
  rw [below_iff h] at f
  have f := of_decide_eq_false f
  change ¬ (low32 v).toNat < n % 2 ^ 64 at f
  rw [show (low32 v).toNat = v.toNat % 2 ^ 64 from BitVec.toNat_setWidth ..] at f
  have := v.isLt
  omega

theorem Ends.leaf1 {e : Evidence} (valid : C.h.Valid e) {u : St} (h : Ok C s u) {v : Bits 32} (r10 : u.gpr.get .r10 = low32 v)
    (hv : ∀ j, ((C.h.cfg.cpu j).cpuid 0 0).eax = v) (last : 1 ≤ v.toNat) (next : ∀ t, Ok C s t → Ends C tail t) :
    Ends C (Entry.leaf1 ++ tail) u := by
  simp only [Entry.leaf1, List.append_assoc]
  refine .cpuid valid (n := 1) (by simp) (fun j => hv j ▸ last) fun j a t ha kt _ _ rcx rdx => ?_
  have edx : ∀ i, a.edx.getLsbD i = true → ((C.h.cfg.cpu j).cpuid 1 0).edx.getLsbD i = true := fun i b => by
    have := ha .edx i b; simp at this; exact this
  have ecx : ∀ i, i ≠ 27 → a.ecx.getLsbD i = true → ((C.h.cfg.cpu j).cpuid 1 0).ecx.getLsbD i = true := fun i n b => by
    have := ha .ecx i b; simp [n] at this; exact this
  have osx : a.ecx.getLsbD 27 = true → C.h.osxsave = true := fun b => by
    have := ha .ecx 27 b; simp at this; exact this
  have good : ∀ f ∈ table, f ≠ .avx512f → (C.h.cfg.cpu j).reports f = true → TrueBits C.h f := fun f m n r =>
    ⟨works valid m r, fun e => absurd e n⟩
  have t10 : t.gpr.get .r10 = low32 v := (kt.gpr _ (by simp)).trans r10
  refine .of_do (P := fun x => Keep [.r11] [] t x ∧ x.gpr.get .r11 = low32 a.ecx) (Sets.wr1 mov32_wr (by simp) fun x _ hx _ => ?_)
    (able_plain (by simp [plain, enc])) fun x ⟨kx, x11⟩ => ?_
  · rw [hx, rcx]; simp [low32]
  refine .pick ((h.next kt (by simp) (by simp) (by simp)).next kx (by simp) (by simp) (by simp))
    ((kx.gpr _ (by simp)).trans rdx) (by decide) (fun f m b c => ?_) fun y hy ky => ?_
  · simp only [table, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact good _ (by decide) (by decide) (edx 26 b)
    all_goals exact absurd c (by decide)
  refine .pick hy (((ky.gpr _ (by simp)).trans (kx.gpr _ (by simp))).trans rdx) (by decide) (fun f m b c => ?_) fun z hz kz => ?_
  · simp only [table, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd c (by decide)
    · exact good _ (by decide) (by decide) (edx 15 b)
    all_goals exact absurd c (by decide)
  have z11 : z.gpr.get .r11 = low32 a.ecx := ((kz.gpr _ (by simp)).trans (ky.gpr _ (by simp))).trans x11
  refine .pick hz z11 (by decide) (fun f m b c => ?_) fun p hp kp => ?_
  · simp only [table, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact good _ (by decide) (by decide) (ecx 23 (by decide) b)
    all_goals exact absurd c (by decide)
  have p10 : p.gpr.get .r10 = low32 v :=
    ((((kp.gpr _ (by simp)).trans (kz.gpr _ (by simp))).trans (ky.gpr _ (by simp))).trans (kx.gpr _ (by simp))).trans t10
  have p11 : p.gpr.get .r11 = low32 a.ecx := (kp.gpr _ (by simp)).trans z11
  refine .of_do (is := [_]) (P := fun q => Keep [] [] p q ∧ q.gpr = p.gpr ∧
    ∃ f0, q.flags = compareFlags (low32 v) (BitVec.ofNat 64 7) f0) ?_ (able_plain (by simp [plain, enc])) fun q ⟨kq, eq, hq⟩ => ?_
  · refine .rg cmp_fl fun q ⟨kq, eq, f0, hq⟩ => .nil ⟨kq, eq, f0, ?_⟩
    rw [hq, p10]; rfl
  have oq := hp.next kq (by simp) (by simp) (by simp)
  refine .unless (fun _ => next q oq) fun n => ?_
  have seven := at_least (by decide) hq n
  refine .of_do (is := [_, _]) (P := fun x => Keep [.r11] [] q x ∧
    Insn.Cond.equal.holds x.flags = (low32 a.ecx &&& 0x8000000 == 0)) ?_ (able_plain (by simp [plain, enc])) fun x ⟨kx, hx⟩ => ?_
  · refine Sets.wr alu_wr (by simp) fun b _ hb _ => ?_
    refine .fl cmp_fl fun c _ ⟨f0, hf⟩ => .nil ?_
    rw [hf, hb, eq, p11]
    exact (code_holds .eq _ _ f0).1
  have ox := oq.next kx (by simp) (by simp) (by simp)
  refine .unless (fun _ => next x ox) fun n => .saved valid ox (osx ?_) (fun j => hv j ▸ seven) next
  rw [hx, beq_eq_false_iff_ne] at n
  by_cases b : a.ecx.getLsbD 27 = true
  · exact b
  · refine absurd ?_ n
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e : (0x8000000 : U64) = 1#64 <<< 27 := by decide
    by_cases l : i = 27
    · subst l
      rw [Bool.not_eq_true] at b
      rw [BitVec.getLsbD_and, show (low32 a.ecx).getLsbD 27 = false by simp only [low32, BitVec.getLsbD_setWidth, b]; rfl]
      simp
    · rw [e]
      have : (1#64 <<< 27).getLsbD i = false := by
        simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Bool.and_eq_false_iff]; simp; omega
      rw [BitVec.getLsbD_and, this]; simp

theorem Ends.one {i : Item} {P : St → Prop} (h : Do C [i] s P) (able : i.need = []) (k : ∀ t, P t → Ends C tail t) :
    Ends C (i :: tail) s :=
  .of_do (is := [i]) h (able_plain (by simpa using able)) k

theorem made_split {bytes : List Byte} (made : cpuWordBytes = some bytes) :
    cpuWord.all (fun i => !i.bytes.isEmpty) = true ∧ cpuWord.flatMap (·.bytes) = bytes := by
  unfold cpuWordBytes at made
  generalize cpuWord = is at made
  split at made
  · exact ⟨by assumption, Option.some.inj made⟩
  · cases made

/-- After the return. -/
structure WordBack (h : UserConfig) (ret : U64) (a : Vec.Registers) (m : Contents) (b : Vec.Registers) (m' : Contents) : Prop where
  rip : b.int.rip = ret
  /-- The word in RAX is true. -/
  word : FeatureWordTrue h (b.int.gpr.get .rax)
  /-- RSP is 8 higher: the return address is gone. -/
  rsp : b.int.gpr.get .rsp = a.int.gpr.get .rsp + 8#64
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.int.gpr.get g = a.int.gpr.get g
  df : b.int.flags.df = a.int.flags.df
  vec : ∀ r, b.vec.get r = a.vec.get r
  memory : ∀ x, m'.get x = m.get x

/-- **The bytes of the feature word.** `valid` is the CPU model's condition on a machine that Linux has set up. The other hypotheses
are those of any call: the bytes lie at `base` and can be run, and the return address is on the stack. -/
theorem cpuWord_true {bytes : List Byte} (made : cpuWordBytes = some bytes) {h : UserConfig} {e : Evidence} (valid : h.Valid e)
    {fp : Footprint} {v : View} {base : Nat} {ret : U64} {a : Vec.Registers} {m : Contents}
    (text : PointsTo v.kernel.space fp m .execute base bytes) (textLow : base + bytes.length < 2 ^ 47)
    (rip : a.int.rip = Bits.ofNat 64 base)
    (slot : PointsTo v.kernel.space fp m .read (a.int.gpr.get .rsp).toNat ret.toBytes)
    (slotLow : (a.int.gpr.get .rsp).toNat < 2 ^ 47) (slotAligned : (a.int.gpr.get .rsp).toNat % 8 = 0) (retLow : ret.toNat < 2 ^ 47) :
    Vec.Reaches h fp v (WordBack h ret a m) a m := by
  obtain ⟨some, hbytes⟩ := made_split made
  let C : Ctx := {
    h, f := fp, v, base, code := bytes, m0 := m
    rd := fun _ => False
    wr := fun _ => False
    Fin := WordBack h ret a m
    text := text
    low := textLow
    textClear := nofun
    once := nofun
    user := fun p hp => hp.elim nofun nofun
    read := fun p hp => hp.elim nofun nofun
    write := nofun }
  let s : St := ⟨a.int.gpr, a.int.flags, a.vec, a.mask, m⟩
  have valid : C.h.Valid e := valid
  have back : ∀ t, Ok C s t → Ends C [plain (movRR .rax .r8), plain (movRR .rbx .r9), retItem] t := by
    intro t ht
    refine .of_do (is := [_, _]) (P := fun u => Keep [.rax, .rbx] [] t u ∧ u.gpr.get .rax = t.gpr.get .r8 ∧
      u.gpr.get .rbx = t.gpr.get .r9) ?_ (able_plain (by simp [plain, enc])) fun u ⟨ku, h1, h2⟩ => ?_
    · refine Sets.wr movRR_wr (by simp) fun b kb hb _ => ?_
      refine .wr1 movRR_wr (by simp) fun c kc hc _ => ⟨(kc.gpr _ (by simp)).trans hb, hc.trans (kb.gpr _ (by simp))⟩
    intro off lies gu
    have keep : Keep scratch [] s u := ht.keep.trans (ku.weaken (by simp) (by simp))
    have hsp : u.gpr.get .rsp = a.int.gpr.get .rsp := keep.gpr _ (by simp)
    refine reach_ret (w := ret) (lies.at (able_plain (by simp [retItem, plain, enc]))) gu ?_
      (by rw [hsp]; exact slotAligned) (by rw [hsp]; exact slotLow) retLow ?_
    · rw [hsp, show u.mem = m from keep.mem]; exact slot
    · have get : ∀ g, g ≠ .rsp → (u.gpr.set .rsp (u.gpr.get .rsp + 8#64)).get g = u.gpr.get g := fun g hg => by
        simp [Table.get_set', hg]
      refine ⟨rfl, ?_, ?_, fun g mg => ?_, keep.df, fun r => keep.vec r (by simp), fun x => congrArg (·.get x) keep.mem⟩
      · show FeatureWordTrue h ((u.gpr.set .rsp (u.gpr.get .rsp + 8#64)).get .rax)
        rw [get _ (by decide), h1]; exact ht.word
      · show (u.gpr.set .rsp (u.gpr.get .rsp + 8#64)).get .rsp = _
        rw [hsp]; simp [Table.get_set']
      · refine (get g (by rintro rfl; exact absurd mg (by decide))).trans ?_
        by_cases b : g = .rbx
        · subst b; exact h2.trans ht.rbx
        · refine keep.gpr g fun x => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mg x
          rcases mg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at x b
  have all : Ends C cpuWord s := by
    unfold cpuWord
    refine .one (P := fun t => Keep [.r9] [] s t ∧ t.gpr.get .r9 = s.gpr.get .rbx)
      (Sets.wr1 movRR_wr (by simp) fun _ _ h _ => h) rfl fun t ⟨kt, t9⟩ => ?_
    refine .of_do (movI_sets _) (able_plain need_movI) fun u ⟨ku, _, u8⟩ => ?_
    have ou : Ok C s u := by
      refine ⟨(kt.weaken (by simp) (by simp)).trans (ku.weaken (by simp) (by simp)), (ku.gpr _ (by simp)).trans t9, ?_⟩
      rw [u8]; exact ⟨fun f n => absurd BitVec.zero_and n, fun n => absurd BitVec.zero_and n⟩
    refine .cpuid valid (n := 0) (by simp) (fun _ => Nat.zero_le _) fun j c x hc kx rax _ _ _ => ?_
    have hv : ∀ k, ((C.h.cfg.cpu k).cpuid 0 0).eax = c.eax := fun k => (last_same valid k j).trans hc.symm
    refine .of_do (is := [_, _]) (P := fun y => Keep [.r10] [] x y ∧ y.gpr.get .r10 = low32 c.eax ∧
      ∃ f0, y.flags = compareFlags (low32 c.eax) (BitVec.ofNat 64 1) f0) ?_ (able_plain (by simp [plain, enc]))
        fun y ⟨ky, y10, hy⟩ => ?_
    · refine Sets.wr mov32_wr (by simp) fun b _ hb _ => ?_
      have hb : b.gpr.get .r10 = low32 c.eax := by rw [hb, rax]; simp [low32]
      refine .fl cmp_fl fun d ed ⟨f0, hf⟩ => .nil ⟨ed ▸ hb, f0, ?_⟩
      rw [hf, hb]; rfl
    have oy := (ou.next kx (by simp) (by simp) (by simp)).next ky (by simp) (by simp) (by simp)
    exact .unless (fun _ => back y oy) fun n => .leaf1 valid oy y10 hv (at_least (by decide) hy n) back
  have start : C.Reach s 0 := by
    refine all 0 ⟨⟨[], ?_⟩, fun i mi => ?_⟩ fun _ _ => rfl
    · rw [hbytes, List.append_nil]; rfl
    · simpa using List.all_eq_true.1 some i mi
  have e : s.at (Bits.ofNat 64 (C.base + 0)) = a := by
    show (⟨⟨a.int.gpr, Bits.ofNat 64 base, a.int.flags⟩, a.vec, a.mask⟩ : Vec.Registers) = a
    rw [← rip]
  rw [Ctx.Reach, e] at start
  exact start

end Entry
