import Entry.Feature

/-!
# What CPUID and XGETBV answer

On a valid machine, in user mode: a set bit in the answer for leaf 1 or 7 is set in the leaf of the CPU model, and OSXSAVE is the
switch of the operating system. The model may hide features (`MsrSwitch.hidden`), so a clear bit says nothing.
-/

namespace Entry

open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem

variable {α β : Type} {w : WpEnv} {r : X86.Regs} {x : InstrState}

/-! ## Bits -/

theorem bit_setBit {n : Nat} (v : Bits n) (i j : Nat) (b : Bool) (hi : i < n) :
    (v.setBit i b).bit j = if j = i then b else v.bit j := by
  have e : v.setBit i b = v ^^^ ((BitVec.setWidth n (BitVec.setWidth 1 (v >>> i) ^^^ BitVec.ofNat 1 (if b then 1 else 0))) <<< i) := by
    rfl
  rw [e]
  unfold Bits.bit
  by_cases h : j = i
  · subst h; cases b <;> simp [hi]
  · by_cases l : j < i
    · simp [h, l]
    · have : ¬ j - i < 1 := by omega
      by_cases c : j < n
      · simp [h, l, c, BitVec.getLsbD_of_ge _ (j - i) (show 1 ≤ j - i by omega)]
      · simp [h, c]

/-- Each set bit of `a` is set in `b`. -/
def Below (a b : CpuidResult) : Prop := ∀ g i, (a.get g).bit i = true → (b.get g).bit i = true

theorem Below.trans {a b c : CpuidResult} (h : Below a b) (k : Below b c) : Below a c := fun g i z => k g i (h g i z)

theorem bit_cleared {v : Bits 32} {i j : Nat} (h : (v.setBit i false).bit j = true) : v.bit j = true := by
  by_cases hi : i < 32
  · rw [bit_setBit _ _ _ _ hi] at h
    split at h
    · cases h
    · exact h
  · have e : v.setBit i false = v := by
      unfold Bits.setBit Bits.splice
      have : ∀ y : BitVec 32, y <<< i = 0#32 := fun y => by
        apply BitVec.eq_of_getLsbD_eq; intro k hk; simp; omega
      erw [this]; exact BitVec.xor_zero
    rwa [e] at h

theorem without_below (a : CpuidResult) (f : Feature) : Below (a.without f) a := by
  intro g i h
  unfold CpuidResult.without at h
  cases hf : f.reg <;> cases g <;> simp only [hf, CpuidResult.get] at h ⊢ <;>
    first | exact h | exact bit_cleared h

theorem hidden_below (fs : List Feature) (a : CpuidResult) : Below (fs.foldl CpuidResult.without a) a := by
  induction fs generalizing a with
  | nil => exact fun _ _ h => h
  | cons f fs ih => exact (ih _).trans (without_below a f)

/-! ## Registers of the platform -/

theorem runs_ask {q : Req} {Q : q.Ans → X86.Regs → InstrState → Prop} (known : Req.Modelled w.space x.saved q)
    (k : ReqWp w.config w.space w.footprint x q fun a y => Q a r y) : w.Runs (X86.Sem.lift (Prog.request q)) r x Q :=
  .lift (show w.Wp (.ask q .ret) x _ from ⟨known, k⟩)

theorem runs_upTo {n : Nat} {Q : Nat → X86.Regs → InstrState → Prop} (k : ∀ v, Q v r x) :
    w.Runs (X86.Sem.anyUpTo n) r x Q := by
  unfold X86.Sem.anyUpTo Prog.anyUpTo
  split
  · exact .done rfl (k 0)
  · exact runs_ask trivial fun v _ => k v

theorem runs_anyBits {n : Nat} {Q : Bits n → X86.Regs → InstrState → Prop} (k : ∀ v, Q v r x) : w.Runs (anyBits n) r x Q :=
  .bind (runs_upTo fun _ => .done rfl (k _))

theorem runs_disturb {bits v : Bits 64} {Q : Bits 64 → X86.Regs → InstrState → Prop}
    (k : ∀ u, (∀ i, bits.bit i = false → u.bit i = v.bit i) → Q u r x) : w.Runs (disturb bits v) r x Q := by
  unfold disturb
  split
  · exact .done rfl (k v fun _ _ => rfl)
  · refine .bind (.bind (runs_anyBits fun z => .done rfl (.done rfl (k _ fun i h => ?_))))
    unfold Bits.bit at h ⊢
    simp [h]

/-- Not a global control of the counters, and not the feature control, which the program model leaves open. -/
def Apart (reg : Nat) : Prop :=
  (⟨IntelMsr.perfGlobalCtrl, IntelMsr.perfGlobalStatusSet⟩ : MsrRange).contains (Bits.ofNat 32 reg).toNat = false ∧
    (Bits.ofNat 32 reg).toNat ≠ IntelMsr.featureControl

theorem runs_setting {reg : Nat} (apart : Apart reg) {Q : Option (Bits 64) → X86.Regs → InstrState → Prop} (none : Q none r x)
    (some : ∀ rule held, PlatformMsr.listed w.env.cpu r (Bits.ofNat 32 reg).toNat = some rule →
      w.env.cpu.lacksMsr (Bits.ofNat 32 reg) = false → w.config.admitsMsr (Bits.ofNat 32 reg) held = true →
      ∀ u, (∀ i, held.isSome = true → rule.volatile.bit i = false → (held.getD 0#64).bit i = false → u.bit i = false) →
        Q (some u) r x) :
    w.Runs (PlatformMsr.setting reg) r x Q := by
  unfold PlatformMsr.setting
  refine .bind (.done rfl ?_)
  refine .bind ?_
  unfold PlatformMsr.described
  dsimp only
  rw [ite_eq_right (by rw [apart.1]; exact Bool.false_ne_true)]
  refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.done rfl ?_))))))
  cases e : PlatformMsr.listed w.env.cpu r (Bits.ofNat 32 reg).toNat with
  | none => exact .done rfl none
  | some rule =>
    cases l : w.env.cpu.lacksMsr (Bits.ofNat 32 reg) with
    | true => simp only [Option.map, Option.filter]; exact .done rfl none
    | false =>
      simp only [Option.map, Option.filter]
      refine .bind ?_
      refine runs_ask (q := .platform (.readMsr _)) apart.2 fun held ok => ?_
      refine .bind ?_
      unfold MsrRule.observe
      dsimp only
      refine .bind (runs_disturb fun u hu => .done rfl (.done rfl (some rule held e l ok _ fun i there calm off => ?_)))
      have := hu i (by rw [ite_eq_left there]; exact calm)
      rw [off] at this
      unfold Bits.bit at this ⊢
      simp [this]

theorem applies_any {s : MsrSwitch} (apart : Apart s.reg) {Q : Bool → X86.Regs → InstrState → Prop} (k : ∀ b, Q b r x) :
    w.Runs s.applies r x Q :=
  .bind (runs_setting apart (.done rfl (k _)) fun _ _ _ _ _ _ _ => .done rfl (k _))

/-- A switch that a valid machine has off is seen off. -/
theorem applies_off {h : UserConfig} {j : Fin (h.lastCore + 1)} {s : MsrSwitch} (config : w.config = h) (cpu : w.env.cpu = h.cfg.cpu j)
    (off : h.unrestricted j s = true) (value : s.value = true) (apart : Apart s.reg)
    (calm : ∀ rule, PlatformMsr.listed w.env.cpu r (Bits.ofNat 32 s.reg).toNat = some rule → rule.volatile.bit s.bit = false)
    {Q : Bool → X86.Regs → InstrState → Prop} (k : Q false r x) : w.Runs s.applies r x Q := by
  refine .bind (runs_setting apart (.done rfl k) fun rule held e has ok u hu => .done rfl ?_)
  have : u.bit s.bit = false := by
    unfold UserConfig.unrestricted at off
    dsimp only at off
    rw [← cpu, has, Bool.false_or, ← config] at off
    unfold UserConfig.admitsMsr at ok
    cases f : w.config.fixedMsr (Bits.ofNat 32 s.reg) with
    | none => rw [f] at off; cases off
    | some y =>
      rw [f] at off ok
      simp only [Option.any_some, Option.all_some, Bool.and_eq_true, value, bne_iff_ne, ne_eq, Bool.not_eq_true] at off ok
      cases held with
      | none => cases ok
      | some v =>
        simp only [Option.any_some, beq_iff_eq] at ok
        refine hu s.bit rfl (calm rule e) ?_
        have b := congrArg (fun z : Bits 64 => z.bit s.bit) ok
        have o1 := off.1
        have o2 := off.2
        unfold Bits.bit at b o1 o2 ⊢
        simpa [o1, o2] using b
  simpa [value, this] using k

/-! ## The three switches that restrict CPUID -/

/-- If the table `t` has a rule for register `i`, hardware does not change bit `b` of it. -/
def Calm (i b : Nat) (t : MsrTable) : Prop :=
  ∀ rule, (t.find? fun row => row.2.any (·.contains i)).map (·.1) = some rule → rule.volatile.bit b = false

variable {i b : Nat}

theorem Calm.append {t u : MsrTable} (h : Calm i b t) (k : Calm i b u) : Calm i b (t ++ u) := by
  intro rule e
  rw [List.find?_append] at e
  cases f : t.find? fun row => row.2.any (·.contains i) with
  | none => rw [f] at e; exact k rule e
  | some y => rw [f] at e; exact h rule (by rw [f]; exact e)

theorem Calm.absent {t : MsrTable} (h : (t.all fun row => !row.2.any (·.contains i)) = true) : Calm i b t := by
  intro rule e
  rw [List.find?_eq_none.mpr fun row hr => by simpa using List.all_eq_true.mp h row hr] at e
  cases e

theorem Calm.cons {row : MsrRule × List MsrRange} {t : MsrTable} (h : row.1.volatile.bit b = false) (k : Calm i b t) :
    Calm i b (row :: t) := by
  intro rule e
  rw [List.find?_cons] at e
  split at e
  · cases e; exact h
  · exact k rule e

theorem Calm.skip {row : MsrRule × List MsrRange} {t : MsrTable} (h : row.2.any (·.contains i) = false) (k : Calm i b t) :
    Calm i b (row :: t) := by
  intro rule e
  rw [List.find?_cons, h] at e
  exact k rule e

theorem Calm.nil : Calm i b [] := fun _ e => nomatch e

theorem calm_listed {c : CpuModel} {r : X86.Regs} (common : Calm i b PlatformMsr.common) (amd : Calm i b (AmdMsr.table c.asReported r))
    (intel : Calm i b (IntelMsr.table c r)) : ∀ rule, PlatformMsr.listed c r i = some rule → rule.volatile.bit b = false := by
  unfold PlatformMsr.listed
  dsimp only
  split
  · exact common.append amd
  · exact common.append intel

theorem calm_workarounds (c : CpuModel) (h : [0xC0011020, 0xC0011028, 0xC0011029, 0xC001102D, 0xC001102E, 0xC00110E3].contains i = false) :
    Calm i b (AmdMsr.workarounds c) := by
  have one : ∀ reg bits, [0xC0011020, 0xC0011028, 0xC0011029, 0xC001102D, 0xC001102E, 0xC00110E3].contains reg = true →
      Calm i b (AmdMsr.optionalBits reg bits) := by
    intro reg bits hr
    refine .skip ?_ .nil
    have : reg ≠ i := fun e => by rw [e, h] at hr; cases hr
    simp only [List.any_cons, List.any_nil, Bool.or_false, MsrRange.one, MsrRange.contains, Bool.and_eq_false_iff]
    rcases Nat.lt_or_gt_of_ne this with l | l
    · exact .inr (Bool.eq_false_iff.mpr fun e => absurd (Nat.le_of_ble_eq_true e) (by omega))
    · exact .inl (Bool.eq_false_iff.mpr fun e => absurd (Nat.le_of_ble_eq_true e) (by omega))
  unfold AmdMsr.workarounds
  split
  · refine .append (.append ?_ (one _ _ rfl)) (one _ _ rfl)
    split
    · exact .append (.append (.append (one _ _ rfl) (one _ _ rfl)) (one _ _ rfl)) (one _ _ rfl)
    · exact .append (one _ _ rfl) (one _ _ rfl)
  · exact .append (one _ _ rfl) (one _ _ rfl)

theorem calm_features (c : CpuModel) (r : X86.Regs) :
    ∀ rule, PlatformMsr.listed c r 0x140 = some rule → rule.volatile.bit 0 = false :=
  calm_listed (.absent rfl)
    (.append (.append (.append (.append (.append (.append (.append (.append (.absent rfl) (.absent rfl)) (.absent rfl))
      (calm_workarounds _ rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl))
    (.append (.append (.append (.append (.append (.append (.append (.append (.absent rfl)
      (.skip rfl (.skip rfl (.skip rfl (.cons rfl (.absent rfl)))))) (.absent rfl)) (.absent rfl)) (.absent rfl))
      (.absent rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl))

theorem calm_hwcr (c : CpuModel) (r : X86.Regs) :
    ∀ rule, PlatformMsr.listed c r 0xC0010015 = some rule → rule.volatile.bit 35 = false :=
  calm_listed (.absent rfl)
    (.append (.append (.append (.append (.append (.append (.append (.append
      (.skip rfl (.skip rfl (.skip rfl (.skip rfl (.cons (show Bits.bit 0#64 35 = false from rfl) (.absent rfl))))))
      (.absent rfl)) (.absent rfl))
      (calm_workarounds _ rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl))
    (.append (.append (.append (.append (.append (.append (.append (.append (.absent rfl)
      (.absent rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl))
      (.absent rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl))

theorem calm_enable (c : CpuModel) (r : X86.Regs) :
    ∀ rule, PlatformMsr.listed c r 0x1A0 = some rule → rule.volatile.bit 22 = false :=
  calm_listed (.absent rfl)
    (.append (.append (.append (.append (.append (.append (.append (.append (.absent rfl) (.absent rfl)) (.absent rfl))
      (calm_workarounds _ rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl))
    (.append (.append (.append (.append (.append (.append (.append (.append (.absent rfl)
      (.skip rfl (.skip rfl (.skip rfl (.skip rfl (.cons (by
        show ((((Bits.setBit 0#64 3 _).setBit 16 _).setBit 23 _).setBit 38 _).bit 22 = false
        rw [bit_setBit _ _ _ _ (by decide), bit_setBit _ _ _ _ (by decide), bit_setBit _ _ _ _ (by decide),
          bit_setBit _ _ _ _ (by decide)]
        rfl) (.absent rfl))))))) (.absent rfl)) (.absent rfl)) (.absent rfl))
      (.absent rfl)) (.absent rfl)) (.absent rfl)) (.absent rfl))

/-- On a valid machine nothing hides leaf 7 or makes CPUID fault in user mode. -/
theorem applies_three {h : UserConfig} {e : Evidence} {j : Fin (h.lastCore + 1)} (valid : h.Valid e) (config : w.config = h)
    (cpu : w.env.cpu = h.cfg.cpu j) {s : MsrSwitch} (hs : s ∈ MsrSwitch.fewLeaves :: MsrSwitch.kernelOnlyCpuid)
    {Q : Bool → X86.Regs → InstrState → Prop} (k : Q false r x) : w.Runs s.applies r x Q := by
  have off := List.all_eq_true.mp (valid.cpuid j) s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact applies_off config cpu off rfl ⟨rfl, by decide⟩ (calm_enable _ _) k
  rcases List.mem_cons.mp hs with rfl | hs
  · exact applies_off config cpu off rfl ⟨rfl, by decide⟩ (calm_features _ _) k
  cases List.mem_singleton.mp hs
  exact applies_off config cpu off rfl ⟨rfl, by decide⟩ (calm_hwcr _ _) k

/-! ## The leaf -/

theorem runs_mapM {f : α → X86.Sem β} : ∀ {l : List α},
    (∀ a ∈ l, ∀ {P : β → X86.Regs → InstrState → Prop}, (∀ b, P b r x) → w.Runs (f a) r x P) →
      ∀ {Q : List β → X86.Regs → InstrState → Prop}, (∀ bs, Q bs r x) → w.Runs (X86.Sem.mapM f l) r x Q
  | [], _, _, k => .done rfl (k _)
  | a :: _, h, _, k => .bind (h a (.head _) fun _ => .bind (runs_mapM (fun a m => h a (.tail _ m)) fun _ => .done rfl (k _)))

theorem apart_hidden : ∀ y ∈ MsrSwitch.hidden, Apart y.1.reg := by
  unfold Apart; decide

theorem runs_hiddenIn {leaf sub : Nat} {y : MsrSwitch × List Feature} (apart : Apart y.1.reg)
    {Q : List Feature → X86.Regs → InstrState → Prop} (k : ∀ b, Q b r x) : w.Runs (hiddenIn leaf sub y) r x Q := by
  unfold hiddenIn
  refine .bind (.done rfl ?_)
  dsimp only
  split
  · exact .bind (applies_any apart fun _ => .done rfl (k _))
  · exact .bind (.done rfl (.done rfl (k _)))

theorem runs_hiddenByMode {leaf : Nat} {Q : List Feature → X86.Regs → InstrState → Prop} (k : ∀ b, Q b r x) :
    w.Runs (hiddenByMode leaf) r x Q := by
  unfold hiddenByMode
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  dsimp only
  split
  · exact .done rfl (k _)
  · split
    · exact .bind (runs_upTo fun _ => .done rfl (k _))
    · exact .done rfl (k _)

theorem runs_shownLeaf {leaf : Nat} (whole : subleafFor leaf 0 = 0) {Q : CpuidResult → X86.Regs → InstrState → Prop}
    (k : ∀ a, Below a (cpuidDynamic w.env.cpu r leaf 0) → Q a r x) : w.Runs (shownLeaf leaf 0) r x Q := by
  unfold shownLeaf
  rw [whole]
  refine .bind (runs_hiddenByMode fun _ => .bind (runs_mapM (fun y m => runs_hiddenIn (apart_hidden y m)) fun _ => ?_))
  exact .bind (.done rfl (.bind (.done rfl (.done rfl (k _ (hidden_below _ _))))))

/-- What the answer `a` for leaf `n`, 0, 1 or 7, says about the CPU model `c`. Bit 27 of ECX in leaf 1 is OSXSAVE, and bit 4 of ECX in
leaf 7 is a switch that nothing is said about. -/
def Shown (h : UserConfig) (c : CpuModel) (n : Nat) (a : CpuidResult) : Prop :=
  if n = 0 then a.eax = (c.cpuid 0 0).eax
  else ∀ g i, (a.get g).bit i = true →
    if n = 1 ∧ g = .ecx ∧ i = 27 then h.osxsave = true else (n = 7 ∧ g = .ecx ∧ i = 4) ∨ ((c.cpuid n 0).get g).bit i = true

theorem runs_leaf {h : UserConfig} {e : Evidence} {j : Fin (h.lastCore + 1)} (valid : h.Valid e) (config : w.config = h)
    (cpu : w.env.cpu = h.cfg.cpu j) (os : r.cr4.osxsave = h.osxsave) {n : Nat} (hn : n = 0 ∨ n = 1 ∨ n = 7)
    (last : n ≤ ((h.cfg.cpu j).cpuid 0 0).eax.toNat) {Q : CpuidResult → X86.Regs → InstrState → Prop}
    (k : ∀ a, Shown h (h.cfg.cpu j) n a → Q a r x) : w.Runs (cpuidLeaf n 0) r x Q := by
  have same : ∀ c : CpuModel, c.lastLeaf n = (c.cpuid 0 0).eax.toNat := by rcases hn with rfl | rfl | rfl <;> intro c <;> rfl
  have zero : ∀ c : CpuModel, c.lastLeaf 0 = (c.cpuid 0 0).eax.toNat := fun _ => rfl
  have basic : (w.env.cpu.lastLeaf 0 <ᵇ n && n ≤ᵇ w.env.cpu.lastLeaf n) = false := by
    rw [zero, cpu, Bool.and_eq_false_iff]
    exact .inl (Bool.eq_false_iff.mpr fun e => absurd (Nat.le_of_ble_eq_true e) (by omega))
  unfold cpuidLeaf
  refine .bind (.done rfl ?_)
  dsimp only
  rw [basic]
  refine .bind (applies_three valid config cpu (.head _) ?_)
  have five : (n == 5) = false := by rcases hn with rfl | rfl | rfl <;> rfl
  rw [five]
  refine .bind (.done rfl ?_)
  have there : (false || (if false = true then 2 else w.env.cpu.lastLeaf n) <ᵇ n) = false := by
    rw [ite_eq_right Bool.false_ne_true, same, cpu, Bool.false_or]
    exact Bool.eq_false_iff.mpr fun e => absurd (Nat.le_of_ble_eq_true e) (by omega)
  rw [there]
  rcases hn with rfl | hn
  · refine .done rfl (k _ ?_)
    unfold Shown
    rw [ite_eq_left rfl]
    show Bits.ofNat 32 (w.env.cpu.lastLeaf 0) = _
    rw [zero, cpu]
    exact BitVec.ofNat_toNat ..
  · have nz : n ≠ 0 := by rcases hn with rfl | rfl <;> decide
    rw [show (n == 0) = false from beq_eq_false_iff_ne.mpr nz]
    refine runs_shownLeaf (by rcases hn with rfl | rfl <;> rfl) fun a b => k a ?_
    unfold Shown
    rw [ite_eq_right nz]
    intro g i t
    have t := b g i t
    rw [cpu] at t
    rcases hn with rfl | rfl
    · change ((CpuidResult.mk _ _ (Bits.setBit _ 27 r.cr4.osxsave) _).get g).bit i = true at t
      cases g <;> simp only [CpuidResult.get, reduceCtorEq, false_and, and_false, true_and, ite_false, false_or] at t ⊢ <;> try exact t
      rw [bit_setBit _ _ _ _ (by decide)] at t
      by_cases z : i = 27
      · simp only [z, ite_true] at t ⊢; exact os ▸ t
      · simp only [z, ite_false] at t ⊢
        exact .inr t
    · change ((CpuidResult.mk _ _ (Bits.setBit _ 4 r.cr4.pke) _).get g).bit i = true at t
      cases g <;> simp only [CpuidResult.get, reduceCtorEq, false_and, and_false, true_and, ite_false, false_or] at t ⊢ <;> try exact t
      rw [bit_setBit _ _ _ _ (by decide)] at t
      by_cases z : i = 4
      · exact .inl z
      · simp only [z, ite_false] at t; exact .inr t

/-! ## The instructions -/

theorem runs_anyApplies {h : UserConfig} {e : Evidence} {j : Fin (h.lastCore + 1)} (valid : h.Valid e) (config : w.config = h)
    (cpu : w.env.cpu = h.cfg.cpu j) : ∀ {l : List MsrSwitch}, (∀ s ∈ l, s ∈ MsrSwitch.kernelOnlyCpuid) →
      ∀ {Q : List Bool → X86.Regs → InstrState → Prop}, (∀ bs, bs.contains true = false → Q bs r x) →
        w.Runs (X86.Sem.mapM MsrSwitch.applies l) r x Q
  | [], _, _, k => .done rfl (k _ rfl)
  | s :: _, h, _, k => .bind (applies_three valid config cpu (.tail _ (h s (.head _)))
      (.bind (runs_anyApplies valid config cpu (fun a m => h a (.tail _ m)) fun bs e => .done rfl (k _ (by simpa using e)))))

theorem runs_serialize {h : UserConfig} (start : UserMode h w.env.start.system) {Q : Unit → X86.Regs → InstrState → Prop}
    (k : Q () r x) : w.Runs serialize r x Q := by
  unfold serialize discardPrefetch
  refine .bind (runs_ask trivial ?_)
  refine .bind (.bind (runs_ask trivial ?_))
  simp only [ReqWp]
  refine runs_ask (q := .changeTlb .dropFailedWalks) rfl fun _ => ?_
  refine .bind (.done rfl (.when (fun n => ?_) fun _ => k))
  have ring := start.ring3
  exact absurd n (by simp [Regs.inUserMode, ring])

def cpuidRegs (g : Table Gpr U64) (a : CpuidResult) : Table Gpr U64 :=
  (((g.set .rax (a.eax.setWidth 64)).set .rbx (a.ebx.setWidth 64)).set .rcx (a.ecx.setWidth 64)).set .rdx (a.edx.setWidth 64)

theorem cpuid_computes {h : UserConfig} {e : Evidence} {j : Fin (h.lastCore + 1)} (valid : h.Valid e) (config : w.config = h)
    (cpu : w.env.cpu = h.cfg.cpu j) (start : UserMode h w.env.start.system) {n : Nat} (hn : n = 0 ∨ n = 1 ∨ n = 7)
    (last : n ≤ ((h.cfg.cpu j).cpuid 0 0).eax.toNat) {a : IntRegs} (rax : a.gpr.get .rax = BitVec.ofNat 64 n)
    (rcx : a.gpr.get .rcx = 0) {Q : IntRegs → Contents → Prop}
    (k : ∀ c, Shown h (h.cfg.cpu j) n c → Q { a with gpr := cpuidRegs a.gpr c } x.mem) :
    w.Computes (.system .cpuid) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  show w.Runs SystemInstr.cpuid.run r x _
  unfold SystemInstr.run
  refine .bind (.done rfl (.bind (.when (fun _ => ?_) fun e => ?_)))
  · refine .bind (.bind (runs_anyApplies valid config cpu (fun _ m => m) fun bs e => .done rfl ?_))
    rw [e]
    refine .done rfl ?_
    refine .bind (.done rfl (.bind (.done rfl ?_)))
    have e1 : (Bits.zext Size.b32.bits (r.gpr.get .rax)).toNat = n := by
      rw [show r.gpr.get .rax = _ from rax]; rcases hn with rfl | rfl | rfl <;> rfl
    have e2 : (Bits.zext Size.b32.bits (r.gpr.get .rcx)).toNat = 0 := by rw [show r.gpr.get .rcx = _ from rcx]; rfl
    rw [e1, e2]
    refine .bind (runs_leaf valid config cpu (config ▸ o.system.osxsave) hn last fun c hc => .bind (runs_serialize start ?_))
    refine .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.done rfl ⟨rfl, _, ?_, k c hc⟩))))))
    rfl
  · rw [show r.cpl = 3#2 from o.system.ring3] at e; exact absurd e (by decide)

theorem xgetbv_computes {a : IntRegs} (os : w.config.osxsave = true) (rcx : a.gpr.get .rcx = 0) {Q : IntRegs → Contents → Prop}
    (k : ∀ d, Q { a with gpr := (a.gpr.set .rax ((w.config.xcr0.toBits.setWidth 32).setWidth 64)).set .rdx d } x.mem) :
    w.Computes (.state .xgetbv) a x Q := by
  rintro r o rfl
  have on : r.cr4.osxsave = true := o.system.osxsave.trans os
  have x0 : r.xcr0 = w.config.xcr0 := o.system.xcr0.1
  refine .bind (.bind (.done rfl ?_))
  rw [on]
  refine .done rfl ?_
  show w.Runs StateInstr.xgetbv.run r x _
  unfold StateInstr.run execXgetbv
  refine .bind (.done rfl ?_)
  rw [show Bits.zext Size.b32.bits (r.gpr.get .rcx) = 0#32 by rw [show r.gpr.get .rcx = _ from rcx]; rfl]
  refine .bind (.done (a := r.xcr0.toBits) rfl ?_)
  rw [x0]
  exact .bind (.done rfl (.done rfl ⟨rfl, _, rfl, k _⟩))

end Entry
