import X86Lower.InsProof

/-!
# Structured code on the machine

`emit_does`: a run of `c` is matched by the machine wherever `emit c` lies.
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {C : Ctx} {D : List Nat} {L : Option Length} {t t' : MSt (width L) Nat} {s u v : St} {is js : Items}

/-- The comparison before a branch. -/
theorem cmp_do {c : Mach.Cond Nat} (hc : okC c = true) (hs : Sim C t s) :
    Do C (cmp c) s fun u => Sim C t u ∧ Stay D s u ∧ (code c.op).1.holds u.flags = c.eval t ∧
      (code c.op).2.holds u.flags = !c.eval t := by
  refine (cmp_sets c).mono fun u ⟨h1, h2⟩ => ⟨hs.keep h1 (by simp), h1.stay (by simp) (by simp), ?_⟩
  rwa [hs.cond hc] at h2

/-- From every state that corresponds to `t` the items lead to one that corresponds to `t'`. -/
def Does (C : Ctx) (D : List Nat) (is : Items) (t t' : MSt (width L) Nat) : Prop :=
  ∀ s, Sim C t s → Do C is s fun u => Sim C t' u ∧ Stay D s u

/-- The same for a loop that starts at its condition: behind the first jump and the body. -/
def Again (C : Ctx) (D : List Nat) (t t' : MSt (width L) Nat) : Code Nat → Prop
  | .loop pre c body => ∀ s off, Sim C t s → At C off (emit L (.loop pre c body)) → C.Good s.mem →
      (∀ u, Sim C t' u → Stay D s u → C.Good u.mem → C.Reach u (off + size (emit L (.loop pre c body)))) →
      C.Reach s (off + (over (size (emit L body))).bytes.length + size (emit L body))
  | _ => True

theorem Again.does {pre body : Code Nat} {c : Mach.Cond Nat} (h : Again C D t t' (.loop pre c body)) :
    Does C D (emit L (.loop pre c body)) t t' := by
  intro s hs off ha g k
  refine Reach.jmp rfl ha.head g (.over ?_) (h s off hs ha g fun u a b => k u ⟨a, b⟩)
  exact (At.append.1 ha.2.2.2).1.le ha.2.1

theorem back_leads {c : Insn.Cond} {n off : Nat} (ok : backOk c n = true) (h : off + n ≤ C.code.length) :
    ∃ d, (back c n).insn = jcc c d ∧ Leads C (off + n + (back c n).bytes.length) d off := by
  have key : ∀ l, (backN c n l).bytes.length = l → ∃ d, (backN c n l).insn = jcc c d ∧
      Leads C (off + n + (backN c n l).bytes.length) d off := by
    intro l e
    refine ⟨_, rfl, by omega, ?_⟩
    rw [e, Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]
  rw [back]
  split
  · rename_i e; exact key 2 e
  · rename_i e
    simp only [backOk, Bool.or_eq_true, beq_iff_eq] at ok
    exact key 6 (ok.resolve_left e)

/-- One round of the condition, up to the branch. -/
theorem round {pre body : Code Nat} {c : Mach.Cond Nat} (hc : okC c = true)
    (hb : backOk (code c.op).1 (size (emit L body) + size (emit L pre ++ cmp c)) = true)
    (ih : Does C D (emit L pre) t t') {off : Nat} (hs : Sim C t s) (ha : At C off (emit L (.loop pre c body)))
    (g : C.Good s.mem)
    (k : ∀ u, Sim C t' u → Stay D s u → C.Good u.mem →
      C.Reach u (if c.eval t' then off + (over (size (emit L body))).bytes.length
        else off + size (emit L (.loop pre c body)))) :
    C.Reach s (off + (over (size (emit L body))).bytes.length + size (emit L body)) := by
  have h1 := At.append.1 ha.2.2.2
  have h2 := At.append.1 h1.2
  have hd : Do C (emit L pre ++ cmp c) s fun u => Sim C t' u ∧ Stay D s u ∧ (code c.op).1.holds u.flags = c.eval t' :=
    Do.append (ih s hs) fun u hu => (cmp_do hc hu.1).mono fun v hv => ⟨hv.1, hu.2.trans hv.2.1, hv.2.2.1⟩
  refine hd _ h2.1 g fun u ⟨hu, su, fu⟩ gu => ?_
  have l1 := h1.1.le ha.2.1
  have l2 := h2.1.le l1
  obtain ⟨d, e, l⟩ := back_leads (C := C) (off := off + (over (size (emit L body))).bytes.length) hb (by omega)
  refine Reach.jcc e h2.2 gu (to := off + (over (size (emit L body))).bytes.length) (by
    rwa [← Nat.add_assoc] at l) ?_
  have := k u hu su gu
  rw [fu]
  have e : off + size (emit L (.loop pre c body)) = off + (over (size (emit L body))).bytes.length + size (emit L body) +
      size (emit L pre ++ cmp c) + (back (code c.op).1 (size (emit L body) + size (emit L pre ++ cmp c))).bytes.length := by
    simp only [emit, size_cons, size_append, size_nil]; omega
  rwa [e] at this

theorem emit_again {c : Code Nat} (hA : L.isSome = true → Avx512 C.h) (h : Runs C.rd C.wr c t t') :
    fit L D c = true → Does C D (emit L c) t t' ∧ Again C D t t' c := by
  induction h with
  | skip => exact fun _ => ⟨fun s hs => .nil ⟨hs, .refl s⟩, trivial⟩
  | ins h => exact fun hf => ⟨fun s hs => ins_do hA hf hs h, trivial⟩
  | seq ha hb ia ib =>
    refine fun hf => ⟨fun s hs => ?_, trivial⟩
    simp only [fit, Bool.and_eq_true] at hf
    rw [emit]
    cases e : both L _ _ with
    | some is => exact both_ins e hA hf.1 hf.2 hs ha hb
    | none => exact Do.append ((ia hf.1).1 s hs) fun u hu => ((ib hf.2).1 u hu.1).mono fun v hv => ⟨hv.1, hu.2.trans hv.2⟩
  | @iteT c a b t t' hc _ ia =>
    refine fun hf => ⟨fun s hs => ?_, trivial⟩
    simp only [fit, Bool.and_eq_true] at hf
    have go : ∀ u, Sim C t u ∧ Stay D s u ∧ (code c.op).1.holds u.flags = c.eval t ∧
        (code c.op).2.holds u.flags = !c.eval t → (code c.op).2.holds u.flags = false ∧
        Do C (emit L a) u fun v => Sim C t' v ∧ Stay D s v := fun u hu =>
      ⟨by rw [hu.2.2.2, hc]; rfl, ((ia hf.1.2).1 u hu.1).mono fun v hv => ⟨hv.1, hu.2.1.trans hv.2⟩⟩
    simp only [emit]
    split
    · exact Do.append (cmp_do hf.1.1 hs) fun u hu =>
        Do.skip rfl (fun h => by rw [(go u hu).1] at h; cases h) fun _ => (go u hu).2
    · exact Do.append (cmp_do hf.1.1 hs) fun u hu =>
        Do.either rfl rfl (fun h => by rw [(go u hu).1] at h; cases h) fun _ => (go u hu).2
  | @iteF c a b t t' hc _ ib =>
    refine fun hf => ⟨fun s hs => ?_, trivial⟩
    simp only [fit, Bool.and_eq_true] at hf
    have go : ∀ u, Sim C t u ∧ Stay D s u ∧ (code c.op).1.holds u.flags = c.eval t ∧
        (code c.op).2.holds u.flags = !c.eval t → (code c.op).2.holds u.flags = true ∧
        Do C (emit L b) u fun v => Sim C t' v ∧ Stay D s v := fun u hu =>
      ⟨by rw [hu.2.2.2, hc]; rfl, ((ib hf.2).1 u hu.1).mono fun v hv => ⟨hv.1, hu.2.1.trans hv.2⟩⟩
    simp only [emit]
    split
    · rename_i e
      refine Do.append (cmp_do hf.1.1 hs) fun u hu => Do.skip rfl (fun _ => ?_) fun h => by rw [(go u hu).1] at h; cases h
      have := (go u hu).2
      rwa [List.isEmpty_iff.1 e] at this
    · exact Do.append (cmp_do hf.1.1 hs) fun u hu =>
        Do.either rfl rfl (fun _ => (go u hu).2) fun h => by rw [(go u hu).1] at h; cases h
  | stop _ hc ih =>
    intro hf
    simp only [fit, Bool.and_eq_true] at hf
    suffices h : Again _ _ _ _ (.loop _ _ _) from ⟨h.does, h⟩
    intro s off hs ha g k
    refine round hf.1.1.2 hf.2 (ih hf.1.1.1).1 hs ha g fun u hu su gu => ?_
    rw [hc]; exact k u hu su gu
  | next _ hc _ _ ih ib il =>
    intro hf
    have hf' := hf
    simp only [fit, Bool.and_eq_true] at hf
    suffices h : Again _ _ _ _ (.loop _ _ _) from ⟨h.does, h⟩
    intro s off hs ha g k
    refine round hf.1.1.2 hf.2 (ih hf.1.1.1).1 hs ha g fun u hu su gu => ?_
    rw [hc]
    refine (ib hf.1.2).1 u hu _ (At.append.1 ha.2.2.2).1 gu fun v ⟨hv, sv⟩ gv => ?_
    exact (il hf').2 v off hv ha gv fun w hw sw => k w hw ((su.trans sv).trans sw)

theorem emit_does {c : Code Nat} (hA : L.isSome = true → Avx512 C.h) (h : Runs C.rd C.wr c t t') (hf : fit L D c = true) : Does C D (emit L c) t t' :=
  (emit_again hA h hf).1

end X86Lower
