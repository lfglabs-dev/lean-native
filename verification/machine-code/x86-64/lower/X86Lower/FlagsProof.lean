import X86Lower.FormsProof

/-!
# No instruction reads an undefined flag

Among the forms only CMOVcc and Jcc read flags. In emitted code, each of them follows a CMP, which defines every
flag, or it is JE after TEST, which defines ZF. Between the two there are moves only, and these keep the flags.
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

/-- The condition that an instruction reads from the flags. -/
def reads : X86.Instr → Option Insn.Cond
  | .move (.cmovcc c _ _ _) => some c
  | .branch (.jcc c _ _) => some c
  | _ => none

/-- The instruction defines all flags that `c` reads. -/
def Defines (i : X86.Instr) (c : Insn.Cond) : Prop :=
  (∃ a b, i = cmpR a b) ∨ (∃ a b, i = testRR a b) ∧ c = .equal

/-- MOV, which keeps the flags. -/
def isMov : X86.Instr → Bool
  | .move (.mov _ _) => true
  | _ => false

inductive Flow : Items → Prop
  | nil : Flow []
  | one {i : Item} (h : reads i.insn = none) : Flow [i]
  | read {w r : Item} {mid : Items} {c : Insn.Cond} (h : Defines w.insn c) (m : ∀ i ∈ mid, isMov i.insn = true)
      (e : reads r.insn = some c) : Flow (w :: (mid ++ [r]))
  | append {is js : Items} (h : Flow is) (t : Flow js) : Flow (is ++ js)

variable {is js : Items} {i : Item} {d g : Gpr}

theorem Flow.cons (h : reads i.insn = none) (t : Flow is) : Flow (i :: is) := .append (.one h) t

theorem Flow.reader (h : Flow is) : ∀ {pre post : Items} {r : Item} {c : Insn.Cond}, is = pre ++ r :: post →
    reads r.insn = some c →
    ∃ before w mid, pre = before ++ w :: mid ∧ Defines w.insn c ∧ ∀ i ∈ mid, isMov i.insn = true := by
  induction h with
  | nil => intro pre _ _ _ e; simp at e
  | one h =>
    intro pre post r c e hr
    cases pre with
    | nil => simp at e; rw [e.1, hr] at h; cases h
    | cons => simp at e
  | @read w r' mid c' h m e' =>
    intro pre post r c e hr
    cases pre with
    | nil =>
      simp at e
      rw [← e.1] at hr
      rcases h with ⟨a, b, h⟩ | ⟨⟨a, b, h⟩, -⟩ <;> rw [h] at hr <;> cases hr
    | cons w2 pre =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      rcases List.append_eq_append_iff.1 e with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
      · cases q with
        | nil =>
          simp at h2; rw [← h2.1, e'] at hr; cases hr
          exact ⟨[], w, mid, by simp [h1], h, m⟩
        | cons => simp at h2
      · cases q with
        | nil =>
          simp at h2; rw [h2.1, e'] at hr; cases hr
          exact ⟨[], w, pre, rfl, h, fun i hi => m i (by simp [h1, hi])⟩
        | cons x q =>
          simp at h2
          have := m r (by simp [h1, h2.1])
          unfold isMov at this
          split at this
          · next e => rw [e] at hr; cases hr
          · cases this
  | @append is js _ _ ih jh =>
    intro pre post r c e hr
    rcases List.append_eq_append_iff.1 e with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
    · obtain ⟨b, w, mid, h3, h, m⟩ := jh h2 hr
      exact ⟨is ++ b, w, mid, by simp [h1, h3], h, m⟩
    · cases q with
      | nil =>
        obtain ⟨b, w, mid, h0, -⟩ := jh (pre := []) (r := r) (post := post) (by simpa using h2.symm) hr
        simp at h0
      | cons x q =>
        simp at h2
        exact ih (pre := pre) (r := r) (post := q) (by simp [h1, h2.1]) hr

/-! ## The operations -/

def Movs (is : Items) : Prop := ∀ i ∈ is, isMov i.insn = true

theorem Movs.nil : Movs [] := fun _ h => nomatch h
theorem Movs.one (h : isMov i.insn = true) : Movs [i] := by simpa [Movs] using h
theorem Movs.append (h : Movs is) (t : Movs js) : Movs (is ++ js) := List.forall_mem_append.2 ⟨h, t⟩

theorem Movs.flow : ∀ {is : Items}, Movs is → Flow is
  | [], _ => .nil
  | i :: is, h => by
    refine .cons ?_ (Movs.flow (is := is) fun j hj => h j (.tail _ hj))
    have := h i (.head _)
    unfold isMov at this
    split at this
    · next e => rw [e]; rfl
    · cases this

theorem cp_movs : Movs (cp d g) := by unfold cp; split <;> first | exact .nil | exact .one rfl
theorem movI_movs {v : U64} : Movs (movI d v) := by unfold movI; split <;> exact .one rfl
theorem put_movs {a : Opd Nat} : Movs (put d a) := by cases a <;> first | exact cp_movs | exact movI_movs
theorem reg_movs {a : Opd Nat} : Movs (reg g a).1 := by cases a <;> first | exact .nil | exact movI_movs
theorem src_movs {a : Opd Nat} : Movs (src g a).1 := by
  cases a with
  | reg n => exact .nil
  | imm v => unfold src; dsimp only; split <;> first | exact .nil | exact movI_movs

theorem two_flow {n : Nat} {a b : Opd Nat} {p : Items × Src} {f : Gpr → Src → X86.Instr} (hp : Movs p.1)
    (hf : ∀ g s, reads (f g s) = none) : Flow (two n a b p f) :=
  .append hp.flow (.append put_movs.flow (.cons (hf _ _) cp_movs.flow))

theorem comm_flow {n : Nat} {a b : Opd Nat} {p : Opd Nat → Items × Src} {f : Gpr → Src → X86.Instr}
    (hp : ∀ o, Movs (p o).1) (hf : ∀ g s, reads (f g s) = none) : Flow (comm n a b p f) := by
  unfold comm; split <;> exact two_flow (hp _) hf

theorem shift_flow {o : ShiftOp} {n : Nat} {a b : Opd Nat} : Flow (shift o n a b) := by
  cases b with
  | reg m => exact .append put_movs.flow (.append put_movs.flow (.one rfl))
  | imm v => exact .append put_movs.flow (.one rfl)

theorem divide_flow {a b : Opd Nat} : Flow (divide a b) := by
  have t : Flow [plain (testRR .rcx .rcx), branch .equal (size (cp .rax .rdx ++ (movI .rdx 0 ++ [plain div])))] :=
    .read (mid := []) (c := .equal) (.inr ⟨⟨_, _, rfl⟩, rfl⟩) Movs.nil rfl
  have u : Flow (cp .rax .rdx ++ (movI .rdx 0 ++ [plain div])) :=
    .append cp_movs.flow (.append movI_movs.flow (.one (i := plain div) rfl))
  exact .append put_movs.flow (.append put_movs.flow (.append movI_movs.flow (Flow.append t u)))

theorem quot_flow {a b : Opd Nat} : Flow (quot a b) := by
  cases b with
  | reg n => exact divide_flow
  | imm v =>
    unfold quot; split
    · exact divide_flow
    · exact .append movI_movs.flow (.append put_movs.flow (.append movI_movs.flow (.one rfl)))

theorem extW_flow {n : Nat} {s : Bool} {w : IntWidth} {a : Opd Nat} : Flow (extW n s w a) := by
  unfold extW; split
  · exact .append reg_movs.flow (.one rfl)
  · exact .append put_movs.flow (.cons rfl (.one rfl))

theorem bin_flow {n : Nat} {op : BinOp} {a b : Opd Nat} : Flow (bin n op a b) := by
  cases op with
  | add | or_ | xor => exact comm_flow (fun _ => src_movs) fun _ _ => rfl
  | and_ =>
    show Flow (conj n a b)
    unfold conj; split
    · exact extW_flow
    split
    · exact extW_flow
    · exact comm_flow (fun _ => src_movs) fun _ _ => rfl
  | sub => exact two_flow src_movs fun _ _ => rfl
  | mul => exact comm_flow (fun _ => reg_movs) fun _ s => by cases s <;> rfl
  | udiv | urem => exact .append quot_flow cp_movs.flow
  | shl | lshr | ashr => exact shift_flow

/-- A comparison, moves and an instruction that reads its flags. -/
theorem cmp_flow {c : Mach.Cond Nat} {mid : Items} {r : Item} {cc : Insn.Cond} (m : Movs mid)
    (h : reads r.insn = some cc) (t : Flow is) : Flow (cmp c ++ (mid ++ r :: is)) := by
  have := Flow.append (.append (reg_movs (g := .rax) (a := c.a)).flow (.append (src_movs (g := .rcx) (a := c.b)).flow
    (.read (w := plain (cmpR (reg .rax c.a).2 (src .rcx c.b).2)) (.inl ⟨_, _, rfl⟩) m h))) t
  simpa [cmp] using this

theorem choose_flow {n : Nat} {c : Mach.Cond Nat} {p : Insn.Cond × Insn.Cond} {a b : Opd Nat} :
    Flow (cmp c ++ choose n p a b) := by
  unfold choose; split
  · exact cmp_flow reg_movs rfl .nil
  · have := cmp_flow (c := c) (is := []) (Movs.append (reg_movs (g := .rcx) (a := a)) (put_movs (d := R n) (a := b)))
      (r := enc [.cmov] (cmov p.1 (R n) (reg .rcx a).2)) rfl .nil
    simpa using this

theorem address_movs {b : Nat} {o : Off Nat} : Movs (address b o).1 := by
  cases o with | idx => exact .nil | opd o =>
  cases o with
  | reg i => exact .nil
  | imm v => unfold address; dsimp only; split <;> first | exact .nil | exact movI_movs

theorem vset_flow {L : Length} {n : Nat} {r : VRhs Nat} : Flow (vset L n r) := by
  cases r with
  | mov => unfold vset; dsimp only; split <;> first | exact .nil | exact .one rfl
  | bin | shift | ext => exact .one rfl
  | splat => unfold vset; dsimp only; split <;> first | exact .one rfl | exact .append reg_movs.flow (.one rfl)
  | cmp | compress | pack => exact .cons rfl (.one rfl)
  | sel => unfold vset; dsimp only; split <;> (try split) <;> first | exact .one rfl | exact .cons rfl (.one rfl)
  | blend => exact .cons rfl (.cons rfl (.one rfl))
  | gate => unfold vset; dsimp only; split <;> first | exact .cons rfl (.one rfl) | exact .cons rfl (.cons rfl (.one rfl))
  | load => exact .append address_movs.flow (.one rfl)

theorem ins_flow {L : Option Length} {i : Mach.Instr Nat} : Flow (ins L i) := by
  cases i with
  | set n r =>
    cases r with
    | opd => exact put_movs.flow
    | bin => exact bin_flow
    | ext => exact extW_flow
    | cset | csel => exact choose_flow
    | pop => exact .append reg_movs.flow (.one rfl)
    | load w => exact .append address_movs.flow (.one (by cases w <;> rfl))
    | count | tally =>
      cases L with
      | none => exact .nil
      | some L => exact .cons rfl (.cons rfl (.one rfl))
    | lane k j a =>
      cases L with
      | none => exact .nil
      | some L => simp only [ins, lane]; split <;> first | exact .one rfl | exact .cons rfl (.one rfl)
  | store => exact .append reg_movs.flow (.append address_movs.flow (.one rfl))
  | vset => cases L <;> first | exact .nil | exact vset_flow
  | vstore => cases L <;> first | exact .nil | exact .append address_movs.flow (.one rfl)

theorem emit_flow {L : Option Length} : ∀ {c : Code Nat}, Flow (emit L c)
  | .skip => .nil
  | .ins _ => ins_flow
  | .seq a b => by
    rw [emit]
    cases e : both L a b with
    | none => exact .append emit_flow emit_flow
    | some is =>
      unfold both at e
      split at e
      · split at e
        · cases e; exact .cons rfl (.cons rfl (.cons rfl (.one rfl)))
        · cases e
      · cases e
  | .ite c a b => by
    unfold emit; dsimp only; split
    · exact cmp_flow Movs.nil rfl emit_flow
    · exact cmp_flow Movs.nil rfl (.append emit_flow (.cons rfl emit_flow))
  | .loop p c b => by
    refine .cons rfl (.append emit_flow ?_)
    rw [List.append_assoc]
    refine .append emit_flow (cmp_flow (cc := (code c.op).1) .nil ?_ .nil)
    unfold back; split <;> rfl

theorem saves_flow : ∀ {ns : List Nat} {i}, Flow (saves i ns)
  | [], _ => .nil
  | _ :: _, _ => .cons rfl saves_flow

theorem restores_flow : ∀ {ns : List Nat} {i}, Flow (restores i ns)
  | [], _ => .nil
  | _ :: _, _ => .cons rfl restores_flow

theorem moves_flow {n : Nat} : Flow (moves n) := by
  refine .append ?_ ?_ <;> split <;> first | exact .nil | exact .one rfl

theorem items_flow {k : K} {f : Found} : Flow (items k f) := by
  unfold items; split
  · exact .append (.append saves_flow (.append moves_flow (.append emit_flow (.cons rfl restores_flow)))) (.one rfl)
  · exact .nil

/-- **Flags are defined where they are read.** Before each CMOVcc and Jcc in the code of any program comes a CMP, or a
TEST for JE, with nothing but MOVs between. -/
theorem flags_defined {k : K} {f : Found} {pre post : Items} {r : Item} {c : Insn.Cond}
    (h : items k f = pre ++ r :: post) (hr : reads r.insn = some c) :
    ∃ before w mid, pre = before ++ w :: mid ∧ Defines w.insn c ∧ ∀ i ∈ mid, isMov i.insn = true :=
  items_flow.reader h hr

end X86Lower
