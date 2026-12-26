import Entry.Stub
import X86Lower.FormsProof

/-!
# An entry has no new instruction form

`entry_forms`: the bytes that `check` accepts are instances of `X86Lower.forms`, one after the other. So the comparison of these
forms with a processor in `lower/test/hardware.sh` is about every instruction of an entry, those of the stub included.
-/

namespace Entry

open X86 X86.User X86.Insn Kernels X86Lower LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {ps : List PTy} {yes no : Items} {k : K} {fs : List Feature} {f : Found}

theorem abi_word (n : Nat) : abi n ∈ words := by unfold abi; split <;> decide

theorem choice_all {c : Insn.Cond} (hc : c ∈ conds) (y : All yes) (n : All no) : All (choice c yes no) :=
  .cons (jcc_listed hc) (.append y n)

theorem widened_all {w : IntWidth} {g : Gpr} (h : g ∈ words) : All (widened w g) := by
  have r : Gpr.r10 ∈ words := by decide
  have hw : 64 - w.bits < 64 := by cases w <;> decide
  unfold widened
  split
  · exact .one (movRR_listed r h)
  · exact .one ⟨.mov32, word_mem (by simp [wordForms]), { d := .r10, a := g }, by simp [Form.ok, h, r], rfl⟩
  · exact .cons (movRR_listed r h) (.cons (sh_listed (.inl rfl) r hw) (.one (sh_listed (.inr (.inl rfl)) r hw)))

theorem compared_all {v : U64} : All (compared v) := by
  unfold compared; split
  · next s => exact .one (cmp_listed (by decide) s)
  · exact .append (movI_all (by decide)) (.one (cmp_listed (by decide) (show Gpr.rax ∈ words by decide)))

theorem guarded_all (y : All yes) (n : All no) : ∀ g : Guard, All (guarded ps yes no g)
  | [] => y
  | a :: g => by
    rw [guarded, Atom.test]; split
    · exact .append (widened_all (abi_word _)) (.append compared_all (choice_all (code_conds _).2 (guarded_all y n g) n))
    · exact n

theorem featured_all {g : Gpr} (h : g ∈ words) (s : small (mask fs) = true) (y : All yes) (n : All no) :
    All (featured g fs yes no) := by
  unfold featured; split
  · exact y
  · exact .cons (movRR_listed (by decide) h) (.cons (alu_listed (by decide) s) (.cons (cmp_listed (by decide) s)
      (choice_all (by simp [conds]) y n)))

theorem ret_all : All [retItem] := .one ⟨.ret, word_mem (by simp [wordForms]), {}, rfl, rfl⟩

theorem refuse_all : All refuse := .append (movI_all (by decide)) (.append (movI_all (by decide)) ret_all)

theorem ran_all {is : Items} (h : All is) : All (ran is) := .append h (.append (movI_all (by decide)) ret_all)

theorem kernel_all {is : Items} {any : Bool} (h : kernel any k fs f = some is) : All is := by
  unfold kernel at h
  split at h
  · next c L _ =>
    rw [Option.ite_none_right_eq_some] at h
    obtain ⟨h, e⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨-, fits⟩, -⟩, six⟩, -⟩, -⟩ := h
    cases e
    exact .append (saves_all (by omega)) (.append moves_all (.append (emit_all fits)
      (.cons (movRR_listed (by decide) (by decide)) (restores_all (by omega)))))
  · cases h

theorem adds_all : ∀ {ms : List (Nat × U64)}, movable ms = true → ∀ i ∈ adds ms, i.bytes ≠ [] ∧ Listed i := by
  intro ms h i hi
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
  have := List.all_eq_true.1 h m hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
  exact ⟨this.2, alu_listed (abi_word _) this.1.2⟩

theorem rest_forms {p : Plan} {f g : Found} {bytes : List Byte} (h : checkRest p f g bytes = true) :
    ∃ is : Items, bytes = is.flatMap (·.bytes) ∧ ∀ i ∈ is, i.bytes ≠ [] ∧ Listed i := by
  simp only [checkRest, testable, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -, s⟩, t⟩, h⟩ := h
  split at h
  · next b q e =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    refine ⟨p.whole b q, h.2.symm, fun i hi => ⟨fun z => by have := h.1 i hi; simp [z] at this, ?_⟩⟩
    refine guarded_all (featured_all (abi_word _) s ?_ refuse_all) refuse_all p.guard i hi
    unfold Plan.bodies at e
    split at e
    · next hb _ => cases e; exact ran_all (kernel_all hb)
    · next hb hp =>
      obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      rw [hp] at t
      simp only [Option.all_some, Bool.and_eq_true] at t
      exact featured_all (abi_word _) t.2 (ran_all (kernel_all hc)) (ran_all (kernel_all hb))
    · cases e
  · cases h

/-- **Every instruction of an entry is in the list of `lower`.** -/
theorem entry_forms {p : Plan} {f g : Found} {bytes : List Byte} (h : check p f g bytes = true) :
    ∃ is : Items, bytes = is.flatMap (·.bytes) ∧ ∀ i ∈ is, i.bytes ≠ [] ∧ Listed i := by
  obtain ⟨hm, rest, rfl, h'⟩ := check_split h
  obtain ⟨is, rfl, hi⟩ := rest_forms h'
  exact ⟨adds p.moves ++ is, List.flatMap_append.symm, fun i m => (List.mem_append.1 m).elim (adds_all hm i) (hi i)⟩

end Entry
