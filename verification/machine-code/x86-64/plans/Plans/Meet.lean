import Kernels.State
import X86User.Proofs.Interp

/-!
# Two results from one state

`Vec.Reaches` says that every run gets to a state as wanted. To refute such a statement one needs a run. `reaches_meet` gives it, without choosing an
execution by hand: if the code reaches `P` and also `Q` from the same state, and stops there, then some state is both. So a statement that asks
for `Q` is false if the code is proved to do something else.

The run is the one in which the machine gives the first answer that the model admits to each question, and no page fault comes. Nothing here is
used for the theorems about correct code.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels

variable {α : Type} {h : UserConfig} {space : AddressSpace} {f : Footprint}

/-- Two postconditions of one computation are met together, by the end of a run without page faults. -/
theorem wp_meet {P Q : α → InstrState → Prop} : ∀ (t : Prog α) {x : InstrState}, x.delayed = false →
    User.Wp h space f P (fun _ y => y.delayed = true) t x → User.Wp h space f Q (fun _ y => y.delayed = true) t x →
    ∃ a y, P a y ∧ Q a y := by
  intro t
  induction t with
  | ret a => exact fun _ p q => ⟨a, _, p, q⟩
  | exit e =>
    intro x d p q
    cases e with
    | «raise» => exact nomatch d.symm.trans p
    | _ => exact False.elim p
  | ask r k ih =>
    rintro x d ⟨ok, p⟩ ⟨_, q⟩
    cases r with
    | any bound => exact ih 0 d (p 0 (Nat.zero_le _)) (q 0 (Nat.zero_le _))
    | choice c => exact ih _ d (p _ (Policy.admits_pick _ false)) (q _ (Policy.admits_pick _ false))
    | translate la acc => exact ih _ d p.1 q.1
    | translatePhysical => exact False.elim ok
    | fetch loc => exact ih _ d p.2 q.2
    | load loc =>
      have pick {R : α → InstrState → Prop} (r : ReqWp h space f x (.load loc) fun a => User.Wp h space f R (fun _ y => y.delayed = true) (k a)) :
          User.Wp h space f R (fun _ y => y.delayed = true) (k (x.mem.read _ loc)) x :=
        r.elim (fun r => r.2 _ fun _ _ => rfl) fun r => r _
      exact ih _ d (pick p) (pick q)
    | store kind bytes => exact ih () (x := x.write bytes) d p.2 q.2
    | rmw who loc g => exact ih _ (x := x.write _) d (p.2 _ fun _ _ => rfl) (q.2 _ fun _ _ => rfl)
    | fence => exact ih () d p q
    | persist g => exact ih () (x := { x with saved := g x.saved }) d p q
    | changeTlb => exact ih () d (p ()) (q ())
    | readApic => exact False.elim ok
    | writeApic => exact False.elim ok
    | virt => exact False.elim ok
    | platform r =>
      cases r with
      | readMsr i =>
        have some : h.admitsMsr i ((h.fixedMsr i).map (·.value)) = true := by
          unfold UserConfig.admitsMsr
          cases h.fixedMsr i <;> simp
        exact ih _ d (p _ some) (q _ some)
      | random => exact False.elim p
      | clock => exact False.elim p
      | _ => exact False.elim ok

/-! ## A state of user code -/

/-- User registers with the integer, vector and mask registers `a`, the rest some values that `Plain` allows. -/
def userOf (a : Vec.Registers) : UserRegs where
  gpr := a.int.gpr
  rip := a.int.rip
  flags := a.int.flags
  systemFlags := .ofBits 0
  es := .null 0
  cs := .flatCode64 (.null 3) 3
  ss := .null 3
  ds := .null 0
  fs := .null 0
  gs := .null 0
  vec := a.vec
  mask := a.mask
  x87 := .initial
  mxcsr := .ofBits 0x1f80
  tiles := .initial
  pkru := 0
  ssp := 0

theorem ordinary (h : UserConfig) (a : Vec.Registers) :
    Ordinary h ⟨userOf a, h.systemRegs 0, .initial⟩ where
  user := ⟨rfl, rfl, rfl, rfl, (by decide : ([Segment.null 0, .null 0, .null 0, .null 0].all fun s => s.selector.toBits == 0#16 &&
    !(s.readable || s.isCode)) = true), (by decide : (0#64).toNat < 2 ^ 47 - pageBytes)⟩
  system := h.userMode 0
  hidden := rfl

/-! ## One step, and many -/

variable {v : View interface State} {M N : Contents → Prop} {P Q : Vec.Registers → Contents → Prop} {a : Vec.Registers} {m : Contents}

theorem step_meet (p : Vec.Step h f v a M P) (hm : M m) (q : Vec.Step h f v a N Q) (hn : N m) : ∃ b m', P b m' ∧ Q b m' := by
  let r : Regs := ⟨userOf a, h.systemRegs 0, .initial⟩
  let s : WpEnv := ⟨h, v.kernel.space, f, fun _ y => y.delayed = true, ⟨h.cfg.cpu 0, r⟩⟩
  have o : Ordinary h r := ordinary h a
  have run : ∀ {M : Contents → Prop} {P : Vec.Registers → Contents → Prop}, Vec.Step h f v a M P → M m →
      s.Wp ((cycleWithin fun _ _ _ => true).run s.env.cpu r) ⟨r, m, false⟩ fun r' y => P (Vec.registers r'.user) y.mem := by
    rintro M P ⟨bytes, insn, next, now⟩ hm
    obtain ⟨fetches, computes⟩ := now m hm
    refine WpEnv.Wp.cycle (s := s) rfl rfl o rfl fetches.low fetches.code (fetches.decodes 0) (fun _ _ _ _ => rfl) ?_
    refine (computes _ 0 r o rfl (fun _ _ _ _ _ _ _ => rfl) _ (o.fetched _) ?_).mono ?_
    · exact congrArg (fun i : U64 => a.at i) fetches.next
    · rintro _ _ y ⟨_, b, rfl, there⟩
      exact ⟨o.user.noStep, there⟩
  obtain ⟨r', y, h1, h2⟩ := wp_meet _ rfl (run p hm) (run q hn)
  exact ⟨_, _, h1, h2⟩

/-- From here no instruction can be fetched. -/
def Stuck (v : View interface State) (a : Vec.Registers) : Prop := v.kernel.space.lookup .execute a.int.rip.toNat = none

theorem not_empty {cpu : CpuModel} {i : Instr} (d : Decodes cpu [] i) : False := by
  cases d false

theorem Stuck.no_step (s : Stuck v a) (p : Vec.Step h f v a M P) (hm : M m) : False := by
  obtain ⟨bytes, insn, next, now⟩ := p
  obtain ⟨fetches, -⟩ := now m hm
  cases bytes with
  | nil => exact not_empty (fetches.decodes 0)
  | cons b rest =>
    obtain ⟨c, found, -⟩ := fetches.code.byte 0 b rfl
    exact nomatch s.symm.trans found

/-- **If every run from here ends as `P` says, and also as `Q` says, and no instruction follows, then `P` and `Q` hold together somewhere.** -/
theorem reaches_meet (p : Vec.Reaches h f v P a m) (q : Vec.Reaches h f v Q a m) (sp : ∀ b m', P b m' → Stuck v b)
    (sq : ∀ b m', Q b m' → Stuck v b) : ∃ b m', P b m' ∧ Q b m' := by
  induction p with
  | done here =>
    cases q with
    | done there => exact ⟨_, _, here, there⟩
    | step N hn R now => exact ((sp _ _ here).no_step now hn).elim
  | step M hm R now _ ih =>
    cases q with
    | done there => exact ((sq _ _ there).no_step now hm).elim
    | step N hn S now' next =>
      obtain ⟨b, m', r, s⟩ := step_meet now hm now' hn
      exact ih b m' r (next b m' s)

end Entry
