import LeanNative.Roadmap.Loop.Mach.Main
import Kernels.VecRules
import Kernels.MemRules
import Kernels.Scalar

/-!
# Lists of instructions that lie in memory

`Do C is s Q`: from every place where `is` lies in the code, the machine gets from `s` to the end of `is` in a
state with `Q`. `Ex C i s Q` is the same for one instruction, wherever it lies.
-/

namespace X86Lower

open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem Kernels

/-! ## Instructions with bytes -/

/-- An instruction, its bytes and the CPU features that it needs. The bytes are empty if the encoder has
none; the checker refuses that. -/
structure Item where
  insn : X86.Instr
  need : List Feature
  bytes : List Byte
  valid : bytes = [] ∨ encodePortably (Encode.baseline .long64 need) insn = some bytes

def enc (need : List Feature) (i : X86.Instr) : Item where
  insn := i
  need := need
  bytes := (encodePortably (Encode.baseline .long64 need) i).getD []
  valid := by
    cases encodePortably (Encode.baseline .long64 need) i with
    | none => exact .inl rfl
    | some => exact .inr rfl

abbrev Items := List Item

/-- The number of bytes. -/
def size (is : Items) : Nat := (is.flatMap (·.bytes)).length

theorem size_nil : size [] = 0 := rfl
theorem size_cons (i : Item) (is : Items) : size (i :: is) = i.bytes.length + size is := by simp [size]
theorem size_append (is js : Items) : size (is ++ js) = size is + size js := by simp [size]

/-! ## States -/

/-- What the code uses, without the instruction pointer. -/
structure St where
  gpr : Table Gpr U64
  flags : Flags
  vec : Table VReg (Bits 512)
  mask : Table KReg (Bits 64)
  mem : Contents

def St.at (s : St) (rip : U64) : Vec.Registers := ⟨⟨s.gpr, rip, s.flags⟩, s.vec, s.mask⟩

def St.set (s : St) (g : Gpr) (v : U64) : St := { s with gpr := s.gpr.set g v }

/-- What is fixed during a call: the machine, the code and its place, the memory at the start, the addresses
that may be read and written, and the end that is to be reached. -/
structure Ctx where
  h : UserConfig
  f : Footprint
  v : View Linux.interface Linux.State
  base : Nat
  code : List Byte
  m0 : Contents
  rd : BitVec 64 → Prop
  wr : BitVec 64 → Prop
  Fin : Vec.Registers → Contents → Prop
  text : PointsTo v.kernel.space f m0 .execute base code
  low : base + code.length < 2 ^ 47
  /-- No byte that may be written is a byte of the code, or of another address in use. -/
  textClear : ∀ p a, wr p → v.kernel.space.lookup .write p.toNat = some a →
    ∀ i, i < code.length → v.kernel.space.lookup .execute (base + i) ≠ some a
  once : ∀ p q a, wr p → v.kernel.space.lookup .write p.toNat = some a → rd q ∨ wr q →
    v.kernel.space.lookup .read q.toNat = some a → q = p
  user : ∀ p, rd p ∨ wr p → p.toNat < 2 ^ 47
  read : ∀ p, rd p ∨ wr p → ∃ a, v.kernel.space.lookup .read p.toNat = some a ∧ f.stable a
  write : ∀ p, wr p → ∃ a, v.kernel.space.lookup .write p.toNat = some a ∧ f.stable a ∧ f.writable a

abbrev Ctx.space (C : Ctx) : AddressSpace := C.v.kernel.space

/-- Memory differs from that at the start in writable addresses only. -/
def Ctx.Good (C : Ctx) (m : Contents) : Prop :=
  ∀ a, (∀ p, C.wr p → C.space.lookup .write p.toNat ≠ some a) → m.get a = C.m0.get a

theorem Ctx.Good.text {C : Ctx} {m : Contents} (g : C.Good m) :
    PointsTo C.space C.f m .execute C.base C.code := by
  exact C.text.congr fun k a within found _ => g a fun p hp e => C.textClear p a hp e k within found

/-- The machine reaches the end from `s` with the instruction pointer at offset `off`. -/
def Ctx.Reach (C : Ctx) (s : St) (off : Nat) : Prop :=
  Vec.Reaches C.h C.f C.v C.Fin (s.at (Bits.ofNat 64 (C.base + off))) s.mem

/-- The items lie at `off`. -/
def At (C : Ctx) (off : Nat) : Items → Prop
  | [] => True
  | i :: is => (C.code.drop off).take i.bytes.length = i.bytes ∧ off + i.bytes.length ≤ C.code.length ∧
      (∀ j, Decodes (C.h.cfg.cpu j) i.bytes i.insn) ∧ At C (off + i.bytes.length) is

theorem At.append {C : Ctx} {is js : Items} : ∀ {off}, At C off (is ++ js) ↔
    At C off is ∧ At C (off + size is) js := by
  induction is with
  | nil => intro off; simp [At, size]
  | cons i is ih =>
    intro off
    rw [List.cons_append, At, At, ih, size_cons, Nat.add_assoc]
    simp only [and_assoc]

theorem At.cast {C : Ctx} {is : Items} {o p : Nat} (h : At C o is) (e : o = p) : At C p is := e ▸ h

/-! ## One instruction -/

def Ex (C : Ctx) (i : X86.Instr) (s : St) (Q : St → Prop) : Prop :=
  ∃ M : Contents → Prop, M s.mem ∧ (∀ m, M m → C.Good m) ∧ ∀ next m, M m → ∀ onFault env saved,
    let e : WpEnv := ⟨C.h, C.space, C.f, onFault, env⟩
    Plain saved.user →
    (∀ y : InstrState, y.saved = saved → M y.mem → e.Restarts y) →
    Vec.Computes e i (s.at next) ⟨saved, m, false⟩ fun b m' =>
      ∃ t : St, b = t.at next ∧ m' = t.mem ∧ C.Good t.mem ∧ Q t

/-- An instruction on registers. -/
def Rg (i : X86.Instr) (s : St) (Q : St → Prop) : Prop :=
  ∀ (e : WpEnv) x next, x.mem = s.mem → Vec.Computes e i (s.at next) x fun b m' =>
    ∃ t : St, b = t.at next ∧ m' = t.mem ∧ t.mem = s.mem ∧ Q t

theorem Rg.ex {C : Ctx} {i : X86.Instr} {s : St} {Q : St → Prop} (h : Rg i s Q) (g : C.Good s.mem) : Ex C i s Q := by
  refine ⟨(· = s.mem), rfl, fun m e => e ▸ g, ?_⟩
  rintro next m rfl onFault env saved e _ _ r o e'
  refine (h e ⟨saved, _, false⟩ next rfl r o e').mono ?_
  rintro _ _ _ ⟨h1, b, h2, t, h3, h4, h5, h6⟩
  exact ⟨h1, b, h2, t, h3, h4, h5 ▸ g, h6⟩

theorem Ex.mono {C : Ctx} {i : X86.Instr} {s : St} {P Q : St → Prop} (h : Ex C i s P) (k : ∀ t, P t → Q t) :
    Ex C i s Q := by
  obtain ⟨M, h1, h2, h3⟩ := h
  refine ⟨M, h1, h2, fun next m hm onFault env saved p rs r o e => (h3 next m hm onFault env saved p rs r o e).mono ?_⟩
  rintro _ _ _ ⟨g1, b, g2, t, g3, g4, g5, g6⟩
  exact ⟨g1, b, g2, t, g3, g4, g5, k t g6⟩

theorem Ex.reach {C : Ctx} {i : Item} {is : Items} {s : St} {Q : St → Prop} {off : Nat} (h : Ex C i.insn s Q)
    (ha : At C off (i :: is)) (k : ∀ t, Q t → C.Good t.mem → C.Reach t (off + i.bytes.length)) : C.Reach s off := by
  obtain ⟨M, here, good, h⟩ := h
  obtain ⟨h1, h2, h3, -⟩ := ha
  have low := C.low
  have rip : (Bits.ofNat 64 (C.base + off)).toNat = C.base + off := Nat.mod_eq_of_lt (by omega)
  refine Vec.Step.reaches (M := M) here ⟨i.bytes, i.insn, Bits.ofNat 64 (C.base + (off + i.bytes.length)),
    fun m hm => ⟨⟨?_, ?_, h3, ?_, fun _ _ _ => rfl⟩, fun onFault j saved => ?_⟩⟩
  · have := ((good m hm).text.drop off).take i.bytes.length
    rw [h1] at this
    show PointsTo C.space C.f m .execute (Bits.ofNat 64 (C.base + off)).toNat _
    rw [rip]; exact this
  · show (Bits.ofNat 64 (C.base + off)).toNat + _ ≤ _
    omega
  · show Bits.ofNat 64 (C.base + off) + Bits.ofNat 64 i.bytes.length = _
    rw [← Nat.add_assoc]; exact (BitVec.ofNat_add ..).symm
  · intro e o _ rs r o' e'
    refine (h _ m hm onFault _ saved o.user rs r o' e').mono ?_
    rintro _ _ _ ⟨g1, b, g2, t, g3, g4, g5, g6⟩
    refine ⟨g1, b, g2, ?_⟩
    rw [g3, g4]; exact k t g6 g5

/-! ## Lists -/

def Do (C : Ctx) (is : Items) (s : St) (Q : St → Prop) : Prop :=
  ∀ off, At C off is → C.Good s.mem → (∀ t, Q t → C.Good t.mem → C.Reach t (off + size is)) → C.Reach s off

variable {C : Ctx} {s : St} {P Q : St → Prop} {is js : Items}

theorem Do.nil (h : Q s) : Do C [] s Q := fun _ _ g k => k s h g

theorem Do.mono (h : Do C is s P) (k : ∀ t, P t → Q t) : Do C is s Q :=
  fun off ha g k' => h off ha g fun t p => k' t (k t p)

theorem Do.append (h : Do C is s P) (k : ∀ t, P t → Do C js t Q) : Do C (is ++ js) s Q := by
  intro off ha g k'
  rw [At.append] at ha
  refine h off ha.1 g fun t p gt => k t p _ ha.2 gt fun u q gu => ?_
  rw [Nat.add_assoc, ← size_append]; exact k' u q gu

theorem Do.cons {i : Item} (h : C.Good s.mem → Ex C i.insn s P) (k : ∀ t, P t → Do C is t Q) : Do C (i :: is) s Q := by
  intro off ha g k'
  refine (h g).reach ha fun t p gt => k t p _ ha.2.2.2 gt fun u q gu => ?_
  rw [Nat.add_assoc, ← size_cons]; exact k' u q gu

theorem Do.one {i : Item} (h : C.Good s.mem → Ex C i.insn s Q) : Do C [i] s Q := .cons h fun _ => .nil

theorem Do.rg {i : Item} (h : Rg i.insn s P) (k : ∀ t, P t → Do C is t Q) : Do C (i :: is) s Q := .cons h.ex k

/-! ## Jumps -/

def jmp (d : BitVec 64) : X86.Instr := .branch (.jmp .b64 d)
def jcc (c : Insn.Cond) (d : BitVec 64) : X86.Instr := .branch (.jcc c .b64 d)

/-- The place `d` bytes from `off` is `to`. -/
def Leads (C : Ctx) (off : Nat) (d : BitVec 64) (to : Nat) : Prop :=
  to ≤ C.code.length ∧ BitVec.ofNat 64 off + d = BitVec.ofNat 64 to

theorem Leads.target {off to : Nat} {d : BitVec 64} (h : Leads C off d to) :
    Bits.ofNat 64 (C.base + off) + d = Bits.ofNat 64 (C.base + to) := by
  have e : ∀ n, Bits.ofNat 64 (C.base + n) = BitVec.ofNat 64 C.base + BitVec.ofNat 64 n := fun n => BitVec.ofNat_add ..
  rw [e, e, BitVec.add_assoc, h.2]

theorem Leads.low {off to : Nat} {d : BitVec 64} (h : Leads C off d to) :
    (Bits.ofNat 64 (C.base + to)).toNat < 2 ^ 47 := by
  have := C.low; have := h.1
  show (C.base + to) % 2 ^ 64 < _
  omega

/-- An instruction that goes to `to`. -/
theorem reach_to {i : Item} {off to : Nat} (ha : At C off [i]) (g : C.Good s.mem)
    (h : ∀ (e : WpEnv) x, x.mem = s.mem → Vec.Computes e i.insn (s.at (Bits.ofNat 64 (C.base + (off + i.bytes.length)))) x
      fun b m' => b = s.at (Bits.ofNat 64 (C.base + to)) ∧ m' = s.mem)
    (k : C.Reach s to) : C.Reach s off := by
  obtain ⟨h1, h2, h3, -⟩ := ha
  have low := C.low
  have rip : (Bits.ofNat 64 (C.base + off)).toNat = C.base + off := Nat.mod_eq_of_lt (by omega)
  refine Vec.Step.reaches (M := (· = s.mem)) rfl ⟨i.bytes, i.insn, Bits.ofNat 64 (C.base + (off + i.bytes.length)),
    ?_⟩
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
  · intro e o _ rs r o' e'
    refine (h _ _ rfl r o' e').mono ?_
    rintro _ _ _ ⟨g1, b, g2, g3, g4⟩
    refine ⟨g1, b, g2, ?_⟩
    rw [g3, g4]; exact k

theorem Computes.jmp {w : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop} {d : BitVec 64}
    (low : (a.rip + d).toNat < 2 ^ 47) (k : Q { a with rip := a.rip + d } x.mem) : w.Computes (jmp d) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  exact .bind (.done rfl (.jump (target := r.rip + d) o low ⟨rfl, _, rfl, k⟩))

theorem Reach.jmp {i : Item} {d : BitVec 64} {off to : Nat} (e : i.insn = jmp d) (ha : At C off [i])
    (g : C.Good s.mem) (l : Leads C (off + i.bytes.length) d to) (k : C.Reach s to) : C.Reach s off := by
  refine reach_to ha g (fun w x hx => ?_) k
  rw [e]
  refine .ofInt (Computes.jmp ?_ ?_)
  · show (Bits.ofNat 64 _ + d).toNat < _
    rw [l.target]; exact l.low
  · show (_ : Vec.Registers) = _ ∧ _
    simp only [St.at, l.target]
    exact ⟨trivial, hx⟩

theorem Reach.jcc {i : Item} {c : Insn.Cond} {d : BitVec 64} {off to : Nat} (e : i.insn = jcc c d) (ha : At C off [i])
    (g : C.Good s.mem) (l : Leads C (off + i.bytes.length) d to)
    (k : C.Reach s (if c.holds s.flags then to else off + i.bytes.length)) : C.Reach s off := by
  refine reach_to ha g (fun w x hx => ?_) k
  rw [e]
  refine .ofInt (.jcc ?_ (fun h => ?_) fun h => ?_)
  · show (Bits.ofNat 64 _ + d).toNat < _
    rw [l.target]; exact l.low
  · have h : c.holds s.flags = true := h
    show (_ : Vec.Registers) = _ ∧ _
    simp only [St.at, l.target, h]
    exact ⟨rfl, hx⟩
  · have h : c.holds s.flags = false := h
    show (_ : Vec.Registers) = _ ∧ _
    simp only [St.at, h]
    exact ⟨rfl, hx⟩

/-! ## Jumps over code -/

theorem At.head {i : Item} {off : Nat} (h : At C off (i :: is)) : At C off [i] := ⟨h.1, h.2.1, h.2.2.1, trivial⟩

theorem At.le {off : Nat} (h : At C off is) (low : off ≤ C.code.length) : off + size is ≤ C.code.length := by
  induction is generalizing off with
  | nil => exact low
  | cons i is ih => rw [size_cons, ← Nat.add_assoc]; exact ih h.2.2.2 h.2.1

theorem Leads.over {off n : Nat} (h : off + n ≤ C.code.length) : Leads C off (BitVec.ofNat 64 n) (off + n) :=
  ⟨h, (BitVec.ofNat_add ..).symm⟩

/-- `is`, unless `c` holds. -/
theorem Do.skip {i : Item} {c : Insn.Cond} (e : i.insn = jcc c (BitVec.ofNat 64 (size is)))
    (ht : c.holds s.flags = true → Do C [] s Q) (hf : c.holds s.flags = false → Do C is s Q) : Do C (i :: is) s Q := by
  intro off ha g k
  rw [size_cons, ← Nat.add_assoc] at k
  refine Reach.jcc e ha.head g (.over (ha.2.2.2.le ha.2.1)) ?_
  split
  · rename_i h; exact ht h _ trivial g k
  · rename_i h; exact hf (Bool.eq_false_of_ne_true h) _ ha.2.2.2 g k

/-- `is` or `js`. -/
theorem Do.either {i j : Item} {c : Insn.Cond} (e : i.insn = jcc c (BitVec.ofNat 64 (size is + j.bytes.length)))
    (e' : j.insn = jmp (BitVec.ofNat 64 (size js)))
    (ht : c.holds s.flags = true → Do C js s Q) (hf : c.holds s.flags = false → Do C is s Q) :
    Do C (i :: (is ++ (j :: js))) s Q := by
  intro off ha g k
  have hb := At.append.1 ha.2.2.2
  have hj := hb.2.2.2.2
  have l1 := hb.1.le ha.2.1
  have l2 := hb.2.2.1
  have l3 := hj.le l2
  rw [size_cons, size_append, size_cons, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at k
  refine Reach.jcc e ha.head g (.over (by omega)) ?_
  split
  · rename_i h
    exact ht h _ (hj.cast (by omega)) g fun t q gt => (show off + i.bytes.length + (size is + j.bytes.length) + size js =
      off + i.bytes.length + size is + j.bytes.length + size js by omega) ▸ k t q gt
  · rename_i h
    refine hf (Bool.eq_false_of_ne_true h) _ hb.1 g fun t q gt => ?_
    exact Reach.jmp e' hb.2.head gt (.over l3) (k t q gt)

end X86Lower
