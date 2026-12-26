import X86Lower.EmitProof
import X86Lower.Save
import X86Lower.Tidy
import X86Lower.Index
import LeanNative.Roadmap.Loop.Mach.Main
import LeanNative.Roadmap.Loop.Mach.AssignProof
import LeanNative.Roadmap.Loop.Mach.OptProof

/-!
# The checker and the theorem

`check k f bytes` tests bytes against a program with the help of an untrusted hint. `check_correct`
covers every program, every hint and every byte list.
-/

namespace X86Lower

open X86 X86.User X86.User.WpEnv X86.Insn Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

/-! ## The code around the program -/

/-- The argument registers of the System V AMD64 convention. -/
def abi : Nat → Gpr
  | 0 => .rdi | 1 => .rsi | 2 => .rdx | 3 => .rcx | 4 => .r8 | _ => .r9

/-- The number of argument registers; a caller's buffer takes two. -/
def abiArgs (k : K) : Nat := argCount k.params + match k.out with | .into _ => 2 | _ => 0

def saves : Nat → List Nat → Items
  | _, [] => []
  | i, n :: ns => enc [.sse2] (saveI i (R n)) :: saves (i + 1) ns

def restores : Nat → List Nat → Items
  | _, [] => []
  | i, n :: ns => enc [.sse2] (restoreI (R n) i) :: restores (i + 1) ns

/-- Arguments 2 and 3 leave the scratch registers. -/
def moves (n : Nat) : Items :=
  (if 2 < n then [plain (movRR .r10 .rdx)] else []) ++ if 3 < n then [plain (movRR .r11 .rcx)] else []

/-- The registers of the caller that `c` writes. -/
def kept (c : Code Nat) : List Nat := (written c).filter (6 ≤ ·)

/-- All but the return. -/
def body (L : Option Length) (n : Nat) (c : Code Nat) : Items :=
  saves 0 (kept c) ++ (moves n ++ (emit L c ++ (plain (movRR .rax .rdi) :: restores 0 (kept c))))

def retItem : Item := plain Kernels.ret

/-! ## The checker -/

/-- What the search found: registers to clear at entry, the register of each virtual register, and the
live registers at the loop heads; the length of the vectors, `none` for a program without; `keep` if the caller's buffer is not
cleared, see `Full.lean`; the level of `optimize`. The registers `VR.new n` are not in `place`: `news` has the place plus 1 in bits
`8 * n` to `8 * n + 7`. -/
structure Found where
  len : Option Length := none
  zero : Live VR
  place : List (VR × Nat)
  heads : Hint VR
  keep : Bool := false
  level : Nat := 0
  news : Nat := 0
  deriving Inhabited

/-- 99 is no register, so `fit` rejects code with a virtual register that has no place. -/
def Found.at (f : Found) : VR → Nat
  | .new n => match Nat.mod (Nat.shiftRight f.news (Nat.mul 8 n)) 256 with
    | 0 => 99
    | p + 1 => p
  | r => (f.place.lookup r).getD 99

def isArg : VR → Bool
  | .arg _ => true
  | _ => false

/-- Only the `n` argument registers are live at entry, each in its place. -/
def entryOk (n : Nat) (ρ : VR → Nat) (L : Live VR) : Bool :=
  L.all fun r => !r.1 && match r.2 with
    | .arg p => ρ (.arg p) == p && decide (p < n)
    | _ => false

/-- The program with virtual registers. -/
def virtual (W : Nat) (zero : Live VR) (k : K) (keep : Bool) (level : Nat) : Code VR :=
  optimize W false level (tidy (fuse (index (comp W zero k keep) []).1))

/-- The instructions for the choices `f`. -/
def items (k : K) (f : Found) : Items :=
  match assign f.at (virtual (width f.len) f.zero k f.keep f.level) f.heads [(false, .res)] with
  | some (c, _) => body f.len (abiArgs k) c ++ [retItem]
  | none => []

/-- The CPU features that the code needs, and AVX-512 for every program with vectors, even if they are all unused. -/
def needs (k : K) (f : Found) : List Feature :=
  ((items k f).flatMap Item.need ++ if f.len.isSome then [Feature.avx512f] else []).eraseDups

def check (k : K) (f : Found) (bytes : List Byte) : Bool :=
  sup (width f.len) k && decide (abiArgs k ≤ 6) && !f.zero.any (fun r => !r.1 && isArg r.2) && f.at .res == 0 &&
    match assign f.at (virtual (width f.len) f.zero k f.keep f.level) f.heads [(false, .res)] with
    | some (c, L) =>
      fit f.len (written c) c && entryOk (abiArgs k) f.at L && decide ((kept c).length ≤ 6) &&
        (kept c).all (· < 12) && (items k f).all (fun i => !i.bytes.isEmpty) &&
        (items k f).flatMap (·.bytes) == bytes
    | none => false

/-! ## Before and after -/

abbrev View := X86.User.View Linux.interface Linux.State

/-- The bytes of the program's address space: 0 where nothing is readable. -/
def flat (v : View) (m : Contents) : FlatMem := shown v.kernel.space m

/-- Readable user memory that no other process changes. -/
def Readable (fp : Footprint) (v : View) (p : BitVec 64) : Prop :=
  p.toNat < 2 ^ 47 ∧ ∃ a, v.kernel.space.lookup .read p.toNat = some a ∧ fp.stable a

/-- The same, and writable. -/
def Writable (fp : Footprint) (v : View) (p : BitVec 64) : Prop :=
  Readable fp v p ∧ ∃ a, v.kernel.space.lookup .write p.toNat = some a ∧ fp.stable a ∧ fp.writable a

/-- The argument registers. -/
def argOf (g : Table Gpr U64) (n : Nat) : BitVec 64 := g.get (abi n)

/-- The caller's output buffer: `K.outSize` bytes from the pointer after the declared arguments. It is
empty for a program that returns a word. -/
def outPtr (k : K) (g : Table Gpr U64) : BitVec 64 := argOf g (argCount k.params)

def Buffer (k : K) (xs : List Arg) (g : Table Gpr U64) (p : BitVec 64) : Prop :=
  ∃ i, i < (k.outSize xs).toNat ∧ p = outPtr k g + BitVec.ofNat 64 i

/-- A store into the output buffer does not reach the byte that address `q` shows to an access of this kind. Two
addresses of a process may well show one physical byte; this is only about `q` and the buffer. -/
def Clear (k : K) (xs : List Arg) (g : Table Gpr U64) (v : View) (kind : AccessKind) (q : Nat) : Prop :=
  ∀ p a, Buffer k xs g p → v.kernel.space.lookup .write p.toNat = some a → v.kernel.space.lookup kind q ≠ some a

/-- Readable user memory that a store into the output buffer does not change. -/
def Input (k : K) (xs : List Arg) (g : Table Gpr U64) (fp : Footprint) (v : View) (p : BitVec 64) : Prop :=
  Readable fp v p ∧ Clear k xs g v .read p.toNat

/-- A call of the bytes at `base` with the arguments `xs`, which returns to `ret`. `features` are the CPU
features that the code needs. -/
structure Before (k : K) (features : List Feature) (xs : List Arg) (bytes : List Byte) (h : UserConfig)
    (fp : Footprint) (v : View) (base : Nat) (ret : U64) (a : Vec.Registers) (m : Contents) : Prop where
  text : PointsTo v.kernel.space fp m .execute base bytes
  textLow : base + bytes.length < 2 ^ 47
  rip : a.int.rip = Bits.ofNat 64 base
  /-- Words are in RDI, RSI, RDX, RCX, R8, R9 with open upper bits; each byte array is given by pointer and
  size, is readable, holds its bytes and is apart from the output buffer. -/
  args : Args (Input k xs a.int.gpr fp v) (Buffer k xs a.int.gpr) (argOf a.int.gpr) (flat v m) 0 k.params xs
  buffer : ∀ p, Buffer k xs a.int.gpr p → Writable fp v p
  /-- The buffer has no byte twice. -/
  once : ∀ p q a', Buffer k xs a.int.gpr p → v.kernel.space.lookup .write p.toNat = some a' →
    Buffer k xs a.int.gpr q → v.kernel.space.lookup .read q.toNat = some a' → q = p
  /-- The buffer is apart from the code. -/
  textClear : ∀ i, i < bytes.length → Clear k xs a.int.gpr v .execute (base + i)
  /-- The return address is on the stack. -/
  slot : PointsTo v.kernel.space fp m .read (a.int.gpr.get .rsp).toNat ret.toBytes
  slotClear : ∀ i, i < 8 → Clear k xs a.int.gpr v .read ((a.int.gpr.get .rsp).toNat + i)
  slotLow : (a.int.gpr.get .rsp).toNat < 2 ^ 47
  slotAligned : (a.int.gpr.get .rsp).toNat % 8 = 0
  retLow : ret.toNat < 2 ^ 47
  cpu : ∀ j, features.all (h.cfg.cpu j).has = true
  /-- Only for code with vectors: the operating system has switched on the AVX-512 state. -/
  os : features.contains .avx512f = true → Avx512 h

/-- The state after the return to the caller. -/
structure After (k : K) (xs : List Arg) (v : View) (ret : U64) (a : Vec.Registers) (m : Contents)
    (b : Vec.Registers) (m' : Contents) : Prop where
  rip : b.int.rip = ret
  /-- RSP is 8 higher: the return address is gone. -/
  rsp : b.int.gpr.get .rsp = a.int.gpr.get .rsp + 8#64
  /-- A word in RAX, zero-extended; or the pointer in RAX and the bytes in the caller's buffer. -/
  result : Result (outPtr k a.int.gpr) (b.int.gpr.get .rax) (flat v m') (k.denote xs)
  /-- Only the buffer changes. -/
  memory : ∀ x, (∀ p, Buffer k xs a.int.gpr p → v.kernel.space.lookup .write p.toNat ≠ some x) →
    m'.get x = m.get x
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.int.gpr.get g = a.int.gpr.get g
  df : b.int.flags.df = a.int.flags.df
  /-- Bits 128 to 511 of ZMM0 to ZMM15 are as before or 0, so no VZEROUPPER is needed. -/
  upper : ∀ r : VReg, r.toNat < 16 → (b.vec.get r).extractLsb' 128 384 = (a.vec.get r).extractLsb' 128 384 ∨
    (b.vec.get r).extractLsb' 128 384 = 0

/-! ## Machines without shared bytes -/

theorem args_imp {rd rd' wr : BitVec 64 → Prop} {A : Nat → BitVec 64} {m m' : FlatMem} {n : Nat} {ps : List PTy}
    {xs : List Arg} (h : Args rd wr A m n ps xs) (hr : ∀ p, rd p → ¬ wr p → rd' p) (hm : ∀ p, rd p → m' p = m p) :
    Args rd' wr A m' n ps xs := by
  induction h with
  | nil => exact .nil
  | word hv _ ih => exact .word hv ih
  | bytes hs hb hsp _ ih =>
    exact .bytes hs (fun i hi => (hm _ (hsp i hi).1).trans (hb i hi)) (fun i hi => ⟨hr _ (hsp i hi).1 (hsp i hi).2, (hsp i hi).2⟩) ih

/-- If no byte of the machine has two linear addresses, it is enough that the addresses are apart. -/
theorem Before.of_apart {k : K} {features : List Feature} {xs : List Arg} {bytes : List Byte} {h : UserConfig}
    {fp : Footprint} {v : View} {base : Nat} {ret : U64} {a : Vec.Registers} {m : Contents}
    (apart : v.kernel.space.Apart) (text : PointsTo v.kernel.space fp m .execute base bytes)
    (textLow : base + bytes.length < 2 ^ 47) (rip : a.int.rip = Bits.ofNat 64 base)
    (args : Args (Readable fp v) (Buffer k xs a.int.gpr) (argOf a.int.gpr) (flat v m) 0 k.params xs)
    (buffer : ∀ p, Buffer k xs a.int.gpr p → Writable fp v p ∧ (p.toNat < base ∨ base + bytes.length ≤ p.toNat) ∧
      (p.toNat < (a.int.gpr.get .rsp).toNat ∨ (a.int.gpr.get .rsp).toNat + 8 ≤ p.toNat))
    (slot : PointsTo v.kernel.space fp m .read (a.int.gpr.get .rsp).toNat ret.toBytes)
    (slotLow : (a.int.gpr.get .rsp).toNat < 2 ^ 47) (slotAligned : (a.int.gpr.get .rsp).toNat % 8 = 0)
    (retLow : ret.toNat < 2 ^ 47) (cpu : ∀ j, features.all (h.cfg.cpu j).has = true)
    (os : features.contains .avx512f = true → Avx512 h) : Before k features xs bytes h fp v base ret a m where
  text; textLow; rip; slot; slotLow; slotAligned; retLow; cpu; os
  args := args_imp args (fun q hq nb => ⟨hq, fun p _ hp e e' => nb (BitVec.eq_of_toNat_eq (apart _ _ _ _ _ e' e) ▸ hp)⟩) fun _ _ => rfl
  buffer p hp := (buffer p hp).1
  once _ _ _ _ e _ e' := BitVec.eq_of_toNat_eq (apart _ _ _ _ _ e' e)
  textClear i hi p _ hp e e' := by have := apart _ _ _ _ _ e' e; have := (buffer p hp).2.1; omega
  slotClear i hi p _ hp e e' := by have := apart _ _ _ _ _ e' e; have := (buffer p hp).2.2; omega

/-! ## The size of the result -/

theorem denote_size {W : Nat} {k : K} (hk : sup W k = true) {xs : List Arg} {b : ByteArray} (h : k.denote xs = .buf b) :
    b.size = (k.outSize xs).toNat := by
  simp only [sup, Bool.and_eq_true] at hk
  cases ho : k.out with
  | buf size => rw [ho] at hk; simp at hk
  | word w e => simp only [K.denote, ho] at h; cases h
  | into size =>
    simp only [K.denote, ho] at h
    cases h
    rw [K.run, exec_size]
    simp only [K.start, K.outSize, ho, St.lend, Bufs.get_put_same, size_zeros]
    rfl

/-! ## The code around the program: proof -/

variable {C : Ctx} {s t u : St} {ns : List Nat} {i : Nat} {g0 : Table Gpr U64}

/-- XMM `i` and the next ones hold the registers `ns` of `g0`. -/
def Held (g0 : Table Gpr U64) (s : St) : Nat → List Nat → Prop
  | _, [] => True
  | i, n :: ns => Bits.zext 64 (s.vec.get (X i)) = g0.get (R n) ∧ Held g0 s (i + 1) ns

theorem X_toNat (h : i < 32) : (X i).toNat = i := Nat.mod_eq_of_lt h

theorem Held.congr (h : Held g0 s i ns) (hi : i + ns.length ≤ 6)
    (e : ∀ v : VReg, i ≤ v.toNat → v.toNat < 6 → t.vec.get v = s.vec.get v) : Held g0 t i ns := by
  induction ns generalizing i with
  | nil => trivial
  | cons n ns ih =>
    simp only [List.length_cons] at hi
    refine ⟨?_, ih h.2 (by omega) fun v a b => e v (by omega) b⟩
    rw [e _ (by rw [X_toNat (by omega)]; exact Nat.le_refl _) (by rw [X_toNat (by omega)]; omega)]
    exact h.1

theorem Held.same (h : Held g0 s i ns) (e : t.vec = s.vec) : Held g0 t i ns := by
  induction ns generalizing i with
  | nil => trivial
  | cons n ns ih => exact ⟨e ▸ h.1, ih h.2⟩

/-- The state after the registers are saved. -/
structure Entered (i : Nat) (s t : St) : Prop where
  gpr : t.gpr = s.gpr
  flags : t.flags = s.flags
  mem : t.mem = s.mem
  vec : ∀ v : VReg, v.toNat < i → t.vec.get v = s.vec.get v
  high : ∀ v, (t.vec.get v).extractLsb' 128 384 = (s.vec.get v).extractLsb' 128 384

theorem saves_do (hi : i + ns.length ≤ 6) :
    Do C (saves i ns) s fun t => Entered i s t ∧ Held s.gpr t i ns := by
  induction ns generalizing i s with
  | nil => exact .nil ⟨⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩, trivial⟩
  | cons n ns ih =>
    simp only [List.length_cons] at hi
    refine Do.rg save_rg fun t ht => ?_
    refine (ih (i := i + 1) (s := { t with mem := t.mem }) (by omega)).mono fun u ⟨h, k⟩ => ?_
    have e : (X i).toNat = i := X_toNat (by omega)
    refine ⟨⟨h.gpr.trans ht.gpr, h.flags.trans ht.flags, h.mem.trans ht.mem, fun v hv => ?_, fun v => (h.high v).trans (ht.high v)⟩, ?_, ?_⟩
    · exact (h.vec v (by omega)).trans (ht.vec v fun c => by rw [c, e] at hv; omega)
    · rw [h.vec _ (by omega)]; exact ht.here
    · rwa [← ht.gpr]

theorem restores_do (h : Held g0 s i ns) : Do C (restores i ns) s fun t =>
    (∃ g, t = { s with gpr := g }) ∧ (∀ g, g ∉ ns.map R → t.gpr.get g = s.gpr.get g) ∧
      ∀ g ∈ ns.map R, t.gpr.get g = g0.get g := by
  induction ns generalizing i s with
  | nil => exact .nil ⟨⟨_, rfl⟩, fun _ _ => rfl, by simp⟩
  | cons n ns ih =>
    refine Do.rg restore_rg fun t ht => ?_
    subst ht
    refine (ih (i := i + 1) (s := s.set _ _) (h.2.same rfl)).mono fun u ⟨⟨g, e⟩, h2, h3⟩ =>
      ⟨⟨g, e⟩, fun g m => ?_, fun g m => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at m
      rw [h2 g m.2]; simp [St.set, Table.get_set', m.1]
    · by_cases m' : g ∈ ns.map R
      · exact h3 g m'
      · simp only [List.map_cons, List.mem_cons, m', or_false] at m
        rw [h2 g m', m]; simpa [St.set, Table.get_set'] using h.1

theorem moves_do {n : Nat} (hn : n ≤ 6) : Do C (moves n) s fun t =>
    Keep [.r10, .r11] [] s t ∧ ∀ p, p < n → rg t p = argOf s.gpr p := by
  have key : ∀ t : St, (∀ g ∈ [Gpr.rdi, .rsi, .r8, .r9], t.gpr.get g = s.gpr.get g) →
      (2 < n → t.gpr.get .r10 = s.gpr.get .rdx) → (3 < n → t.gpr.get .r11 = s.gpr.get .rcx) →
      ∀ p, p < n → rg t p = argOf s.gpr p := by
    intro t h h2 h3 p hp
    match p, hp with
    | 0, _ => exact h .rdi (by simp)
    | 1, _ => exact h .rsi (by simp)
    | 2, hp => exact h2 hp
    | 3, hp => exact h3 hp
    | 4, _ => exact h .r8 (by simp)
    | 5, _ => exact h .r9 (by simp)
    | p + 6, hp => omega
  rw [moves]
  by_cases h2 : 2 < n
  · rw [ite_eq_left h2]
    refine Do.append (P := fun t => Keep [.r10] [] s t ∧ t.gpr.get .r10 = s.gpr.get .rdx)
      (Do.rg movRR_wr fun t ht => .nil ⟨ht.1, ht.2.1⟩) fun t ⟨kt, et⟩ => ?_
    by_cases h3 : 3 < n
    · rw [ite_eq_left h3]
      refine Do.rg movRR_wr fun u ⟨ku, eu, _⟩ => .nil ⟨?_, key u ?_ ?_ ?_⟩
      · exact (kt.weaken (by simp) (by simp)).trans (ku.weaken (by simp) (by simp))
      · intro g m
        rw [ku.gpr g (by simp at m; rcases m with rfl | rfl | rfl | rfl <;> decide),
          kt.gpr g (by simp at m; rcases m with rfl | rfl | rfl | rfl <;> decide)]
      · intro _; rw [ku.gpr _ (by decide)]; exact et
      · intro _; rw [eu, kt.gpr _ (by decide)]
    · rw [ite_eq_right h3]
      refine .nil ⟨kt.weaken (by simp) (by simp), key t ?_ (fun _ => et) fun h => absurd h h3⟩
      intro g m
      rw [kt.gpr g (by simp at m; rcases m with rfl | rfl | rfl | rfl <;> decide)]
  · rw [ite_eq_right h2, ite_eq_right (by omega)]
    exact .nil ⟨.refl s, key s (fun _ _ => rfl) (fun h => absurd h h2) fun h => by omega⟩

theorem R_rsp (n : Nat) : R n ≠ .rsp := by unfold R; split <;> decide

/-- The registers that belong to the caller. -/
abbrev callee : List Gpr := [.rbx, .rbp, .r12, .r13, .r14, .r15]

theorem R_callee {n : Nat} (h : R n ∈ callee) : 6 ≤ n := by
  match n, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h => exact absurd h (by decide)
  | n + 6, _ => omega

/-- What the code leaves, besides the result. -/
structure Left (s t : St) : Prop where
  rsp : t.gpr.get .rsp = s.gpr.get .rsp
  saved : ∀ g ∈ callee, t.gpr.get g = s.gpr.get g
  df : t.flags.df = s.flags.df
  upper : ∀ r : VReg, r.toNat < 16 → (t.vec.get r).extractLsb' 128 384 = (s.vec.get r).extractLsb' 128 384 ∨
    (t.vec.get r).extractLsb' 128 384 = 0

theorem body_do {n : Nat} {c : Code Nat} {L : Option Length} {P : MSt (width L) Nat → Prop} (hn : n ≤ 6) (hA : L.isSome = true → Avx512 C.h) (hf : fit L (written c) c = true)
    (hk : (kept c).length ≤ 6)
    (hr : ∀ T : MSt (width L) Nat, (∀ p, p < n → T.x p = argOf s.gpr p) → T.m = C.flat s.mem →
      ∃ T', Runs C.rd C.wr c T T' ∧ P T') :
    Do C (body L n c) s fun t => (∃ T, P T ∧ t.gpr.get .rax = T.x 0 ∧ T.m = C.flat t.mem) ∧ Left s t := by
  refine Do.append (saves_do (by omega)) fun t1 ⟨e1, h1⟩ => ?_
  refine Do.append (moves_do hn) fun t2 ⟨k2, a2⟩ => ?_
  obtain ⟨T', run, hP⟩ := hr ⟨rg t2, fun n => (t2.vec.get (V n)).setWidth (width L), C.flat t2.mem⟩
    (fun p hp => by rw [← e1.gpr]; exact a2 p hp) (by rw [k2.mem, e1.mem])
  refine Do.append (emit_does hA run hf t2 ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩) fun t3 ⟨h3, s3⟩ => ?_
  refine Do.rg movRR_wr fun t4 ⟨k4, r4, _⟩ => ?_
  have held : Held s.gpr t4 0 (kept c) := h1.congr (by omega) fun v _ hv => by
    rw [k4.vec v (by simp), s3.vec v hv, k2.vec v (by simp)]
  refine (restores_do held).mono fun t5 ⟨⟨g, e5⟩, keep5, back5⟩ => ?_
  have other : ∀ g, g ∉ scr → g ∉ [Gpr.r10, .r11] → g ∉ (written c).map R → t5.gpr.get g = s.gpr.get g := by
    intro g a b d
    rw [keep5 g fun m => d ?_, k4.gpr g ?_, s3.gpr g a d, k2.gpr g b, e1.gpr]
    · intro m; exact a (by simp at m; simp [m])
    · obtain ⟨n, m, e⟩ := List.mem_map.1 m
      exact e ▸ List.mem_map_of_mem (List.mem_filter.1 m).1
  refine ⟨⟨T', hP, ?_, ?_⟩, ?_, fun g m => ?_, ?_, fun r hr => ?_⟩
  · rw [keep5 _ fun m => ?_, r4]
    · exact h3.x 0 (by omega)
    · obtain ⟨n, -, e⟩ := List.mem_map.1 m
      exact R_ne (by simp) n e
  · rw [h3.m, e5, ← k4.mem]
  · refine other _ (by decide) (by decide) fun m => ?_
    obtain ⟨n, -, e⟩ := List.mem_map.1 m
    exact R_rsp n e
  · by_cases h : g ∈ (written c).map R
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
      exact back5 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hn, by simpa using R_callee m⟩))
    · refine other g ?_ ?_ h <;> (simp at m; rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  · rw [e5]
    show t4.flags.df = _
    rw [k4.df, s3.df, k2.df, e1.flags]
  · rw [e5]
    show (t4.vec.get r).extractLsb' 128 384 = _ ∨ _
    rw [k4.vec r (by simp), ← e1.high r, ← k2.vec r (by simp)]
    exact (s3.clean r hr).imp (fun e => by rw [e]) id

/-! ## The return, and the theorem -/

theorem reach_ret {off : Nat} {w : U64} (ha : At C off [retItem]) (g : C.Good s.mem)
    (held : PointsTo C.space C.f s.mem .read (s.gpr.get .rsp).toNat w.toBytes)
    (aligned : (s.gpr.get .rsp).toNat % 8 = 0) (low : (s.gpr.get .rsp).toNat < 2 ^ 47) (target : w.toNat < 2 ^ 47)
    (k : C.Fin ((s.set .rsp (s.gpr.get .rsp + 8#64)).at w) s.mem) : C.Reach s off := by
  obtain ⟨h1, h2, h3, -⟩ := ha
  have clow := C.low
  have rip : (Bits.ofNat 64 (C.base + off)).toNat = C.base + off := Nat.mod_eq_of_lt (by omega)
  refine Vec.Step.reaches (M := (· = s.mem)) rfl ⟨retItem.bytes, Kernels.ret,
    Bits.ofNat 64 (C.base + (off + retItem.bytes.length)), ?_⟩
  rintro m rfl
  refine ⟨⟨?_, ?_, h3, ?_, fun _ _ _ => rfl⟩, fun onFault j saved => ?_⟩
  · have := (g.text.drop off).take retItem.bytes.length
    rw [h1] at this
    show PointsTo C.space C.f _ .execute (Bits.ofNat 64 (C.base + off)).toNat _
    rw [rip]; exact this
  · show (Bits.ofNat 64 (C.base + off)).toNat + _ ≤ _
    omega
  · show Bits.ofNat 64 (C.base + off) + Bits.ofNat 64 retItem.bytes.length = _
    rw [← Nat.add_assoc]; exact (BitVec.ofNat_add ..).symm
  · intro e o _ rs
    exact .ofInt (ret_rule o.user (rs _ rfl rfl) aligned low rfl target held (.done k))

/-- The items lie at `off` if the rest of the code is their bytes. -/
theorem at_of_bytes {features : List Feature} (hc : ∀ j, features.all (C.h.cfg.cpu j).has = true) :
    ∀ {is : Items} {off : Nat}, C.code.drop off = is.flatMap (·.bytes) → (∀ i ∈ is, i.bytes ≠ []) →
      (∀ i ∈ is, ∀ x ∈ i.need, x ∈ features) → At C off is
  | [], _, _, _, _ => trivial
  | i :: is, off, h, hb, hn => by
    rw [List.flatMap_cons] at h
    have len := congrArg List.length h
    rw [List.length_drop, List.length_append] at len
    have pos : 0 < i.bytes.length := List.length_pos_iff.2 (hb i (.head _))
    refine ⟨by rw [h, List.take_left], by omega, fun j => ?_, at_of_bytes hc ?_ (fun j m => hb j (.tail _ m))
      fun j m => hn j (.tail _ m)⟩
    · refine decodes_of i.need ?_ (i.valid.resolve_left (hb i (.head _)))
      exact List.all_eq_true.2 fun x m => List.all_eq_true.1 (hc j) x (hn i (.head _) x m)
    · rw [← List.drop_drop, h, List.drop_left]

/-- **Correctness for all programs.** If the checker accepts `bytes` for `k`, with any hint, then every run
from a call of `bytes` with arguments `xs` in the contract of `k` returns to the caller with the value
`K.denote k xs`. `Vec.Reaches` is about each instruction decoded from memory, all answers to the model's
nondeterministic questions, and restarts after page faults; `total` below is about whole machines. -/
theorem check_correct {k : K} {f : Found} {bytes : List Byte} (hc : check k f bytes = true)
    {xs : List Arg} (hb : k.inBounds xs = true) (full : f.keep = true → AnyStart k xs)
    {h : UserConfig} {fp : Footprint} {v : View} {base : Nat} {ret : U64}
    {a : Vec.Registers} {m : Contents} (hs : Before k (needs k f) xs bytes h fp v base ret a m) :
    Vec.Reaches h fp v (After k xs v ret a m) a m := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨hk, hn⟩, hz⟩, hres⟩, hc⟩ := hc
  split at hc
  · rename_i c L hasg
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hfit, hent⟩, hlen⟩, -⟩, hne⟩, hbytes⟩ := hc
    let C : Ctx := {
      h, f := fp, v, base, code := bytes, m0 := m
      rd := Input k xs a.int.gpr fp v
      wr := Buffer k xs a.int.gpr
      Fin := After k xs v ret a m
      text := hs.text
      low := hs.textLow
      textClear := fun p x hp e i hi => hs.textClear i hi p x hp e
      once := fun p q x hp e hq e' => hq.elim (fun hq => absurd e' (hq.2 p x hp e)) fun hq => hs.once p q x hp e hq e'
      user := fun p hp => hp.elim (·.1.1) fun hp => (hs.buffer p hp).1.1
      read := fun p hp => hp.elim (·.1.2) fun hp => (hs.buffer p hp).1.2
      write := fun p hp => (hs.buffer p hp).2 }
    have hbuf : Span (Buffer k xs a.int.gpr) (argOf a.int.gpr (argCount k.params)) (k.outSize xs).toNat :=
      fun i hi => ⟨i, hi, rfl⟩
    obtain ⟨t', hr, hres'⟩ := comp_runs hk f.zero full (fun r hr p e => by
      rw [List.any_eq_false] at hz
      exact hz r hr (by rw [e]; rfl)) hb (args_imp hs.args (m' := C.flat m) (fun _ h _ => h) fun p hp => C.flat_in (.inl hp)) hbuf
    obtain ⟨t1, hr, hx, hm1⟩ := optimize_runs false f.level (tidy_runs (fuse_runs (index_runs (E := []) hr nofun).1))
    have hA : f.len.isSome = true → Avx512 h := fun e => hs.os (by
      rw [needs, ite_eq_left e, List.contains_iff_mem, List.mem_eraseDups]; simp)
    let s : St := ⟨a.int.gpr, a.int.flags, a.vec, a.mask, m⟩
    have hdo : Do C (body f.len (abiArgs k) c) s fun t => (∃ T : MSt (width f.len) Nat, Result (outPtr k a.int.gpr) (T.x 0) T.m (k.denote xs) ∧
        t.gpr.get .rax = T.x 0 ∧ T.m = C.flat t.mem) ∧ Left s t := by
      refine body_do (P := fun T => Result (outPtr k a.int.gpr) (T.x 0) T.m (k.denote xs)) hn hA hfit hlen fun T hT hm => ?_
      have ha : Agree f.at L ⟨initX (argOf a.int.gpr), fun _ => 0, C.flat m⟩ T := by
        have hent := List.all_eq_true.1 hent
        refine ⟨fun r hr => ?_, fun r hr => ?_, hm⟩
        · have := hent _ hr
          cases r <;> simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq] at this
          rename_i p
          show T.x (f.at (.arg p)) = argOf a.int.gpr p
          rw [this.1]; exact hT p this.2
        · have := hent _ hr
          simp at this
      obtain ⟨T', hT', ha'⟩ := assign_runs hr hasg ha
      refine ⟨T', hT', ?_⟩
      have e := ha'.x .res (by simp)
      rw [hres] at e
      rw [e, ha'.m, hx, hm1]; exact hres'
    have hitems : items k f = body f.len (abiArgs k) c ++ [retItem] := by simp only [items, hasg]
    have hat : At C 0 (body f.len (abiArgs k) c ++ [retItem]) := by
      refine at_of_bytes (features := needs k f) hs.cpu ?_ (fun i m => ?_) fun i m x mx => ?_
      · rw [← hitems, hbytes]; rfl
      · rw [← hitems] at m
        have := List.all_eq_true.1 hne i m
        simpa using this
      · rw [needs, List.mem_eraseDups, hitems]
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨i, m, mx⟩)
    have hat := At.append.1 hat
    have start : C.Reach s 0 := by
      refine hdo 0 hat.1 (fun _ _ => rfl) fun t ⟨⟨T, hT, hax, hTm⟩, hl⟩ gt => ?_
      have hsp : t.gpr.get .rsp = a.int.gpr.get .rsp := hl.rsp
      refine reach_ret (w := ret) hat.2 gt ?_ (by rw [hsp]; exact hs.slotAligned) (by rw [hsp]; exact hs.slotLow) hs.retLow ?_
      · rw [hsp]
        refine hs.slot.congr fun j x within found _ => gt x fun p hp e => ?_
        rw [size_toBytes] at within
        exact hs.slotClear j within p x hp e found
      · have get : ∀ g, g ≠ .rsp → (t.gpr.set .rsp (t.gpr.get .rsp + 8#64)).get g = t.gpr.get g := fun g hg => by
          simp [Table.get_set', hg]
        refine ⟨rfl, ?_, ?_, gt, fun g mg => ?_, hl.df, hl.upper⟩
        · show (t.gpr.set .rsp (t.gpr.get .rsp + 8#64)).get .rsp = _
          rw [hsp]; simp [Table.get_set']
        · show Result _ ((t.gpr.set .rsp (t.gpr.get .rsp + 8#64)).get .rax) (flat v t.mem) _
          rw [get _ (by decide), hax]
          rw [hTm] at hT
          cases hd : k.denote xs with
          | word w e => rw [hd] at hT; exact hT
          | buf b =>
            rw [hd] at hT
            refine ⟨hT.1, fun i hi => ?_⟩
            exact (C.flat_in (.inr ⟨i, denote_size hk hd ▸ hi, rfl⟩)).symm.trans (hT.2 i hi)
        · refine (get g ?_).trans (hl.saved g mg)
          rintro rfl; exact absurd mg (by decide)
    have e : s.at (Bits.ofNat 64 (C.base + 0)) = a := by
      show (⟨⟨a.int.gpr, Bits.ofNat 64 base, a.int.flags⟩, a.vec, a.mask⟩ : Vec.Registers) = a
      rw [← hs.rip]
    have := start
    rw [Ctx.Reach, e] at this
    exact this
  · cases hc

end X86Lower
