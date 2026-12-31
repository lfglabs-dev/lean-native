import Installed.Branch
import Image.Proof

/-!
# From an accepted file to a correct call on x86-64

`call_correct` and `callFast_correct`: at every branch that the checker of the linked file reports, the CPU model goes to the
proved bytes, runs them and comes back with the result of `K.denote`. `call_total` and `callFast_total` are about whole machines.
`object_call_correct` and the three others with `object_` say the same with the branch that the compiler wrote.

The branch is `call` or `jmp`, as the byte in memory says (`isCall`), and this is the one in the object of the caller
(`isCall_of_object`). After `call`, control returns to the instruction after
it. A `jmp` is a tail call: control returns to the address that RSP points at before it, in the caller's caller.
-/

namespace Installed

open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem Kernels X86Lower LeanNative.Loop.Mach
open LeanNative.Loop hiding St

/-! ## The loader's memory and the machine's -/

/-- What is assumed of the operating system besides `Image.Loaded`: `m`, the memory that the loader made, is what the page
table `v` and the physical memory `mem` give at the time of the call. `used` are the addresses of the kernel and the
branch. Any page may be mapped at other addresses too; only the code of the file must not be mapped writable. -/
structure Agree (used : Nat → Prop) (m : Image.Memory) (fp : Footprint) (v : View) (mem : Contents) : Prop where
  /-- Linux maps no user page at 2^47 - 4096 or higher. -/
  low : ∀ a, used a → a < 2 ^ 47 - 4096
  /-- An executable address of the file that is not writable still has its byte, and nobody writes or remaps it during the
  call (`fp.code`). -/
  text : ∀ a, used a → m.x a = true → m.w a = false →
    ∃ c, v.kernel.space.lookup .execute a = some c ∧ mem.get c = (m.byte a).toBitVec ∧ fp.code c
  /-- No page is writable that is not so in `m`. -/
  write : ∀ a c, v.kernel.space.lookup .write a = some c → m.w a = true
  /-- A writable address that shows the physical byte of an executable one does so in `m` too: nobody has mapped the program
  file again, shared and writable. Further mappings that only read are allowed. -/
  phys : ∀ a a' c, v.kernel.space.lookup .write a = some c → v.kernel.space.lookup .execute a' = some c →
    m.phys a = m.phys a'

/-- The addresses of `size` bytes of code at `base` and of the branch at `site`. -/
def Used (base size site a : Nat) : Prop := (base ≤ a ∧ a < base + size) ∨ (site ≤ a ∧ a < site + 5)

def bits (code : ByteArray) : List Byte := code.data.toList.map (·.toBitVec)

theorem bits_length (code : ByteArray) : (bits code).length = code.size := by simp [bits]

variable {used : Nat → Prop} {m : Image.Memory} {fp : Footprint} {v : View} {mem : Contents} {code : ByteArray}
  {base site : Nat} {sites : List Nat}

theorem text_of_installed (h : Image.Installed .x86_64 code m base sites) (hm : Agree used m fp v mem)
    (hu : ∀ i, i < code.size → used (base + i)) : PointsTo v.kernel.space fp mem .execute base (bits code) := by
  refine ⟨fun i b hi => ?_⟩
  obtain ⟨u, hu', rfl⟩ : ∃ u, code.data.toList[i]? = some u ∧ u.toBitVec = b := by
    simpa [bits, List.getElem?_map, Option.map_eq_some_iff] using hi
  obtain ⟨hlt, hu'⟩ := List.getElem?_eq_some_iff.1 hu'
  have hlt : i < code.size := by simpa using hlt
  have p := h.perms i hlt
  obtain ⟨c, h1, h2, h3⟩ := hm.text _ (hu i hlt) p.2.2 p.2.1
  refine ⟨c, h1, ?_, h3⟩
  rw [h2, h.bytes i hlt, ← hu']; rfl

/-- No writable address shows a byte of the code. -/
theorem never_written (h : Image.Installed .x86_64 code m base sites) (hm : Agree used m fp v mem) {i a : Nat} {c : PAddr}
    (hi : i < code.size) (w : v.kernel.space.lookup .write a = some c) :
    v.kernel.space.lookup .execute (base + i) ≠ some c := fun x => by
  have e := h.alone i hi a (hm.phys _ _ _ w x)
  subst e
  exact absurd (hm.write _ _ w) (by simp [(h.perms i hi).2.1])

/-! ## The branch -/

/-- The branch at `site` is `call`, else `jmp`. -/
def isCall (m : Image.Memory) (site : Nat) : Bool := m.byte site == 0xe8

theorem rel_eq (w : BitVec 32) : rel w = BitVec.ofInt 64 (Image.signed 32 w.toNat) := by
  have h : w.toInt = Image.signed 32 w.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]
    unfold Image.signed
    split <;> split <;> omega
  rw [rel, BitVec.signExtend, h]

/-- Four bytes, least first. -/
theorem four_bytes (b0 b1 b2 b3 : Byte) : Bits.toBytes (n := 32) (b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3] := by
  have h : ∀ i, i < 4 → ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32) >>> (8 * i)).setWidth 8 = [b0, b1, b2, b3].getD i 0#8 := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have key (j : Nat) : BitVec.getLsbD (w := 8 + 8 + 8 + 8) (BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0) j =
        if j < 8 then BitVec.getLsbD b0 j else if j - 8 < 8 then BitVec.getLsbD b1 (j - 8) else
          if j - 8 - 8 < 8 then BitVec.getLsbD b2 (j - 8 - 8) else BitVec.getLsbD b3 (j - 8 - 8 - 8) := by
      have app {n k : Nat} (x : BitVec n) (y : BitVec k) (i : Nat) :
          (BitVec.append x y).getLsbD i = if i < k then y.getLsbD i else x.getLsbD (i - k) := BitVec.getLsbD_append
      rw [app, app, app]
    refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    refine (congrArg (decide (j < 8) && ·) (key (8 * i + j))).trans ?_
    rcases this with rfl | rfl | rfl | rfl
    · rw [ite_eq_left (by omega)]; simp [hj]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), show 8 * 1 + j - 8 = j by omega]; simp [hj]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 8 * 2 + j - 8 - 8 = j by omega]; simp [hj]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 8 * 3 + j - 8 - 8 - 8 = j by omega]; simp [hj]
  refine List.ext_getElem (by simp [Bits.toBytes]) fun i h1 h2 => ?_
  have hi : i < 4 := h2
  have := h i hi
  simp only [Bits.toBytes, List.getElem_map, List.getElem_range]
  refine this.trans ?_
  rw [List.getD, List.getElem?_eq_getElem h2]; rfl

/-- The bytes of the branch, and what they mean. -/
theorem branch_bytes (h : Image.Reaches .x86_64 m site base) (hm : Agree used m fp v mem)
    (hu : ∀ i, i < 5 → used (site + i)) : ∃ w : BitVec 32,
      PointsTo v.kernel.space fp mem .execute site (opcode (isCall m site) :: Bits.toBytes (n := 32) w) ∧
      Bits.ofNat 64 (site + 5) + rel w = Bits.ofNat 64 base := by
  obtain ⟨-, -, hb, hp⟩ := h
  simp only [Image.branch] at hb
  split at hb
  case isFalse => cases hb
  rename_i hc
  refine ⟨(m.byte (site + 4)).toBitVec ++ (m.byte (site + 3)).toBitVec ++ (m.byte (site + 2)).toBitVec ++
    (m.byte (site + 1)).toBitVec, ?_, ?_⟩
  · rw [four_bytes]
    have op : opcode (isCall m site) = (m.byte (site + 0)).toBitVec := by
      simp only [Nat.add_zero, Bool.or_eq_true, decide_eq_true_eq] at hc ⊢
      unfold isCall opcode
      rcases hc with hc | hc <;> rw [hc] <;> rfl
    refine ⟨fun i b hi => ?_⟩
    have hi' : i < 5 := by have := (List.getElem?_eq_some_iff.1 hi).1; simpa using this
    have p := hp i hi'
    obtain ⟨c, h1, h2, h3⟩ := hm.text _ (hu i hi') p.2.2 p.2.1
    refine ⟨c, h1, h2.trans ?_, h3⟩
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi
    · rw [← hi, op]
    all_goals exact hi
  · rw [rel_eq]
    have e : ((m.byte (site + 4)).toBitVec ++ (m.byte (site + 3)).toBitVec ++ (m.byte (site + 2)).toBitVec ++
        (m.byte (site + 1)).toBitVec : BitVec 32).toNat = (m.byte (site + 1)).toNat + 2 ^ 8 * (m.byte (site + (1 + 1))).toNat +
        2 ^ 16 * (m.byte (site + (1 + 2))).toNat + 2 ^ 24 * (m.byte (site + (1 + 3))).toNat := by
      have b1 := (m.byte (site + 1)).toNat_lt; have b2 := (m.byte (site + 2)).toNat_lt
      have b3 := (m.byte (site + 3)).toNat_lt
      simp only [BitVec.toNat_append, UInt8.toNat_toBitVec]
      rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
        ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
      simp only [Nat.shiftLeft_eq, Nat.reduceAdd]
      omega
    rw [e]
    have := Option.some.inj hb
    show BitVec.ofNat 64 _ + _ = BitVec.ofNat 64 _
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 1; omega

/-! ## Before the branch and after the return -/

/-- Where the return address is when the kernel starts: `call` pushes it, `jmp` leaves the one of the caller's caller. -/
def slot (call : Bool) (a : Vec.Registers) : U64 := if call then a.int.gpr.get .rsp - 8#64 else a.int.gpr.get .rsp

/-- Where the kernel returns to. `back` matters only for `jmp`: the address on the stack. -/
def returnsTo (call : Bool) (site : Nat) (back : U64) : U64 := if call then Bits.ofNat 64 (site + 5) else back

/-- `call` does not change the byte that address `q` shows. -/
def Unpushed (call : Bool) (a : Vec.Registers) (v : View) (q : Nat) : Prop :=
  call = true → ∀ i c, i < 8 → v.kernel.space.lookup .write ((slot call a).toNat + i) = some c →
    v.kernel.space.lookup .read q ≠ some c

/-- What the caller has to do, as System V wants it, stated before the branch: arguments in RDI, RSI, RDX, RCX, R8, R9,
buffers in place, RSP aligned, the CPU features there. -/
structure Ready (k : K) (features : List Feature) (xs : List Arg) (h : UserConfig) (fp : Footprint) (v : View)
    (call : Bool) (back : U64) (a : Vec.Registers) (mem : Contents) : Prop where
  /-- Inputs are readable, hold their bytes, and are changed neither by a store into the output buffer nor by the push. -/
  args : Args (fun p => Input k xs a.int.gpr fp v p ∧ Unpushed call a v p.toNat) (Buffer k xs a.int.gpr)
    (argOf a.int.gpr) (flat v mem) 0 k.params xs
  buffer : ∀ p, Buffer k xs a.int.gpr p → Writable fp v p
  /-- The buffer has no byte twice. -/
  once : ∀ p q c, Buffer k xs a.int.gpr p → v.kernel.space.lookup .write p.toNat = some c →
    Buffer k xs a.int.gpr q → v.kernel.space.lookup .read q.toNat = some c → q = p
  /-- A store into the buffer does not reach the return address. -/
  slotClear : ∀ i, i < 8 → Clear k xs a.int.gpr v .read ((slot call a).toNat + i)
  slotLow : (slot call a).toNat < 2 ^ 47
  slotAligned : (slot call a).toNat % 8 = 0
  /-- `call`: there is stack for the return address. -/
  push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i)
  /-- `jmp`: RSP points at a return address. -/
  tail : call = false → back.toNat < 2 ^ 47 ∧
    PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes
  cpu : ∀ j, features.all (h.cfg.cpu j).has = true
  /-- Only for code with vectors: the operating system has switched on the AVX-512 state. -/
  os : features.contains .avx512f = true → Avx512 h

/-- The state after the return, compared with the state before the branch. -/
structure Done (k : K) (xs : List Arg) (v : View) (call : Bool) (site : Nat) (back : U64) (a : Vec.Registers)
    (mem : Contents) (b : Vec.Registers) (mem' : Contents) : Prop where
  rip : b.int.rip = returnsTo call site back
  /-- `call`: RSP is as before. `jmp`: RSP is 8 higher, as after the return of the caller itself. -/
  rsp : b.int.gpr.get .rsp = if call then a.int.gpr.get .rsp else a.int.gpr.get .rsp + 8#64
  /-- A word in RAX, zero-extended; or the pointer in RAX and the bytes in the caller's buffer. -/
  result : Result (outPtr k a.int.gpr) (b.int.gpr.get .rax) (flat v mem') (k.denote xs)
  /-- Only the buffer changes, and for `call` the 8 bytes below RSP. -/
  memory : ∀ c, (∀ p, Buffer k xs a.int.gpr p → v.kernel.space.lookup .write p.toNat ≠ some c) →
    (call = true → ∀ i, i < 8 → v.kernel.space.lookup .write ((slot call a).toNat + i) ≠ some c) →
    mem'.get c = mem.get c
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.int.gpr.get g = a.int.gpr.get g
  df : b.int.flags.df = a.int.flags.df
  upper : ∀ r : VReg, r.toNat < 16 → (b.vec.get r).extractLsb' 128 384 = (a.vec.get r).extractLsb' 128 384 ∨
    (b.vec.get r).extractLsb' 128 384 = 0

/-! ## One step -/

/-- The registers after the branch to `base`. -/
def enter (call : Bool) (base : Nat) (a : Vec.Registers) : Vec.Registers :=
  { a with int := { a.int.set .rsp (slot call a) with rip := Bits.ofNat 64 base } }

/-- The memory after the branch. -/
def pushed (call : Bool) (site : Nat) (v : View) (a : Vec.Registers) (mem : Contents) : Contents :=
  if call then v.kernel.space.store mem (slot call a).toNat (Bits.ofNat 64 (site + 5) : U64).toBytes else mem

variable {k : K} {fs : List Feature} {xs : List Arg} {cfg : UserConfig} {call : Bool} {back : U64} {a : Vec.Registers}

theorem reach_branch {Q : Vec.Registers → Contents → Prop} {w : BitVec 32} (rip : a.int.rip = Bits.ofNat 64 site)
    (text : PointsTo v.kernel.space fp mem .execute site (opcode call :: Bits.toBytes (n := 32) w))
    (low : site + 5 < 2 ^ 47) (low' : base < 2 ^ 47) (goes : Bits.ofNat 64 (site + 5) + rel w = Bits.ofNat 64 base)
    (slotLow : (slot call a).toNat < 2 ^ 47) (slotAligned : (slot call a).toNat % 8 = 0)
    (push : call = true → ∃ old, old.length = 8 ∧ PointsTo v.kernel.space fp mem .write (slot call a).toNat old)
    (go : Vec.Reaches cfg fp v Q (enter call base a) (pushed call site v a mem)) : Vec.Reaches cfg fp v Q a mem := by
  have at_site : (Bits.ofNat 64 site).toNat = site := Nat.mod_eq_of_lt (by omega)
  have at_base : (Bits.ofNat 64 base).toNat = base := Nat.mod_eq_of_lt (by omega)
  have len : (opcode call :: Bits.toBytes (n := 32) w).length = 5 := by simp [Bits.toBytes]
  refine Vec.Step.reaches (M := (· = mem)) rfl ⟨opcode call :: Bits.toBytes (n := 32) w, branchInsn call (rel w),
    Bits.ofNat 64 (site + 5), ?_⟩
  rintro mem rfl
  refine ⟨⟨?_, ?_, fun _ => branch_decodes call w, ?_, fun _ _ _ => rfl⟩, fun onFault j saved => ?_⟩
  · rw [rip, at_site]; exact text
  · rw [rip, at_site, len]; omega
  · rw [rip, len]; exact (BitVec.ofNat_add ..).symm
  · intro s o e rs
    refine .ofInt ?_
    cases call with
    | true =>
      obtain ⟨old, size, held⟩ := push rfl
      refine Computes.call o.user (rs _ rfl rfl) slotAligned slotLow ?_ ?_ held size ?_
      · show a.int.gpr.get .rsp = a.int.gpr.get .rsp - 8#64 + 8#64
        rw [BitVec.sub_add_cancel]
      · show (Bits.ofNat 64 (site + 5) + rel w).toNat < _
        rw [goes, at_base]; exact low'
      · show Vec.Reaches cfg fp v Q { a with int := { a.int.set .rsp (slot true a) with rip := Bits.ofNat 64 (site + 5) + rel w } } _
        rw [goes]; exact go
    | false =>
      refine X86Lower.Computes.jmp ?_ ?_
      · show (Bits.ofNat 64 (site + 5) + rel w).toNat < _
        rw [goes, at_base]; exact low'
      · show Vec.Reaches cfg fp v Q { a with int := { a.int with rip := Bits.ofNat 64 (site + 5) + rel w } } _
        rw [goes]
        have : a.int.gpr.set .rsp (a.int.gpr.get .rsp) = a.int.gpr := by
          refine Table.ext _ _ fun g => ?_
          rw [Table.get_set']; split <;> simp_all
        have e : enter false base a = { a with int := { a.int with rip := Bits.ofNat 64 base } } := by
          simp only [enter, slot, IntRegs.set, Bool.false_eq_true, ite_false, this]
        rw [← e]; exact go

/-! ## The kernel's own hypotheses hold after the branch -/

theorem argOf_enter (n : Nat) : argOf (enter call base a).int.gpr n = argOf a.int.gpr n := by
  show (a.int.gpr.set .rsp _).get (abi n) = _
  rw [Table.get_set', ite_eq_right (by unfold abi; split <;> decide)]; rfl

theorem outPtr_enter : outPtr k (enter call base a).int.gpr = outPtr k a.int.gpr := argOf_enter _

theorem buffer_enter : Buffer k xs (enter call base a).int.gpr = Buffer k xs a.int.gpr := by
  funext p; unfold X86Lower.Buffer; rw [outPtr_enter]

theorem clear_enter : Clear k xs (enter call base a).int.gpr = Clear k xs a.int.gpr := by
  funext v kind q; unfold Clear; rw [buffer_enter]

theorem rsp_enter : (enter call base a).int.gpr.get .rsp = slot call a := by
  show (a.int.gpr.set .rsp _).get .rsp = _
  rw [Table.get_set', ite_eq_left rfl]

/-- Memory that the push does not reach. -/
theorem pushed_other {c : PAddr}
    (h : call = true → ∀ i, i < 8 → v.kernel.space.lookup .write ((slot call a).toNat + i) ≠ some c) :
    (pushed call site v a mem).get c = mem.get c := by
  unfold pushed
  split
  next e =>
    refine store_elsewhere fun inside => ?_
    obtain ⟨i, lt, found⟩ := AddressSpace.mem_loc inside
    exact h e i (by rwa [size_toBytes] at lt) found
  · rfl

theorem plus_toNat {p : U64} {i : Nat} (low : p.toNat < 2 ^ 47) (hi : i < 8) :
    BitVec.toNat (p + BitVec.ofNat 64 i) = p.toNat + i := by
  have low : BitVec.toNat p < 2 ^ 47 := low
  refine (BitVec.toNat_add ..).trans ?_
  rw [BitVec.toNat_ofNat]
  show (BitVec.toNat p + _) % _ = BitVec.toNat p + i
  omega

/-- Eight aligned bytes lie on one page, so they are at places of their own. -/
theorem word_distinct {space : AddressSpace} {l : Nat} (h : l % 8 = 0) : Distinct space l 8 := by
  intro i j c hi hj x y
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 x
  obtain ⟨q, hq, e'⟩ := Option.map_eq_some_iff.1 y
  have pi : (l + i) / pageBytes = l / pageBytes := by unfold pageBytes; omega
  have pj : (l + j) / pageBytes = l / pageBytes := by unfold pageBytes; omega
  rw [pi] at hp; rw [pj] at hq
  cases hp.symm.trans hq
  have : p.frame * pageBytes + (l + i) % pageBytes = p.frame * pageBytes + (l + j) % pageBytes := e.trans e'.symm
  unfold pageBytes at this; omega

theorem Ready.held (h : Ready k fs xs cfg fp v call back a mem) (hc : call = true) :
    ∃ old, old.length = 8 ∧ PointsTo v.kernel.space fp mem .write (slot call a).toNat old := by
  refine ⟨(List.range 8).map fun i => match v.kernel.space.lookup .write ((slot call a).toNat + i) with
    | some c => mem.get c | none => 0#8, by simp, ⟨fun i b hi => ?_⟩⟩
  obtain ⟨hlt, hi⟩ := List.getElem?_eq_some_iff.1 hi
  have hlt : i < 8 := by simpa using hlt
  obtain ⟨-, c, found, st, wr⟩ := h.push hc i hlt
  rw [plus_toNat h.slotLow hlt] at found
  refine ⟨c, found, ?_, st, wr⟩
  rw [← hi]; simp [found]

theorem Ready.before (h : Ready k fs xs cfg fp v call back a mem)
    (inst : Image.Installed .x86_64 code m base sites) (hm : Agree used m fp v mem)
    (hu : ∀ i, i < code.size → used (base + i)) (pos : 0 < code.size) (low : site + 5 < 2 ^ 47) :
    Before k fs xs (bits code) cfg fp v base (returnsTo call site back) (enter call base a) (pushed call site v a mem) where
  text := (text_of_installed inst hm hu).congr fun i c hi found _ => pushed_other fun _ j _ w =>
    never_written inst hm (by rwa [bits_length] at hi) w found
  textLow := by
    rw [bits_length]
    have := hm.low _ (hu (code.size - 1) (by omega)); omega
  rip := rfl
  args := by
    rw [buffer_enter, show argOf (enter call base a).int.gpr = argOf a.int.gpr from funext argOf_enter]
    refine args_imp h.args (fun p hp _ => ⟨hp.1.1, by rw [clear_enter]; exact hp.1.2⟩) fun p hp => ?_
    obtain ⟨⟨⟨-, c, found, -⟩, -⟩, un⟩ := hp
    simp only [flat, shown, found]
    exact pushed_other fun e i hi w => un e i c hi w found
  buffer := by rw [buffer_enter]; exact h.buffer
  once := by rw [buffer_enter]; exact h.once
  textClear i hi := by
    rw [clear_enter]
    exact fun p c _ w => never_written inst hm (by rwa [bits_length] at hi) w
  slot := by
    rw [rsp_enter]
    cases call with
    | false => exact (h.tail rfl).2
    | true =>
      obtain ⟨old, size, held⟩ := h.held rfl
      have mapped := Kernels.PointsTo.mapped held
      rw [size] at mapped
      refine ⟨fun i b hi => ?_⟩
      have hlt := (List.getElem?_eq_some_iff.1 hi).1
      rw [size_toBytes] at hlt
      have hlt : i < 8 := hlt
      obtain ⟨⟨-, c, found, st⟩, c', found', -⟩ := h.push rfl i hlt
      rw [plus_toNat h.slotLow hlt] at found found'
      cases AddressSpace.address_unique found found'
      refine ⟨c, found, ?_, st⟩
      refine (store_at (by rw [size_toBytes]; exact mapped) (by rw [size_toBytes]; exact word_distinct h.slotAligned) i
        (by rw [size_toBytes]; exact hlt) c found').trans ?_
      exact congrArg (·.getD 0#8) hi
  slotClear := by rw [rsp_enter, clear_enter]; exact h.slotClear
  slotLow := by rw [rsp_enter]; exact h.slotLow
  slotAligned := by rw [rsp_enter]; exact h.slotAligned
  retLow := by
    cases call with
    | false => exact (h.tail rfl).1
    | true => show (site + 5) % 2 ^ 64 < _; omega
  cpu := h.cpu
  os := h.os

theorem done_of_after {b : Vec.Registers} {mem' : Contents}
    (h : After k xs v (returnsTo call site back) (enter call base a) (pushed call site v a mem) b mem') :
    Done k xs v call site back a mem b mem' where
  rip := h.rip
  rsp := by
    rw [h.rsp, rsp_enter]
    cases call
    · rfl
    · exact BitVec.sub_add_cancel ..
  result := by have := h.result; rwa [outPtr_enter] at this
  memory c hc hp := by
    refine (h.memory c ?_).trans (pushed_other hp)
    rw [buffer_enter]; exact hc
  saved g hg := by
    rw [h.saved g hg]
    show (a.int.gpr.set .rsp _).get g = _
    rw [Table.get_set', ite_eq_right (by rintro rfl; exact absurd hg (by decide))]
  df := h.df
  upper := h.upper

/-! ## From the file to the result -/

/-- For any correct bytes. -/
theorem installed_correct {f name code : ByteArray} {allowed callers : List ByteArray} {r : Image.Report}
    (correct : ∀ {base ret a mem}, Before k fs xs (bits code) cfg fp v base ret a mem →
      Vec.Reaches cfg fp v (After k xs v ret a mem) a mem)
    (hk : Image.check f name code allowed callers = .ok r) (hv : r.view.machine = .x86_64) {P b : Nat}
    (hl : Image.Loaded P f r.view b m) (hs : site ∈ r.sites)
    (hm : Agree (Used (b + r.addr) code.size (b + site)) m fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (b + site))
    (ready : Ready k fs xs cfg fp v (isCall m (b + site)) back a mem) :
    Vec.Reaches cfg fp v (Done k xs v (isCall m (b + site)) (b + site) back a mem) a mem := by
  have inst := (Image.check_sound hk).2.2 hl
  rw [hv] at inst
  have pos : 0 < code.size := by
    obtain ⟨_, _, ⟨o, ho, _⟩, _⟩ := Image.check_ok hk
    exact Image.quiet_pos ho
  have uk : ∀ i, i < code.size → Used (b + r.addr) code.size (b + site) (b + r.addr + i) := fun i hi => .inl ⟨by omega, by omega⟩
  have ub : ∀ i, i < 5 → Used (b + r.addr) code.size (b + site) (b + site + i) := fun i hi => .inr ⟨by omega, by omega⟩
  obtain ⟨w, text, goes⟩ := branch_bytes (inst.calls _ (List.mem_map_of_mem hs)) hm ub
  have low : b + site + 5 < 2 ^ 47 := by have := hm.low _ (ub 0 (by omega)); omega
  refine reach_branch rip text low ?_ goes ready.slotLow ready.slotAligned ready.held ?_
  · have := hm.low _ (uk 0 pos); omega
  · exact (correct (ready.before inst hm uk pos low)).trans fun _ _ q => .done (done_of_after q)

/-- **From the file to the result.** Let `compile` make the bytes `code` for the program `k`, let the checker accept the
linked file, let `m` be a memory that the loader makes of it, and let the machine agree with `m`. If RIP is at a branch that
the checker reports and the caller has done its part (`Ready`), then every run gets to the return, with the result
`k.denote xs` (`Done`). -/
theorem call_correct {f name code : ByteArray} {allowed callers : List ByteArray} {r : Image.Report}
    (hc : compile k = some (bits code)) (hk : Image.check f name code allowed callers = .ok r)
    (hv : r.view.machine = .x86_64) {P b : Nat} (hl : Image.Loaded P f r.view b m) (hi : k.inBounds xs = true)
    (hs : site ∈ r.sites) (hm : Agree (Used (b + r.addr) code.size (b + site)) m fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (b + site))
    (ready : Ready k (features k) xs cfg fp v (isCall m (b + site)) back a mem) :
    Vec.Reaches cfg fp v (Done k xs v (isCall m (b + site)) (b + site) back a mem) a mem :=
  installed_correct (compile_correct hc hi) hk hv hl hs hm rip ready

/-- The same for `compileFast`; `fs` are the CPU features that it reports. -/
theorem callFast_correct {f name code : ByteArray} {allowed callers : List ByteArray} {r : Image.Report}
    (hc : compileFast k = some (bits code, fs)) (hk : Image.check f name code allowed callers = .ok r)
    (hv : r.view.machine = .x86_64) {P b : Nat} (hl : Image.Loaded P f r.view b m) (hi : k.inBounds xs = true)
    (hs : site ∈ r.sites) (hm : Agree (Used (b + r.addr) code.size (b + site)) m fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (b + site))
    (ready : Ready k fs xs cfg fp v (isCall m (b + site)) back a mem) :
    Vec.Reaches cfg fp v (Done k xs v (isCall m (b + site)) (b + site) back a mem) a mem :=
  installed_correct (compileFast_correct hc hi) hk hv hl hs hm rip ready

/-! ## The branch in the object of the caller -/

/-- The branch to the kernel is `call` in the object `c`, as its compiler wrote it; else it is `jmp`. -/
def ObjectCall (c : ByteArray) (u : Image.Caller) : Bool := Image.isCall .x86_64 fun i => u.byte c (u.call + i)

/-- The branch in memory is the one in the object. -/
theorem isCall_of_object {f name c : ByteArray} {view : Image.View} {u : Image.Caller}
    {allowed : List ByteArray} {q : Image.Call} (h : Image.From f name allowed view c u q) (hv : view.machine = .x86_64)
    {P b : Nat} (hl : Image.Loaded P f view b m) : isCall m (b + q.site) = ObjectCall c u := by
  obtain ⟨a, e, copied, _⟩ := h.copied
  have kind := (copied hl).kind
  rw [hv] at kind
  rw [ObjectCall, ← kind, isCall, Image.isCall, Nat.add_zero, e, Nat.add_assoc]
  rfl

/-- **From the file and the objects to the result.** As `call_correct`, but whether the branch is `call` or `jmp`, and so
what the caller must do and where control returns, is read from the object `c` that the compiler wrote, not from the linked
file. `From` says more: the whole function around the branch is the one in `c`, except for the instructions with a
relocation, and no operand size prefix shortens the branch. -/
theorem object_call_correct {f name code : ByteArray} {allowed callers : List ByteArray} {r : Image.Report}
    (hc : compile k = some (bits code)) (hk : Image.check f name code allowed callers = .ok r)
    (hv : r.view.machine = .x86_64) {P b : Nat} (hl : Image.Loaded P f r.view b m) (hi : k.inBounds xs = true)
    (hs : site ∈ r.sites) (hm : Agree (Used (b + r.addr) code.size (b + site)) m fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (b + site)) :
    ∃ c ∈ callers, ∃ u, ∃ q ∈ r.calls, q.site = site ∧ Image.From f name allowed r.view c u q ∧
      (Ready k (features k) xs cfg fp v (ObjectCall c u) back a mem →
        Vec.Reaches cfg fp v (Done k xs v (ObjectCall c u) (b + site) back a mem) a mem) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
  obtain ⟨c, hc', u, hu⟩ := (Image.callers_sound hk).2 q hq
  refine ⟨c, hc', u, q, hq, rfl, hu, ?_⟩
  rw [← isCall_of_object hu hv hl]
  exact call_correct hc hk hv hl hi hs hm rip

/-- The same for `compileFast`. -/
theorem object_callFast_correct {f name code : ByteArray} {allowed callers : List ByteArray} {r : Image.Report}
    (hc : compileFast k = some (bits code, fs)) (hk : Image.check f name code allowed callers = .ok r)
    (hv : r.view.machine = .x86_64) {P b : Nat} (hl : Image.Loaded P f r.view b m) (hi : k.inBounds xs = true)
    (hs : site ∈ r.sites) (hm : Agree (Used (b + r.addr) code.size (b + site)) m fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (b + site)) :
    ∃ c ∈ callers, ∃ u, ∃ q ∈ r.calls, q.site = site ∧ Image.From f name allowed r.view c u q ∧
      (Ready k fs xs cfg fp v (ObjectCall c u) back a mem →
        Vec.Reaches cfg fp v (Done k xs v (ObjectCall c u) (b + site) back a mem) a mem) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
  obtain ⟨c, hc', u, hu⟩ := (Image.callers_sound hk).2 q hq
  refine ⟨c, hc', u, q, hq, rfl, hu, ?_⟩
  rw [← isCall_of_object hu hv hl]
  exact callFast_correct hc hk hv hl hi hs hm rip

/-! ## Whole machines -/

/-- **From the file to the result, for whole machines**, as `compile_total`: if the caller's code ends well from every state
after the return, then every fair run of the machine from the branch ends well. Store buffers, page faults, interrupts and
the other processors are part of the model. -/
theorem call_total {f name code : ByteArray} {allowed callers : List ByteArray} {r : Image.Report}
    (hc : compile k = some (bits code)) (hk : Image.check f name code allowed callers = .ok r)
    (hv : r.view.machine = .x86_64) {P b : Nat} (hl : Image.Loaded P f r.view b m) (hi : k.inBounds xs = true)
    (hs : site ∈ r.sites) {X : Demo.Setting} {u : UserRegs}
    (hm : Agree (Used (b + r.addr) code.size (b + site)) m X.footprint v v.mem)
    (rip : u.rip = Bits.ofNat 64 (b + site))
    (args : Ready k (features k) xs X.config X.footprint v (isCall m (b + site)) back (Vec.registers u) v.mem)
    (caller : ∀ c mem', Done k xs v (isCall m (b + site)) (b + site) back (Vec.registers u) v.mem c mem' →
      Vec.Halts X c { v with mem := mem' })
    {s : UserMachine Linux.interface Linux.State} (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, (), []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    Total x86Isa X.config X.scope.linux (.reliableOutput 1#64) ⟨s, (), []⟩ fun _ => (Demo.goal X.text).post :=
  Vec.Halts.total ((call_correct hc hk hv hl hi hs hm rip args).halts caller) valid alone ready plain idle

/-- The same for `compileFast`. -/
theorem callFast_total {f name code : ByteArray} {allowed callers : List ByteArray} {r : Image.Report}
    (hc : compileFast k = some (bits code, fs)) (hk : Image.check f name code allowed callers = .ok r)
    (hv : r.view.machine = .x86_64) {P b : Nat} (hl : Image.Loaded P f r.view b m) (hi : k.inBounds xs = true)
    (hs : site ∈ r.sites) {X : Demo.Setting} {u : UserRegs}
    (hm : Agree (Used (b + r.addr) code.size (b + site)) m X.footprint v v.mem)
    (rip : u.rip = Bits.ofNat 64 (b + site))
    (args : Ready k fs xs X.config X.footprint v (isCall m (b + site)) back (Vec.registers u) v.mem)
    (caller : ∀ c mem', Done k xs v (isCall m (b + site)) (b + site) back (Vec.registers u) v.mem c mem' →
      Vec.Halts X c { v with mem := mem' })
    {s : UserMachine Linux.interface Linux.State} (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, (), []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    Total x86Isa X.config X.scope.linux (.reliableOutput 1#64) ⟨s, (), []⟩ fun _ => (Demo.goal X.text).post :=
  Vec.Halts.total ((callFast_correct hc hk hv hl hi hs hm rip args).halts caller) valid alone ready plain idle

/-- `object_call_correct` for whole machines. -/
theorem object_call_total {f name code : ByteArray} {allowed callers : List ByteArray} {r : Image.Report}
    (hc : compile k = some (bits code)) (hk : Image.check f name code allowed callers = .ok r)
    (hv : r.view.machine = .x86_64) {P b : Nat} (hl : Image.Loaded P f r.view b m) (hi : k.inBounds xs = true)
    (hs : site ∈ r.sites) {X : Demo.Setting} {u : UserRegs}
    (hm : Agree (Used (b + r.addr) code.size (b + site)) m X.footprint v v.mem)
    (rip : u.rip = Bits.ofNat 64 (b + site))
    {s : UserMachine Linux.interface Linux.State} (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, (), []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    ∃ c ∈ callers, ∃ w, ∃ q ∈ r.calls, q.site = site ∧ Image.From f name allowed r.view c w q ∧
      (Ready k (features k) xs X.config X.footprint v (ObjectCall c w) back (Vec.registers u) v.mem →
        (∀ d mem', Done k xs v (ObjectCall c w) (b + site) back (Vec.registers u) v.mem d mem' →
          Vec.Halts X d { v with mem := mem' }) →
        Total x86Isa X.config X.scope.linux (.reliableOutput 1#64) ⟨s, (), []⟩ fun _ => (Demo.goal X.text).post) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
  obtain ⟨c, hc', w, hw⟩ := (Image.callers_sound hk).2 q hq
  refine ⟨c, hc', w, q, hq, rfl, hw, ?_⟩
  rw [← isCall_of_object hw hv hl]
  exact fun args caller => call_total hc hk hv hl hi hs hm rip args caller valid alone ready plain idle

/-- `object_callFast_correct` for whole machines. -/
theorem object_callFast_total {f name code : ByteArray} {allowed callers : List ByteArray} {r : Image.Report}
    (hc : compileFast k = some (bits code, fs)) (hk : Image.check f name code allowed callers = .ok r)
    (hv : r.view.machine = .x86_64) {P b : Nat} (hl : Image.Loaded P f r.view b m) (hi : k.inBounds xs = true)
    (hs : site ∈ r.sites) {X : Demo.Setting} {u : UserRegs}
    (hm : Agree (Used (b + r.addr) code.size (b + site)) m X.footprint v v.mem)
    (rip : u.rip = Bits.ofNat 64 (b + site))
    {s : UserMachine Linux.interface Linux.State} (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, (), []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    ∃ c ∈ callers, ∃ w, ∃ q ∈ r.calls, q.site = site ∧ Image.From f name allowed r.view c w q ∧
      (Ready k fs xs X.config X.footprint v (ObjectCall c w) back (Vec.registers u) v.mem →
        (∀ d mem', Done k xs v (ObjectCall c w) (b + site) back (Vec.registers u) v.mem d mem' →
          Vec.Halts X d { v with mem := mem' }) →
        Total x86Isa X.config X.scope.linux (.reliableOutput 1#64) ⟨s, (), []⟩ fun _ => (Demo.goal X.text).post) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
  obtain ⟨c, hc', w, hw⟩ := (Image.callers_sound hk).2 q hq
  refine ⟨c, hc', w, q, hq, rfl, hw, ?_⟩
  rw [← isCall_of_object hw hv hl]
  exact fun args caller => callFast_total hc hk hv hl hi hs hm rip args caller valid alone ready plain idle

end Installed
