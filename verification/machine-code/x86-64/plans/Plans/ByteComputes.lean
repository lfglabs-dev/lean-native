import Plans.ByteFold
import Plans.Computes
import Plans.FoldUser

/-!
# From the bytes of a `ByteArray` to one word: what code computes, and the plan

`ComputesWord size bytes mask f`: the machine code `bytes` computes `f : ByteArray → β`, where `β` is a word. Like `ComputesArray` it is a statement
about these bytes, `f` and the CPU model, for every file that `Image.check` accepts with them, every load of it and every checked call, and nothing in it is a
plan, a term or a search. `computes_word` proves it for every `BFold`.

The differences from `ComputesArray`:

* The caller passes RDI = address of the object, RSI = its length, RDX = feature word. There is no second object, so RCX and R8 are free, and what
  `ObjectCall` says about the second object (`buffer`, `once`, `slotClear`, a part of `readable`) has no counterpart.
* There is no bound on the length. `ComputesArray` may decline from 2^59 elements on.
* The caller owes readable bytes for every length.
* The result is the whole of RAX: `f xs` extended with zeros. So nothing is read from memory after the call, and no byte but the return address that
  `call` pushes is written, if the code runs or not.
* If the code declines, RAX is 0.
* The result type is a word of `Word` of at most 64 bits, with `β` in place of `Array UInt32`. A wider one would not fit into RAX. The bound is the first
  part of `ComputesWord`, and `Came.fits` gives it after every call, also a declined one.
* Nothing is said about MXCSR (see below). The calling convention of x86-64 Linux lets a function change RCX, RSI, RDI, R8 to R11, the flags but DF, and all
  vector and mask registers. Of these the statement says one thing (`Came.upper`): bits 128 to 511 of each of ZMM0 to ZMM15 are as before, or all 0. So a
  caller must not have anything in them that it still needs.

The object may be persistent or shared: nobody writes to it, and the premise does not speak of its reference count (`ByteObject.call`).
-/

namespace Entry

open X86 X86.User X86.User.Linux X86.User.WpEnv Kernels X86Lower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (Result)
open Installed (Agree Used Unpushed bits isCall slot returnsTo)

variable {β : Type} {m : Nat} [Word β m]

/-- What the caller owes: RDI is the address of the object, RSI the number of its bytes, RDX the feature word. `call`: the branch is a `call`; else a
tail `jmp`, and `back` is the return address on the stack. -/
structure ByteCall (h : UserConfig) (fp : Footprint) (v : View) (call : Bool) (back : U64) (xs : ByteArray) (a : Vec.Registers)
    (mem : Contents) : Prop where
  size : (a.int.gpr.get .rsi).toNat = xs.size
  /-- A set bit of the feature word says the truth about every core and the operating system. -/
  feature : FeatureWordTrue h (a.int.gpr.get .rdx)
  bytes : ∀ i (hi : i < xs.size), X86Lower.flat v mem (a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i)) = xs[i].toBitVec
  /-- The bytes are readable, and the push of the return address does not touch them. -/
  readable : ∀ i, i < xs.size → let q := a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i)
    Readable fp v q ∧ Unpushed call a v q.toNat
  slotLow : (slot call a).toNat < 2 ^ 47
  slotAligned : (slot call a).toNat % 8 = 0
  push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i)
  tail : call = false → back.toNat < 2 ^ 47 ∧
    PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes

/-- When the code has to give the word: all bits of `mask` are in the feature word. -/
def Served (mask : Nat) (a : Vec.Registers) : Prop := a.int.gpr.get .rdx &&& BitVec.ofNat 64 mask = BitVec.ofNat 64 mask

instance (mask : Nat) (a : Vec.Registers) : Decidable (Served mask a) := inferInstanceAs (Decidable (_ = _))

/-- After the call, back at the caller. `ran`: status 1 and the word `r` in RAX; else status 0 and 0 in RAX. No byte has changed but those of the
return address that `call` pushes. -/
structure Came (ran : Bool) (r : β) (v : View) (call : Bool) (site : Nat) (back : U64) (a : Vec.Registers) (mem : Contents)
    (b : Vec.Registers) (mem' : Contents) : Prop where
  rip : b.int.rip = returnsTo call site back
  rsp : b.int.gpr.get .rsp = if call then a.int.gpr.get .rsp else a.int.gpr.get .rsp + 8#64
  status : b.int.gpr.get .rdx = if ran then 1 else 0
  result : b.int.gpr.get .rax = if ran then (Word.bits r).setWidth 64 else 0
  memory : ∀ c, (call = true → ∀ i, i < 8 → v.kernel.space.lookup .write ((slot call a).toNat + i) ≠ some c) → mem'.get c = mem.get c
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.int.gpr.get g = a.int.gpr.get g
  df : b.int.flags.df = a.int.flags.df
  upper : ∀ r : VReg, r.toNat < 16 → (b.vec.get r).extractLsb' 128 384 = (a.vec.get r).extractLsb' 128 384 ∨
    (b.vec.get r).extractLsb' 128 384 = 0
  /-- The whole word is in RAX. -/
  fits : m ≤ 64

/-- With the word, or declined; the second one only if a bit of `mask` is missing. -/
def CameBack (mask : Nat) (v : View) (call : Bool) (site : Nat) (back : U64) (r : β) (a : Vec.Registers) (mem : Contents)
    (b : Vec.Registers) (mem' : Contents) : Prop :=
  Came true r v call site back a mem b mem' ∨ ¬ Served mask a ∧ Came false r v call site back a mem b mem'

/-- **The code `bytes` computes `f`**, and the word has at most 64 bits. `file` is a program or library in which `Image.check` finds these bytes under the name `symbol`; it is loaded at
`n`, and memory is as loaded where the entry and the call are (`Agree`). The CPU is at a checked call site and the caller has done what `ByteCall` says.
Then every execution comes back to the caller, as `CameBack` says: with the word `f xs` if the feature word has all bits of `mask`; otherwise with
this word or with status 0. -/
def ComputesWord (size bytes mask : Nat) (f : ByteArray → β) : Prop := m ≤ 64 ∧
  ∀ (file symbol : ByteArray) (allowed callers : List ByteArray) (rep : Image.Report),
    Image.check file symbol (bytesOf size bytes) allowed callers = .ok rep → rep.view.machine = .x86_64 →
  ∀ (P n : Nat) (l : Image.Memory), Image.Loaded P file rep.view n l →
  ∀ site ∈ rep.sites, ∀ (h : UserConfig) (fp : Footprint) (v : View) (mem : Contents),
    Agree (Used (n + rep.addr) size (n + site)) l fp v mem →
  ∀ (a : Vec.Registers) (back : U64) (xs : ByteArray), a.int.rip = Bits.ofNat 64 (n + site) →
    ByteCall h fp v (isCall l (n + site)) back xs a mem →
    Vec.Reaches h fp v (CameBack mask v (isCall l (n + site)) (n + site) back (f xs) a mem) a mem

/-- A larger mask says less. -/
theorem ComputesWord.mono {size bytes mask mask' : Nat} {f : ByteArray → β} (h : ComputesWord size bytes mask f) (le : mask' &&& mask = mask) :
    ComputesWord size bytes mask' f := by
  refine ⟨h.1, ?_⟩
  intro file symbol allowed callers rep hk hv P n l hl site hs h' fp v mem hm a back xs rip s
  refine (h.2 file symbol allowed callers rep hk hv P n l hl site hs h' fp v mem hm a back xs rip s).trans fun _ _ d => .done ?_
  refine d.imp_right fun d => ⟨fun t => d.1 ?_, d.2⟩
  unfold Served at t ⊢
  rw [← le, BitVec.ofNat_and, ← BitVec.and_assoc, t]

/-! ## A Lean object -/

/-- The `ByteArray` `xs` as Lean has it at `p`: the length in the word at 8, the bytes from 24 on. Nothing is said about the header, where the reference
count is, so the object may be persistent, shared or owned. -/
structure ByteObject (v : View) (mem : Contents) (p : U64) (xs : ByteArray) : Prop where
  length : LeanNative.Loop.Mach.rdN (X86Lower.flat v mem) (p + BitVec.ofNat 64 8) 8 = xs.size
  bytes : ∀ i (hi : i < xs.size), X86Lower.flat v mem (p + BitVec.ofNat 64 (24 + i)) = xs[i].toBitVec

/-- A caller that has such an object in RDI and has loaded its length into RSI. -/
theorem ByteObject.call {h : UserConfig} {fp : Footprint} {v : View} {call : Bool} {back : U64} {xs : ByteArray} {a : Vec.Registers} {mem : Contents}
    (o : ByteObject v mem (a.int.gpr.get .rdi) xs)
    (load : (a.int.gpr.get .rsi).toNat = LeanNative.Loop.Mach.rdN (X86Lower.flat v mem) (a.int.gpr.get .rdi + BitVec.ofNat 64 8) 8)
    (feature : FeatureWordTrue h (a.int.gpr.get .rdx))
    (readable : ∀ i, i < xs.size → Readable fp v (a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i)) ∧
      Unpushed call a v (a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i)).toNat)
    (slotLow : (slot call a).toNat < 2 ^ 47) (slotAligned : (slot call a).toNat % 8 = 0)
    (push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i))
    (tail : call = false → back.toNat < 2 ^ 47 ∧ PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes) :
    ByteCall h fp v call back xs a mem :=
  ⟨load.trans o.length, feature, o.bytes, readable, slotLow, slotAligned, push, tail⟩

/-! ## MXCSR -/

/-- **No instruction of a run changes MXCSR.** `Vec.Reaches` is made of steps `Vec.Step`, and this is one of them: for every state of the processor that
has the registers of the step, the instruction ends with the MXCSR that it began with. The registers that a statement with `Vec.Reaches` names do not
include MXCSR, so the field is not in `Came`. -/
theorem step_mxcsr {h : UserConfig} {fp : Footprint} {v : View} {a : Vec.Registers} {M : Contents → Prop} {P : Vec.Registers → Contents → Prop}
    (now : Vec.Step h fp v a M P) :
    ∃ bytes insn next, ∀ m, M m → Fetches (fun _ _ _ => true) h fp a.int { v with mem := m } bytes insn next ∧
      ∀ onFault j saved, let s : WpEnv := ⟨h, v.kernel.space, fp, onFault, ⟨h.cfg.cpu j, saved⟩⟩
        Ordinary h saved → Vec.registers saved.user = a → (∀ y : InstrState, y.saved = saved → M y.mem → s.Restarts y) →
        ∀ r, Ordinary h r → Vec.registers r.user = a.at next → s.Runs insn.dispatch r ⟨saved, m, false⟩ fun _ r' y =>
          r'.user.mxcsr = r.user.mxcsr ∧ ∃ b, P b y.mem := by
  obtain ⟨bytes, insn, next, all⟩ := now
  refine ⟨bytes, insn, next, fun m hm => ⟨(all m hm).1, fun onFault j saved o e re r o' e' => ?_⟩⟩
  refine ((all m hm).2 onFault j saved o e re r o' e').mono fun _ r' y ⟨_, b, same, q⟩ => ⟨?_, b, q⟩
  subst same; rfl

/-! ## The plan -/

/-- The plan for a loop over bytes, with a second kernel for processors with AVX-512, if there is one. -/
def bytePlan {w : IntWidth} (name : String) (F : BFold w) (fast : Option K) : Plan where
  name := name
  guard := []
  base := foldBytesK name F
  needs := [.sse2, .cmov]
  fast := fast.map fun k => (k, [.sse2, .cmov, .avx512f, .avx512dq])
  moves := [(0, 24)]

/-- What a second kernel has to be. -/
structure Right {w : IntWidth} (F : BFold w) (k : K) : Prop where
  params : k.params = [.bytes]
  out : k.out = foldOut F
  run : ∀ b : ByteArray, b.size < 2 ^ 64 → k.inBounds [.bytes b] = true ∧ k.denote [.bytes b] = .word .i64 ((F.den (bytesIn b)).setWidth 64)

def byteRule {w : IntWidth} (name : String) (F : BFold w) (fast : Option K) (right : ∀ k, fast = some k → Right F k) : Rule where
  toPlan := bytePlan name F fast
  post xs r := ∃ b, xs = [.bytes b] ∧ r = .word .i64 ((F.den (bytesIn b)).setWidth 64)
  meets ht _ := by
    obtain ⟨b, rfl, hb⟩ := typed_bytes ht
    exact ⟨(bytes_base F hb).1, ⟨b, rfl, (bytes_base F hb).2⟩, nofun⟩
  same k fs hk := by
    obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.mp hk
    cases e
    have r := right _ hk'
    refine ⟨r.params, r.out, fun ht _ => ?_⟩
    obtain ⟨b, rfl, hb⟩ := typed_bytes ht
    exact ⟨(r.run b hb).1, ⟨b, rfl, (r.run b hb).2⟩, nofun⟩

/-- The loop `F` is the function `f`, for every array that fits into an address space. -/
def BFold.Is {w : IntWidth} (F : BFold w) (f : ByteArray → β) : Prop :=
  ∀ xs : ByteArray, xs.size < 2 ^ 64 → (F.den (bytesIn xs)).setWidth 64 = (Word.bits (f xs)).setWidth 64

variable {w : IntWidth} {name : String} {F : BFold w} {fast : Option K} {h : UserConfig} {fp : Footprint} {v : View} {call : Bool} {back : U64}
  {a b : Vec.Registers} {mem mem' : Contents} {xs : ByteArray}

theorem byte_rdi : ((bytePlan name F fast).moved a).int.gpr.get .rdi = a.int.gpr.get .rdi + BitVec.ofNat 64 24 := by
  simp [Plan.moved, movedGpr, bytePlan, abi, Table.get_set']
theorem byte_rsi : ((bytePlan name F fast).moved a).int.gpr.get .rsi = a.int.gpr.get .rsi := by
  simp [Plan.moved, movedGpr, bytePlan, abi, Table.get_set']
theorem byte_rdx : ((bytePlan name F fast).moved a).int.gpr.get .rdx = a.int.gpr.get .rdx := by
  simp [Plan.moved, movedGpr, bytePlan, abi, Table.get_set']

theorem byte_runs : (bytePlan name F fast).runs [.bytes xs] ((bytePlan name F fast).moved a).int.gpr = decide (Served 3 a) := by
  rw [Plan.runs, show (bytePlan name F fast).guard.holds [.bytes xs] = true from rfl, Bool.true_and]
  show covers (((bytePlan name F fast).moved a).int.gpr.get .rdx) _ = _
  rw [byte_rdx, Bool.eq_iff_iff, decide_eq_true_iff]
  exact beq_iff_eq

theorem ByteCall.ready (s : ByteCall h fp v call back xs a mem) :
    Ready (bytePlan name F fast) [.bytes xs] h fp v call back ((bytePlan name F fast).moved a) mem := by
  have none : ∀ G q, ¬ Buffer (bytePlan name F fast).base [.bytes xs] G q := fun G q ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  have es : slot call ((bytePlan name F fast).moved a) = slot call a := slot_moved
  refine ⟨.bytes ((congrArg BitVec.toNat byte_rsi).trans s.size) .nil, ?_, fun _ => ?_,
    fun _ q hq => absurd hq (none _ q), fun _ q _ _ hq => absurd hq (none _ q), fun _ _ _ q _ hq => absurd hq (none _ q),
    es ▸ s.slotLow, es ▸ s.slotAligned, es ▸ s.push, ?_⟩
  · show FeatureWordTrue h (((bytePlan name F fast).moved a).int.gpr.get .rdx)
    rw [byte_rdx]; exact s.feature
  · have ed : argOf ((bytePlan name F fast).moved a).int.gpr 0 = a.int.gpr.get .rdi + BitVec.ofNat 64 24 := byte_rdi
    refine .bytes ?_ (fun i hi => ?_) (fun i hi => ?_) .nil
    · apply BitVec.eq_of_toNat_eq
      rw [small (s.size ▸ (a.int.gpr.get .rsi).isLt)]; exact (congrArg BitVec.toNat byte_rsi).trans s.size
    · rw [ed, LeanNative.Loop.Mach.add_ofNat, s.bytes i hi, getB, dite_eq_left hi]
    · obtain ⟨r, u⟩ := s.readable i hi
      rw [ed, LeanNative.Loop.Mach.add_ofNat]
      exact ⟨⟨⟨r, fun q _ hq => absurd hq (none _ q)⟩, by unfold Unpushed; rw [es]; exact u⟩, none _ _⟩
  · rw [rsp_moved]; exact s.tail

theorem came_of (fits : m ≤ 64) {right : ∀ k, fast = some k → Right F k} {r : β} (hr : (F.den (bytesIn xs)).setWidth 64 = (Word.bits r).setWidth 64) {site : Nat}
    (d : Done (bytePlan name F fast) ((byteRule name F fast right).post [.bytes xs]) [.bytes xs] v call site back
      ((bytePlan name F fast).moved a) mem b mem') : Came (decide (Served 3 a)) r v call site back a mem b mem' := by
  have e := byte_runs (name := name) (F := F) (fast := fast) (a := a) (xs := xs)
  have es : slot call ((bytePlan name F fast).moved a) = slot call a := slot_moved
  refine ⟨d.rip, by rw [d.rsp, rsp_moved], by rw [d.status, e], ?_,
    fun c hp => d.memory c (fun _ q ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)) (es ▸ hp),
    fun r hr => (d.saved r hr).trans (movedGpr_other (not_abi (List.mem_cons_of_mem _ hr)) _ _), d.df, d.upper, fits⟩
  cases c : decide (Served 3 a) with
  | false => exact d.notRun (e.trans c)
  | true =>
    obtain ⟨_, ⟨b', e', rfl⟩, this⟩ := d.run (e.trans c)
    cases e'
    have this : (b.int.gpr.get .rax).setWidth 64 = _ := this
    rw [BitVec.setWidth_eq] at this
    exact this.trans hr

/-- **The class theorem.** For every loop `F`, every function `f` that it is, with a result of at most 64 bits, every second kernel that is right, and whatever the searches for registers
find: if the checker of the entry accepts the bytes, they compute `f`. The mask is 3, SSE2 and CMOV: without AVX-512 the loop byte by byte answers. -/
theorem computes_word {f : ByteArray → β} (is : F.Is f) (right : ∀ k, fast = some k → Right F k) {g g' : Found} {size bytes : Nat}
    (hc : check (bytePlan name F fast) g g' (bits (bytesOf size bytes)) = true)
    (fits : m ≤ 64 := by decide) : ComputesWord size bytes 3 f := by
  refine ⟨fits, ?_⟩
  intro file symbol allowed callers rep hk hv P n l hl site hs h fp v mem hm a back xs rip s
  refine (call_correct (r := byteRule name F fast right) hc hk hv hl hs ((size_bytesOf size bytes).symm ▸ hm) rip s.ready).trans
    fun _ _ d => .done ?_
  have c := came_of fits (is xs (s.size ▸ (a.int.gpr.get .rsi).isLt)) d
  by_cases t : Served 3 a
  · rw [decide_eq_true t] at c; exact .inl c
  · rw [decide_eq_false t] at c; exact .inr ⟨t, c⟩

end Entry
