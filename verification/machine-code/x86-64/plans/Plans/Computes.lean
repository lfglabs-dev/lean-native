import Plans.EmitUser
import Plans.Name

/-!
# What code computes, without a word about how it was made

`ComputesArray size bytes mask f`: the machine code `bytes` computes `f : Array UInt32 → Array UInt32`. It is a statement about these bytes, `f`
and the CPU model, for every file that `Image.check` accepts with them, every load of it and every checked call. Nothing in it is a plan, a rule or a
search. `computes_array` proves it for whatever `planOf` returns for this signature, if the checker of the entry accepts the bytes.

`ObjectCall` is what the caller owes. It is `ArrayCall` of `Entry/User.lean` with one difference: there the caller owes the slots and the second object
only if the entry runs, and for that one has to know which features the plan asks for. Here they are owed for every array with fewer than
2^59 elements. So a caller that hands over a feature word without the bits still has to hand over good pointers.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN)
open Installed (Agree Used Unpushed bits isCall slot returnsTo)

/-- The `size` bytes of the number `bytes`, the lowest one first. -/
def bytesOf (size bytes : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin size => UInt8.ofNat (bytes >>> (8 * i.val))⟩

theorem size_bytesOf (size bytes : Nat) : (bytesOf size bytes).size = size := Array.size_ofFn

/-- What the caller owes, in terms of registers and memory: RDI is the address of the array object, RSI the size of its slots in
bytes, RDX the address of the second object, R8 the feature word. `call`: the branch is a `call`; else a tail `jmp`, and `back` is the
return address on the stack. -/
structure ObjectCall (h : UserConfig) (fp : Footprint) (v : View) (call : Bool) (back : U64) (xs : Array UInt32)
    (a : Vec.Registers) (mem : Contents) : Prop where
  size : (a.int.gpr.get .rsi).toNat = 8 * xs.size
  /-- A set bit of the feature word says the truth about every core and the operating system. -/
  feature : FeatureWordTrue h (a.int.gpr.get .r8)
  slots : xs.size < 2 ^ 59 → ∀ i (hi : i < xs.size),
    rdN (X86Lower.flat v mem) (a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + 8 * i)) 8 = 2 * xs[i].toNat + 1
  /-- The slots are readable, and neither the second object nor the push of the return address touches them. -/
  readable : xs.size < 2 ^ 59 → ∀ i, i < 8 * xs.size → let q := a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i)
    Readable fp v q ∧ ¬ Space xs a q ∧ Unpushed call a v q.toNat ∧
      ∀ q' c, Space xs a q' → v.kernel.space.lookup .write q'.toNat = some c → v.kernel.space.lookup .read q.toNat ≠ some c
  buffer : xs.size < 2 ^ 59 → ∀ q, Space xs a q → Writable fp v q
  /-- The second object has no byte twice. -/
  once : xs.size < 2 ^ 59 → ∀ q q' c, Space xs a q → v.kernel.space.lookup .write q.toNat = some c → Space xs a q' →
    v.kernel.space.lookup .read q'.toNat = some c → q' = q
  /-- A store into the second object does not reach the return address. -/
  slotClear : xs.size < 2 ^ 59 → ∀ i, i < 8 → ∀ q c, Space xs a q → v.kernel.space.lookup .write q.toNat = some c →
    v.kernel.space.lookup .read ((slot call a).toNat + i) ≠ some c
  slotLow : (slot call a).toNat < 2 ^ 47
  slotAligned : (slot call a).toNat % 8 = 0
  push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i)
  tail : call = false → back.toNat < 2 ^ 47 ∧
    PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes

/-- When the code has to give the array: fewer than 2^59 elements, and all bits of `mask` in the feature word. -/
def Takes (mask : Nat) (xs : Array UInt32) (a : Vec.Registers) : Prop :=
  xs.size < 2 ^ 59 ∧ a.int.gpr.get .r8 &&& BitVec.ofNat 64 mask = BitVec.ofNat 64 mask

instance (mask : Nat) (xs : Array UInt32) (a : Vec.Registers) : Decidable (Takes mask xs a) := inferInstanceAs (Decidable (_ ∧ _))

/-- After the call, back at the caller. `Sent True`: status 1, the second object is the array `ys`, and nothing else is written but the return
address. `Sent False`: status 0, and nothing is written but the return address. The second one only if `Takes` does not hold. -/
def SentBack (mask : Nat) (v : View) (call : Bool) (site : Nat) (back : U64) (xs ys : Array UInt32) (a : Vec.Registers) (mem : Contents)
    (b : Vec.Registers) (mem' : Contents) : Prop :=
  Sent True v call site back xs ys a mem b mem' ∨ ¬ Takes mask xs a ∧ Sent False v call site back xs ys a mem b mem'

/-- **The code `bytes` computes `f`.** `file` is a program or library in which `Image.check` finds these bytes under the name `symbol`; it is
loaded at `n`, and memory is as loaded where the entry and the call are (`Agree`). The CPU is at a checked call site and the
caller has done what `ObjectCall` says. Then every execution comes back to the caller, as `SentBack` says: with the array `f xs` if there are fewer than 2^59
elements and the feature word has all bits of `mask`; otherwise with this array or with status 0. -/
def ComputesArray (size bytes mask : Nat) (f : Array UInt32 → Array UInt32) : Prop :=
  ∀ (file symbol : ByteArray) (allowed callers : List ByteArray) (rep : Image.Report),
    Image.check file symbol (bytesOf size bytes) allowed callers = .ok rep → rep.view.machine = .x86_64 →
  ∀ (P n : Nat) (m : Image.Memory), Image.Loaded P file rep.view n m →
  ∀ site ∈ rep.sites, ∀ (h : UserConfig) (fp : Footprint) (v : View) (mem : Contents),
    Agree (Used (n + rep.addr) size (n + site)) m fp v mem →
  ∀ (a : Vec.Registers) (back : U64) (xs : Array UInt32), a.int.rip = Bits.ofNat 64 (n + site) →
    ObjectCall h fp v (isCall m (n + site)) back xs a mem →
    Vec.Reaches h fp v (SentBack mask v (isCall m (n + site)) (n + site) back xs (f xs) a mem) a mem

/-! ## Every kernel of the signature -/

variable {h : UserConfig} {fp : Footprint} {v : View} {call : Bool} {back : U64} {a b : Vec.Registers} {mem mem' : Contents}
  {xs ys : Array UInt32}

theorem ObjectCall.array (s : ObjectCall h fp v call back xs a mem) : ArrayCall h fp v call back xs a mem :=
  ⟨s.size, s.feature, fun r => s.slots r.1, fun r => s.readable r.1, fun r => s.buffer r.1, fun r => s.once r.1, fun r => s.slotClear r.1,
    s.slotLow, s.slotAligned, s.push, s.tail⟩

theorem Sent.good {r : Prop} [d : Decidable r] {mask site : Nat} (t : Takes mask xs a → r) (s : Sent r v call site back xs ys a mem b mem') :
    SentBack mask v call site back xs ys a mem b mem' := by
  by_cases hr : r
  · obtain rfl : r = True := eq_true hr
    exact .inl (by rwa [Subsingleton.elim d instDecidableTrue] at s)
  · obtain rfl : r = False := eq_false hr
    exact .inr ⟨t, by rwa [Subsingleton.elim d instDecidableFalse] at s⟩

/-- **The run condition of every plan of this signature is a size and a mask.** The mask is the one of the features that the plan needs. -/
theorem goes_iff {name : String} {c : Term 32 .cond} {g : Term 32 .word} {w : Shape} :
    Goes c g xs a ↔ Takes (mask (planFor name c g w).needs).toNat xs a := by
  rw [Goes, Runs, Takes, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rcases Bool.eq_false_or_eq_true (oneByOne (slotCond 32 (c.widen 64 true)) (slotWord 32 (g.widen 64 true))) with o | o
  · rw [show mask (planFor name c g w).needs = 3#64 by simp only [emitPlan, o]; decide]
    exact ⟨(·.1), fun h => ⟨h, fun e => absurd (o.symm.trans e) (by decide)⟩⟩
  · rw [show mask (planFor name c g w).needs = 31#64 by simp only [emitPlan, o]; decide]
    refine ⟨fun h => ⟨h.1.1, h.2 o⟩, fun h => ⟨⟨h.1, ?_⟩, fun _ => h.2⟩⟩
    rw [show (3#64 : BitVec 64) = 31#64 &&& 3#64 from rfl, ← BitVec.and_assoc, h.2]

/-- **Whatever `planOf` returns for this signature**, and whatever the searches for registers find: if the checker of the entry accepts the bytes for
the plan, they compute the function, with the mask of the plan. -/
theorem computes_array {c : Term 32 .cond} {g : Term 32 .word} {p : Plan} (hp : planOf (.emit c g) = some p) {f f' : Found}
    {size bytes : Nat} (hc : check p f f' (bits (bytesOf size bytes)) = true) :
    ComputesArray size bytes (mask p.needs).toNat (emit c g) := by
  obtain ⟨w, rfl⟩ := planOf_emit hp
  intro file symbol allowed callers rep hk hv P n m hl site hs h fp v mem hm a back xs rip s
  exact (emit_correct rfl hc hk hv hl hs ((size_bytesOf size bytes).symm ▸ hm) rip s.array).trans fun _ _ d => .done (d.good goes_iff.2)

/-- The same for the filter that has its own plan. -/
theorem computes_multiplesOf3 {f f' : Found} {size bytes : Nat} (hc : check filterPlan f f' (bits (bytesOf size bytes)) = true) :
    ComputesArray size bytes 3 multiplesOf3 := by
  intro file symbol allowed callers rep hk hv P n m hl site hs h fp v mem hm a back xs rip s
  refine (multiplesOf3_correct hc hk hv hl hs ((size_bytesOf size bytes).symm ▸ hm) rip s.array).trans fun _ _ d => .done ?_
  exact Sent.good (r := Runs xs a) (fun t => t) ⟨d.rip, d.rsp, d.status, d.pointer, d.result, d.memory, d.saved, d.df, d.upper⟩

/-- A larger mask says less. -/
theorem ComputesArray.mono {size bytes mask mask' : Nat} {f : Array UInt32 → Array UInt32} (h : ComputesArray size bytes mask f)
    (le : mask' &&& mask = mask) : ComputesArray size bytes mask' f := by
  intro file symbol allowed callers rep hk hv P n m hl site hs h' fp v mem hm a back xs rip s
  refine (h file symbol allowed callers rep hk hv P n m hl site hs h' fp v mem hm a back xs rip s).trans fun _ _ d => .done ?_
  refine d.imp_right fun d => ⟨fun t => d.1 ⟨t.1, ?_⟩, d.2⟩
  rw [← le, BitVec.ofNat_and, ← BitVec.and_assoc, t.2]

end Entry
