import Entry.User
import LeanNative.Proofs.Replace.ArrayWrapperProof

/-!
# The wrapper and the machine code, joined

`arrayWrapper_ok` is about a heap of cells and assumes what the machine code does. `multiplesOf3_correct` is about bytes in memory.
Here a heap is related to memory (`HeapHolds`), the call of the entry is *defined* by the CPU model (`machineCall`), and the assumption
about the machine code is proved from `multiplesOf3_correct` (`machine_entry`). `wrapper_on_machine` is the result: the wrapper
computes `multiplesOf3`.

**Still assumed:** the ordinary code computes `multiplesOf3`; the other four functions that the wrapper calls do what `Contracts`
says; and what `machineCall` says of a call: the object code for the wrapper puts the arguments in the registers, and
the program's memory is as `HeapHolds` says, in particular the runtime stores an array as `IsArray` says. A run that ends because there
is no memory for the new array has no result, and nothing is said of it (`Contracts`).
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower
open LeanNative.Loop.Mach (rdN FlatMem)
open LeanNative.IR.LNIR0 (Decl)
open LeanNative.IR (Addr)
open LeanNative.Semantics LeanNative.Replace
open Installed (Agree Used Unpushed bits isCall slot returnsTo)

/-! ## Objects in memory -/

/-- Memory `m` and `m'` have the same `n` bytes from `p` on. -/
def SameBytes (m m' : FlatMem) (p : U64) (n : Nat) : Prop := ∀ i, i < n → m (p + BitVec.ofNat 64 i) = m' (p + BitVec.ofNat 64 i)

/-- How the runtime stores what the entry does not touch. Both may be anything that depends on the bytes of the object only. -/
structure Layout where
  /-- The first 8 bytes of an array with this reference count. -/
  head : Nat → U64 → FlatMem → Prop
  head_same : ∀ {rc p m m'}, SameBytes m m' p 8 → head rc p m → head rc p m'
  /-- An object that is no array of `UInt32`, with its number of bytes. -/
  other : HeapObj → U64 → Nat → FlatMem → Prop
  other_same : ∀ {o p n m m'}, SameBytes m m' p n → other o p n m → other o p n m'

/-- The array `xs` in the `n` bytes from `p` on. -/
def IsArray (L : Layout) (rc : Nat) (xs : Array UInt32) (p : U64) (n : Nat) (m : FlatMem) : Prop :=
  L.head rc p m ∧ ∃ cap, ArrayAt m p cap xs ∧ xs.size ≤ cap ∧ 24 + 8 * cap ≤ n

def IsObject (L : Layout) (o : HeapObj) (p : U64) (n : Nat) (m : FlatMem) : Prop :=
  (∀ rc xs, o = arrayCell rc xs → IsArray L rc xs p n m) ∧ ((∀ rc xs, o ≠ arrayCell rc xs) → L.other o p n m)

/-- Where each object of the heap is, its number of bytes, and whether the program may write to it. -/
structure World where
  layout : Layout
  place : Addr → U64
  extent : Addr → Nat
  mayWrite : Addr → Prop

/-- What `Contracts` calls room: writable memory for `n` elements. -/
def World.Room (W : World) (b : Addr) (n : Nat) : Prop := W.mayWrite b ∧ 24 + 8 * n ≤ W.extent b

def World.In (W : World) (c : Addr) (q : Nat) : Prop := (W.place c).toNat ≤ q ∧ q < (W.place c).toNat + W.extent c

def Live (h : Heap) (c : Addr) : Prop := ∃ o, h.lookup? c = some o

/-- The 8 bytes of the return address at `s`. -/
def InSlot (s : U64) (q : Nat) : Prop := s.toNat ≤ q ∧ q < s.toNat + 8

/-- The bytes of the live objects and of the return address. -/
def Ours (W : World) (h : Heap) (s : U64) (q : Nat) : Prop := (∃ c, Live h c ∧ W.In c q) ∨ InSlot s q

/-- The live objects lie in user memory, apart from each other and from the return address. -/
structure Placed (W : World) (h : Heap) (fp : Footprint) (v : View) (s : U64) : Prop where
  low : ∀ c, Live h c → (W.place c).toNat + W.extent c ≤ 2 ^ 47
  apart : ∀ c d q, Live h c → Live h d → W.In c q → W.In d q → c = d
  slotApart : ∀ c q, Live h c → W.In c q → ¬ InSlot s q
  readable : ∀ c q, Live h c → W.In c q → ∃ k, v.kernel.space.lookup .read q = some k ∧ fp.stable k
  writable : ∀ c q, Live h c → W.mayWrite c → W.In c q → ∃ k, v.kernel.space.lookup .write q = some k ∧ fp.stable k ∧ fp.writable k
  /-- No two of these addresses show one physical byte. -/
  once : ∀ q q' k, Ours W h s q → Ours W h s q' → v.kernel.space.lookup .write q = some k →
    v.kernel.space.lookup .read q' = some k → q' = q

/-- **The heap `h` is in memory.** -/
structure HeapHolds (W : World) (h : Heap) (fp : Footprint) (v : View) (s : U64) (mem : Contents) : Prop extends Placed W h fp v s where
  object : ∀ c o, h.lookup? c = some o → IsObject W.layout o (W.place c) (W.extent c) (X86Lower.flat v mem)

/-- The register `w` has the value `x`. Nothing is said of the unit value: no code reads it. -/
def World.Is (W : World) : Val → U64 → Prop
  | .word _ z, w => w = z
  | .imm n, w => w = BitVec.ofNat 64 (2 * n + 1)
  | .ptr c, w => w = W.place c
  | .unit, _ => True

/-! ## The call as the CPU model has it -/

/-- The program in its file, and the entry in it, as the checks have accepted them. -/
structure Program (file name code : ByteArray) (allowed callers : List ByteArray) (rep : Image.Report) : Prop where
  accepted : ∃ f g, check filterPlan f g (bits code) = true
  file : Image.check file name code allowed callers = .ok rep
  machine : rep.view.machine = .x86_64

/-- The CPU is at the call instruction `site`, or at the tail `jmp`, of the program at address `n`. -/
structure AtCall (file code : ByteArray) (rep : Image.Report) (n : Nat) (m : Image.Memory) (site : Nat) (fp : Footprint) (v : View)
    (back : U64) (a : Vec.Registers) (mem : Contents) : Prop where
  loaded : ∃ page, Image.Loaded page file rep.view n m
  listed : site ∈ rep.sites
  agree : Agree (Used (n + rep.addr) code.size (n + site)) m fp v mem
  rip : a.int.rip = Bits.ofNat 64 (n + site)
  slotLow : (slot (isCall m (n + site)) a).toNat < 2 ^ 47
  slotAligned : (slot (isCall m (n + site)) a).toNat % 8 = 0
  push : isCall m (n + site) = true → ∀ i, i < 8 → Writable fp v (slot (isCall m (n + site)) a + BitVec.ofNat 64 i)
  tail : isCall m (n + site) = false → back.toNat < 2 ^ 47 ∧
    PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes

/-- The five arguments in RDI, RSI, RDX, RCX and R8. -/
def World.Args (W : World) (args : List Val) (a : Vec.Registers) : Prop :=
  ∃ x1 x2 x3 x4 x5, args = [x1, x2, x3, x4, x5] ∧ W.Is x1 (a.int.gpr.get .rdi) ∧ W.Is x2 (a.int.gpr.get .rsi) ∧
    W.Is x3 (a.int.gpr.get .rdx) ∧ W.Is x4 (a.int.gpr.get .rcx) ∧ W.Is x5 (a.int.gpr.get .r8)

/-- The CPU is back behind the call, with the registers that System V keeps, a value in RAX and a heap in memory that `Q` allows.
**The frame**: `a` and `mem` are the registers and the memory before the call, `mem'` is the memory after it. The two differ only in
bytes of objects among the arguments `args` that may be written, and in the 8 bytes of the return address that a `call` pushes. This
is about all of the memory, also what is no object of the heap: the stack of the caller, the data of the program. -/
structure Back (W : World) (Q : Val → Heap → Prop) (fp : Footprint) (v : View) (call : Bool) (site : Nat) (back : U64)
    (args : List Val) (a : Vec.Registers) (mem : Contents) (b : Vec.Registers) (mem' : Contents) : Prop where
  rip : b.int.rip = returnsTo call site back
  rsp : b.int.gpr.get .rsp = if call then a.int.gpr.get .rsp else a.int.gpr.get .rsp + 8#64
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.int.gpr.get g = a.int.gpr.get g
  df : b.int.flags.df = a.int.flags.df
  frame : ∀ k, (∀ c q, .ptr c ∈ args → W.mayWrite c → W.In c q → v.kernel.space.lookup .write q ≠ some k) →
    (call = true → ∀ i, i < 8 → v.kernel.space.lookup .write ((slot call a).toNat + i) ≠ some k) → mem'.get k = mem.get k
  result : ∃ x h, Q x h ∧ W.Is x (b.int.gpr.get .rax) ∧ HeapHolds W h fp v (slot call a) mem'

/-- **The call of the entry, as the CPU model has it**: from every state at a call site with the arguments in the registers and the
heap in memory, every execution gets back to the caller, with a result and a heap that `Q` allows. -/
def machineCall (cfg : UserConfig) (W : World) (file code : ByteArray) (rep : Image.Report) (args : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop :=
  ∀ n m site fp v back a mem, AtCall file code rep n m site fp v back a mem → W.Args args a →
    HeapHolds W h fp v (slot (isCall m (n + site)) a) mem →
    Vec.Reaches cfg fp v (Back W Q fp v (isCall m (n + site)) (n + site) back args a mem) a mem

/-! ## Cells -/

theorem arrayCell_inj {rc rc' : Nat} {xs ys : Array UInt32} : arrayCell rc xs = arrayCell rc' ys → rc = rc' ∧ xs = ys := by
  intro e
  have e1 := congrArg HeapObj.rc e
  have e2 := congrArg HeapObj.objs e
  refine ⟨e1, Array.toList_inj.1 ((List.map_inj_right fun x y hxy => ?_).1 e2)⟩
  exact UInt32.toNat_inj.1 (Val.imm.inj hxy)

theorem isObject_array {L : Layout} {rc : Nat} {xs : Array UInt32} {p : U64} {n : Nat} {m : FlatMem} :
    IsObject L (arrayCell rc xs) p n m ↔ IsArray L rc xs p n m := by
  refine ⟨fun h => h.1 _ _ rfl, fun h => ⟨fun rc' ys e => ?_, fun no => absurd rfl (no _ _)⟩⟩
  obtain ⟨rfl, rfl⟩ := arrayCell_inj e
  exact h

theorem same_read {m m' : FlatMem} (k : Nat) : ∀ {p : U64} {n o : Nat}, SameBytes m m' p n → o + k ≤ n →
    rdN m (p + BitVec.ofNat 64 o) k = rdN m' (p + BitVec.ofNat 64 o) k := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro p n o s hn
    rw [rdN, rdN, s o (by omega), show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, LeanNative.Loop.Mach.add_ofNat,
      ih s (by omega)]

theorem IsObject.same {L : Layout} {o : HeapObj} {p : U64} {n : Nat} {m m' : FlatMem} (s : SameBytes m m' p n) :
    IsObject L o p n m → IsObject L o p n m' := by
  refine fun h => ⟨fun rc xs e => ?_, fun no => L.other_same s (h.2 no)⟩
  obtain ⟨hd, cap, ar, le, fit⟩ := h.1 rc xs e
  refine ⟨L.head_same (fun i hi => s i (by omega)) hd, cap, ⟨?_, ?_, fun i hi => ?_⟩, le, fit⟩
  · rw [← same_read 8 s (by omega)]; exact ar.size
  · rw [← same_read 8 s (by omega)]; exact ar.capacity
  · rw [← same_read 8 s (by omega)]; exact ar.slots i hi

theorem live_write {h : Heap} {b c : Addr} {o : HeapObj} (ho : o.minRc ≤ o.rc) (hb : Live h b) :
    Live (h.writeCell b o) c ↔ Live h c := by
  unfold Live
  rw [lookup_write _ _ _ _ ho]
  by_cases e : c = b
  · subst e; exact ⟨fun _ => hb, fun _ => ⟨o, ite_eq_left rfl⟩⟩
  · rw [ite_eq_right e]

theorem Placed.of_live {W : World} {h h' : Heap} {fp : Footprint} {v : View} {s : U64} (same : ∀ c, Live h' c ↔ Live h c) :
    Placed W h fp v s → Placed W h' fp v s := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  have e : ∀ q, Ours W h' s q ↔ Ours W h s q := fun q => by simp only [Ours, same]
  exact ⟨fun c l => h1 c ((same c).1 l), fun c d q l l' => h2 c d q ((same c).1 l) ((same d).1 l'),
    fun c q l => h3 c q ((same c).1 l), fun c q l => h4 c q ((same c).1 l), fun c q l => h5 c q ((same c).1 l),
    fun q q' k o o' => h6 q q' k ((e q).1 o) ((e q').1 o')⟩

/-! ## The machine code does what the wrapper needs -/

section
variable {W : World} {h : Heap} {fp : Footprint} {v : View} {call : Bool} {back : U64} {a b : Vec.Registers} {mem mem' : Contents}
  {src out : Addr} {rc : Nat} {xs : Array UInt32} {s : U64}

theorem at_offset {p : U64} {n i : Nat} (low : p.toNat + n ≤ 2 ^ 47) (hi : i < n) :
    (p + BitVec.ofNat 64 i : U64).toNat = p.toNat + i := by
  have low : BitVec.toNat p + n ≤ 2 ^ 47 := low
  show BitVec.toNat (p + BitVec.ofNat 64 i) = BitVec.toNat p + i
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The bytes that the entry writes are bytes of the second object, behind its header. -/
theorem space_in (m : Placed W h fp v s) (live : Live h out) (room : W.Room out xs.size) (rdx : a.int.gpr.get .rdx = W.place out)
    {q : U64} : Space xs a q → W.In out q.toNat ∧ (W.place out).toNat + 8 ≤ q.toNat := by
  rintro ⟨i, hi, e⟩
  have low := m.low out live
  have := room.2
  have e : q.toNat = (W.place out).toNat + (8 + i) := by rw [e, rdx]; exact at_offset low (by omega)
  exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- The heap in memory and the arguments in the registers are what `multiplesOf3_correct` asks for. -/
theorem arrayCall_of (hold : HeapHolds W h fp v (slot call a) mem) {cfg : UserConfig}
    (hs : h.lookup? src = some (arrayCell rc xs)) (ho : h.lookup? out = some (arrayCell 1 #[])) (fits : ArrayFits xs)
    (room : W.Room out xs.size) (rdi : a.int.gpr.get .rdi = W.place src)
    (rsi : a.int.gpr.get .rsi = BitVec.ofNat 64 (8 * xs.size)) (rdx : a.int.gpr.get .rdx = W.place out)
    (feature : FeatureWordTrue cfg (a.int.gpr.get .r8)) (slotLow : (slot call a).toNat < 2 ^ 47)
    (slotAligned : (slot call a).toNat % 8 = 0) (push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i))
    (tail : call = false → back.toNat < 2 ^ 47 ∧ PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes) :
    ArrayCall cfg fp v call back xs a mem := by
  have ls : Live h src := ⟨_, hs⟩
  have lo : Live h out := ⟨_, ho⟩
  have map := hold.toPlaced
  obtain ⟨-, cap, arr, le, fit⟩ := isObject_array.1 (hold.object src _ hs)
  have low := map.low src ls
  have lowOut := map.low out lo
  have space := fun q => space_in (xs := xs) (a := a) map lo room rdx (q := q)
  have ours : ∀ q, Space xs a q → Ours W h (slot call a) q.toNat := fun q hq => .inl ⟨out, lo, (space q hq).1⟩
  have inSlot : ∀ i, i < 8 → InSlot (slot call a) ((slot call a).toNat + i) := fun i hi => ⟨by omega, by omega⟩
  refine ⟨?_, feature, fun _ i hi => ?_, fun _ i hi => ?_, fun _ q hq => ?_, fun _ q q' c hq l hq' l' => ?_,
    fun _ i hi q c hq l l' => ?_, slotLow, slotAligned, push, tail⟩
  · rw [rsi]; show BitVec.toNat (BitVec.ofNat 64 _) = _; rw [BitVec.toNat_ofNat]; unfold ArrayFits SizeFits at fits; omega
  · rw [rdi]; exact arr.slots i hi
  · have e : (a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i) : U64).toNat = (W.place src).toNat + (24 + i) := by
      rw [rdi]; exact at_offset low (by omega)
    have here : W.In src (a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i) : U64).toNat := ⟨by omega, by omega⟩
    have differ : src ≠ out := by
      intro same
      rw [same, ho] at hs
      have := (arrayCell_inj (Option.some.inj hs)).2
      rw [← this] at hi
      exact absurd hi (by simp)
    have notOut : ∀ q, Space xs a q → (a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i) : U64).toNat ≠ q.toNat := fun q hq e' =>
      differ (map.apart _ _ _ ls lo here (e' ▸ (space q hq).1))
    refine ⟨⟨Nat.lt_of_lt_of_le here.2 low, map.readable _ _ ls here⟩, fun hq => notOut _ hq rfl, fun _ j c hj l l' => ?_, fun q c hq l l' => ?_⟩
    · have := map.once _ _ _ (.inr (inSlot j hj)) (.inl ⟨src, ls, here⟩) l l'
      exact map.slotApart _ _ ls here (this ▸ inSlot j hj)
    · exact notOut q hq (map.once _ _ _ (ours q hq) (.inl ⟨src, ls, here⟩) l l')
  · have hin := (space q hq).1
    exact ⟨⟨Nat.lt_of_lt_of_le hin.2 lowOut, map.readable _ _ lo hin⟩, map.writable _ _ lo room.1 hin⟩
  · exact BitVec.eq_of_toNat_eq (map.once _ _ _ (ours q hq) (ours q' hq') l l')
  · have := map.once _ _ _ (ours q hq) (.inr (inSlot i hi)) l l'
    exact map.slotApart _ _ lo (space q hq).1 (this ▸ inSlot i hi)

/-- After the call the heap in memory is the old one, or the one with the new array. -/
theorem holds_after {site : Nat} (hold : HeapHolds W h fp v (slot call a) mem) (ho : h.lookup? out = some (arrayCell 1 #[]))
    (room : W.Room out xs.size) (rdx : a.int.gpr.get .rdx = W.place out)
    (ans : Answer v call site back xs (multiplesOf3 xs) a mem b mem') :
    (b.int.gpr.get .rax = 0 ∧ HeapHolds W h fp v (slot call a) mem') ∨
    (b.int.gpr.get .rax ≠ 0 ∧ HeapHolds W (h.writeCell out (arrayCell 1 (multiplesOf3 xs))) fp v (slot call a) mem') := by
  have lo : Live h out := ⟨_, ho⟩
  have map := hold.toPlaced
  have lowOut := map.low out lo
  have hroom := room.2
  have space := fun q => space_in (xs := xs) (a := a) map lo room rdx (q := q)
  -- A byte of a live object that the entry does not write.
  have byte : ∀ c (q : U64), Live h c → W.In c q.toNat → (Runs xs a → ¬ (c = out ∧ (W.place out).toNat + 8 ≤ q.toNat)) →
      X86Lower.flat v mem q = X86Lower.flat v mem' q := by
    intro c q lc hq hne
    obtain ⟨k, hk, -⟩ := map.readable c _ lc hq
    have : mem'.get k = mem.get k := by
      refine ans.memory k (fun r q' hq' l => ?_) (fun _ i hi l => ?_)
      · obtain ⟨hin, h8⟩ := space q' hq'
        have e := map.once _ _ _ (.inl ⟨out, lo, hin⟩) (.inl ⟨c, lc, hq⟩) l hk
        rw [← e] at hin h8
        exact hne r ⟨map.apart _ _ _ lc lo hq hin, h8⟩
      · have hin : InSlot (slot call a) ((slot call a).toNat + i) := ⟨by omega, by omega⟩
        have e := map.once _ _ _ (.inr hin) (.inl ⟨c, lc, hq⟩) l hk
        exact map.slotApart _ _ lc hq (e ▸ hin)
    simp only [X86Lower.flat, shown, hk, this]
  have inside : ∀ c i, Live h c → i < W.extent c → (W.place c + BitVec.ofNat 64 i : U64).toNat = (W.place c).toNat + i :=
    fun c i lc hi => at_offset (map.low c lc) hi
  have keep : ∀ c, Live h c → (Runs xs a → c ≠ out) → SameBytes (X86Lower.flat v mem) (X86Lower.flat v mem') (W.place c) (W.extent c) := by
    intro c lc hne i hi
    have e := inside c i lc hi
    exact byte c _ lc ⟨by omega, by omega⟩ fun r x => hne r x.1
  by_cases run : Runs xs a
  · refine .inr ⟨(ans.ran ?_).2 run, map.of_live fun c => live_write (Nat.le_refl 1) lo, fun c o hc => ?_⟩
    · intro e
      have e8 : (W.place out + BitVec.ofNat 64 8 : U64).toNat = 0 := by rw [← rdx]; exact congrArg BitVec.toNat e
      rw [inside out 8 lo (by omega)] at e8
      omega
    · rw [lookup_write _ _ _ _ (show (arrayCell 1 (multiplesOf3 xs)).minRc ≤ (arrayCell 1 (multiplesOf3 xs)).rc from Nat.le_refl 1)] at hc
      by_cases e : c = out
      · subst e
        rw [ite_eq_left rfl] at hc
        cases hc
        obtain ⟨hd, -⟩ := isObject_array.1 (hold.object c _ ho)
        refine isObject_array.2 ⟨W.layout.head_same (fun i hi => ?_) hd, xs.size, rdx ▸ ans.result run, size_filter_le xs, hroom⟩
        have e := inside c i lo (by omega)
        exact byte c _ lo ⟨by omega, by omega⟩ fun _ x => by have := x.2; omega
      · rw [ite_eq_right e] at hc
        exact (hold.object c o hc).same (keep c ⟨o, hc⟩ fun _ => e)
  · refine .inl ⟨by rw [ans.pointer, ite_eq_right run], map, fun c o hc => ?_⟩
    exact (hold.object c o hc).same (keep c ⟨o, hc⟩ fun r => absurd r run)

end

/-- **The part of `Contracts` about the machine code, proved.** It answers 0 only for 2^59 elements or more, or without SSE2 and CMOV in
the feature word. -/
theorem machine_entry {cfg : UserConfig} {W : World} {file name code : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (p : Program file name code allowed callers rep) {h : Heap} {src out : Addr} {rc : Nat} {xs : Array UInt32} {z : BitVec 64} {n' : Val}
    {Q : Val → Heap → Prop} (hs : h.lookup? src = some (arrayCell rc xs)) (ho : h.lookup? out = some (arrayCell 1 #[]))
    (fits : ArrayFits xs) (room : W.Room out xs.size) (feature : FeatureWordTrue cfg z)
    (not : ¬ (xs.size < 2 ^ 59 ∧ z &&& 3#64 = 3#64) → Q (.word .usize 0#64) h)
    (done : ∀ r, r ≠ 0#64 → Q (.word .usize r) (h.writeCell out (arrayCell 1 (multiplesOf3 xs)))) :
    machineCall cfg W file code rep [.ptr src, sizeWord (8 * xs.size), .ptr out, n', .word .usize z] h Q := by
  obtain ⟨⟨f, g, hc⟩, hk, hv⟩ := p
  rintro n m site fp v back a mem ⟨⟨_, loaded⟩, hsite, agree, rip, slotLow, slotAligned, push, tail⟩ args hold
  obtain ⟨_, _, _, _, _, e, rdi, rsi, rdx, -, r8⟩ := args
  cases e
  have r8 : a.int.gpr.get .r8 = z := r8
  refine (multiplesOf3_correct hc hk hv loaded hsite agree rip
    (arrayCall_of hold hs ho fits room rdi rsi rdx (r8 ▸ feature) slotLow slotAligned push tail)).trans fun b mem' ans => .done ?_
  have frame : ∀ k, (∀ c q, Val.ptr c ∈ [.ptr src, sizeWord (8 * xs.size), .ptr out, n', .word .usize z] → W.mayWrite c → W.In c q →
      v.kernel.space.lookup .write q ≠ some k) → (isCall m (n + site) = true → ∀ i, i < 8 →
      v.kernel.space.lookup .write ((slot (isCall m (n + site)) a).toNat + i) ≠ some k) → mem'.get k = mem.get k := fun k others =>
    ans.memory k fun _ q hq => others out q.toNat (by simp) room.1 (space_in hold.toPlaced ⟨_, ho⟩ room rdx hq).1
  refine ⟨ans.rip, ans.rsp, ans.saved, ans.df, frame, ?_⟩
  rcases holds_after hold ho room rdx ans with ⟨r, hd⟩ | ⟨r, hd⟩
  · refine ⟨_, _, not fun run => ?_, r, hd⟩
    have run : Runs xs a := ⟨run.1, r8 ▸ run.2⟩
    refine (ans.ran fun e => ?_).2 run r
    have e : (W.place out + BitVec.ofNat 64 8 : U64).toNat = 0 := rdx ▸ congrArg BitVec.toNat e
    rw [at_offset (hold.low out ⟨_, ho⟩) (by have := room.2; omega)] at e
    omega
  · exact ⟨.word .usize (b.int.gpr.get .rax), _, done _ r, rfl, hd⟩

/-- What the wrapper needs from the functions other than the entry: `Contracts` without its part about the machine code. -/
structure Others (P : ProgEnv) (w : ArrayWrapper) (Room : Addr → Nat → Prop) (Cpu : BitVec 64 → Prop) : Prop where
  outside : ∀ n ∈ [rtSize, rtToNat, rtEmpty, w.cpuWord, w.entry], P.decls.find? (·.name == n) = none
  size : ∀ h a rc xs Q, h.lookup? a = some (arrayCell rc xs) → ArrayFits xs → Q (sizeWord xs.size) h → P.extCall rtSize [.ptr a] h Q
  toNat : ∀ h n Q, n < 2 ^ 63 → Q (.imm n) h → P.extCall rtToNat [sizeWord n] h Q
  empty : ∀ h n Q, SizeFits n → (∀ b, h.lookup? b = none → Room b n → Q (.ptr b) (h.writeCell b (arrayCell 1 #[]))) →
    P.extCall rtEmpty [.imm n] h Q
  cpuWord : ∀ h n Q, (∀ z, Cpu z → Q (.word .usize z) h) → P.extCall w.cpuWord [sizeWord n] h Q

/-- **The wrapper computes `multiplesOf3`**, if calling the entry is running its bytes in the CPU model. -/
theorem wrapper_on_machine {cfg : UserConfig} {W : World} {file name code : ByteArray} {allowed callers : List ByteArray}
    {rep : Image.Report} (p : Program file name code allowed callers rep) {P : ProgEnv} {w : ArrayWrapper}
    (here : P.decls.find? (·.name == w.name) = some (arrayWrapper w)) (others : Others P w W.Room (FeatureWordTrue cfg))
    (entry : ∀ args h Q, machineCall cfg W file code rep args h Q → P.extCall w.entry args h Q)
    (ordinary : Computes P w.ordinary w.owned multiplesOf3) : Computes P w.name w.owned multiplesOf3 :=
  arrayWrapper_ok here
    ⟨others.outside, others.size, others.toNat, others.empty, others.cpuWord, fun _ _ _ _ _ _ _ _ hs ho fits room feature not done =>
      entry _ _ _ (machine_entry p hs ho fits room feature (fun _ => not) done)⟩ ordinary

end Entry
