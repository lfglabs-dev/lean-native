import Entry.Joined
import Plans.ByteComputes

/-!
# From `Computes…` to what a wrapper needs from its call

`Entry/Joined.lean` proves the part of `Contracts` about the machine code for one filter, from the theorem about the plan of that filter. Here it is
proved from the statement about the bytes alone, for every function that has one:

* `array_entry`: if `ComputesArray size bytes mask f`, the call of the entry does what `Contracts.entry` says for `f`. With it `wrapper_computes`:
  the wrapper computes `f`.
* `word_entry`: if `ComputesWord size bytes mask f`, the call of the entry with a byte array gives the word `f xs` and the status 1, or 0 and the status 0
  if the feature word lacks a bit of `mask`, and the heap is as it was.
* `word_alone`: if the feature word has all bits of `mask`, the word in RAX is `f xs`, and the status need not be read. So a wrapper for such an entry
  needs neither a second result nor the ordinary code. The entries of `BFold` have the mask 3, which is SSE2 and CMOV.

There is no wrapper for words in the compiler, and no theorem about one: `word_entry` and `word_alone` are about the call.

**Assumed**, as in `Entry/Joined.lean`: the other functions that the wrapper calls (`Others`), the ordinary code, and what `machineCall` and `HeapHolds` say
about registers and memory. For a byte array also `Stores`: how the runtime stores it.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower
open LeanNative.Loop.Mach (rdN FlatMem)
open LeanNative.IR (Addr)
open LeanNative.Semantics LeanNative.Replace
open Installed (Agree Used Unpushed isCall slot returnsTo)

/-- The program in its file, with these bytes, as `Image.check` has accepted it. Nothing is said about how the bytes were made. -/
structure InFile (file name : ByteArray) (size bytes : Nat) (allowed callers : List ByteArray) (rep : Image.Report) : Prop where
  file : Image.check file name (bytesOf size bytes) allowed callers = .ok rep
  machine : rep.view.machine = .x86_64

section
variable {W : World} {h : Heap} {fp : Footprint} {v : View} {call : Bool} {back : U64} {a b : Vec.Registers} {mem mem' : Contents}
  {src out : Addr} {rc : Nat} {xs ys : Array UInt32} {s : U64}

/-! ## Arrays -/

/-- The heap in memory and the arguments in the registers are what `ComputesArray` asks for. -/
theorem objectCall_of (hold : HeapHolds W h fp v (slot call a) mem) {cfg : UserConfig}
    (hs : h.lookup? src = some (arrayCell rc xs)) (ho : h.lookup? out = some (arrayCell 1 #[])) (fits : ArrayFits xs)
    (room : W.Room out xs.size) (rdi : a.int.gpr.get .rdi = W.place src)
    (rsi : a.int.gpr.get .rsi = BitVec.ofNat 64 (8 * xs.size)) (rdx : a.int.gpr.get .rdx = W.place out)
    (feature : FeatureWordTrue cfg (a.int.gpr.get .r8)) (slotLow : (slot call a).toNat < 2 ^ 47)
    (slotAligned : (slot call a).toNat % 8 = 0) (push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i))
    (tail : call = false → back.toNat < 2 ^ 47 ∧ PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes) :
    ObjectCall cfg fp v call back xs a mem := by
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

/-- A byte of a live object that no store of the entry reaches is the same after it. -/
theorem same_byte (map : Placed W h fp v s) {c : Addr} {q : U64} (lc : Live h c) (hq : W.In c q.toNat)
    (kept : ∀ k, v.kernel.space.lookup .read q.toNat = some k → mem'.get k = mem.get k) :
    X86Lower.flat v mem q = X86Lower.flat v mem' q := by
  obtain ⟨k, hk, -⟩ := map.readable c _ lc hq
  simp only [X86Lower.flat, shown, hk, kept k hk]

/-- The push of the return address does not reach a live object. -/
theorem push_apart (map : Placed W h fp v s) {c : Addr} {q : Nat} {k : Nat} (lc : Live h c) (hq : W.In c q)
    (hk : v.kernel.space.lookup .read q = some k) {i : Nat} (hi : i < 8) : v.kernel.space.lookup .write (s.toNat + i) ≠ some k := by
  intro l
  have hin : InSlot s (s.toNat + i) := ⟨by omega, by omega⟩
  exact map.slotApart _ _ lc hq (map.once _ _ _ (.inr hin) (.inl ⟨c, lc, hq⟩) l hk ▸ hin)

/-- Nothing but the return address is written: the heap in memory is the old one. -/
theorem holds_still (hold : HeapHolds W h fp v s mem)
    (memory : ∀ k, (∀ i, i < 8 → v.kernel.space.lookup .write (s.toNat + i) ≠ some k) → mem'.get k = mem.get k) : HeapHolds W h fp v s mem' := by
  refine ⟨hold.toPlaced, fun c o hc => (hold.object c o hc).same fun i hi => ?_⟩
  have lc : Live h c := ⟨o, hc⟩
  have e := at_offset (hold.low c lc) hi
  have hin : W.In c (W.place c + BitVec.ofNat 64 i : U64).toNat := ⟨by omega, by omega⟩
  exact same_byte hold.toPlaced lc hin fun k hk => memory k fun j hj => push_apart hold.toPlaced lc hin hk hj

/-- The second object is the array `ys` now, and the rest of the heap is as it was. -/
theorem holds_sent {site : Nat} (hold : HeapHolds W h fp v (slot call a) mem) (ho : h.lookup? out = some (arrayCell 1 #[]))
    (room : W.Room out xs.size) (rdx : a.int.gpr.get .rdx = W.place out) (small : ys.size ≤ xs.size)
    (ans : Sent True v call site back xs ys a mem b mem') :
    HeapHolds W (h.writeCell out (arrayCell 1 ys)) fp v (slot call a) mem' := by
  have lo : Live h out := ⟨_, ho⟩
  have map := hold.toPlaced
  have hroom := room.2
  have byte : ∀ c (q : U64), Live h c → W.In c q.toNat → ¬ (c = out ∧ (W.place out).toNat + 8 ≤ q.toNat) →
      X86Lower.flat v mem q = X86Lower.flat v mem' q := by
    intro c q lc hq hne
    refine same_byte map lc hq fun k hk => ans.memory k (fun _ q' hq' l => ?_) fun _ i hi => push_apart map lc hq hk hi
    obtain ⟨hin, h8⟩ := space_in map lo room rdx hq'
    have e := map.once _ _ _ (.inl ⟨out, lo, hin⟩) (.inl ⟨c, lc, hq⟩) l hk
    rw [← e] at hin h8
    exact hne ⟨map.apart _ _ _ lc lo hq hin, h8⟩
  have inside : ∀ c i, Live h c → i < W.extent c → (W.place c + BitVec.ofNat 64 i : U64).toNat = (W.place c).toNat + i :=
    fun c i lc hi => at_offset (map.low c lc) hi
  refine ⟨map.of_live fun c => live_write (Nat.le_refl 1) lo, fun c o hc => ?_⟩
  rw [lookup_write _ _ _ _ (show (arrayCell 1 ys).minRc ≤ (arrayCell 1 ys).rc from Nat.le_refl 1)] at hc
  by_cases e : c = out
  · subst e
    rw [ite_eq_left rfl] at hc
    cases hc
    obtain ⟨hd, -⟩ := isObject_array.1 (hold.object c _ ho)
    refine isObject_array.2 ⟨W.layout.head_same (fun i hi => ?_) hd, xs.size, rdx ▸ ans.result trivial, small, hroom⟩
    have e := inside c i lo (by omega)
    exact byte c _ lo ⟨by omega, by omega⟩ fun x => by have := x.2; omega
  · rw [ite_eq_right e] at hc
    refine (hold.object c o hc).same fun i hi => ?_
    have e' := inside c i ⟨o, hc⟩ hi
    exact byte c _ ⟨o, hc⟩ ⟨by omega, by omega⟩ fun x => e x.1

end

/-- **The part of `Contracts` about the machine code, for every function that the bytes compute.** It answers 0 only for 2^59 elements or more, or if the
feature word lacks a bit of `mask`. `small`: the new array has room for as many elements as the old one. -/
theorem array_entry {size bytes mask : Nat} {f : Array UInt32 → Array UInt32} (computes : ComputesArray size bytes mask f)
    {cfg : UserConfig} {W : World} {file name : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (p : InFile file name size bytes allowed callers rep) {h : Heap} {src out : Addr} {rc : Nat} {xs : Array UInt32} {z : BitVec 64} {n' : Val}
    {Q : Val → Heap → Prop} (small : (f xs).size ≤ xs.size) (hs : h.lookup? src = some (arrayCell rc xs))
    (ho : h.lookup? out = some (arrayCell 1 #[])) (fits : ArrayFits xs) (room : W.Room out xs.size) (feature : FeatureWordTrue cfg z)
    (not : ¬ (xs.size < 2 ^ 59 ∧ z &&& BitVec.ofNat 64 mask = BitVec.ofNat 64 mask) → Q (.word .usize 0#64) h)
    (done : ∀ r, r ≠ 0#64 → Q (.word .usize r) (h.writeCell out (arrayCell 1 (f xs)))) :
    machineCall cfg W file (bytesOf size bytes) rep [.ptr src, sizeWord (8 * xs.size), .ptr out, n', .word .usize z] h Q := by
  rintro n m site fp v back a mem ⟨⟨_, loaded⟩, hsite, agree, rip, slotLow, slotAligned, push, tail⟩ args hold
  obtain ⟨_, _, _, _, _, e, rdi, rsi, rdx, -, r8⟩ := args
  cases e
  have r8 : a.int.gpr.get .r8 = z := r8
  refine (computes file name allowed callers rep p.file p.machine _ n m loaded site hsite cfg fp v mem (by rwa [size_bytesOf] at agree) a back xs rip
    (objectCall_of hold hs ho fits room rdi rsi rdx (r8 ▸ feature) slotLow slotAligned push tail)).trans fun b mem' ans => .done ?_
  rcases ans with ans | ⟨no, ans⟩
  · refine ⟨ans.rip, ans.rsp, ans.saved, ans.df, fun k others => ans.memory k fun _ q hq => others out q.toNat (by simp) room.1
      (space_in hold.toPlaced ⟨_, ho⟩ room rdx hq).1, .word .usize (b.int.gpr.get .rax), _, done _ fun e => ?_, rfl, holds_sent hold ho room rdx small ans⟩
    have e : (W.place out + BitVec.ofNat 64 8 : U64).toNat = 0 :=
      rdx ▸ congrArg BitVec.toNat ((ans.pointer.trans (ite_eq_left trivial)).symm.trans e)
    rw [at_offset (hold.low out ⟨_, ho⟩) (by have := room.2; omega)] at e
    omega
  · refine ⟨ans.rip, ans.rsp, ans.saved, ans.df, fun k others => ans.memory k fun r => r.elim, .word .usize 0#64, h,
      not fun t => no ⟨t.1, r8 ▸ t.2⟩, ans.pointer.trans (ite_eq_right id), ?_⟩
    exact holds_still hold fun k hk => ans.memory k (fun r => r.elim) fun _ => hk

/-- **The wrapper computes `f`**, for every `f` that the bytes compute, if calling the entry is running its bytes in the CPU model. -/
theorem wrapper_computes {size bytes mask : Nat} {f : Array UInt32 → Array UInt32} (computes : ComputesArray size bytes mask f)
    (small : ∀ xs, (f xs).size ≤ xs.size) {cfg : UserConfig} {W : World} {file name : ByteArray} {allowed callers : List ByteArray}
    {rep : Image.Report} (p : InFile file name size bytes allowed callers rep) {P : ProgEnv} {w : ArrayWrapper}
    (here : P.decls.find? (·.name == w.name) = some (arrayWrapper w)) (others : Others P w W.Room (FeatureWordTrue cfg))
    (entry : ∀ args h Q, machineCall cfg W file (bytesOf size bytes) rep args h Q → P.extCall w.entry args h Q)
    (ordinary : Computes P w.ordinary w.owned f) : Computes P w.name w.owned f :=
  arrayWrapper_ok here
    ⟨others.outside, others.size, others.toNat, others.empty, others.cpuWord, fun _ _ _ _ _ _ _ _ hs ho fits room feature not done =>
      entry _ _ _ (array_entry computes p (small _) hs ho fits room feature (fun _ => not) done)⟩ ordinary

/-! ## Words -/

/-- **Assumed of the runtime**: where the object `o` lies, the bytes of `xs` lie from 24 on. `o` is any object that is no array of `UInt32`, with any
reference count. -/
def Stores (L : Layout) (o : HeapObj) (xs : ByteArray) : Prop :=
  ∀ p n m, IsObject L o p n m → 24 + xs.size ≤ n ∧ ∀ i (hi : i < xs.size), m (p + BitVec.ofNat 64 (24 + i)) = xs[i].toBitVec

/-- The three arguments in RDI, RSI and RDX. -/
def World.Three (W : World) (args : List Val) (a : Vec.Registers) : Prop :=
  ∃ x1 x2 x3, args = [x1, x2, x3] ∧ W.Is x1 (a.int.gpr.get .rdi) ∧ W.Is x2 (a.int.gpr.get .rsi) ∧ W.Is x3 (a.int.gpr.get .rdx)

/-- `machineCall` for an entry with three arguments and two results: `Q` is about the value in RAX, the status in RDX and the heap. -/
def wordCall (cfg : UserConfig) (W : World) (file code : ByteArray) (rep : Image.Report) (args : List Val) (h : Heap)
    (Q : Val → BitVec 64 → Heap → Prop) : Prop :=
  ∀ n m site fp v back a mem, AtCall file code rep n m site fp v back a mem → W.Three args a →
    HeapHolds W h fp v (slot (isCall m (n + site)) a) mem →
    Vec.Reaches cfg fp v (fun b => Back W (fun x => Q x (b.int.gpr.get .rdx)) fp v (isCall m (n + site)) (n + site) back args a mem b) a mem

variable {β : Type} {w : Nat} [Word β w]

/-- The word `r` as the value of a 64-bit register. -/
def wordVal (r : β) : Val := .word .usize ((Word.bits r).setWidth 64)

/-- **What a wrapper needs from the call of an entry for bytes**, for every function that the bytes compute and every length. Nothing is written but the
return address, so the heap is the same. It declines only if the feature word lacks a bit of `mask`. -/
theorem word_entry {size bytes mask : Nat} {f : ByteArray → β} (computes : ComputesWord size bytes mask f)
    {cfg : UserConfig} {W : World} {file name : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (p : InFile file name size bytes allowed callers rep) {h : Heap} {src : Addr} {o : HeapObj} {xs : ByteArray} {z : BitVec 64}
    {Q : Val → BitVec 64 → Heap → Prop} (hs : h.lookup? src = some o) (stores : Stores W.layout o xs) (feature : FeatureWordTrue cfg z)
    (not : z &&& BitVec.ofNat 64 mask ≠ BitVec.ofNat 64 mask → Q (.word .usize 0#64) 0#64 h) (done : Q (wordVal (f xs)) 1#64 h) :
    wordCall cfg W file (bytesOf size bytes) rep [.ptr src, sizeWord xs.size, .word .usize z] h Q := by
  rintro n m site fp v back a mem ⟨⟨_, loaded⟩, hsite, agree, rip, slotLow, slotAligned, push, tail⟩ args hold
  obtain ⟨_, _, _, e, rdi, rsi, rdx⟩ := args
  cases e
  have rdi : a.int.gpr.get .rdi = W.place src := rdi
  have rsi : a.int.gpr.get .rsi = BitVec.ofNat 64 xs.size := rsi
  have rdx : a.int.gpr.get .rdx = z := rdx
  have map := hold.toPlaced
  have ls : Live h src := ⟨_, hs⟩
  have low := map.low src ls
  obtain ⟨fit, here⟩ := stores _ _ _ (hold.object src _ hs)
  have bytes : ByteCall cfg fp v (isCall m (n + site)) back xs a mem := by
    refine ⟨?_, rdx ▸ feature, fun i hi => by rw [rdi]; exact here i hi, fun i hi => ?_, slotLow, slotAligned, push, tail⟩
    · rw [rsi]; show BitVec.toNat (BitVec.ofNat 64 _) = _; rw [BitVec.toNat_ofNat]; omega
    · have e : (a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i) : U64).toNat = (W.place src).toNat + (24 + i) := by
        rw [rdi]; exact at_offset low (by omega)
      have hin : W.In src (a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i) : U64).toNat := ⟨by omega, by omega⟩
      exact ⟨⟨Nat.lt_of_lt_of_le hin.2 low, map.readable _ _ ls hin⟩, fun _ j c hj l l' => push_apart map ls hin l' hj l⟩
  refine (computes.2 file name allowed callers rep p.file p.machine _ n m loaded site hsite cfg fp v mem (by rwa [size_bytesOf] at agree) a back xs rip
    bytes).trans fun b mem' ans => .done ?_
  have still : ∀ {ran}, Came ran (f xs) v (isCall m (n + site)) (n + site) back a mem b mem' →
      HeapHolds W h fp v (slot (isCall m (n + site)) a) mem' := fun c => holds_still hold fun k hk => c.memory k fun _ => hk
  rcases ans with ans | ⟨no, ans⟩
  · refine ⟨ans.rip, ans.rsp, ans.saved, ans.df, fun k _ => ans.memory k, wordVal (f xs), h, ?_, ans.result, still ans⟩
    rw [ans.status]; exact done
  · refine ⟨ans.rip, ans.rsp, ans.saved, ans.df, fun k _ => ans.memory k, .word .usize 0#64, h, ?_, ans.result, still ans⟩
    rw [ans.status]; exact not fun t => no (show _ = _ by rw [rdx]; exact t)

/-- **One result is enough** if the feature word has all bits of `mask`: the call gives `f xs` in RAX. -/
theorem word_alone {size bytes mask : Nat} {f : ByteArray → β} (computes : ComputesWord size bytes mask f)
    {cfg : UserConfig} {W : World} {file name : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (p : InFile file name size bytes allowed callers rep) {h : Heap} {src : Addr} {o : HeapObj} {xs : ByteArray} {z : BitVec 64}
    {Q : Val → Heap → Prop} (hs : h.lookup? src = some o) (stores : Stores W.layout o xs) (feature : FeatureWordTrue cfg z)
    (all : z &&& BitVec.ofNat 64 mask = BitVec.ofNat 64 mask) (done : Q (wordVal (f xs)) h) :
    wordCall cfg W file (bytesOf size bytes) rep [.ptr src, sizeWord xs.size, .word .usize z] h fun x _ => Q x :=
  word_entry computes p hs stores feature (fun no => absurd all no) done

end Entry
