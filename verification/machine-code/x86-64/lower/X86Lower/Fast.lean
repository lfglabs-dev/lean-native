import X86Lower.FormsProof
import X86Lower.WidenStore

/-!
# The compiler with vectors for loops

`compileFast` first gives loops over 64-bit words vectors (`Widen.lean`, `WidenStore.lean`), then compiles as `compile` does. The meaning in
its theorem is that of the program as written. The code needs AVX-512 if a loop has got vectors; `compile` stays for
processors without it.
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {k : K} {l n : Nat} {xs : List Arg} {bytes : List Byte} {fs : List Feature} {cfg : UserConfig} {fp : Footprint}
  {v : View} {base : Nat} {ret : U64} {a b : Vec.Registers} {m m' : Contents}

/-- A call for `k` is one for `widen l n k`. -/
theorem Before.widen (h : Before k fs xs bytes cfg fp v base ret a m) :
    Before (widen l n k) fs xs bytes cfg fp v base ret a m := by
  unfold X86Lower.widen
  split
  · exact ⟨h.text, h.textLow, h.rip, h.args, h.buffer, h.once, h.textClear, h.slot, h.slotClear, h.slotLow, h.slotAligned, h.retLow, h.cpu, h.os⟩
  · exact h

/-- A correct return for `widen l n k` is one for `k`. -/
theorem After.of_widen (h : After (widen l n k) xs v ret a m b m') : After k xs v ret a m b m' := by
  have e := widen_denote l n k xs
  revert h e
  unfold X86Lower.widen
  split
  · intro h e
    exact ⟨h.rip, h.rsp, e ▸ h.result, h.memory, h.saved, h.df, h.upper⟩
  · exact fun h _ => h

/-- **Correctness with vectors for loops**, for any choice of `l` and `n`. -/
theorem widen_correct (h : compile (widen l n k) = some bytes) (hb : k.inBounds xs = true)
    (hs : Before k (features (widen l n k)) xs bytes cfg fp v base ret a m) :
    Vec.Reaches cfg fp v (After k xs v ret a m) a m :=
  (compile_correct h (widen_inBounds l n k xs hb) hs.widen).trans fun _ _ q => .done q.of_widen

/-- **Correctness with vectors for loops, those that store too**, for any choice of `l` and `n`. -/
theorem widenStore_correct (h : compile (widenStore l n k) = some bytes) (hb : k.inBounds xs = true)
    (hs : Before k (features (widenStore l n k)) xs bytes cfg fp v base ret a m) :
    Vec.Reaches cfg fp v (After k xs v ret a m) a m := by
  have o := widenStore_inBounds l n k xs hb
  have e := widenStore_denote l n k xs hb
  revert h hs o e
  unfold X86Lower.widenStore
  split
  · intro h hs o e
    refine (compile_correct h o ⟨hs.text, hs.textLow, hs.rip, hs.args, hs.buffer, hs.once, hs.textClear, hs.slot, hs.slotClear,
      hs.slotLow, hs.slotAligned, hs.retLow, hs.cpu, hs.os⟩).trans fun _ _ q => .done ?_
    exact ⟨q.rip, q.rsp, e ▸ q.result, q.memory, q.saved, q.df, q.upper⟩
  · exact fun h hs _ _ => compile_correct h hb hs

/-- `widenStore`, which widens loops that store and loops that add up, if it makes vectors at all; else `widen`. -/
def vectors (l n : Nat) (k : K) : K := if .avx512f ∈ features (widenStore l n k) then widenStore l n k else widen l n k

theorem vectors_correct (h : compile (vectors l n k) = some bytes) (hb : k.inBounds xs = true)
    (hs : Before k (features (vectors l n k)) xs bytes cfg fp v base ret a m) :
    Vec.Reaches cfg fp v (After k xs v ret a m) a m := by
  revert h hs
  unfold vectors
  split
  · exact fun h hs => widenStore_correct h hb hs
  · exact fun h hs => widen_correct h hb hs

/-- What to try: four vectors for each variable if all constant words fit in registers too; then two, then one, with fewer
and fewer constant words in registers. -/
def choices : List (Nat × Nat) :=
  (2, 15) :: [1, 0].flatMap fun l => (List.range 16).reverse.map fun n => (l, n)

/-- The bytes and the CPU features that they need. If no choice fits in the registers, those of `compile`. -/
def compileFast (k : K) : Option (List Byte × List Feature) :=
  (compile k).map fun bytes =>
    (choices.findSome? fun c => (compile (vectors c.1 c.2 k)).map (·, features (vectors c.1 c.2 k))).getD (bytes, features k)

theorem compileFast_cases (h : compileFast k = some (bytes, fs)) :
    (compile k = some bytes ∧ features k = fs) ∨ ∃ l n, compile (vectors l n k) = some bytes ∧ features (vectors l n k) = fs := by
  simp only [compileFast, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, h⟩ := h
  cases e : choices.findSome? fun c => (compile (vectors c.1 c.2 k)).map (·, features (vectors c.1 c.2 k)) with
  | none => rw [e] at h; cases h; exact .inl ⟨hp, rfl⟩
  | some q =>
    rw [e] at h
    cases h
    obtain ⟨c, _, h⟩ := List.exists_of_findSome?_eq_some e
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨q, h1, rfl, h2⟩ := h
    exact .inr ⟨_, _, h1, h2⟩

/-- `compileFast` accepts the programs that `compile` accepts. -/
theorem compileFast_isSome (k : K) : (compileFast k).isSome = (compile k).isSome := Option.isSome_map ..

/-- **Correctness of `compileFast`.** -/
theorem compileFast_correct (h : compileFast k = some (bytes, fs)) (hb : k.inBounds xs = true)
    (hs : Before k fs xs bytes cfg fp v base ret a m) : Vec.Reaches cfg fp v (After k xs v ret a m) a m := by
  rcases compileFast_cases h with ⟨h', rfl⟩ | ⟨l, n, h', rfl⟩
  · exact compile_correct h' hb hs
  · exact vectors_correct h' hb hs

/-- The same for whole machines, as `compile_total`. -/
theorem compileFast_total (h : compileFast k = some (bytes, fs)) (hb : k.inBounds xs = true) {X : Demo.Setting}
    {u : UserRegs} (hs : Before k fs xs bytes X.config X.footprint v base ret (Vec.registers u) v.mem)
    (caller : ∀ b m', After k xs v ret (Vec.registers u) v.mem b m' → Vec.Halts X b { v with mem := m' })
    {s : UserMachine Linux.interface Linux.State}
    (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, (), []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    Total x86Isa X.config X.scope.linux (.reliableOutput 1#64) ⟨s, (), []⟩ fun _ => (Demo.goal X.text).post :=
  Vec.Halts.total ((compileFast_correct h hb hs).halts caller) valid alone ready plain idle

/-- `compileFast` emits listed forms only, as `compile`. -/
theorem compileFast_forms (h : compileFast k = some (bytes, fs)) :
    ∃ is : Items, bytes = is.flatMap (·.bytes) ∧ ∀ i ∈ is, i.bytes ≠ [] ∧ Listed i := by
  rcases compileFast_cases h with ⟨h', _⟩ | ⟨l, n, h', _⟩ <;> exact compile_forms h'

end X86Lower
