import X86Lower.Rules
import Kernels.Arrays

/-!
# Memory

`C.flat m` is the memory of a call as `Mach` sees it: bytes by address, 0 outside the addresses in use. Other addresses
may show the same bytes, as in any real process.
-/

namespace X86Lower

open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem Kernels
open LeanNative.Loop.Mach (FlatMem rdN wrN)
open Kernels (Starts)

abbrev Span := @LeanNative.Loop.Mach.Span
abbrev mupd := @LeanNative.Loop.Mach.upd (BitVec 64) (BitVec 8) _

/-! ## Bytes of a number -/

def bytesOf : Nat → Nat → List Byte
  | 0, _ => []
  | n + 1, v => BitVec.ofNat 8 v :: bytesOf n (v / 256)

theorem bytesOf_length : ∀ n v, (bytesOf n v).length = n
  | 0, _ => rfl
  | n + 1, v => by rw [bytesOf, List.length_cons, bytesOf_length]

theorem bytesOf_get : ∀ n v i, i < n → (bytesOf n v)[i]? = some (BitVec.ofNat 8 (v / 2 ^ (8 * i)))
  | n + 1, v, 0, _ => by simp [bytesOf]
  | n + 1, v, i + 1, h => by
    rw [bytesOf, List.getElem?_cons_succ, bytesOf_get n _ i (by omega), Nat.div_div_eq_div_mul,
      show 256 * 2 ^ (8 * i) = 2 ^ (8 * (i + 1)) by rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]]

theorem toBytes_eq {n : Nat} (v : Bits n) : v.toBytes = bytesOf (n / 8) (BitVec.toNat v) := by
  refine List.ext_getElem? fun i => ?_
  by_cases h : i < n / 8
  · rw [bytesOf_get _ _ _ h, Bits.toBytes, List.getElem?_map, List.getElem?_range h]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    show (BitVec.setWidth 8 (v >>> _)).toNat = _
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    show (v.toNat >>> _) % _ = _
    rw [Nat.shiftRight_eq_div_pow]
  · rw [List.getElem?_eq_none (by rw [size_toBytes]; omega), List.getElem?_eq_none (by rw [bytesOf_length]; omega)]

theorem rdN_lt (m : FlatMem) : ∀ n p, rdN m p n < 2 ^ (8 * n)
  | 0, _ => by simp [rdN]
  | n + 1, p => by
    have := rdN_lt m n (p + 1)
    have := (m p).isLt
    rw [rdN, Nat.mul_add, Nat.pow_add]
    omega

/-! ## The view of memory -/

def shown (space : AddressSpace) (m : Contents) (p : BitVec 64) : BitVec 8 :=
  match space.lookup .read p.toNat with
  | some a => m.get a
  | none => 0#8

open Classical in
noncomputable def Ctx.flat (C : Ctx) (m : Contents) : FlatMem := fun p =>
  if C.rd p ∨ C.wr p then shown C.space m p else 0#8

theorem Ctx.flat_in {C : Ctx} {m : Contents} {p : BitVec 64} (h : C.rd p ∨ C.wr p) : C.flat m p = shown C.space m p :=
  ite_eq_left h

variable {C : Ctx} {m : Contents} {p : BitVec 64} {n : Nat}

theorem span_tail {P : BitVec 64 → Prop} (h : Span P p (n + 1)) : P p ∧ Span P (p + 1#64) n := by
  refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
  have := h (i + 1) (by omega)
  rwa [show p + 1#64 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega]

theorem span_low {P : BitVec 64 → Prop} (low : ∀ q, P q → q.toNat < 2 ^ 47) (h : Span P p (n + 1)) :
    p.toNat + (n + 1) ≤ 2 ^ 47 := by
  induction n generalizing p with
  | zero => have := low _ (span_tail h).1; omega
  | succ n ih =>
    have h1 := low _ (span_tail h).1
    have := ih (span_tail h).2
    rw [BitVec.toNat_add] at this
    simp only [BitVec.toNat_ofNat] at this
    omega

theorem succ_toNat (h : p.toNat < 2 ^ 47) : (p + 1#64).toNat = p.toNat + 1 := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

/-- The bytes that a load finds. -/
theorem Ctx.readable (C : Ctx) (m : Contents) : ∀ (n : Nat) (p : BitVec 64), Span (fun a => C.rd a ∨ C.wr a) p n →
    PointsTo C.space C.f m .read p.toNat (bytesOf n (rdN (C.flat m) p n))
  | 0, _, _ => .nil
  | n + 1, p, h => by
    obtain ⟨h0, h1⟩ := span_tail h
    obtain ⟨a, found, stable⟩ := C.read p h0
    have rest := C.readable m n _ h1
    rw [succ_toNat (C.user p h0)] at rest
    have value : C.flat m p = m.get a := by rw [C.flat_in h0]; simp only [shown, found]
    have lt := (m.get a).isLt
    rw [rdN, value, bytesOf]
    refine .cons found ?_ stable ?_
    · refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_ofNat]
      show BitVec.toNat (m.get a) = _
      generalize BitVec.toNat (m.get a) = u at lt
      generalize rdN _ _ _ = w
      show u = (u + _) % 256
      have lt : u < 256 := lt
      omega
    · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by exact lt), Nat.zero_add]
      exact rest

/-- There is room for a store. -/
theorem Ctx.room (C : Ctx) (m : Contents) : ∀ (n : Nat) (p : BitVec 64), Span C.wr p n →
    ∃ old, old.length = n ∧ PointsTo C.space C.f m .write p.toNat old
  | 0, _, _ => ⟨[], rfl, .nil⟩
  | n + 1, p, h => by
    obtain ⟨h0, h1⟩ := span_tail h
    obtain ⟨a, found, stable⟩ := C.write p h0
    obtain ⟨old, len, rest⟩ := C.room m n _ h1
    rw [succ_toNat (C.user p (.inr h0))] at rest
    exact ⟨m.get a :: old, by simp [len], .cons found rfl stable rest⟩

theorem Ctx.flat_write {a : PAddr} {b : Byte} (h : C.wr p) (found : C.space.lookup .write p.toNat = some a) :
    C.flat (m.write [(a, b)]) = mupd (C.flat m) p b := by
  obtain ⟨a', found', -⟩ := C.read p (.inr h)
  cases AddressSpace.address_unique found found'
  funext q
  unfold mupd LeanNative.Loop.Mach.upd
  have new : ∀ c, (m.write [(a, b)]).get c = if c = a then b else m.get c := fun c => m.get_set' _ _ _
  by_cases e : q = p
  · subst e
    rw [Ctx.flat_in (.inr h)]
    simp only [shown, found', new, ite_true]
  · rw [ite_eq_right e]
    by_cases used : C.rd q ∨ C.wr q
    case neg => simp only [Ctx.flat, ite_eq_right used]
    rw [Ctx.flat_in used, Ctx.flat_in used]
    simp only [shown, new]
    cases fq : C.space.lookup .read q.toNat with
    | none => rfl
    | some c =>
      refine ite_eq_right fun h => ?_
      subst h
      exact e (C.once _ _ _ h found used fq)

theorem Ctx.flat_store : ∀ (n : Nat) (m : Contents) (p : BitVec 64) (v : Nat), Span C.wr p n →
    C.flat (C.space.store m p.toNat (bytesOf n v)) = wrN (C.flat m) p n v
  | 0, _, _, _, _ => rfl
  | n + 1, m, p, v, h => by
    obtain ⟨h0, h1⟩ := span_tail h
    obtain ⟨a, found, -⟩ := C.write p h0
    rw [bytesOf, AddressSpace.store_cons found, wrN, ← succ_toNat (C.user p (.inr h0)), Ctx.flat_store n _ _ _ h1,
      Ctx.flat_write h0 found]
    rfl

/-- Bytes that may be written are at places of their own. -/
theorem Ctx.distinct (C : Ctx) (h : Span C.wr p n) (low : p.toNat + n ≤ 2 ^ 47) : Distinct C.space p.toNat n := by
  intro i j a hi hj x y
  have at_ : ∀ k, k < n → (p + BitVec.ofNat 64 k).toNat = p.toNat + k := fun k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨b, r, -⟩ := C.read _ (.inr (h j hj))
  have := C.once _ _ a (h i hi) (by rw [at_ i hi]; exact x) (.inr (h j hj)) (by
    rw [at_ j hj] at r ⊢
    exact AddressSpace.address_unique r y ▸ r)
  have := congrArg BitVec.toNat this
  rw [at_ i hi, at_ j hj] at this
  omega

/-- Partial stores are good too. -/
theorem Ctx.Good.part {bytes : List Byte} {m' : Contents} (g : C.Good m) (h : Span C.wr p bytes.length)
    (low : p.toNat + bytes.length ≤ 2 ^ 47) (k : (Target.of C.space m p.toNat bytes).Part m m') : C.Good m' := by
  intro a out
  rcases k a with e | ⟨inside, -⟩
  · rw [e]; exact g a out
  · obtain ⟨k, lt, found⟩ := AddressSpace.mem_loc inside
    refine absurd ?_ (out _ (h k lt))
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    exact found

theorem Ctx.Good.store {bytes : List Byte} (g : C.Good m) (h : Span C.wr p bytes.length)
    (low : p.toNat + bytes.length ≤ 2 ^ 47) : C.Good (C.space.store m p.toNat bytes) := by
  refine g.part h low fun a => ?_
  by_cases i : a ∈ C.space.loc .write p.toNat bytes.length
  · exact .inr ⟨i, rfl⟩
  · exact .inl (store_elsewhere i)

/-! ## Addresses -/

/-- `b + x * k + d`.
RBP as a base goes with the stack segment, whose base is 0 like that of the data segment. -/
def adr (b : Gpr) (x : Option (Gpr × Scale)) (d : U64) : Address :=
  ⟨if b = .rbp then .ss else .ds, .regs (some b) (x.map fun x => ⟨x.1, x.2⟩), d, .b64⟩

def adrOf (t : Table Gpr U64) (b : Gpr) (x : Option (Gpr × Scale)) (d : U64) : U64 :=
  t.get b + (match x with | some x => t.get x.1 <<< x.2.shift | none => 0#64) + d

theorem adr_starts {t : Table Gpr U64} {b x d} (r : Regs) (h : r.gpr = t) :
    Starts r (adr b x d) (adrOf t b x d) := by
  subst h
  refine ⟨by simp only [adr]; split <;> rfl, rfl, ?_⟩
  cases x <;> simp [adr, adrOf, AddrOrigin.value]

/-! ## Loads and stores -/

open LeanNative.Backend.TargetIR (IntWidth)

variable {s : St} {d g : Gpr} {a : Address} {la : U64}

/-- MOVZX from memory. -/
def loadZx (w : Size32Down) (d : Gpr) (a : Address) : X86.Instr := .move (.extend .unsigned .b64 d w (.mem a))

def loadIns (w : IntWidth) (d : Gpr) (a : Address) : X86.Instr :=
  match w with
  | .i8 => loadZx .b8 d a
  | .i16 => loadZx .b16 d a
  | .i32 => loadReg .b32 d a
  | _ => loadReg .b64 d a

def szOf : IntWidth → Size
  | .i8 => .b8
  | .i16 => .b16
  | .i32 => .b32
  | _ => .b64

/-- The widths with a load and a store. -/
def okW (w : IntWidth) : Bool := w == .i8 || w == .i16 || w == .i32 || w == .i64

theorem szOf_bits {w : IntWidth} (h : okW w = true) : (szOf w).bits / 8 = w.byteSize ∧ (szOf w).bits = 8 * w.byteSize := by
  cases w <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- Any load, when its value `v` is at `la`. -/
theorem load_any {i : X86.Instr} {v : U64} {n : Nat} (hn : 0 < n)
    (ok : Span (fun p => C.rd p ∨ C.wr p) la n)
    (rule : ∀ (e : WpEnv) (x : InstrState) (b : Vec.Registers) Q, b.int.gpr = s.gpr → Plain x.saved.user →
      (∀ y : InstrState, y.saved = x.saved → y.mem = x.mem → e.Restarts y) → la.toNat + n ≤ 2 ^ 47 →
      PointsTo e.space e.footprint x.mem .read la.toNat (bytesOf n (rdN (C.flat s.mem) la n)) →
      Q { b with int := b.int.set d v } x.mem → Vec.Computes e i b x Q) (g : C.Good s.mem) :
    Ex C i s fun t => Keep [d] [] s t ∧ t.gpr.get d = v ∧ t.flags = s.flags := by
  refine ⟨(· = s.mem), rfl, fun m e => e ▸ g, ?_⟩
  rintro next m rfl onFault env saved e plain rs
  have low : la.toNat + n ≤ 2 ^ 47 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact span_low C.user ok
  refine rule e _ _ _ rfl plain (fun y h1 h2 => rs y h1 h2) low (C.readable _ _ _ ok) ?_
  exact ⟨upd s d v s.flags, rfl, rfl, g, upd_keep rfl, upd_get, rfl⟩

theorem loadZx_rule {e : WpEnv} {x : InstrState} {b : Vec.Registers} {Q} {w : Size32Down} {v : Bits w.size.bits}
    (plain : Plain x.saved.user) (restarts : ∀ y : InstrState, y.saved = x.saved → y.mem = x.mem → e.Restarts y)
    (starts : ∀ r : Regs, Vec.registers r.user = b → Starts r a la) (low : la.toNat + w.size.bits / 8 ≤ 2 ^ 47)
    (bytes : PointsTo e.space e.footprint x.mem .read la.toNat v.toBytes)
    (k : Q { b with int := b.int.set d (Bits.zext 64 v) } x.mem) : Vec.Computes e (loadZx w d a) b x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind ?_))
  refine SPar.runs (SPar.readMem o plain (starts r rfl) low bytes) (fun y l => restarts y l.saved l.mem.eq) ?_
  rintro _ y l rfl
  exact .done rfl ⟨l.saved, _, rfl, l.mem.eq ▸ k⟩

theorem load_ex {w : IntWidth} {b : Gpr} {x : Option (Gpr × Scale)} {c : U64} (hw : okW w = true)
    (ok : Span (fun p => C.rd p ∨ C.wr p) (adrOf s.gpr b x c) w.byteSize) (g : C.Good s.mem) :
    Ex C (loadIns w d (adr b x c)) s fun t => Keep [d] [] s t ∧
      t.gpr.get d = BitVec.ofNat 64 (rdN (C.flat s.mem) (adrOf s.gpr b x c) w.byteSize) ∧ t.flags = s.flags := by
  have pos : 0 < w.byteSize := by cases w <;> first | decide | cases hw
  refine load_any pos ok (fun e y b' Q hb plain rs low bytes k => ?_) g
  have starts : ∀ r : Regs, Vec.registers r.user = b' → Starts r (adr b x c) (adrOf s.gpr b x c) :=
    fun r h => adr_starts r (by rw [← hb, ← h]; rfl)
  have lt := rdN_lt (C.flat s.mem) w.byteSize (adrOf s.gpr b x c)
  generalize rdN _ _ _ = v at bytes k lt
  have same : ∀ n, n % 8 = 0 → n / 8 = w.byteSize → bytesOf w.byteSize v = Bits.toBytes (BitVec.ofNat n v : Bits n) := by
    intro n h1 h2
    rw [toBytes_eq, h2]
    show _ = bytesOf _ (BitVec.ofNat n v).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rwa [show n = 8 * w.byteSize by omega])]
  have val : ∀ n, n = 8 * w.byteSize → n ≤ 64 → (BitVec.ofNat n v).setWidth 64 = BitVec.ofNat 64 v := by
    intro n h1 h2
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := v) (by rwa [h1])]
  cases w <;> try cases hw
  · rw [same 8 rfl rfl] at bytes
    refine loadZx_rule (w := .b8) plain rs starts low bytes ?_
    rw [← val 8 rfl (by omega)] at k; exact k
  · rw [same 16 rfl rfl] at bytes
    refine loadZx_rule (w := .b16) plain rs starts low bytes ?_
    rw [← val 16 rfl (by omega)] at k; exact k
  · rw [same 32 rfl rfl] at bytes
    refine Vec.loadReg_rule (sz := .b32) plain rs starts low bytes ?_
    rw [← val 32 rfl (by omega)] at k; exact k
  · rw [same 64 rfl rfl] at bytes
    refine Vec.loadReg_rule (sz := .b64) plain rs starts low bytes ?_
    rw [← val 64 rfl (by omega)] at k; exact k

/-- After a store of `n` bytes of `v` at `p`. -/
def Stored (C : Ctx) (s : St) (p : U64) (n v : Nat) (t : St) : Prop :=
  t.gpr = s.gpr ∧ t.vec = s.vec ∧ t.flags = s.flags ∧ C.flat t.mem = wrN (C.flat s.mem) p n v

theorem store_any {i : X86.Instr} {v n : Nat} (hn : 0 < n) (ok : Span C.wr la n)
    (rule : ∀ (e : WpEnv) (x : InstrState) (b : Vec.Registers) old Q, b.int.gpr = s.gpr → b.vec = s.vec →
      e.config = C.h → e.space = C.space → Plain x.saved.user → Distinct e.space la.toNat n → la.toNat + n ≤ 2 ^ 47 →
      PointsTo e.space e.footprint s.mem .write la.toNat old → old.length = n →
      (Target.of e.space s.mem la.toNat (bytesOf n v)).Part s.mem x.mem →
      (∀ y : InstrState, y.saved = x.saved → (Target.of e.space s.mem la.toNat (bytesOf n v)).Part s.mem y.mem →
        e.Restarts y) →
      Q b (e.space.store s.mem la.toNat (bytesOf n v)) → Vec.Computes e i b x Q) (g : C.Good s.mem) :
    Ex C i s (Stored C s la n v) := by
  have low : la.toNat + n ≤ 2 ^ 47 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact span_low (fun q h => C.user q (.inr h)) ok
  have ok' : Span C.wr la (bytesOf n v).length := by rwa [bytesOf_length]
  have low' : la.toNat + (bytesOf n v).length ≤ 2 ^ 47 := by rwa [bytesOf_length]
  refine ⟨(Target.of C.space s.mem la.toNat (bytesOf n v)).Part s.mem, .refl _, fun m p => g.part ok' low' p, ?_⟩
  intro next m p onFault env saved e plain rs
  obtain ⟨old, size, room⟩ := C.room s.mem n la ok
  refine rule e _ _ old _ rfl rfl rfl rfl plain (C.distinct ok low) low room size p rs ?_
  exact ⟨⟨s.gpr, s.flags, s.vec, s.mask, C.space.store s.mem la.toNat (bytesOf n v)⟩, rfl, rfl, g.store ok' low', rfl, rfl, rfl, Ctx.flat_store _ _ _ _ ok⟩

theorem mod_bytes (n v m : Nat) (h : 8 * n ≤ m) : bytesOf n (v % 2 ^ m) = bytesOf n v := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < n
  · rw [bytesOf_get _ _ _ hi, bytesOf_get _ _ _ hi]
    refine congrArg some (BitVec.eq_of_toNat_eq (Nat.eq_of_testBit_eq fun j => ?_))
    show (v % 2 ^ m / 2 ^ (8 * i) % 2 ^ 8).testBit j = (v / 2 ^ (8 * i) % 2 ^ 8).testBit j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
      Nat.testBit_mod_two_pow]
    by_cases hj : j < 8
    · simp only [show j + 8 * i < m by omega, decide_true, Bool.true_and]
    · simp only [hj, decide_false, Bool.false_and]
  · rw [List.getElem?_eq_none (by rw [bytesOf_length]; omega), List.getElem?_eq_none (by rw [bytesOf_length]; omega)]

theorem store_ex {w : IntWidth} {b : Gpr} {x : Option (Gpr × Scale)} {c : U64} (hw : okW w = true)
    (ok : Span C.wr (adrOf s.gpr b x c) w.byteSize) (gd : C.Good s.mem) :
    Ex C (storeReg (szOf w) (adr b x c) g) s
      (Stored C s (adrOf s.gpr b x c) w.byteSize (s.gpr.get g).toNat) := by
  have pos : 0 < w.byteSize := by cases w <;> first | decide | cases hw
  obtain ⟨bits, bits'⟩ := szOf_bits hw
  refine store_any pos ok (fun e y b' old Q hb _ _ _ plain apart low room size part rs k => ?_) gd
  have starts : ∀ r : Regs, Vec.registers r.user = b' → Starts r (adr b x c) (adrOf s.gpr b x c) :=
    fun r h => adr_starts r (by rw [← hb, ← h]; rfl)
  have same : bytesOf w.byteSize (s.gpr.get g).toNat = Bits.toBytes (Bits.zext (szOf w).bits (b'.int.gpr.get g)) := by
    rw [toBytes_eq, bits, hb]
    show _ = bytesOf _ (BitVec.setWidth _ _).toNat
    rw [BitVec.toNat_setWidth, mod_bytes _ _ _ (by omega)]
  rw [same] at part rs k
  exact Vec.storeReg_rule plain (by rw [bits]; exact apart) _ rfl starts (by rw [bits]; exact low) room (by rw [bits]; exact size) part rs k

end X86Lower
