import LeanNative.Proofs.PushFastProofs
import LeanNative.Proofs.Par.LL.Schedule

/-!
# The fast path of push is the push of the semantics

`Rep` says how an array lies in memory. `fast_push`: given an exclusive array with room, the function adds the element
to the array and changes no other byte. `fast_cow`: this is `arrayCowPush`, the push of LNIR0. For byte arrays the
semantics has no push of its own; there `fast_push` with `UInt8` is the statement.

`model_ok`: the assumption `PushOk` can be met. `eager_wrong`: without the test of the reference count the function
is wrong.
-/

namespace LeanNative.Backend.PushFast

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst ThreadRules.LL

/-! ## Arrays in memory -/

/-- At `p` is an array with the elements `xs`, `low x` being the machine value of `x`. If it is exclusive, its size and
the elements after the last can be written. -/
structure Rep {α : Type} (k : Kind) (low : α → LLVMVal) (m : ByteMem) (p : BitVec 64) (rc : BitVec 32) (cap : BitVec 64)
    (xs : List α) : Prop where
  full : xs.length ≤ cap.toNat
  small : cap.toNat < 2 ^ 60
  fits : p.toNat + 24 + k.size * cap.toNat < 2 ^ 64
  count : Reads m p .i32 rc
  size : Reads m (p + 8) .i64 (BitVec.ofNat 64 xs.length)
  room : Reads m (p + 16) .i64 cap
  elems : ∀ i x, xs[i]? = some x → m.readBytesAt (p.toNat + 24 + k.size * i) k.size = serializeTypedVal k.elem (low x)
  resize : rc = 1 → accessCheck m (p + 8) 8 8 true = none
  slots : rc = 1 → ∀ i, xs.length ≤ i → i < cap.toNat →
    accessCheck m (p + 24 + BitVec.ofNat 64 k.size * BitVec.ofNat 64 i) k.size k.size true = none

/-- The bytes that a push writes: the size and the new element. -/
def Written (k : Kind) (p : BitVec 64) (n : Nat) (a : Nat) : Prop :=
  Word8 (p.toNat + 8) a ∨ p.toNat + 24 + k.size * n ≤ a ∧ a < p.toNat + 24 + k.size * n + k.size

section
variable {α : Type} {k : Kind} {low : α → LLVMVal} {m : ByteMem} {p : BitVec 64} {rc : BitVec 32} {cap : BitVec 64}
  {xs : List α}

theorem toNat_field {n : Nat} (h : p.toNat + n < 2 ^ 64) : (p + BitVec.ofNat 64 n).toNat = p.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem toNat_slot {i : Nat} (h : p.toNat + 24 + k.size * i < 2 ^ 64) :
    (p + 24 + BitVec.ofNat 64 k.size * BitVec.ofNat 64 i).toNat = p.toNat + 24 + k.size * i := by
  rw [← BitVec.ofNat_mul, show p + 24 = p + BitVec.ofNat 64 24 from rfl, toNat_field, toNat_field] <;>
    (try rw [toNat_field]) <;> omega

theorem Rep.lt_slot (h : Rep k low m p rc cap xs) {i : Nat} (hi : i < cap.toNat) :
    p.toNat + 24 + k.size * i + k.size < 2 ^ 64 := by
  have := h.fits
  have : k.size * (i + 1) ≤ k.size * cap.toNat := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_add] at this; omega

theorem Rep.len (h : Rep k low m p rc cap xs) : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
  have := h.full; have := h.small
  rw [BitVec.toNat_ofNat]; omega

theorem Rep.at (h : Rep k low m p rc cap xs) : ArrayAt k m p rc (BitVec.ofNat 64 xs.length) cap where
  count := h.count
  size := h.size
  room := h.room
  small _ _ := by rw [h.len]; have := h.full; have := h.small; omega
  slot h1 h2 := h.slots h1 _ (Nat.le_refl _) (by have := BitVec.lt_def.mp h2; rwa [h.len] at this)
  resize h1 _ := h.resize h1

theorem grow_allocs (m : ByteMem) (p n : BitVec 64) (v : LLVMVal) : (grow k m p n v).allocs = m.allocs :=
  (writeBytes_allocs _ _ _).1.trans (writeBytes_allocs _ _ _).1

variable {x : α}

theorem Rep.other (h : Rep k low m p rc cap xs) (hx : (serializeTypedVal k.elem (low x)).length = k.size)
    (hr : xs.length < cap.toNat) {b n : Nat} (h1 : b + n ≤ p.toNat + 8 ∨ p.toNat + 16 ≤ b)
    (h2 : b + n ≤ p.toNat + 24 + k.size * xs.length ∨ p.toNat + 24 + k.size * xs.length + k.size ≤ b) :
    (grow k m p (BitVec.ofNat 64 xs.length) (low x)).readBytesAt b n = m.readBytesAt b n := by
  have hs := h.lt_slot hr
  unfold grow storeTypedVal
  rw [ByteMem.readBytesAt_writeBytesAt_disjoint, ByteMem.readBytesAt_writeBytesAt_disjoint]
  · rw [toNat_slot (by omega), hx]
    exact decide_eq_true (by omega)
  · rw [show p + 8 = p + BitVec.ofNat 64 8 from rfl, toNat_field (by omega)]
    exact decide_eq_true (by show _ + 8 ≤ _ ∨ _; omega)

theorem Rep.reads (h : Rep k low m p rc cap xs) (hx : (serializeTypedVal k.elem (low x)).length = k.size)
    (hr : xs.length < cap.toNat) {q : BitVec 64} {w : IntWidth} {v : BitVec w.bits} (hv : Reads m q w v)
    (h1 : q.toNat + w.byteSize ≤ p.toNat + 8 ∨ p.toNat + 16 ≤ q.toNat ∧ q.toNat + w.byteSize ≤ p.toNat + 24) :
    Reads (grow k m p (BitVec.ofNat 64 xs.length) (low x)) q w v := by
  refine ⟨(accessCheck_write (grow_allocs ..) _ _ _ _).trans hv.1, ?_⟩
  rw [← hv.2]
  unfold loadVal
  rw [h.other hx hr (by show _ + w.byteSize ≤ _ ∨ _; omega) (by show _ + w.byteSize ≤ _ ∨ _; omega)]

/-- The memory after the push holds the array with the new element. -/
theorem Rep.grow (h : Rep k low m p 1 cap xs) (hx : (serializeTypedVal k.elem (low x)).length = k.size)
    (hr : xs.length < cap.toNat) :
    Rep k low (grow k m p (BitVec.ofNat 64 xs.length) (low x)) p 1 cap (xs ++ [x]) := by
  have hs := h.lt_slot hr
  have acc : ∀ a n al w, accessCheck (PushFast.grow k m p (BitVec.ofNat 64 xs.length) (low x)) a n al w =
      accessCheck m a n al w := accessCheck_write (grow_allocs ..)
  have h8 : (p + 8).toNat = p.toNat + 8 := toNat_field (n := 8) (by omega)
  have h16 : (p + 16).toNat = p.toNat + 16 := toNat_field (n := 16) (by omega)
  refine ⟨by rw [List.length_append]; exact hr, h.small, h.fits, h.reads hx hr h.count (.inl (by show _ + 4 ≤ _; omega)), ?_,
    h.reads hx hr h.room (.inr (by rw [h16]; show _ ∧ _ + 8 ≤ _; omega)), ?_, fun e => (acc ..).trans (h.resize e),
    fun e i h1 h2 => (acc ..).trans (h.slots e i (by simp at h1; omega) h2)⟩
  · refine ⟨(acc ..).trans h.size.1, ?_⟩
    have := put_word (storeTypedVal m (p + 24 + BitVec.ofNat 64 k.size * BitVec.ofNat 64 xs.length) k.elem (low x))
      (p + 8).toNat (BitVec.ofNat 64 (xs ++ [x]).length)
    unfold word put at this
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [← this, List.length_append, BitVec.ofNat_add]; rfl
  · intro i y hy
    by_cases e : i < xs.length
    · rw [List.getElem?_append_left e] at hy
      have : k.size * (i + 1) ≤ k.size * xs.length := Nat.mul_le_mul_left _ e
      rw [Nat.mul_add] at this
      rw [h.other hx hr (by omega) (by omega)]
      exact h.elems i y hy
    · have e : i = xs.length := by
        have := (List.getElem?_eq_some_iff.mp hy).1
        simp at this; omega
      subst e
      obtain rfl : x = y := by simpa using hy
      unfold PushFast.grow storeTypedVal
      rw [ByteMem.readBytesAt_writeBytesAt_disjoint]
      · have := ByteMem.readBytesAt_writeBytesAt_same m (p.toNat + 24 + k.size * xs.length) (serializeTypedVal k.elem (low x))
        rw [toNat_slot (by omega)]
        rwa [hx] at this
      · rw [h8]
        exact decide_eq_true (by show _ + 8 ≤ _ ∨ _; omega)

theorem Rep.same (h : Rep k low m p rc cap xs) (hx : (serializeTypedVal k.elem (low x)).length = k.size)
    (hr : xs.length < cap.toNat) :
    SameBut (Written k p xs.length) m (PushFast.grow k m p (BitVec.ofNat 64 xs.length) (low x)) := by
  have hs := h.lt_slot hr
  refine ⟨grow_allocs .., fun _ _ a _ ha => ?_⟩
  unfold Written Word8 at ha
  have := h.other hx hr (b := a) (n := 1) (by omega) (by omega)
  simpa [ByteMem.readBytesAt] using this

/-- **The fast path pushes.** Given an exclusive array with room, the function returns the same array, now with `x` at the
end. No other byte changes, and the runtime is not called: this holds for every `O`. -/
theorem fast_push {M : LLVMModule} {O : Oracle} (hk : k ∈ kinds)
    (hf : M.fns.find? (fun f => f.name == k.fast) = some (fastFn k)) (h : Rep k low m p 1 cap xs)
    (hx : (serializeTypedVal k.elem (low x)).length = k.size) (hr : xs.length < cap.toNat) :
    ∃ m', Rep k low m' p 1 cap (xs ++ [x]) ∧ SameBut (Written k p xs.length) m m' ∧
      ∀ (st : ExecState) (dst : Option RegName), st.mem = m →
        Calls M O st dst (.ptr 0) k.fast [.ptr p, low x] (back st dst (.ptr 0) (some (.ptr p)) m') := by
  refine ⟨_, h.grow hx hr, h.same hx hr, ?_⟩
  rintro st dst rfl
  exact fast_run (r := ⟨some (.ptr p), _⟩) (good_of_mem hk) hf h.at (fun _ _ => rfl)
    fun e => (e ⟨rfl, BitVec.lt_def.mpr (by rwa [h.len])⟩).elim

end

/-- **For arrays of objects this is `arrayCowPush`.** `addr` gives the pointer or scalar that stands for a value. -/
theorem fast_cow {M : LLVMModule} {O : Oracle}
    (hf : M.fns.find? (fun f => f.name == arrayPush.fast) = some (fastFn arrayPush))
    {h : Semantics.Heap} {base : IR.Addr} {o : Semantics.HeapObj} {v : Semantics.Val}
    {addr : Semantics.Val → BitVec 64} {m : ByteMem} {p cap : BitVec 64} (hl : h.lookup? base = some o) (h1 : o.rc = 1)
    (hv : Semantics.valWellFormed (h.eraseCell base) v = true)
    (hm : Rep arrayPush (fun v => .ptr (addr v)) m p 1 cap o.objs) (hr : o.objs.length < cap.toNat) :
    ∃ h' o' m', Semantics.Wave1Specs.arrayCowPush h base v = some (.ptr base, h') ∧ h'.lookup? base = some o' ∧ o'.rc = 1 ∧
      Rep arrayPush (fun v => .ptr (addr v)) m' p 1 cap o'.objs ∧ SameBut (Written arrayPush p o.objs.length) m m' ∧
      ∀ (st : ExecState) (dst : Option RegName), st.mem = m → Calls M O st dst (.ptr 0) arrayPush.fast
        [.ptr p, .ptr (addr v)] (back st dst (.ptr 0) (some (.ptr p)) m') := by
  obtain ⟨m', a, b, c⟩ := fast_push (M := M) (O := O) (x := v) (List.mem_cons_self) hf hm rfl hr
  refine ⟨h.writeCell base { o with objs := o.objs ++ [v] }, { o with objs := o.objs ++ [v] }, m', ?_, ?_, h1, a, b, c⟩
  · simp [Semantics.Wave1Specs.arrayCowPush, hl, h1, hv]
  · simp [Semantics.Heap.lookup?, Semantics.Heap.writeCell, h1]

/-- The same for bytes. -/
theorem fast_bytes {M : LLVMModule} {O : Oracle}
    (hf : M.fns.find? (fun f => f.name == bytePush.fast) = some (fastFn bytePush))
    {m : ByteMem} {p cap : BitVec 64} {bs : List UInt8} {b : UInt8}
    (hm : Rep bytePush (fun b : UInt8 => .bits .i8 b.toBitVec) m p 1 cap bs) (hr : bs.length < cap.toNat) :
    ∃ m', Rep bytePush (fun b : UInt8 => .bits .i8 b.toBitVec) m' p 1 cap (bs ++ [b]) ∧
      SameBut (Written bytePush p bs.length) m m' ∧ ∀ (st : ExecState) (dst : Option RegName), st.mem = m →
        Calls M O st dst (.ptr 0) bytePush.fast [.ptr p, .bits .i8 b.toBitVec]
          (back st dst (.ptr 0) (some (.ptr p)) m') :=
  fast_push (List.mem_cons_of_mem _ List.mem_cons_self) hf hm rfl hr

/-! ## The assumption can be met, and the test is needed -/

theorem Reads.inj {m : ByteMem} {p : BitVec 64} {w : IntWidth} {v v' : BitVec w.bits} (h : Reads m p w v)
    (h' : Reads m p w v') : v = v' := by
  have := h.2.symm.trans h'.2
  injection this

/-- What a push may answer: it does the fast path where this is possible and else says that the new array is at `new`. -/
def Answer (k : Kind) (new p : BitVec 64) (v : LLVMVal) (m : ByteMem) (r : ExtResult) : Prop :=
  ∃ rc n cap, ArrayAt k m p rc n cap ∧
    r = if rc = 1 ∧ n < cap then ⟨some (.ptr p), grow k m p n v⟩ else ⟨some (.ptr new), m⟩

open Classical in
/-- A push that answers when it is given an array. -/
noncomputable def model (k : Kind) (new : BitVec 64) : Oracle
  | _, [.ptr p, v], m => if h : ∃ r, Answer k new p v m r then some h.choose else none
  | _, _, _ => none

theorem model_eq {k : Kind} {new : BitVec 64} {g : GlobalSym} {m : ByteMem} {p : BitVec 64} {v : LLVMVal} {rc : BitVec 32}
    {n cap : BitVec 64} (A : ArrayAt k m p rc n cap) : model k new g [.ptr p, v] m =
      some (if rc = 1 ∧ n < cap then ⟨some (.ptr p), grow k m p n v⟩ else ⟨some (.ptr new), m⟩) := by
  have h : ∃ r, Answer k new p v m r := ⟨_, _, _, _, A, rfl⟩
  obtain ⟨_, _, _, B, e⟩ := h.choose_spec
  rw [A.count.inj B.count, A.size.inj B.size, A.room.inj B.room, ← e]
  exact dite_eq_left h

theorem model_ok (k : Kind) (new : BitVec 64) : PushOk (model k new) k := by
  intro a v m r h
  unfold model at h
  split at h
  · rename_i ha
    injection ha with ha hv
    injection hv with hv
    subst ha hv
    split at h
    · rename_i hA
      obtain ⟨rc, n, cap, A, e⟩ := hA.choose_spec
      cases h
      rw [e]
      exact ⟨by split <;> rfl, _, rc, n, cap, rfl, A, fun h1 h2 => by rw [ite_eq_left (And.intro h1 h2)]⟩
    · cases h
  · cases h

/-- The function without the test of the reference count. -/
def eager (k : Kind) : LLVMFn := { fastFn k with blocks := [{ entryBlock with term := .br "room" }, roomBlock, fastBlock k, slowBlock k] }

/-- An array at 4096 that has two owners, no element and room for one. -/
def two : ByteMem where
  cells := [(4096, .init 2), (4097, .init 0), (4098, .init 0), (4099, .init 0)] ++
    (List.range 8).map (fun i => (4104 + i, .init 0)) ++ (4112, .init 1) :: (List.range 7).map (fun i => (4113 + i, .init 0))
  allocs := [{ base := 4096, size := 32, align := 8, writable := true }]

theorem two_at : ArrayAt arrayPush two 4096 2 0 1 where
  count := ⟨by decide, by rfl⟩
  size := ⟨by decide, by rfl⟩
  room := ⟨by decide, by rfl⟩
  small h := absurd h (by decide)
  slot h := absurd h (by decide)
  resize h := absurd h (by decide)

/-- `fast_calls` is false for `eager`: the runtime returns a new array, `eager` writes to the shared one. -/
theorem eager_wrong : ¬ ∀ (O : Oracle) (M : LLVMModule) (st : ExecState) (dst : Option RegName) (a v : LLVMVal)
    (r : ExtResult), PushOk O arrayPush → M.fns.find? (fun f => f.name == arrayPush.shim) = none →
    M.fns.find? (fun f => f.name == arrayPush.fast) = some (eager arrayPush) → O arrayPush.shim [a, v] st.mem = some r →
    Calls M O st dst (.ptr 0) arrayPush.fast [a, v] (back st dst (.ptr 0) r.dst r.mem) := by
  intro h
  have hr := model_eq (new := 8192) (g := arrayPush.shim) (v := .ptr 1) two_at
  rw [ite_eq_right (by decide)] at hr
  obtain ⟨F, H⟩ := h (model arrayPush 8192) { fns := [eager arrayPush] } { mem := two } (some "x") (.ptr 4096) (.ptr 1) _
    (model_ok _ _) rfl rfl hr
  have := H (F + 8) (by omega)
  have e : ∃ m', runCallWith { fns := [eager arrayPush] } (F + 8) { mem := two } (some "x") .ccc (.ptr 0) arrayPush.fast
      [.ptr 4096, .ptr 1] (model arrayPush 8192) = .inr (bindReg { mem := m' } "x" (.ptr 4096)) := ⟨_, rfl⟩
  obtain ⟨m', e⟩ := e
  rw [e] at this
  have := congrArg (fun s => match s with | .inr s => evalOperand s (.reg "x") | _ => .poison) this
  exact absurd (show LLVMVal.ptr 4096 = .ptr 8192 from this) (by decide)

end LeanNative.Backend.PushFast
