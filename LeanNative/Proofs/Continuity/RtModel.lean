import LeanNative.Proofs.Continuity.RtNorm

/-!
# The runtime laws hold together (`LeanNative.Proofs.Continuity.RtModel`)

`model sig F` is an oracle that meets every field of `RtLaws` (`model_laws`). `sig` lists the declared functions and
`F` gives their meaning in LNIR0; `ExtFits` says what `F` has to satisfy.

The memory of this model is an encoding of the LNIR0 heap (`enc`), not the byte layout of the C runtime. So the model
shows that the laws contradict neither each other nor the evaluator. It does not show that the C code meets them.

It meets the laws for every `Safe`.

The model has `cap` blocks. It has no answer only to a call that needs one more (`Full`), and this is the only stop.
No stop at all is needed for a call that starts with one free block (`model_laws_free`), and for all calls if `Safe`
bounds the number of addresses (`model_laws_small`). With `Safe := True` some stop is needed, whatever the oracle is
(`no_laws_without_stop`): there are only `2 ^ 64` pointers.
-/

namespace LeanNative.Proofs.Continuity.RtModel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Proofs.Passes.HeapRename
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.RtSim
open LeanNative.Proofs.Lowering.ObjRel (AddrMap Oracle VRel TysO scBytes scBytes_layout scAligned ValBits)
open LeanNative.Proofs.Passes.ValNorm

/-! ## Heaps as memories -/

/-- `g` reads back what `f` writes. -/
def Reads {α : Type} (f : α → List Nat) (g : List Nat → Option (α × List Nat)) : Prop :=
  ∀ x r, g (f x ++ r) = some (x, r)

def listCode {α : Type} (f : α → List Nat) : List α → List Nat
  | [] => [0]
  | x :: xs => 1 :: (f x ++ listCode f xs)

/-- Reads at most `n` elements. -/
def listDec {α : Type} (g : List Nat → Option (α × List Nat)) : Nat → List Nat → Option (List α × List Nat)
  | _, 0 :: r => some ([], r)
  | n + 1, 1 :: r => (g r).bind fun x => (listDec g n x.2).map fun xs => (x.1 :: xs.1, xs.2)
  | _, _ => none

theorem listDec_code {α : Type} {f : α → List Nat} {g} (h : Reads f g) (r : List Nat) :
    ∀ (xs : List α) n, xs.length ≤ n → listDec g n (listCode f xs ++ r) = some (xs, r)
  | [], n, _ => by simp [listCode, listDec]
  | x :: xs, n + 1, hn => by
    simp only [listCode, List.cons_append, List.append_assoc, listDec, h x, Option.bind_some,
      listDec_code h r xs n (Nat.le_of_succ_le_succ hn), Option.map_some]

theorem listCode_length {α : Type} (f : α → List Nat) : ∀ xs : List α, xs.length ≤ (listCode f xs).length
  | [] => Nat.zero_le _
  | x :: xs => by have := listCode_length f xs; simp [listCode]; omega

/-- `listDec` with as many steps as there are numbers. -/
def listRead {α : Type} (g : List Nat → Option (α × List Nat)) (l : List Nat) : Option (List α × List Nat) :=
  listDec g l.length l

theorem listRead_code {α : Type} {f : α → List Nat} {g} (h : Reads f g) : Reads (listCode f) (listRead g) :=
  fun xs r => listDec_code h r xs _ (by have := listCode_length f xs; simp; omega)

def tyCode : ScalarTy → Nat
  | .i1 => 0 | .i8 => 1 | .i16 => 2 | .i32 => 3 | .i64 => 4 | .usize => 5

def tyDec : Nat → ScalarTy
  | 0 => .i1 | 1 => .i8 | 2 => .i16 | 3 => .i32 | 4 => .i64 | _ => .usize

theorem tyDec_code (s : ScalarTy) : tyDec (tyCode s) = s := by cases s <;> rfl

def valCode : Val → List Nat
  | .word s b => [0, tyCode s, b.toNat]
  | .imm n => [1, n]
  | .ptr a => [2, a]
  | .unit => [3]

def valDec : List Nat → Option (Val × List Nat)
  | 0 :: s :: b :: r => some (.word (tyDec s) (BitVec.ofNat 64 b), r)
  | 1 :: n :: r => some (.imm n, r)
  | 2 :: a :: r => some (.ptr a, r)
  | 3 :: r => some (.unit, r)
  | _ => none

theorem valDec_code : Reads valCode valDec := by
  intro v r; cases v <;> simp [valCode, valDec, tyDec_code]

def scCode (x : ScalarTy × BitVec 64) : List Nat := [tyCode x.1, x.2.toNat]

def scDec : List Nat → Option ((ScalarTy × BitVec 64) × List Nat)
  | s :: b :: r => some ((tyDec s, BitVec.ofNat 64 b), r)
  | _ => none

theorem scDec_code : Reads scCode scDec := by
  rintro ⟨s, b⟩ r; simp [scCode, scDec, tyDec_code]

def cellCode (c : Addr × HeapObj) : List Nat :=
  c.1 :: c.2.rc :: c.2.tag :: c.2.pers.toNat :: (listCode valCode c.2.objs ++ listCode scCode c.2.scalars)

def cellDec : List Nat → Option ((Addr × HeapObj) × List Nat)
  | a :: rc :: tag :: p :: r => (listRead valDec r).bind fun os => (listRead scDec os.2).map fun ss =>
      ((a, ⟨rc, tag, os.1, ss.1, p == 1⟩), ss.2)
  | _ => none

theorem cellDec_code : Reads cellCode cellDec := by
  rintro ⟨a, rc, tag, os, ss, p⟩ r
  simp only [cellCode, List.cons_append, List.append_assoc, cellDec, listRead_code valDec_code os,
    listRead_code scDec_code ss, Option.bind_some, Option.map_some]
  cases p <;> rfl

/-- The memory that stands for the heap `H`. -/
def enc (H : Heap) : ByteMem :=
  { cells := [], allocs := (listCode cellCode H.cells).map fun n => ⟨n, 0, 0, false⟩, nextAlloc := H.nextAddr }

/-- The heap that a memory stands for. -/
def dec (m : ByteMem) : Heap :=
  { cells := match listRead cellDec (m.allocs.map (·.base)) with
      | some r => r.1
      | none => [],
    nextAddr := m.nextAlloc }

theorem dec_enc (H : Heap) : dec (enc H) = H := by
  have h := listRead_code cellDec_code H.cells []
  rw [List.append_nil] at h
  simp only [dec, enc, List.map_map, Function.comp_def, List.map_id', h]

/-! ## Values -/

/-- The number of addresses in the model. -/
def cap : Nat := 2 ^ 60

/-- Block `a` is at pointer `8 * (a + 1)`. -/
def at8 : AddrMap := fun a => 8 * (a + 1)

/-- The pointer of each address, if `r` gives the blocks. -/
def blk (r : Ren) : AddrMap := fun a => at8 (r a)

/-- The LLVM value of an object or a word. -/
def el : Val → LLVMVal
  | .ptr a => .ptr (BitVec.ofNat 64 (at8 a))
  | .imm n => .ptr (BitVec.ofNat 64 (2 * n + 1))
  | .unit => .ptr 1#64
  | .word s b => .bits (intWidthOfScalar s) (BitVec.ofNat _ b.toNat)

def tyOf : IntWidth → ScalarTy
  | .i1 => .i1 | .i8 => .i8 | .i16 => .i16 | .i32 => .i32 | _ => .i64

/-- The value, up to `nv`, that an LLVM value stands for. -/
def dl : LLVMVal → Val
  | .ptr p => if p.toNat % 2 = 1 then .imm (p.toNat / 2) else .ptr (p.toNat / 8 - 1)
  | .bits w b => .word (tyOf w) (BitVec.ofNat 64 b.toNat)
  | _ => .unit

/-- `v` is a normalized value of type `ty`. -/
def Fits : LNIRType → Val → Prop
  | .obj, v => Field v
  | .scalar s, .word t b => t = s ∧ s.clamp b = b
  | _, _ => False

theorem fits_vrel {r ty v} (h : Fits ty v) : VRel (blk r) ty v (el (nv r v)) := by
  cases ty with
  | obj => cases v with
    | imm n => exact ⟨_, ⟨rfl, by simp only [Fits, Field] at h; omega⟩, rfl⟩
    | ptr a => exact ⟨_, rfl, rfl⟩
    | unit => exact ⟨_, rfl, rfl⟩
    | word _ _ => exact h.elim
  | scalar s => cases v with
    | word t b => obtain ⟨rfl, hb⟩ := h; cases t <;> exact ⟨⟨rfl, rfl⟩, hb⟩
    | _ => exact h.elim
  | unit => exact h.elim

theorem vrel_fits {r ty v lv} (h : VRel (blk r) ty v lv) (hu : ty ≠ .unit) : Fits ty v ∧ lv = el (nv r v) := by
  cases ty with
  | obj =>
    obtain ⟨p, hp, rfl⟩ := h
    cases v with
    | imm n => obtain ⟨rfl, hn⟩ := hp; exact ⟨by simp only [Fits, Field]; omega, rfl⟩
    | ptr a => cases hp; exact ⟨trivial, rfl⟩
    | unit => cases hp; exact ⟨trivial, rfl⟩
    | word _ _ => exact hp.elim
  | scalar s => cases v with
    | word t b => obtain ⟨⟨rfl, rfl⟩, hb⟩ := h; exact ⟨⟨rfl, hb⟩, by cases t <;> rfl⟩
    | _ => exact h.1.elim
  | unit => exact (hu rfl).elim

theorem clamp_bits (s : ScalarTy) (b : BitVec 64) :
    (BitVec.ofNat 64 (BitVec.ofNat (intWidthOfScalar s).bits b.toNat).toNat) = s.clamp b := by
  apply BitVec.eq_of_toNat_eq
  have h1 := Nat.and_two_pow_sub_one_eq_mod b.toNat 1
  have h8 := Nat.and_two_pow_sub_one_eq_mod b.toNat 8
  have h16 := Nat.and_two_pow_sub_one_eq_mod b.toNat 16
  have h32 := Nat.and_two_pow_sub_one_eq_mod b.toNat 32
  have h64 := Nat.and_two_pow_sub_one_eq_mod b.toNat 64
  have hb := b.isLt
  simp only [Nat.reducePow, Nat.reduceSub] at h1 h8 h16 h32 h64
  cases s <;> simp [ScalarTy.clamp, ScalarTy.mask64, intWidthOfScalar, IntWidth.bits] <;> omega

theorem at8_back (a : Nat) : 8 * (a + 1) / 8 - 1 = a := by omega

theorem ptr_back {a : Nat} (ha : Nat.lt a cap) : dl (el (.ptr a)) = .ptr a := by
  unfold cap at ha
  simp only [Nat.lt_eq] at ha
  have : (BitVec.ofNat 64 (at8 a)).toNat = 8 * (a + 1) := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold at8; omega)
  simp only [dl, el, this]
  rw [ite_eq_right (by omega), at8_back a]

theorem dl_el {r ty v} (h : Fits ty v) (hp : ∀ a, v = .ptr a → Nat.lt (r a) cap) : dl (el (nv r v)) = nv r v := by
  cases v with
  | imm n =>
    cases ty with
    | obj =>
      simp only [Fits, Field] at h
      have : (BitVec.ofNat 64 (2 * n + 1)).toNat = 2 * n + 1 := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      simp only [dl, el, this, nv]
      rw [ite_eq_left (by omega)]; congr 1; omega
    | _ => exact h.elim
  | ptr a => exact ptr_back (hp a rfl)
  | unit => rfl
  | word s b =>
    cases ty with
    | scalar t =>
      obtain ⟨rfl, hb⟩ := h
      simp only [dl, el, nv, clamp_bits, ns_clamp, hb]
      cases s <;> rfl
    | _ => exact h.elim

/-- Related arguments, seen from both sides. -/
theorem args_dl {r : Ren} {n : Nat} (hn : ∀ a : Nat, a < n → Nat.lt (r a) cap) : ∀ {tys vals lvs},
    TysO (blk r) tys vals lvs → (∀ t ∈ tys, t ≠ .unit) → ValsBelow n vals →
    lvs = (vals.map (nv r)).map el ∧ lvs.map dl = vals.map (nv r) ∧ ∀ v ∈ vals, ∃ t ∈ tys, Fits t v
  | [], [], [], _, _, _ => ⟨rfl, rfl, by simp⟩
  | t :: ts, v :: vs, a :: as, h, hu, hb => by
    obtain ⟨hf, rfl⟩ := vrel_fits h.1 (hu t (by simp))
    obtain ⟨e1, e2, h3⟩ := args_dl hn h.2 (fun t ht => hu t (by simp [ht])) (fun v hv => hb v (by simp [hv]))
    refine ⟨by rw [e1]; rfl, ?_, ?_⟩
    · simp only [List.map_cons, e2, dl_el hf fun a ha => hn a (hb v (by simp) a ha)]
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨t, by simp, hf⟩
      · obtain ⟨t', ht', hf'⟩ := h3 w hw; exact ⟨t', by simp [ht'], hf'⟩

/-! ## The oracle -/

abbrev Result := Option (Option LLVMVal × Heap)

/-- The unshared cell whose block `reuse_or_alloc_ctor` can take over. -/
def reusable (H : Heap) (a n sz : Nat) : Bool :=
  match H.lookup? a with
  | some o => o.rc == 1 && o.objs.length == n && scBytes o.scalars == sz
  | none => false

/-- A new cell with `n` fields, at the next address. -/
def fresh (H : Heap) (tag n : Nat) : Result :=
  some (some (el (.ptr H.nextAddr)),
    { H with nextAddr := H.nextAddr + 1 }.writeCell H.nextAddr ⟨1, tag, List.replicate n (.imm 0), [], false⟩)

/-- The functions that lowering calls by itself. -/
def shim (f : String) (vs : List Val) (H : Heap) : Result :=
  match f, vs with
  | "lean_native_rt_inc", [v] => (heapRcInc H v 1).map (none, ·)
  | "lean_native_rt_dec", [v] => (dec1 H v).map (none, ·)
  | "lean_native_rt_ctor_get", [o, .word _ i] => (evalPrimOp (.projObj i.toNat) [o] H).map (some <| el ·, H)
  | "lean_native_rt_ctor_get_uint8", [o, .word _ i] => (evalPrimOp (.projScalar i.toNat .i8) [o] H).map (some <| el ·, H)
  | "lean_native_rt_ctor_get_uint16", [o, .word _ i] => (evalPrimOp (.projScalar i.toNat .i16) [o] H).map (some <| el ·, H)
  | "lean_native_rt_ctor_get_uint32", [o, .word _ i] => (evalPrimOp (.projScalar i.toNat .i32) [o] H).map (some <| el ·, H)
  | "lean_native_rt_ctor_get_uint64", [o, .word _ i] => (evalPrimOp (.projScalar i.toNat .i64) [o] H).map (some <| el ·, H)
  | "lean_native_rt_obj_tag", [o] => (evalPrimOp .ctorTag [o] H).map (some <| el ·, H)
  | "lean_native_rt_is_exclusive_obj", [o] => match evalPrimOp .isShared [o] H with
    | some (.word _ b) => some (some (el (.word .i8 (b ^^^ 1#64))), H)
    | _ => none
  | "lean_native_rt_is_scalar", [.imm _] => some (some (el (.word .i8 1#64)), H)
  | "lean_native_rt_is_scalar", [.ptr _] => some (some (el (.word .i8 0#64)), H)
  | "lean_native_rt_box", [.word _ b] => some (some (el (.imm b.toNat)), H)
  | "lean_native_rt_unbox", [.imm n] => some (some (el (.word .i64 (BitVec.ofNat 64 n))), H)
  | "lean_native_rt_box_uint32", [v] => (evalPrimOp (.box .i32) [v] H).map (some <| el ·, H)
  | "lean_native_rt_unbox_uint32", [v] => (evalPrimOp (.unbox .i32) [v] H).map (some <| el ·, H)
  | "lean_native_rt_alloc_ctor", [.word _ t, .word _ n, _] => fresh H t.toNat n.toNat
  | "lean_native_rt_reuse_or_alloc_ctor", [.imm _, .word _ t, .word _ n, _] => fresh H t.toNat n.toNat
  | "lean_native_rt_reuse_or_alloc_ctor", [.ptr a, .word _ t, .word _ n, .word _ sz] =>
    match H.lookup? a with
    | none => none
    | some o =>
      if o.rc = 1 then
        match heapRcDecList H.cells.length (H.eraseCell a) o.objs with
        | none => none
        | some H' =>
          if reusable H a n.toNat sz.toNat then
            some (some (el (.ptr a)), H'.writeCell a ⟨1, t.toNat, List.replicate n.toNat (.imm 0), [], false⟩)
          else fresh H' t.toNat n.toNat
      else (heapRcDec H (.ptr a) 1).bind fun H' => fresh H' t.toNat n.toNat
  | "lean_native_rt_ctor_set", [.ptr a, .word _ i, v] =>
    (H.lookup? a).map fun o => (none, H.writeCell a { o with objs := o.objs.set i.toNat v })
  | "lean_native_rt_ctor_set_uint8", [.ptr a, _, .word s b] | "lean_native_rt_ctor_set_uint16", [.ptr a, _, .word s b]
  | "lean_native_rt_ctor_set_uint32", [.ptr a, _, .word s b] | "lean_native_rt_ctor_set_uint64", [.ptr a, _, .word s b] =>
    (H.lookup? a).map fun o => (none, H.writeCell a { o with scalars := o.scalars ++ layoutScalars [(s, b)] })
  | _, _ => none

abbrev Table := String → Option (List LLVMType × LNIRType)
abbrev Meaning := String → List Val → Heap → Option (Val × Heap)

def step (sig : Table) (F : Meaning) (f : String) (lvs : List LLVMVal) (H : Heap) : Result :=
  match sig f with
  | some _ => (F f (lvs.map dl) H).map fun r => (some (el r.1), r.2)
  | none => shim f (lvs.map dl) H

/-- The oracle of the model. -/
def model (sig : Table) (F : Meaning) : Oracle := fun f lvs m =>
  match step sig F f lvs (dec m) with
  | some (d, H') => if H'.nextAddr ≤ cap then some ⟨d, enc H'⟩ else none
  | none => none

/-- The calls that need a block when all `cap` blocks are in use. This is "no memory". -/
def Full (sig : Table) (F : Meaning) : StopsAt := fun f lvs m => ∃ d H', step sig F f lvs (dec m) = some (d, H') ∧
  H'.nextAddr = cap + 1

theorem model_enc (sig F f lvs H) : model sig F f lvs (enc H) = match step sig F f lvs H with
    | some (d, H') => if H'.nextAddr ≤ cap then some ⟨d, enc H'⟩ else none
    | none => none := by
  simp only [model, dec_enc]

/-- The addresses below `K` keep their blocks. They are for objects that the runtime itself holds, such as `stdout`: a C
function finds them without an argument. -/
def Fixed (K : Nat) (r : Ren) (h : Heap) : Prop := K ≤ h.nextAddr ∧ ∀ a, a < K → r a = a

/-- Memory `m` holds the heap `h`, with `r` and `n` as in `nh`. -/
structure At (K : Nat) (r : Ren) (n : Nat) (φ : AddrMap) (h : Heap) (m : ByteMem) : Prop where
  map : φ = blk r
  mem : m = enc (nh r n h)
  inv : Inv r n h
  room : n ≤ cap
  size : n ≤ h.nextAddr
  fixed : Fixed K r h

/-- Memory `m` holds the heap `h`. -/
def Holds (K : Nat) : MemRel := fun φ h m => ∃ r n, At K r n φ h m

/-- Memory `m` holds the heap `h`, and one more block is free. -/
def Free (K : Nat) : MemRel := fun φ h m => ∃ r n, At K r n φ h m ∧ n < cap

/-- What `Stops` has to allow for the calls that start in `Pre`: a stop if all blocks are in use and the heap `h'` after
the call would be in `Safe`. -/
def Allows (K : Nat) (sig : Table) (F : Meaning) (Stops : StopsAt) (Safe : SafeHeap) (Pre : MemRel) : Prop :=
  ∀ φ h m, Pre φ h m → ∃ r n, At K r n φ h m ∧
    ∀ h' : Heap, Safe h' → n < h'.nextAddr → n = cap → ∀ f lvs, Full sig F f lvs m → Stops f lvs m

theorem allows_full (K sig F Safe) : Allows K sig F (Full sig F) Safe (Holds K) :=
  fun _ _ _ ⟨r, n, H⟩ => ⟨r, n, H, fun _ _ _ _ _ _ h => h⟩

theorem allows_free (K sig F Safe) : Allows K sig F (fun _ _ _ => False) Safe (Free K) := fun _ _ _ ⟨r, n, H, hn⟩ =>
  ⟨r, n, H, fun _ _ _ e => absurd e (Nat.ne_of_lt hn)⟩

theorem allows_small {K sig F Safe} (hS : ∀ h : Heap, Safe h → h.nextAddr ≤ cap) :
    Allows K sig F (fun _ _ _ => False) Safe (Holds K) := fun _ _ _ ⟨r, n, H⟩ =>
  ⟨r, n, H, fun h' hs hn e => absurd (Nat.lt_of_lt_of_le (e ▸ hn) (hS h' hs)) (Nat.lt_irrefl _)⟩

theorem at8_inj {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) (e : BitVec.ofNat 64 (at8 a) = BitVec.ofNat 64 (at8 b)) :
    a = b := by
  have h := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
  have h1 : (8 * (a + 1)) % 2 ^ 64 = (8 * (b + 1)) % 2 ^ 64 := h
  omega

/-- Live cells have different pointers. -/
theorem live_inj {K r n φ h m} (H : At K r n φ h m) : LiveInj φ h := by
  intro a b ha hb e
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 hb
  rw [H.map] at e
  exact H.inv.at ho' _ (lookup_mem ho) (at8_inj (Nat.lt_of_lt_of_le (H.inv.blocks a (H.inv.look ho).1) H.room)
    (Nat.lt_of_lt_of_le (H.inv.blocks b (H.inv.look ho').1) H.room) e)

/-- A step of the model is an answer if its heap has at most `cap` blocks. -/
theorem answer {sig F Stops f lvs H d H'} (h : step sig F f lvs H = some (d, H')) (hn : H'.nextAddr ≤ cap)
    {P : ExtResult → Prop} (hP : P ⟨d, enc H'⟩) : Answers (model sig F) Stops f lvs (enc H) P :=
  Or.inl ⟨_, by rw [model_enc, h]; simp [hn], hP⟩

/-- Heap `h'` with `r'` and `n'` follows `h` with `r` and `n`, and takes at most one new block. -/
structure Next (r : Ren) (n : Nat) (h : Heap) (r' : Ren) (n' : Nat) (h' : Heap) : Prop where
  inv : Inv r' n' h'
  one : n' ≤ n + 1
  next : h.nextAddr ≤ h'.nextAddr
  keep : ∀ a : Nat, a < h.nextAddr → r' a = r a
  size : n' + h.nextAddr ≤ n + h'.nextAddr

theorem Next.refl {r n h} (H : Inv r n h) : Next r n h r n h :=
  ⟨H, Nat.le_succ n, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _⟩

theorem Same.to {r n h h'} (s : Same r n h h') : Next r n h r n h' :=
  ⟨s.inv, Nat.le_succ n, Nat.le_of_eq s.next.symm, fun _ _ => rfl, by rw [s.next]; exact Nat.le_refl _⟩

theorem Next.fits {K r n h r' n' h' φ m} (N : Next r n h r' n' h') (H : At K r n φ h m) : n' ≤ h'.nextAddr := by
  have key : ∀ x y z : Nat, x ≤ y → n' + y ≤ x + z → n' ≤ z := by intros; omega
  exact key _ _ _ H.size N.size

theorem Next.after {K r n h r' n' h' φ m} (N : Next r n h r' n' h') (H : At K r n φ h m) (hc : n' ≤ cap) :
    After (Holds K) φ h (blk r') h' (enc (nh r' n' h')) :=
  ⟨⟨r', n', rfl, rfl, N.inv, hc, N.fits H, Nat.le_trans H.fixed.1 N.next,
    fun a ha => (N.keep a (Nat.lt_of_lt_of_le ha H.fixed.1)).trans (H.fixed.2 a ha)⟩, N.next, fun a ha => by rw [H.map]; exact congrArg at8 (N.keep a ha)⟩

/-- A call that takes at most one new block has an answer, or it is a stop that `Stops` allows. -/
theorem answers {K sig F Stops f lvs r n φ h m d H'} (H : At K r n φ h m)
    (hS : H'.nextAddr = cap + 1 → n = cap → ∀ f lvs, Full sig F f lvs m → Stops f lvs m) (h : step sig F f lvs (nh r n h) = some (d, H'))
    (h1 : H'.nextAddr ≤ n + 1) {P : ExtResult → Prop} (hP : H'.nextAddr ≤ cap → P ⟨d, enc H'⟩) :
    Answers (model sig F) Stops f lvs m P := by
  obtain rfl := H.mem
  by_cases hn : H'.nextAddr ≤ cap
  · exact answer h hn (hP hn)
  · have key : ∀ x : Nat, ¬ x ≤ cap → x ≤ n + 1 → n ≤ cap → n = cap ∧ x = cap + 1 := by intros; omega
    obtain ⟨e1, e2⟩ := key _ hn h1 H.room
    exact Or.inr ⟨by rw [model_enc, h]; simp [hn], hS e2 e1 _ _ ⟨d, H', by rw [dec_enc, h], e2⟩⟩

/-- The names of `shim`. -/
def shimNames : List String :=
  ["lean_native_rt_inc", "lean_native_rt_dec", "lean_native_rt_ctor_get", "lean_native_rt_ctor_get_uint8",
   "lean_native_rt_ctor_get_uint16", "lean_native_rt_ctor_get_uint32", "lean_native_rt_ctor_get_uint64",
   "lean_native_rt_obj_tag", "lean_native_rt_is_exclusive_obj", "lean_native_rt_is_scalar", "lean_native_rt_box",
   "lean_native_rt_unbox", "lean_native_rt_box_uint32", "lean_native_rt_unbox_uint32", "lean_native_rt_alloc_ctor",
   "lean_native_rt_reuse_or_alloc_ctor", "lean_native_rt_ctor_set", "lean_native_rt_ctor_set_uint8",
   "lean_native_rt_ctor_set_uint16", "lean_native_rt_ctor_set_uint32", "lean_native_rt_ctor_set_uint64"]

/-- `F` treats heaps alike that C cannot tell apart, and gives results of the declared type. -/
structure ExtFits (K : Nat) (sig : Table) (F : Meaning) : Prop where
  shims : ∀ f ∈ shimNames, sig f = none
  args : ∀ f ltys rty, sig f = some (ltys, rty) → LLVMType.int .i8 ∉ ltys
  res : ∀ f ltys rty r n h vs v h', sig f = some (ltys, rty) → Inv r n h → Fixed K r h → (∀ v ∈ vs, ∃ t, Fits t v) →
    F f vs h = some (v, h') → ∃ r' n', F f (vs.map (nv r)) (nh r n h) = some (nv r' v, nh r' n' h') ∧
      Next r n h r' n' h' ∧ Fits rty v ∧ ∀ a, v = .ptr a → a < h'.nextAddr

/-! ## The laws -/

theorem tys_unit {tys : List LNIRType} {ltys} (h : tys.map llvmTypeOfLNIR = ltys) (hi : LLVMType.int .i8 ∉ ltys) :
    ∀ t ∈ tys, t ≠ .unit := by
  rintro t ht rfl
  exact hi (h ▸ List.mem_map.2 ⟨_, ht, rfl⟩)

/-- The stop that `Allows` gives for a step to `h'`. -/
theorem stop_of {K r n h r' n' h' φ m sig F} {Safe : SafeHeap} {Stops : StopsAt} (H : At K r n φ h m) (N : Next r n h r' n' h')
    (hS : ∀ h' : Heap, Safe h' → n < h'.nextAddr → n = cap → ∀ f lvs, Full sig F f lvs m → Stops f lvs m)
    (hn : n' = n ∨ Safe h') (e' : n' = cap + 1) (e : n = cap) : ∀ f lvs, Full sig F f lvs m → Stops f lvs m := by
  rcases hn with hn | hn
  · omega
  · have key : ∀ x : Nat, n' ≤ x → n < x := by intros; omega
    exact hS h' hn (key _ (N.fits H)) e

/-- What one function of the model has to show. -/
theorem obeys {K sig F Stops Safe Pre f ltys rty sem} (G : Allows K sig F Stops Safe Pre) (R : List Val → Heap → Result)
    (hR : ∀ lvs H, step sig F f lvs H = R (lvs.map dl) H) (hi : LLVMType.int .i8 ∉ ltys)
    (hs : ∀ r n h vals Q, Inv r n h → Fixed K r h → (∀ v ∈ vals, ∃ t, Fits t v) → sem vals h Q →
      ∃ v h' r' n', Q v h' ∧ Next r n h r' n' h' ∧ (n' = n ∨ Safe h') ∧ (∀ a, v = .ptr a → a < h'.nextAddr) ∧
        ((voidShim f rty = true ∧ v = .unit ∧ ∃ d, R (vals.map (nv r)) (nh r n h) = some (d, nh r' n' h')) ∨
          (Fits rty v ∧ R (vals.map (nv r)) (nh r n h) = some (some (el (nv r' v)), nh r' n' h')))) :
    ObeysOn (model sig F) Stops Pre (Holds K) f ltys rty sem := by
  intro φ h m tys vals lvs Q ht hP hv hb hq
  obtain ⟨r, n, H, hS⟩ := G φ h m hP
  obtain ⟨-, e, hf⟩ := args_dl (fun a ha => Nat.lt_of_lt_of_le (H.inv.blocks a ha) H.room) (H.map ▸ hv) (tys_unit ht hi) hb
  obtain ⟨v, h', r', n', hq, N, hn, hp, hr⟩ := hs r n h vals Q H.inv H.fixed (fun v hv => (hf v hv).imp fun _ h => h.2) hq
  rcases hr with ⟨hvd, hu, d, hr⟩ | ⟨hft, hr⟩
  · exact answers H (stop_of H N hS hn) ((hR _ _).trans (e ▸ hr)) N.one fun hc => ⟨v, h', blk r', hq, N.after H hc, hp, Or.inl ⟨hvd, hu⟩⟩
  · exact answers H (stop_of H N hS hn) ((hR _ _).trans (e ▸ hr)) N.one fun hc =>
      ⟨v, h', blk r', hq, N.after H hc, hp, Or.inr ⟨_, rfl, fits_vrel hft⟩⟩

theorem step_shim {sig F f} (h : sig f = none) (lvs H) : step sig F f lvs H = shim f (lvs.map dl) H := by
  simp only [step, h]

section Prim
variable {r : Ren} {n : Nat} {h : Heap} {o v : Val}

theorem get_nh {i : Nat} (he : evalPrimOp (.projObj i) [o] h = some v) (H : Inv r n h) :
    evalPrimOp (.projObj i) [nv r o] (nh r n h) = some (nv r v) ∧ Field v ∧ ∀ a, v = .ptr a → a < h.nextAddr := by
  cases o with
  | ptr a =>
    simp only [evalPrimOp, Option.bind_eq_some_iff] at he
    obtain ⟨c, hl, hv⟩ := he
    have := (H.look hl).2 v (List.mem_of_getElem? hv)
    exact ⟨by simp [evalPrimOp, nv, H.read hl, no, hv], this⟩
  | _ => simp [evalPrimOp] at he

theorem getS_nh {i : Nat} {s : ScalarTy} (he : evalPrimOp (.projScalar i s) [o] h = some v) (H : Inv r n h) :
    evalPrimOp (.projScalar i (ns s)) [nv r o] (nh r n h) = some (nv r v) ∧ Fits (.scalar s) v ∧ ∀ a, v ≠ .ptr a := by
  cases o with
  | ptr a =>
    simp only [evalPrimOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨c, hl, he⟩ := he
    split at he
    · cases he
    · rename_i hb
      obtain ⟨b, hb', he⟩ := Option.bind_eq_some_iff.1 he
      cases he
      refine ⟨?_, ⟨rfl, lookupScalarAtByte_clamp _ _ _ _ hb'⟩, by simp⟩
      simp [evalPrimOp, nv, H.read hl, no, hb, scalar_nh hb']
  | _ => simp [evalPrimOp] at he

end Prim

theorem fits_i8 (c : Prop) [Decidable c] : Fits (.scalar .i8) (.word .i8 (if c then 1#64 else 0#64)) := by
  refine ⟨rfl, ?_⟩
  split <;> decide

section Laws
variable {K : Nat} {sig : Table} {F : Meaning} {Stops : StopsAt} {Safe : SafeHeap} {Pre : MemRel} (E : ExtFits K sig F) (G : Allows K sig F Stops Safe Pre)
include E G

theorem law_ext (f ltys rty) (hs : sig f = some (ltys, rty)) :
    ObeysOn (model sig F) Stops Pre (Holds K) f ltys rty fun vs h Q =>
      (∃ r, F f vs h = some r ∧ Q r.1 r.2) ∧ ∀ v h', Q v h' → Safe h' := by
  refine obeys G (fun vs H => (F f vs H).map fun r => (some (el r.1), r.2)) (fun lvs H => by simp only [step, hs])
    (E.args f ltys rty hs) ?_
  rintro r n h vals Q H hx hf ⟨⟨⟨v, h'⟩, he, hq⟩, hsafe⟩
  obtain ⟨r', n', e, N, hft, hp⟩ := E.res f ltys rty r n h vals v h' hs H hx hf he
  exact ⟨v, h', r', n', hq, N, .inr (hsafe _ _ hq), hp, Or.inr ⟨hft, by simp [e]⟩⟩

theorem law_inc : ObeysOn (model sig F) Stops Pre (Holds K) "lean_native_rt_inc" [.ptr 0] .unit fun vs h Q =>
    ∃ v h', vs = [v] ∧ heapRcInc h v 1 = some h' ∧ Q .unit h' := by
  refine obeys G _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro r n h _ Q H - - ⟨v, h', rfl, he, hq⟩
  obtain ⟨e, S⟩ := inc_nh he H
  exact ⟨.unit, h', r, n, hq, S.to, .inl rfl, by simp, Or.inl ⟨by decide, rfl, none, by simp [shim, e]⟩⟩

theorem law_dec : ObeysOn (model sig F) Stops Pre (Holds K) "lean_native_rt_dec" [.ptr 0] .unit fun vs h Q =>
    ∃ v h', vs = [v] ∧ heapRcDec h v 1 = some h' ∧ Q .unit h' := by
  refine obeys G _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro r n h _ Q H - - ⟨v, h', rfl, he, hq⟩
  obtain ⟨e, S⟩ := dec_nh he H
  exact ⟨.unit, h', r, n, hq, S.to, .inl rfl, by simp, Or.inl ⟨by decide, rfl, none, by simp [shim, dec1_eq, e]⟩⟩

theorem law_get : ObeysOn (model sig F) Stops Pre (Holds K) "lean_native_rt_ctor_get" [.ptr 0, .int .i32] .obj
    fun vs h Q => ∃ o i v, vs = [o, .word .i32 i] ∧ CtorObj h o ∧ evalPrimOp (.projObj i.toNat) [o] h = some v ∧ Q v h := by
  refine obeys G _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro r n h _ Q H - - ⟨o, i, v, rfl, -, he, hq⟩
  obtain ⟨e, hf, hp⟩ := get_nh he H
  exact ⟨v, h, r, n, hq, .refl H, .inl rfl, hp, Or.inr ⟨hf, by
    show (evalPrimOp (.projObj i.toNat) [nv r o] (nh r n h)).map (some <| el ·, nh r n h) = _
    simp only [e, Option.map_some]⟩⟩

theorem law_getScalar (s sym w) (hg : ctorGetScalarShim? s = some (sym, w)) :
    ObeysOn (model sig F) Stops Pre (Holds K) sym [.ptr 0, .int .i32] (.scalar s) fun vs h Q =>
      ∃ o i v, vs = [o, .word .i32 i] ∧ CtorObj h o ∧ i.toNat % s.byteSize = 0 ∧
        evalPrimOp (.projScalar i.toNat s) [o] h = some v ∧ Q v h := by
  cases s <;> cases hg <;> (
    refine obeys G _ (step_shim (E.shims _ (by decide))) (by decide) ?_
    rintro r n h _ Q H - - ⟨o, i, v, rfl, -, -, he, hq⟩
    obtain ⟨e, hf, hp⟩ := getS_nh he H
    exact ⟨v, h, r, n, hq, .refl H, .inl rfl, fun a ha => absurd ha (hp a), Or.inr ⟨hf,
      congrArg (Option.map fun x => (some (el x), nh r n h)) e⟩⟩)

theorem law_tag : ObeysOn (model sig F) Stops Pre (Holds K) "lean_native_rt_obj_tag" [.ptr 0] (.scalar .i32)
    fun vs h Q => ∃ v, evalPrimOp .ctorTag vs h = some v ∧ Q v h := by
  refine obeys G _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro r n h vs Q H - - ⟨v, he, hq⟩
  match vs, he with
  | [.ptr a], he =>
    simp only [evalPrimOp, Option.map_eq_some_iff] at he
    obtain ⟨o, hl, rfl⟩ := he
    exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨⟨rfl, clamp_clamp _ _⟩, by
      simp [shim, nv, evalPrimOp, ns, H.read hl, no]⟩⟩
  | [.imm k], he =>
    cases he
    exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨⟨rfl, clamp_clamp _ _⟩, by simp [shim, nv, ns, evalPrimOp]⟩⟩

theorem law_exclusive : ObeysOn (model sig F) Stops Pre (Holds K) "lean_native_rt_is_exclusive_obj" [.ptr 0]
    (.scalar .i8) fun vs h Q =>
      ∃ v b, vs = [v] ∧ evalPrimOp .isShared [v] h = some (.word .i8 b) ∧ Q (.word .i8 (b ^^^ 1#64)) h := by
  refine obeys G _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro r n h _ Q H - - ⟨v, b, rfl, he, hq⟩
  cases v with
  | ptr a =>
    simp only [evalPrimOp, Option.map_eq_some_iff, Val.word.injEq, true_and] at he
    obtain ⟨o, hl, rfl⟩ := he
    refine ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨⟨rfl, ?_⟩, by
      simp [shim, nv, evalPrimOp, ns, H.read hl, no]⟩⟩
    split <;> decide
  | imm k =>
    cases he
    exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨⟨rfl, by decide⟩, by simp [shim, nv, ns, evalPrimOp]⟩⟩
  | _ => simp [evalPrimOp] at he

theorem law_isScalar : ObeysOn (model sig F) Stops Pre (Holds K) "lean_native_rt_is_scalar" [.ptr 0] (.scalar .i8)
    fun vs h Q => (∃ n, vs = [.imm n] ∧ Q (.word .i8 1#64) h) ∨
      (∃ a, vs = [.ptr a] ∧ h.isLive a = true ∧ Q (.word .i8 0#64) h) := by
  refine obeys G _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro r n h _ Q H - - (⟨k, rfl, hq⟩ | ⟨a, rfl, -, hq⟩)
  · exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨⟨rfl, by decide⟩, rfl⟩⟩
  · exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨⟨rfl, by decide⟩, rfl⟩⟩

theorem law_box : ObeysOn (model sig F) Stops Pre (Holds K) "lean_native_rt_box" [.int .i64] .obj fun vs h Q =>
    ∃ b, vs = [.word .i64 b] ∧ b.toNat < 2 ^ 63 ∧ Q (.imm b.toNat) h := by
  refine obeys G _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro r n h _ Q H - - ⟨b, rfl, hb, hq⟩
  exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨hb, rfl⟩⟩

theorem law_unbox : ObeysOn (model sig F) Stops Pre (Holds K) "lean_native_rt_unbox" [.ptr 0] (.scalar .i64)
    fun vs h Q => ∃ n, vs = [.imm n] ∧ Q (.word .i64 (BitVec.ofNat 64 n)) h := by
  refine obeys G _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro r n h _ Q H - - ⟨k, rfl, hq⟩
  exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨⟨rfl, BitVec.and_allOnes⟩, rfl⟩⟩

theorem law_box32 : ObeysOn (model sig F) Stops Pre (Holds K) "lean_native_rt_box_uint32" [.int .i32] .obj
    fun vs h Q => ∃ v, evalPrimOp (.box .i32) vs h = some v ∧ Q v h := by
  refine obeys G _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro r n h vs Q H - - ⟨v, he, hq⟩
  match vs, he with
  | [.word s b], he =>
    simp only [evalPrimOp] at he
    split at he <;> cases he
    rename_i hs
    obtain rfl : ScalarTy.i32 = s := by simp at hs; exact hs.1
    have hb := (ScalarTy.i32.clamp b).isLt
    have : (ScalarTy.i32.clamp b).toNat < 2 ^ 32 := by
      have := Nat.and_two_pow_sub_one_eq_mod b.toNat 32
      simp only [Nat.reducePow, Nat.reduceSub] at this
      simp [ScalarTy.clamp, ScalarTy.mask64]; omega
    exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨by simp only [Fits, Field]; omega, by
      simp [shim, nv, ns, evalPrimOp, ScalarTy.bits]⟩⟩

theorem law_unbox32 : ObeysOn (model sig F) Stops Pre (Holds K) "lean_native_rt_unbox_uint32" [.ptr 0] (.scalar .i32)
    fun vs h Q => ∃ v, evalPrimOp (.unbox .i32) vs h = some v ∧ Q v h := by
  refine obeys G _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro r n h vs Q H - - ⟨v, he, hq⟩
  match vs, he with
  | [.imm k], he =>
    cases he
    exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨⟨rfl, clamp_clamp _ _⟩, by
      simp [shim, nv, ns, evalPrimOp, ScalarTy.bits]⟩⟩

end Laws

/-! ## Allocation -/

theorem callsThen_append {oracle Stops P} : ∀ {a b : List (GlobalSym × List LLVMVal)} {m},
    CallsThen oracle Stops a m (fun m' => CallsThen oracle Stops b m' P) → CallsThen oracle Stops (a ++ b) m P
  | [], _, _, h => h
  | (_, _) :: _, _, _, h => h.imp (fun ⟨er, h1, h2⟩ => ⟨er, h1, callsThen_append h2⟩) id

theorem write_write (H : Heap) (a : Addr) (o o' : HeapObj) : (H.writeCell a o).writeCell a o' = H.writeCell a o' := by
  simp [Heap.writeCell, List.filter_filter]

theorem idx_back {i : Nat} (hi : i < 2 ^ 32) : dl (.bits .i32 (BitVec.ofNat 32 i)) = .word .i32 (BitVec.ofNat 64 i) := by
  have : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi
  exact congrArg (fun n => Val.word .i32 (BitVec.ofNat 64 n)) this

theorem idx_nat {i : Nat} (hi : i < 2 ^ 32) : (BitVec.ofNat 64 i).toNat = i := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem scBytes_nf : ∀ l : List (ScalarTy × BitVec 64), scBytes (l.map nf) = scBytes l
  | [] => rfl
  | (s, _) :: l => by simp only [List.map_cons, nf, scBytes, ns_size, scBytes_nf l]

theorem scBytes_types : ∀ {l l' : List (ScalarTy × BitVec 64)}, l.map Prod.fst = l'.map Prod.fst → scBytes l = scBytes l'
  | [], [], _ => rfl
  | (s, _) :: l, (t, _) :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [scBytes, h.1, scBytes_types h.2]

theorem scBytes_zero : ∀ {l : List (ScalarTy × BitVec 64)}, scBytes l = 0 → l = []
  | [], _ => rfl
  | (s, _) :: _, h => by cases s <;> simp [scBytes, ScalarTy.byteSize] at h

section Alloc
variable {K : Nat} {sig : Table} {F : Meaning} {Stops : StopsAt} (E : ExtFits K sig F) {B : Heap} {p : Addr} {tag : Nat}
include E

/-- The object fields are stored one after the other. -/
theorem sets (hB : B.nextAddr ≤ cap) (hp : p < B.nextAddr) {P : ByteMem → Prop} :
    ∀ (objs pre : List Val), pre.length + objs.length < 2 ^ 32 → (∀ v ∈ objs, dl (el v) = v) →
      P (enc (B.writeCell p ⟨1, tag, pre ++ objs, [], false⟩)) →
      CallsThen (model sig F) Stops (((objs.map el).zipIdx pre.length).map fun x =>
          ("lean_native_rt_ctor_set", [.ptr (BitVec.ofNat 64 (at8 p)), .bits .i32 (BitVec.ofNat 32 x.2), x.1]))
        (enc (B.writeCell p ⟨1, tag, pre ++ List.replicate objs.length (.imm 0), [], false⟩)) P
  | [], pre, _, _, h => by simpa [CallsThen] using h
  | v :: vs, pre, hl, hv, h => by
    simp only [List.length_cons] at hl
    have ih := sets hB hp vs (pre ++ [v]) (by simp; omega) (fun w hw => hv w (by simp [hw]))
      (P := P) (by simpa using h)
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at ih
    simp only [List.map_cons, List.zipIdx_cons, CallsThen]
    refine answer (d := none) (H' := B.writeCell p ⟨1, tag, (pre ++ [v]) ++ List.replicate vs.length (.imm 0), [], false⟩)
      ?_ hB ih
    rw [step_shim (E.shims _ (by decide))]
    have hi : pre.length < 2 ^ 32 := by omega
    have hl : (B.writeCell p ⟨1, tag, pre ++ List.replicate (vs.length + 1) (.imm 0), [], false⟩).lookup? p = some _ :=
      lookup_writeCell_self B p _ (Nat.le_refl 1)
    have e1 : dl (.ptr (BitVec.ofNat 64 (at8 p))) = .ptr p := ptr_back (Nat.lt_of_lt_of_le hp hB)
    simp only [List.map_cons, List.map_nil, e1, idx_back hi, hv v (by simp), List.length_cons]
    show ((B.writeCell p ⟨1, tag, pre ++ List.replicate (vs.length + 1) (.imm 0), [], false⟩).lookup? p).map _ = _
    rw [hl]
    simp only [Option.map_some, write_write, idx_nat hi]
    simp [List.replicate_succ]

/-- The scalar fields are stored one after the other. -/
theorem scSets (hB : B.nextAddr ≤ cap) (hp : p < B.nextAddr) {os : List Val} {P : ByteMem → Prop} :
    ∀ (scs pre : List (ScalarTy × BitVec 64)) (c : Nat), (∀ x ∈ scs, (ctorSetScalarShim? x.1).isSome) →
      P (enc (B.writeCell p ⟨1, tag, os, pre ++ layoutScalars (scs.map nf), false⟩)) →
      CallsThen (model sig F) Stops (scWrites (BitVec.ofNat 64 (at8 p)) c scs)
        (enc (B.writeCell p ⟨1, tag, os, pre, false⟩)) P
  | [], pre, _, _, h => by simpa [CallsThen, scWrites] using h
  | (s, b) :: scs, pre, c, hs, h => by
    have ih := scSets hB hp scs (pre ++ layoutScalars [nf (s, b)]) (c + s.byteSize) (fun x hx => hs x (by simp [hx]))
      (P := P) (by simpa using h)
    have e1 : dl (.ptr (BitVec.ofNat 64 (at8 p))) = .ptr p := ptr_back (Nat.lt_of_lt_of_le hp hB)
    have hl : (B.writeCell p ⟨1, tag, os, pre, false⟩).lookup? p = some _ := lookup_writeCell_self B p _ (Nat.le_refl 1)
    have h1 := hs (s, b) (by simp)
    have key : ∀ sym w, ctorSetScalarShim? s = some (sym, w) →
        step sig F sym [.ptr (BitVec.ofNat 64 (at8 p)), .bits .i32 (BitVec.ofNat 32 c), .bits w (BitVec.ofNat w.bits b.toNat)]
          (B.writeCell p ⟨1, tag, os, pre, false⟩) = some (none, B.writeCell p ⟨1, tag, os, pre ++ layoutScalars [nf (s, b)], false⟩) := by
      intro sym w hc
      have hb := clamp_bits s b
      cases s <;> cases hc <;> (
        rw [step_shim (E.shims _ (by decide))]
        simp only [List.map_cons, List.map_nil, e1]
        show ((B.writeCell p ⟨1, tag, os, pre, false⟩).lookup? p).map _ = _
        rw [hl]
        simp only [Option.map_some, write_write]
        simp only [intWidthOfScalar] at hb
        rw [hb]; rfl)
    simp only [scWrites]
    cases hc : ctorSetScalarShim? s with
    | none => simp [hc] at h1
    | some x => exact answer (key _ _ hc) hB ih

/-- From the first call of an allocation to its end. The new cell of `h'` is at address `a`, in block `p`. -/
theorem ctor_of {r r' : Ren} {n : Nat} {φ m} {h h' : Heap} {Safe : SafeHeap} {a : Addr} {v os lvs scs f ls} (hv : v = .ptr a) (H : At K r n φ h m)
    (hS : ∀ h' : Heap, Safe h' → n < h'.nextAddr → n = cap → ∀ f lvs, Full sig F f lvs m → Stops f lvs m) (hsafe : Safe h')
    (hl : os.length < 256)
    (hs : ∀ x ∈ scs, (ctorSetScalarShim? x.1).isSome) (he : lvs = os.map el) (ho : ∀ v ∈ os, dl (el v) = v)
    (h1 : step sig F f ls (nh r n h) =
      some (some (el (.ptr p)), B.writeCell p ⟨1, tag, List.replicate os.length (.imm 0), [], false⟩))
    (hp : p < B.nextAddr) (N : Next r n h r' B.nextAddr h') (ha : a < h'.nextAddr) (hr : r' a = p)
    (hh : nh r' B.nextAddr h' = B.writeCell p ⟨1, tag, os, layoutScalars (scs.map nf), false⟩) :
    Answers (model sig F) Stops f ls m fun er =>
      ∃ p, er.dst = some (.ptr p) ∧ CallsThen (model sig F) Stops (ctorWrites p lvs scs) er.mem fun m' =>
        ∃ φ', After (Holds K) φ h φ' h' m' ∧ (∀ b, v = .ptr b → b < h'.nextAddr) ∧
          LeanNative.Proofs.Lowering.ObjRel.ValRel φ' v (.ptr p) := by
  subst he hv
  refine answers (H' := B.writeCell p ⟨1, tag, List.replicate os.length (.imm 0), [], false⟩) H (stop_of H N hS (.inr hsafe)) h1 N.one
    fun hc => ⟨_, rfl, callsThen_append (sets E (B := B) (tag := tag) hc hp os [] (by simp; omega) ho
    (scSets E (B := B) (tag := tag) hc hp scs [] _ hs ?_))⟩
  refine ⟨blk r', ?_, by rintro _ ⟨⟩; exact ha, _, rfl, by rw [← hr]; rfl⟩
  simpa [hh] using N.after H hc

theorem law_ctor {Safe : SafeHeap} {Pre : MemRel} (G : Allows K sig F Stops Safe Pre) (h : Heap) (m : ByteMem) (φ : AddrMap)
    (slot? : Option (Val × LLVMVal)) (objs lvs scs v h')
    (hr : Pre φ h m) (ht : tag < 244) (hl : objs.length < 256) (hz : scBytes scs < 1024)
    (hs : ∀ x ∈ scs, (ctorSetScalarShim? x.1).isSome) (ho : TysO φ (objs.map fun _ => .obj) objs lvs)
    (hb : ValsBelow h.nextAddr objs)
    (hsl : ∀ s ∈ slot?, LeanNative.Proofs.Lowering.ObjRel.ValRel φ s.1 s.2 ∧ ValsBelow h.nextAddr [s.1] ∧ CtorObj h s.1)
    (he : ctorSem h (slot?.map (·.1)) tag objs scs = some (v, h')) (hsafe : Safe h') :
    Answers (model sig F) Stops (ctorFirst (slot?.map (·.2)) tag objs.length (scBytes scs)).1
        (ctorFirst (slot?.map (·.2)) tag objs.length (scBytes scs)).2 m fun er =>
      ∃ p, er.dst = some (.ptr p) ∧ CallsThen (model sig F) Stops (ctorWrites p lvs scs) er.mem fun m' =>
        ∃ φ', After (Holds K) φ h φ' h' m' ∧ (∀ a, v = .ptr a → a < h'.nextAddr) ∧
          LeanNative.Proofs.Lowering.ObjRel.ValRel φ' v (.ptr p) := by
  obtain ⟨r, n, A, hS⟩ := G φ h m hr
  have H := A.inv
  obtain rfl := A.map
  have hn : ∀ a : Nat, a < h.nextAddr → Nat.lt (r a) cap := fun a ha => Nat.lt_of_lt_of_le (H.blocks a ha) A.room
  obtain ⟨hlv, -, hf⟩ := args_dl hn ho (by simp) hb
  have hf' : ∀ w ∈ objs, Field w := fun w hw => by
    obtain ⟨t, ht, hf⟩ := hf w hw
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ht
    exact hf
  have hd : ∀ w ∈ objs.map (nv r), dl (el w) = w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    exact dl_el (ty := .obj) (hf' u hu) fun a ha => hn a (hb u hu a ha)
  have hl' : (objs.map (nv r)).length < 256 := by simpa using hl
  have t1 := idx_nat (show tag < 2 ^ 32 by omega)
  have t2 := idx_nat (show objs.length < 2 ^ 32 by omega)
  have t3 := idx_nat (show scBytes scs < 2 ^ 32 by omega)
  have b1 := idx_back (show tag < 2 ^ 32 by omega)
  have b2 := idx_back (show objs.length < 2 ^ 32 by omega)
  have b3 := idx_back (show scBytes scs < 2 ^ 32 by omega)
  -- A new LNIR0 cell in a heap `h1` that follows `h`, in block `p`.
  have new : ∀ {f ls h1} (p n' : Nat), step sig F f ls (nh r n h) = some (some (el (.ptr p)),
        { nh r n h1 with nextAddr := n' }.writeCell p ⟨1, tag, List.replicate objs.length (.imm 0), [], false⟩) →
      Inv r n h1 → h1.nextAddr = h.nextAddr → p < n' → n ≤ n' → n' ≤ n + 1 → (∀ c ∈ h1.cells, r c.1 ≠ p) →
      heapAlloc h1 tag objs (layoutScalars scs) = some (v, h') → _ := fun {f ls h1} p n' hst H1 hn1 hp hle hge free ha => by
    obtain ⟨hv, hx, HI, hh⟩ := alloc_nh ha H1 hf' hp hle free
    rw [layout_nf] at hh
    have hx1 : h'.nextAddr = h.nextAddr + 1 := by rw [hx, hn1]
    exact ctor_of E (f := f) (ls := ls) (p := p) (tag := tag) (B := { nh r n h1 with nextAddr := n' }) hv A hS hsafe hl' hs hlv hd
      (by simpa using hst) hp ⟨HI, hge, hx1 ▸ Nat.le_succ _, fun a ha => put_lt r (hn1 ▸ ha),
        by rw [hx1]; exact Nat.le_trans (Nat.add_le_add_right hge _) (Nat.le_of_eq (Nat.succ_add_eq_add_succ _ _))⟩ (by rw [hx]; exact Nat.lt_succ_self _) (put_self r _ p) hh
  have fr : ∀ {f ls h1}, step sig F f ls (nh r n h) = fresh (nh r n h1) tag objs.length → Inv r n h1 →
      h1.nextAddr = h.nextAddr → heapAlloc h1 tag objs (layoutScalars scs) = some (v, h') → _ := fun {f ls h1} hst H1 hn1 ha =>
    new n (n + 1) hst H1 hn1 (Nat.lt_succ_self n) (Nat.le_succ n) (Nat.le_refl _)
      (fun c hc => Nat.ne_of_lt (H1.blocks _ (H1.cells c hc).1)) ha
  cases slot? with
  | none =>
    refine fr ?_ H rfl he
    rw [step_shim (by simp only [ctorFirst, Option.map_none]; exact E.shims _ (by decide))]
    simp only [ctorFirst, Option.map_none, List.map_cons, List.map_nil, b1, b2, b3]
    show fresh _ (BitVec.ofNat 64 tag).toNat (BitVec.ofNat 64 objs.length).toNat = _
    rw [t1, t2]
  | some x =>
    obtain ⟨s, ls⟩ := x
    obtain ⟨hsv, hsb, -⟩ := hsl _ rfl
    dsimp only at hsv hsb
    obtain ⟨hsf, rfl⟩ := vrel_fits (r := r) (ty := .obj) hsv (by simp)
    have hsd := dl_el (r := r) (ty := .obj) hsf fun a ha => hn a (hsb s (by simp) a ha)
    have hst : ∀ R, shim "lean_native_rt_reuse_or_alloc_ctor" [nv r s, .word .i32 (BitVec.ofNat 64 tag),
          .word .i32 (BitVec.ofNat 64 objs.length), .word .i32 (BitVec.ofNat 64 (scBytes scs))] (nh r n h) = R →
        step sig F (ctorFirst (some (el (nv r s))) tag objs.length (scBytes scs)).1
          (ctorFirst (some (el (nv r s))) tag objs.length (scBytes scs)).2 (nh r n h) = R := fun R hR => by
      rw [step_shim (by simp only [ctorFirst]; exact E.shims _ (by decide))]
      simp only [ctorFirst, List.map_cons, List.map_nil, b1, b2, b3, hsd]
      exact hR
    simp only [Option.map_some] at he ⊢
    cases s with
    | word _ _ => exact hsf.elim
    | unit => simp [ctorSem, heapReuse] at he
    | imm k =>
      refine fr (hst _ ?_) H rfl he
      show fresh _ (BitVec.ofNat 64 tag).toNat (BitVec.ofNat 64 objs.length).toNat = _
      rw [t1, t2]
    | ptr a =>
      simp only [ctorSem, heapReuse, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨o, hlk, he⟩ := he
      have hlk' := H.read hlk
      split at he
      · rename_i hrc
        have hrc : o.rc = 1 := by simpa using hrc
        simp only [Option.bind_eq_some_iff] at he
        obtain ⟨h1, hdr, he⟩ := he
        obtain ⟨hdr', S1⟩ := drop_nh hdr (H.erase a)
        have H1 := S1.inv
        have hn1 : h1.nextAddr = h.nextAddr := S1.next
        have free : ∀ c ∈ h1.cells, r c.1 ≠ r a := fun c hc e => by
          obtain ⟨d, hd, e'⟩ := S1.sub c hc
          obtain ⟨hd, hne⟩ := List.mem_filter.1 hd
          exact bne_iff_ne.1 hne (H.at hlk d hd (e' ▸ e))
        split at he
        · cases he
        rename_i hw
        have hdr' : heapRcDecList (nh r n h).cells.length ((nh r n h).eraseCell (r a)) (o.objs.map (nv r)) = some (nh r n h1) := by
          rw [nh_length, ← nh_erase (H.at hlk)]; exact hdr'
        have hval : ∀ R, (if reusable (nh r n h) (r a) objs.length (scBytes scs) then
              some (some (el (.ptr (r a))), (nh r n h1).writeCell (r a) ⟨1, tag, List.replicate objs.length (.imm 0), [], false⟩)
            else fresh (nh r n h1) tag objs.length) = R → shim "lean_native_rt_reuse_or_alloc_ctor" [nv r (.ptr a),
              .word .i32 (BitVec.ofNat 64 tag), .word .i32 (BitVec.ofNat 64 objs.length),
              .word .i32 (BitVec.ofNat 64 (scBytes scs))] (nh r n h) = R := by
          rintro R rfl
          show (match (nh r n h).lookup? (r a) with
            | none => none
            | some o => if o.rc = 1 then _ else _) = _
          rw [hlk']
          simp only [show (no r o).rc = 1 from hrc, ↓reduceIte, show (no r o).objs = o.objs.map (nv r) from rfl, hdr', t1, t2, t3]
        have hre : reusable (nh r n h) (r a) objs.length (scBytes scs) =
            (o.objs.length == objs.length && scBytes o.scalars == scBytes scs) := by
          simp [reusable, hlk', no, hrc, scBytes_layout, scBytes_nf]
        by_cases hR : reusable (nh r n h) (r a) objs.length (scBytes scs) = true
        · have hst1 := hst _ (hval _ (ite_eq_left hR))
          have hra : Nat.lt (r a) n := H.blocks a (H.look hlk).1
          split at he
          · -- LNIR0 keeps the address.
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
            have Sa : Sep r h1 a := fun c hc e => absurd e (free c hc)
            have ha : a < h1.nextAddr := hn1 ▸ (H.look hlk).1
            exact ctor_of E (p := r a) (tag := tag) (B := nh r n h1) rfl A hS hsafe hl' hs hlv hd (by simpa using hst1) hra
              ⟨H1.write ha Sa fun w hw => ⟨hf' w hw, fun c hc => hn1 ▸ hb w hw c hc⟩, Nat.le_succ n, Nat.le_of_eq hn1.symm,
                fun _ _ => rfl, Nat.le_of_eq (congrArg (n + ·) hn1.symm)⟩ ha rfl ((nh_write (n := n) Sa _).trans (by simp only [no, layout_nf]))
          · -- LNIR0 takes a new address, C the old block: the scalar types differ, but not their size.
            exact new (r a) n hst1 H1 hn1 hra (Nat.le_refl n) (Nat.le_succ n) free he
        · refine fr (hst _ (hval _ (by simp [hR]))) H1 hn1 ?_
          split at he
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            have hsz := scBytes_types hc.2
            simp only [scBytes_layout] at hsz
            exact absurd (by rw [hre]; simp [hc.1, hsz]) hR
          · exact he
      · rename_i hrc
        have hrc : ¬ o.rc = 1 := by simpa using hrc
        obtain ⟨h1, hdr, he⟩ := Option.bind_eq_some_iff.1 he
        obtain ⟨hdr', S1⟩ := dec_nh hdr H
        refine fr (hst _ ?_) S1.inv S1.next he
        show (match (nh r n h).lookup? (r a) with
            | none => none
            | some o => if o.rc = 1 then _ else (heapRcDec (nh r n h) (nv r (.ptr a)) 1).bind _) = _
        rw [hlk']
        simp only [show (no r o).rc = o.rc from rfl, hrc, ↓reduceIte, hdr', Option.bind_some, t1, t2]

end Alloc

/-! ## All laws together -/

/-- The LNIR0 meaning of the declared functions. -/
abbrev semOf (F : Meaning) : String → List Val → Heap → (Val → Heap → Prop) → Prop :=
  fun f vs h Q => ∃ r, F f vs h = some r ∧ Q r.1 r.2

/-- A function that obeys a meaning obeys every meaning that allows less. -/
theorem ObeysOn.weaken {oracle Stops Pre Rel f ltys rty} {sem sem' : List Val → Heap → (Val → Heap → Prop) → Prop}
    (H : ObeysOn oracle Stops Pre Rel f ltys rty sem) (hs : ∀ vs h Q, sem' vs h Q → sem vs h Q) :
    ObeysOn oracle Stops Pre Rel f ltys rty sem' :=
  fun φ h m tys vals lvs Q a b c d q => H φ h m tys vals lvs Q a b c d (hs _ _ _ q)

theorem laws_on {K : Nat} {sig : Table} {F : Meaning} {Stops : StopsAt} {Pre : MemRel} (E : ExtFits K sig F)
    {Safe : SafeHeap} (G : Allows K sig F Stops Safe Pre) : RtLawsOn (model sig F) Stops Safe Pre (Holds K) sig (semOf F) where
  wf φ h m hP := by obtain ⟨r, n, H, -⟩ := G φ h m hP; exact ⟨H.inv.ptrs, H.inv.keys⟩
  inj φ h m hP := by obtain ⟨r, n, H, -⟩ := G φ h m hP; exact live_inj H
  ext := law_ext E G
  inc := ObeysOn.weaken (law_inc E G) fun _ _ _ ⟨v, h', a, b, _, q⟩ => ⟨v, h', a, b, q⟩
  dec := ObeysOn.weaken (law_dec E G) fun _ _ _ ⟨v, h', a, b, _, q⟩ => ⟨v, h', a, b, q⟩
  get := law_get E G
  getScalar := law_getScalar E G
  tag := law_tag E G
  exclusive := law_exclusive E G
  isScalar := law_isScalar E G
  box := law_box E G
  unbox := law_unbox E G
  box32 := law_box32 E G
  unbox32 := law_unbox32 E G
  ctor φ h m slot? tag objs lvs scs v h' hr ht hl hz hs _ ho hb hsl he hS :=
    law_ctor E G h m φ slot? objs lvs scs v h' hr ht hl hz hs ho hb hsl he hS

/-- **The laws hold together**: the model meets each of them, for every table and meaning with `ExtFits`. A call stops
only if there is no memory left. -/
theorem model_laws {K : Nat} {sig : Table} {F : Meaning} (E : ExtFits K sig F) (Safe : SafeHeap) :
    RtLaws (model sig F) (Full sig F) Safe (Holds K) sig (semOf F) := laws_on E (allows_full K sig F Safe)

/-- **No stop is needed**: a call that starts with one free block has an answer. -/
theorem model_laws_free {K : Nat} {sig : Table} {F : Meaning} (E : ExtFits K sig F) (Safe : SafeHeap) :
    RtLawsOn (model sig F) (fun _ _ _ => False) Safe (Free K) (Holds K) sig (semOf F) :=
  laws_on E (allows_free K sig F Safe)

/-- **No stop is needed for all heaps in `Holds`**, if a heap in `Safe` has used at most `cap` addresses. -/
theorem model_laws_small {K : Nat} {sig : Table} {F : Meaning} (E : ExtFits K sig F) {Safe : SafeHeap}
    (hS : ∀ h, Safe h → h.nextAddr ≤ cap) : RtLaws (model sig F) (fun _ _ _ => False) Safe (Holds K) sig (semOf F) :=
  laws_on E (allows_small hS)

/-! ## Why some stop is needed if every heap is `Safe` -/

/-- A list without repetition has no more elements than there are values for `f`, if `f` tells them apart. -/
theorem length_le_of_inj {f : Addr → Nat} : ∀ (N : Nat) (l : List Addr), l.Nodup → (∀ a ∈ l, f a < N) →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.length ≤ N
  | 0, [], _, _, _ => Nat.le_refl 0
  | 0, a :: _, _, h, _ => absurd (h a (by simp)) (Nat.not_lt_zero _)
  | N + 1, l, hd, h, hi => by
    by_cases hN : ∃ a ∈ l, f a = N
    · obtain ⟨a, ha, e⟩ := hN
      have := length_le_of_inj N (l.erase a) (hd.erase a) (fun b hb => by
          have hb' := (hd.mem_erase_iff.1 hb)
          have : f b ≠ N := fun e' => hb'.1 (hi b hb'.2 a ha (e'.trans e.symm))
          have := h b hb'.2
          omega)
        fun b hb c hc => hi b (List.mem_of_mem_erase hb) c (List.mem_of_mem_erase hc)
      rw [List.length_erase_of_mem ha] at this
      omega
    · have := length_le_of_inj N l hd (fun b hb => by
        have : f b ≠ N := fun e => hN ⟨b, hb, e⟩
        have := h b hb
        omega) hi
      omega

/-- Without a stop, `k` allocations in a row succeed for every `k`. -/
theorem grow {oracle Rel sig ext φ h m} (L : RtLaws oracle (fun _ _ _ => False) (fun _ => True) Rel sig ext) (h0 : Rel φ h m) :
    ∀ k : Nat, ∃ φ h m, Rel φ h m ∧ ∃ l : List Addr, l.Nodup ∧ l.length = k ∧ ∀ a ∈ l, h.isLive a = true
  | 0 => ⟨φ, h, m, h0, [], List.nodup_nil, rfl, by simp⟩
  | k + 1 => by
    obtain ⟨φ, h, m, h1, l, hd, hl, ha⟩ := grow L h0 k
    have lt : ∀ a ∈ l, a < h.nextAddr := fun a hm => by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (ha a hm)
      exact ((L.wf φ h m h1).1 _ _ ho).1
    have hc := L.ctor φ h m none 0 [] [] [] _ _ h1 (by decide) (by decide) (by decide) (by simp) rfl trivial
      (fun _ h => by cases h) (by simp) rfl trivial
    rcases hc with ⟨er, -, p, -, φ', A, -, -⟩ | ⟨-, h⟩
    · refine ⟨φ', _, _, A.rel, h.nextAddr :: l, List.nodup_cons.2 ⟨fun hm => Nat.lt_irrefl _ (lt _ hm), hd⟩,
        by simp [hl], fun a hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact Option.isSome_iff_exists.2 ⟨_, lookup_writeCell_self _ _ _ (Nat.le_refl 1)⟩
      · have hne : a ≠ h.nextAddr := Nat.ne_of_lt (lt a hm)
        unfold Heap.isLive
        exact (congrArg Option.isSome (lookup_writeCell_ne h _ hne.symm)).trans (ha a hm)
    · exact h.elim

/-- **No oracle meets the laws for all heaps without a stop**, if every heap is `Safe`: memory is finite. A relation `Rel` that holds for no
heap meets them, and no other does. -/
theorem no_laws_without_stop {oracle Rel sig ext φ h m} (L : RtLaws oracle (fun _ _ _ => False) (fun _ => True) Rel sig ext) :
    ¬ Rel φ h m := fun h0 => by
  obtain ⟨φ, h, m, h1, l, hd, hl, ha⟩ := grow L h0 (2 ^ 64 + 1)
  have := length_le_of_inj (f := fun a => (BitVec.ofNat 64 (φ a)).toNat) (2 ^ 64) l hd (fun a _ => BitVec.isLt _)
    fun a hm b hm' e => L.inj φ h m h1 a b (ha a hm) (ha b hm') (BitVec.eq_of_toNat_eq e)
  omega

/-- **Why a persistent object needs the mark: with `Safe := True`, no C code with a frozen count meets the laws for a cell without it.** `lean.h` never
changes the count of a persistent object, and `is_exclusive_obj` answers 0 for it. In LNIR0 `rcDec` takes the count of a cell without the mark down to 1,
and then the cell is exclusive. So `Rel` relates no heap that has such a cell at the pointer of a persistent object: the cell has to be marked, or
`Safe` has to keep its count at 2 or more, which takes the last step out of the laws, as `RtWitness.Counts` does for the streams. -/
theorem no_laws_with_frozen_count {oracle Stops Rel sig ext} (L : RtLaws oracle Stops (fun _ => True) Rel sig ext) (p : BitVec 64)
    (hd : ∀ m, oracle "lean_native_rt_dec" [.ptr p] m ≠ none)
    (hx : ∀ m, ∃ m', oracle "lean_native_rt_is_exclusive_obj" [.ptr p] m = some ⟨some (.bits .i8 0#8), m'⟩) :
    ∀ (k : Nat) φ h m a o, Rel φ h m → h.lookup? a = some o → o.pers = false → o.rc = k + 1 → BitVec.ofNat 64 (φ a) ≠ p
  | 0, φ, h, m, a, o, hR, ho, hp, hk, e => by
    subst e
    have hb := ((L.wf φ h m hR).1 _ _ ho).1
    obtain ⟨m', hx⟩ := hx m
    rcases L.exclusive φ h m [.obj] [.ptr a] [.ptr (BitVec.ofNat 64 (φ a))] (fun v _ => v = .word .i8 1#64) rfl hR ⟨⟨_, rfl, rfl⟩, trivial⟩
      (by rintro _ hv _ rfl; cases List.mem_singleton.1 hv; exact hb)
      ⟨_, 0#64, rfl, by simp [evalPrimOp, ho, hk], rfl⟩ with ⟨er, he, v, _, _, rfl, -, -, hv⟩ | ⟨hn, -⟩
    · cases hx.symm.trans he
      rcases hv with ⟨-, h⟩ | ⟨lv, h1, h2, -⟩
      · cases h
      · cases h1; simp only [ValLL] at h2; revert h2; decide
    · rw [hx] at hn; cases hn
  | k + 1, φ, h, m, a, o, hR, ho, hp, hk, e => by
    subst e
    have hb := ((L.wf φ h m hR).1 _ _ ho).1
    have h1 : heapRcDec h (.ptr a) 1 = some (h.writeCell a { o with rc := k + 1 }) := by
      simp [heapRcDec, heapRcDecAux, ho, hp, hk]
    rcases L.dec φ h m [.obj] [.ptr a] [.ptr (BitVec.ofNat 64 (φ a))] (fun _ h' => h' = h.writeCell a { o with rc := k + 1 }) rfl hR
      ⟨⟨_, rfl, rfl⟩, trivial⟩ (by rintro _ hv _ rfl; cases List.mem_singleton.1 hv; exact hb)
      ⟨_, _, rfl, h1, trivial, rfl⟩ with ⟨er, -, _, _, φ', rfl, A, -, -⟩ | ⟨hn, -⟩
    · exact no_laws_with_frozen_count L _ hd hx k φ' _ _ a _ A.rel (lookup_writeCell_self h a _ (by simp [HeapObj.minRc, hp]))
        hp rfl (by rw [A.keep a hb])
    · exact hd m hn

end LeanNative.Proofs.Continuity.RtModel
