import LeanNative.Proofs.Continuity.RtNorm

/-!
# The runtime laws hold together (`LeanNative.Proofs.Continuity.RtModel`)

`model sig F` is an oracle that meets every field of `RtLaws` (`model_laws`). `sig` lists the declared functions and
`F` gives their meaning in LNIR0; `ExtFits` says what `F` has to satisfy.

The memory of this model is an encoding of the LNIR0 heap (`enc`), not the byte layout of the C runtime. So the model
shows that the laws contradict neither each other nor the evaluator. It does not show that the C code meets them.

The model has no answer in two cases, and `Stops` lists exactly these: the address space is full, or
`reuse_or_alloc_ctor` is called on an unshared cell with scalar fields of the same total size. In the second case C reuses the block,
while LNIR0 reuses it only if the scalar types agree, and the types are not among the arguments of the call.
-/

namespace LeanNative.Proofs.Continuity.RtModel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Proofs.Passes.HeapRename
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.RtSim
open LeanNative.Proofs.Lowering.ObjRel (AddrMap Oracle VRel TysO scBytes scAligned ValBits)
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
  c.1 :: c.2.rc :: c.2.tag :: (listCode valCode c.2.objs ++ listCode scCode c.2.scalars)

def cellDec : List Nat → Option ((Addr × HeapObj) × List Nat)
  | a :: rc :: tag :: r => (listRead valDec r).bind fun os => (listRead scDec os.2).map fun ss =>
      ((a, ⟨rc, tag, os.1, ss.1⟩), ss.2)
  | _ => none

theorem cellDec_code : Reads cellCode cellDec := by
  rintro ⟨a, rc, tag, os, ss⟩ r
  simp only [cellCode, List.cons_append, List.append_assoc, cellDec, listRead_code valDec_code os,
    listRead_code scDec_code ss, Option.bind_some, Option.map_some]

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

/-- The cell at address `a` is at pointer `8 * (a + 1)`. -/
def at8 : AddrMap := fun a => 8 * (a + 1)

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

theorem fits_vrel {ty v} (h : Fits ty v) : VRel at8 ty v (el v) := by
  cases ty with
  | obj => cases v with
    | imm n => exact ⟨_, ⟨rfl, by simp only [Fits, Field] at h; omega⟩, rfl⟩
    | ptr a => exact ⟨_, rfl, rfl⟩
    | unit => exact ⟨_, rfl, rfl⟩
    | word _ _ => exact h.elim
  | scalar s => cases v with
    | word t b => obtain ⟨rfl, hb⟩ := h; exact ⟨⟨rfl, rfl⟩, hb⟩
    | _ => exact h.elim
  | unit => exact h.elim

theorem vrel_fits {ty v lv} (h : VRel at8 ty v lv) (hu : ty ≠ .unit) : Fits ty v ∧ lv = el v := by
  cases ty with
  | obj =>
    obtain ⟨p, hp, rfl⟩ := h
    cases v with
    | imm n => obtain ⟨rfl, hn⟩ := hp; exact ⟨by simp only [Fits, Field]; omega, rfl⟩
    | ptr a => cases hp; exact ⟨trivial, rfl⟩
    | unit => cases hp; exact ⟨trivial, rfl⟩
    | word _ _ => exact hp.elim
  | scalar s => cases v with
    | word t b => obtain ⟨⟨rfl, rfl⟩, hb⟩ := h; exact ⟨⟨rfl, hb⟩, rfl⟩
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

theorem el_nv (v : Val) : el (nv v) = el v := by
  cases v with
  | word s b => cases s <;> rfl
  | _ => rfl

theorem at8_back (a : Nat) : 8 * (a + 1) / 8 - 1 = a := by omega

theorem dl_el {ty v} (h : Fits ty v) (hp : ∀ a, v = .ptr a → a < cap) : dl (el v) = nv v := by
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
  | ptr a =>
    have ha : Nat.lt a cap := hp a rfl
    unfold cap at ha
    simp only [Nat.lt_eq] at ha
    have : (BitVec.ofNat 64 (at8 a)).toNat = 8 * (a + 1) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold at8; omega)
    simp only [dl, el, this, nv]
    rw [ite_eq_right (by omega), at8_back a]
  | unit => rfl
  | word s b =>
    cases ty with
    | scalar t =>
      obtain ⟨rfl, hb⟩ := h
      simp only [dl, el, nv, clamp_bits, hb]
      cases s <;> rfl
    | _ => exact h.elim

/-- Related arguments, seen from both sides. -/
theorem args_dl {n : Nat} (hn : n ≤ cap) : ∀ {tys vals lvs}, TysO at8 tys vals lvs → (∀ t ∈ tys, t ≠ .unit) →
    ValsBelow n vals → lvs = vals.map el ∧ lvs.map dl = vals.map nv ∧ ∀ v ∈ vals, ∃ t ∈ tys, Fits t v
  | [], [], [], _, _, _ => ⟨rfl, rfl, by simp⟩
  | t :: ts, v :: vs, a :: as, h, hu, hb => by
    obtain ⟨hf, rfl⟩ := vrel_fits h.1 (hu t (by simp))
    obtain ⟨e1, e2, h3⟩ := args_dl hn h.2 (fun t ht => hu t (by simp [ht])) (fun v hv => hb v (by simp [hv]))
    refine ⟨by rw [e1]; rfl, ?_, ?_⟩
    · simp only [List.map_cons, e2, dl_el hf fun a ha => Nat.lt_of_lt_of_le (hb v (by simp) a ha) hn]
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
    { H with nextAddr := H.nextAddr + 1 }.writeCell H.nextAddr ⟨1, tag, List.replicate n (.imm 0), []⟩)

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
            if sz = 0 then some (some (el (.ptr a)), H'.writeCell a ⟨1, t.toNat, List.replicate n.toNat (.imm 0), []⟩)
            else none
          else fresh H' t.toNat n.toNat
      else (heapRcDec H (.ptr a) 1).bind fun H' => fresh H' t.toNat n.toNat
  | "lean_native_rt_ctor_set", [.ptr a, .word _ i, v] =>
    (H.lookup? a).map fun o => (none, H.writeCell a { o with objs := o.objs.set i.toNat v })
  | "lean_native_rt_ctor_set_uint8", [.ptr a, _, .word s b] | "lean_native_rt_ctor_set_uint16", [.ptr a, _, .word s b]
  | "lean_native_rt_ctor_set_uint32", [.ptr a, _, .word s b] | "lean_native_rt_ctor_set_uint64", [.ptr a, _, .word s b] =>
    (H.lookup? a).map fun o => (none, H.writeCell a { o with scalars := o.scalars ++ [(s, b)] })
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

/-- The calls without an answer: the address space is full, or C and LNIR0 may differ about the reuse of a block. -/
def Limits (sig : Table) (F : Meaning) : StopsAt := fun f lvs m => ∃ H, m = enc H ∧
  ((∃ d H', step sig F f lvs H = some (d, H') ∧ cap < H'.nextAddr) ∨
    (f = "lean_native_rt_reuse_or_alloc_ctor" ∧ ∃ a s t s' n s'' sz,
      lvs.map dl = [.ptr a, .word s t, .word s' n, .word s'' sz] ∧ sz ≠ 0 ∧ reusable H a n.toNat sz.toNat = true))

theorem model_enc (sig F f lvs H) : model sig F f lvs (enc H) = match step sig F f lvs H with
    | some (d, H') => if H'.nextAddr ≤ cap then some ⟨d, enc H'⟩ else none
    | none => none := by
  simp only [model, dec_enc]

/-- Memory `m` holds the heap `h`. -/
def Holds : MemRel := fun φ h m => φ = at8 ∧ m = enc (nh h) ∧ Inv h ∧ h.nextAddr ≤ cap

theorem at8_inj {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) (e : BitVec.ofNat 64 (at8 a) = BitVec.ofNat 64 (at8 b)) :
    a = b := by
  have h := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
  have h1 : (8 * (a + 1)) % 2 ^ 64 = (8 * (b + 1)) % 2 ^ 64 := h
  omega

/-- Live cells have different pointers. -/
theorem live_inj {h : Heap} (H : Inv h) (hn : h.nextAddr ≤ cap) : LiveInj at8 h := by
  have lt : ∀ a, h.isLive a = true → Nat.lt a (2 ^ 60) := fun a ha => by
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ha
    exact Nat.lt_of_lt_of_le (H.look ho).1 hn
  exact fun a b ha hb e => at8_inj (lt a ha) (lt b hb) e

/-- A step of the model is an answer, or it is one of the listed limits. -/
theorem answers {sig F f lvs H d H'} (h : step sig F f lvs H = some (d, H')) {P : ExtResult → Prop}
    (hP : H'.nextAddr ≤ cap → P ⟨d, enc H'⟩) : Answers (model sig F) (Limits sig F) f lvs (enc H) P := by
  by_cases hn : H'.nextAddr ≤ cap
  · exact Or.inl ⟨_, by rw [model_enc, h]; simp [hn], hP hn⟩
  · exact Or.inr ⟨by rw [model_enc, h]; simp [hn], H, rfl, Or.inl ⟨d, H', h, Nat.lt_of_not_le hn⟩⟩

/-- The names of `shim`. -/
def shimNames : List String :=
  ["lean_native_rt_inc", "lean_native_rt_dec", "lean_native_rt_ctor_get", "lean_native_rt_ctor_get_uint8",
   "lean_native_rt_ctor_get_uint16", "lean_native_rt_ctor_get_uint32", "lean_native_rt_ctor_get_uint64",
   "lean_native_rt_obj_tag", "lean_native_rt_is_exclusive_obj", "lean_native_rt_is_scalar", "lean_native_rt_box",
   "lean_native_rt_unbox", "lean_native_rt_box_uint32", "lean_native_rt_unbox_uint32", "lean_native_rt_alloc_ctor",
   "lean_native_rt_reuse_or_alloc_ctor", "lean_native_rt_ctor_set", "lean_native_rt_ctor_set_uint8",
   "lean_native_rt_ctor_set_uint16", "lean_native_rt_ctor_set_uint32", "lean_native_rt_ctor_set_uint64"]

/-- `F` treats heaps alike that C cannot tell apart, and gives results of the declared type. -/
structure ExtFits (sig : Table) (F : Meaning) : Prop where
  shims : ∀ f ∈ shimNames, sig f = none
  args : ∀ f ltys rty, sig f = some (ltys, rty) → LLVMType.int .i8 ∉ ltys
  res : ∀ f ltys rty h vs v h', sig f = some (ltys, rty) → Inv h → (∀ v ∈ vs, ∃ t, Fits t v) →
    F f vs h = some (v, h') → F f (vs.map nv) (nh h) = some (nv v, nh h') ∧ Inv h' ∧ h.nextAddr ≤ h'.nextAddr ∧
      Fits rty v ∧ ∀ a, v = .ptr a → a < h'.nextAddr

/-! ## The laws -/

theorem tys_unit {tys : List LNIRType} {ltys} (h : tys.map llvmTypeOfLNIR = ltys) (hi : LLVMType.int .i8 ∉ ltys) :
    ∀ t ∈ tys, t ≠ .unit := by
  rintro t ht rfl
  exact hi (h ▸ List.mem_map.2 ⟨_, ht, rfl⟩)

/-- What one function of the model has to show. -/
theorem obeys {sig F f ltys rty sem} (R : List Val → Heap → Result)
    (hR : ∀ lvs H, step sig F f lvs H = R (lvs.map dl) H) (hi : LLVMType.int .i8 ∉ ltys)
    (hs : ∀ h vals Q, Inv h → (∀ v ∈ vals, ∃ t, Fits t v) → ValsBelow h.nextAddr vals → sem vals h Q →
      ∃ v h', Q v h' ∧ Inv h' ∧ h.nextAddr ≤ h'.nextAddr ∧ (∀ a, v = .ptr a → a < h'.nextAddr) ∧
        ((voidShim f rty = true ∧ v = .unit ∧ ∃ d, R (vals.map nv) (nh h) = some (d, nh h')) ∨
          (Fits rty v ∧ R (vals.map nv) (nh h) = some (some (el v), nh h')))) :
    Obeys (model sig F) (Limits sig F) Holds f ltys rty sem := by
  rintro φ h m tys vals lvs Q ht ⟨rfl, rfl, H, hn⟩ hv hb hq
  obtain ⟨-, e, hf⟩ := args_dl hn hv (tys_unit ht hi) hb
  obtain ⟨v, h', hq, H', hle, hp, hr⟩ := hs h vals Q H (fun v hv => (hf v hv).imp fun _ h => h.2) hb hq
  rcases hr with ⟨hvd, hu, d, hr⟩ | ⟨hft, hr⟩
  · exact answers ((hR _ _).trans (e ▸ hr)) fun hc => ⟨v, h', at8, hq, ⟨⟨rfl, rfl, H', hc⟩, hle, fun _ _ => rfl⟩, hp,
      Or.inl ⟨hvd, hu⟩⟩
  · exact answers ((hR _ _).trans (e ▸ hr)) fun hc => ⟨v, h', at8, hq, ⟨⟨rfl, rfl, H', hc⟩, hle, fun _ _ => rfl⟩, hp,
      Or.inr ⟨_, rfl, fits_vrel hft⟩⟩

theorem step_shim {sig F f} (h : sig f = none) (lvs H) : step sig F f lvs H = shim f (lvs.map dl) H := by
  simp only [step, h]

section Prim
variable {h : Heap} {o v : Val}

theorem get_nh {i : Nat} (he : evalPrimOp (.projObj i) [o] h = some v) (H : Inv h) :
    evalPrimOp (.projObj i) [nv o] (nh h) = some (nv v) ∧ Field v ∧ ∀ a, v = .ptr a → a < h.nextAddr := by
  cases o with
  | ptr a =>
    simp only [evalPrimOp, Option.bind_eq_some_iff] at he
    obtain ⟨c, hl, hv⟩ := he
    have := (H.look hl).2 v (List.mem_of_getElem? hv)
    exact ⟨by simp [evalPrimOp, nv, nh_lookup, hl, no, hv], this⟩
  | _ => simp [evalPrimOp] at he

theorem getS_nh {i : Nat} {s : ScalarTy} (he : evalPrimOp (.projScalar i s) [o] h = some v) :
    ∃ b, evalPrimOp (.projScalar i (ns s)) [nv o] (nh h) = some (.word (ns s) b) ∧ v = .word s b ∧ s.clamp b = b := by
  cases o with
  | ptr a =>
    simp only [evalPrimOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨c, hl, he⟩ := he
    split at he
    · cases he
    · rename_i hb
      obtain ⟨b, hb', he⟩ := Option.bind_eq_some_iff.1 he
      cases he
      refine ⟨b, ?_, rfl, lookupScalarAtByte_clamp _ _ _ _ hb'⟩
      simp [evalPrimOp, nv, nh_lookup, hl, no, hb, scalar_nh _ _ _ _ hb']
  | _ => simp [evalPrimOp] at he

end Prim

theorem fits_i8 (c : Prop) [Decidable c] : Fits (.scalar .i8) (.word .i8 (if c then 1#64 else 0#64)) := by
  refine ⟨rfl, ?_⟩
  split <;> decide

section Laws
variable {sig : Table} {F : Meaning} (E : ExtFits sig F)
include E

theorem law_ext (f ltys rty) (hs : sig f = some (ltys, rty)) :
    Obeys (model sig F) (Limits sig F) Holds f ltys rty fun vs h Q => ∃ r, F f vs h = some r ∧ Q r.1 r.2 := by
  refine obeys (fun vs H => (F f vs H).map fun r => (some (el r.1), r.2)) (fun lvs H => by simp only [step, hs])
    (E.args f ltys rty hs) ?_
  rintro h vals Q H hf hb ⟨⟨v, h'⟩, he, hq⟩
  obtain ⟨e, H', hle, hft, hp⟩ := E.res f ltys rty h vals v h' hs H hf he
  exact ⟨v, h', hq, H', hle, hp, Or.inr ⟨hft, by simp [e, el_nv]⟩⟩

theorem law_inc : Obeys (model sig F) (Limits sig F) Holds "lean_native_rt_inc" [.ptr 0] .unit fun vs h Q =>
    ∃ v h', vs = [v] ∧ heapRcInc h v 1 = some h' ∧ Q .unit h' := by
  refine obeys _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro h _ Q H - - ⟨v, h', rfl, he, hq⟩
  obtain ⟨e, H', hn⟩ := inc_nh he H
  exact ⟨.unit, h', hq, H', Nat.le_of_eq hn.symm, by simp, Or.inl ⟨by decide, rfl, none, by simp [shim, e]⟩⟩

theorem law_dec : Obeys (model sig F) (Limits sig F) Holds "lean_native_rt_dec" [.ptr 0] .unit fun vs h Q =>
    ∃ v h', vs = [v] ∧ heapRcDec h v 1 = some h' ∧ Q .unit h' := by
  refine obeys _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro h _ Q H - - ⟨v, h', rfl, he, hq⟩
  obtain ⟨e, H', hn⟩ := dec_nh he H
  exact ⟨.unit, h', hq, H', Nat.le_of_eq hn.symm, by simp, Or.inl ⟨by decide, rfl, none, by simp [shim, dec1_eq, e]⟩⟩

theorem law_get : Obeys (model sig F) (Limits sig F) Holds "lean_native_rt_ctor_get" [.ptr 0, .int .i32] .obj
    fun vs h Q => ∃ o i v, vs = [o, .word .i32 i] ∧ evalPrimOp (.projObj i.toNat) [o] h = some v ∧ Q v h := by
  refine obeys _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro h _ Q H - - ⟨o, i, v, rfl, he, hq⟩
  obtain ⟨e, hf, hp⟩ := get_nh he H
  exact ⟨v, h, hq, H, Nat.le_refl _, hp, Or.inr ⟨hf, by
    show (evalPrimOp (.projObj i.toNat) [nv o] (nh h)).map (some <| el ·, nh h) = _
    simp only [e, Option.map_some, el_nv]⟩⟩

theorem law_getScalar (s sym w) (hg : ctorGetScalarShim? s = some (sym, w)) :
    Obeys (model sig F) (Limits sig F) Holds sym [.ptr 0, .int .i32] (.scalar s) fun vs h Q =>
      ∃ o i v, vs = [o, .word .i32 i] ∧ evalPrimOp (.projScalar i.toNat s) [o] h = some v ∧ Q v h := by
  cases s <;> cases hg <;> (
    refine obeys _ (step_shim (E.shims _ (by decide))) (by decide) ?_
    rintro h _ Q H - - ⟨o, i, v, rfl, he, hq⟩
    obtain ⟨b, e, rfl, hb⟩ := getS_nh he
    exact ⟨_, h, hq, H, Nat.le_refl _, by simp, Or.inr ⟨⟨rfl, hb⟩, 
      congrArg (Option.map fun x => (some (el x), nh h)) e⟩⟩)

theorem law_tag : Obeys (model sig F) (Limits sig F) Holds "lean_native_rt_obj_tag" [.ptr 0] (.scalar .i32)
    fun vs h Q => ∃ v, evalPrimOp .ctorTag vs h = some v ∧ Q v h := by
  refine obeys _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro h vs Q H - - ⟨v, he, hq⟩
  match vs, he with
  | [.ptr a], he =>
    simp only [evalPrimOp, Option.map_eq_some_iff] at he
    obtain ⟨o, hl, rfl⟩ := he
    exact ⟨_, h, hq, H, Nat.le_refl _, by simp, Or.inr ⟨⟨rfl, clamp_clamp _ _⟩, by
      simp [shim, nv, evalPrimOp, nh_lookup, hl, no]⟩⟩
  | [.imm n], he =>
    cases he
    exact ⟨_, h, hq, H, Nat.le_refl _, by simp, Or.inr ⟨⟨rfl, clamp_clamp _ _⟩, by simp [shim, nv, evalPrimOp]⟩⟩

theorem law_exclusive : Obeys (model sig F) (Limits sig F) Holds "lean_native_rt_is_exclusive_obj" [.ptr 0]
    (.scalar .i8) fun vs h Q =>
      ∃ v b, vs = [v] ∧ evalPrimOp .isShared [v] h = some (.word .i8 b) ∧ Q (.word .i8 (b ^^^ 1#64)) h := by
  refine obeys _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro h _ Q H - - ⟨v, b, rfl, he, hq⟩
  cases v with
  | ptr a =>
    simp only [evalPrimOp, Option.map_eq_some_iff, Val.word.injEq, true_and] at he
    obtain ⟨o, hl, rfl⟩ := he
    refine ⟨_, h, hq, H, Nat.le_refl _, by simp, Or.inr ⟨⟨rfl, ?_⟩, by
      simp [shim, nv, evalPrimOp, nh_lookup, hl, no]⟩⟩
    split <;> decide
  | imm n =>
    cases he
    exact ⟨_, h, hq, H, Nat.le_refl _, by simp, Or.inr ⟨⟨rfl, by decide⟩, by simp [shim, nv, evalPrimOp]⟩⟩
  | _ => simp [evalPrimOp] at he

theorem law_isScalar : Obeys (model sig F) (Limits sig F) Holds "lean_native_rt_is_scalar" [.ptr 0] (.scalar .i8)
    fun vs h Q => (∃ n, vs = [.imm n] ∧ Q (.word .i8 1#64) h) ∨
      (∃ a, vs = [.ptr a] ∧ h.isLive a = true ∧ Q (.word .i8 0#64) h) := by
  refine obeys _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro h _ Q H - - (⟨n, rfl, hq⟩ | ⟨a, rfl, -, hq⟩)
  · exact ⟨_, h, hq, H, Nat.le_refl _, by simp, Or.inr ⟨⟨rfl, by decide⟩, rfl⟩⟩
  · exact ⟨_, h, hq, H, Nat.le_refl _, by simp, Or.inr ⟨⟨rfl, by decide⟩, rfl⟩⟩

theorem law_box : Obeys (model sig F) (Limits sig F) Holds "lean_native_rt_box" [.int .i64] .obj fun vs h Q =>
    ∃ b, vs = [.word .i64 b] ∧ b.toNat < 2 ^ 63 ∧ Q (.imm b.toNat) h := by
  refine obeys _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro h _ Q H - - ⟨b, rfl, hb, hq⟩
  exact ⟨_, h, hq, H, Nat.le_refl _, by simp, Or.inr ⟨hb, rfl⟩⟩

theorem law_unbox : Obeys (model sig F) (Limits sig F) Holds "lean_native_rt_unbox" [.ptr 0] (.scalar .i64)
    fun vs h Q => ∃ n, vs = [.imm n] ∧ Q (.word .i64 (BitVec.ofNat 64 n)) h := by
  refine obeys _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro h _ Q H - - ⟨n, rfl, hq⟩
  exact ⟨_, h, hq, H, Nat.le_refl _, by simp, Or.inr ⟨⟨rfl, BitVec.and_allOnes⟩, rfl⟩⟩

theorem law_box32 : Obeys (model sig F) (Limits sig F) Holds "lean_native_rt_box_uint32" [.int .i32] .obj
    fun vs h Q => ∃ v, evalPrimOp (.box .i32) vs h = some v ∧ Q v h := by
  refine obeys _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro h vs Q H - - ⟨v, he, hq⟩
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
    exact ⟨_, h, hq, H, Nat.le_refl _, by simp, Or.inr ⟨by simp only [Fits, Field]; omega, by
      simp [shim, nv, ns, evalPrimOp, ScalarTy.bits]⟩⟩

theorem law_unbox32 : Obeys (model sig F) (Limits sig F) Holds "lean_native_rt_unbox_uint32" [.ptr 0] (.scalar .i32)
    fun vs h Q => ∃ v, evalPrimOp (.unbox .i32) vs h = some v ∧ Q v h := by
  refine obeys _ (step_shim (E.shims _ (by decide))) (by decide) ?_
  rintro h vs Q H - - ⟨v, he, hq⟩
  match vs, he with
  | [.imm n], he =>
    cases he
    exact ⟨_, h, hq, H, Nat.le_refl _, by simp, Or.inr ⟨⟨rfl, clamp_clamp _ _⟩, by
      simp [shim, nv, evalPrimOp, ScalarTy.bits]⟩⟩

end Laws

/-! ## Allocation -/

theorem callsThen_append {oracle Stops P} : ∀ {a b : List (GlobalSym × List LLVMVal)} {m},
    CallsThen oracle Stops a m (fun m' => CallsThen oracle Stops b m' P) → CallsThen oracle Stops (a ++ b) m P
  | [], _, _, h => h
  | (_, _) :: _, _, _, h => h.imp (fun ⟨er, h1, h2⟩ => ⟨er, h1, callsThen_append h2⟩) id

theorem write_write (H : Heap) (a : Addr) (o o' : HeapObj) : (H.writeCell a o).writeCell a o' = H.writeCell a o' := by
  simp [Heap.writeCell, List.filter_filter]

theorem ptr_back {a : Addr} (ha : a < cap) : dl (el (.ptr a)) = .ptr a :=
  dl_el (ty := .obj) (v := .ptr a) trivial (by rintro _ ⟨⟩; exact ha)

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
variable {sig : Table} {F : Meaning} (E : ExtFits sig F) {B : Heap} {p : Addr} {tag : Nat}
include E

/-- The object fields are stored one after the other. -/
theorem sets (hB : B.nextAddr ≤ cap) (hp : p < B.nextAddr) {P : ByteMem → Prop} :
    ∀ (objs pre : List Val), pre.length + objs.length < 2 ^ 32 → (∀ v ∈ objs, dl (el v) = nv v) →
      P (enc (B.writeCell p ⟨1, tag, pre ++ objs.map nv, []⟩)) →
      CallsThen (model sig F) (Limits sig F) (((objs.map el).zipIdx pre.length).map fun x =>
          ("lean_native_rt_ctor_set", [.ptr (BitVec.ofNat 64 (at8 p)), .bits .i32 (BitVec.ofNat 32 x.2), x.1]))
        (enc (B.writeCell p ⟨1, tag, pre ++ List.replicate objs.length (.imm 0), []⟩)) P
  | [], pre, _, _, h => by simpa [CallsThen] using h
  | v :: vs, pre, hl, hv, h => by
    simp only [List.length_cons] at hl
    have ih := sets hB hp vs (pre ++ [nv v]) (by simp; omega) (fun w hw => hv w (by simp [hw]))
      (P := P) (by simpa using h)
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at ih
    simp only [List.map_cons, List.zipIdx_cons, CallsThen]
    refine answers (d := none) (H' := B.writeCell p ⟨1, tag, (pre ++ [nv v]) ++ List.replicate vs.length (.imm 0), []⟩)
      ?_ (fun _ => ih)
    rw [step_shim (E.shims _ (by decide))]
    have hi : pre.length < 2 ^ 32 := by omega
    have hl : (B.writeCell p ⟨1, tag, pre ++ List.replicate (vs.length + 1) (.imm 0), []⟩).lookup? p = some _ :=
      lookup_writeCell_self B p _ (Nat.le_refl 1)
    have e1 : dl (.ptr (BitVec.ofNat 64 (at8 p))) = .ptr p := ptr_back (Nat.lt_of_lt_of_le hp hB)
    simp only [List.map_cons, List.map_nil, e1, idx_back hi, hv v (by simp), List.length_cons]
    show ((B.writeCell p ⟨1, tag, pre ++ List.replicate (vs.length + 1) (.imm 0), []⟩).lookup? p).map _ = _
    rw [hl]
    simp only [Option.map_some, write_write, idx_nat hi]
    simp [List.replicate_succ]

/-- The scalar fields are stored one after the other. -/
theorem scSets (hB : B.nextAddr ≤ cap) (hp : p < B.nextAddr) {os : List Val} {P : ByteMem → Prop} :
    ∀ (scs pre : List (ScalarTy × BitVec 64)) (c : Nat), (∀ x ∈ scs, (ctorSetScalarShim? x.1).isSome) →
      P (enc (B.writeCell p ⟨1, tag, os, pre ++ scs.map nf⟩)) →
      CallsThen (model sig F) (Limits sig F) (scWrites (BitVec.ofNat 64 (at8 p)) c scs)
        (enc (B.writeCell p ⟨1, tag, os, pre⟩)) P
  | [], pre, _, _, h => by simpa [CallsThen, scWrites] using h
  | (s, b) :: scs, pre, c, hs, h => by
    have ih := scSets hB hp scs (pre ++ [nf (s, b)]) (c + s.byteSize) (fun x hx => hs x (by simp [hx]))
      (P := P) (by simpa using h)
    have e1 : dl (.ptr (BitVec.ofNat 64 (at8 p))) = .ptr p := ptr_back (Nat.lt_of_lt_of_le hp hB)
    have hl : (B.writeCell p ⟨1, tag, os, pre⟩).lookup? p = some _ := lookup_writeCell_self B p _ (Nat.le_refl 1)
    have h1 := hs (s, b) (by simp)
    have key : ∀ sym w, ctorSetScalarShim? s = some (sym, w) →
        step sig F sym [.ptr (BitVec.ofNat 64 (at8 p)), .bits .i32 (BitVec.ofNat 32 c), .bits w (BitVec.ofNat w.bits b.toNat)]
          (B.writeCell p ⟨1, tag, os, pre⟩) = some (none, B.writeCell p ⟨1, tag, os, pre ++ [nf (s, b)]⟩) := by
      intro sym w hc
      have hb := clamp_bits s b
      cases s <;> cases hc <;> (
        rw [step_shim (E.shims _ (by decide))]
        simp only [List.map_cons, List.map_nil, e1]
        show ((B.writeCell p ⟨1, tag, os, pre⟩).lookup? p).map _ = _
        rw [hl]
        simp only [Option.map_some, write_write]
        simp only [intWidthOfScalar] at hb
        rw [hb]; rfl)
    simp only [scWrites]
    cases hc : ctorSetScalarShim? s with
    | none => simp [hc] at h1
    | some x => exact answers (key _ _ hc) (fun _ => ih)

/-- All stores of one allocation. -/
theorem fill (hB : B.nextAddr ≤ cap) (hp : p < B.nextAddr) {objs scs} {P : ByteMem → Prop}
    (hl : objs.length < 256) (ho : ∀ v ∈ objs, dl (el v) = nv v) (hs : ∀ x ∈ scs, (ctorSetScalarShim? x.1).isSome)
    (h : P (enc (B.writeCell p (no ⟨1, tag, objs, scs⟩)))) :
    CallsThen (model sig F) (Limits sig F) (ctorWrites (BitVec.ofNat 64 (at8 p)) (objs.map el) scs)
      (enc (B.writeCell p ⟨1, tag, List.replicate objs.length (.imm 0), []⟩)) P :=
  callsThen_append (sets E hB hp objs [] (by simp; omega) ho
    (scSets E hB hp scs [] _ hs (by simpa [no] using h)))

/-- From the first call of an allocation to its end. -/
theorem ctor_of {h B0 h' : Heap} {p : Addr} {objs lvs scs v f ls} (hl : objs.length < 256)
    (hs : ∀ x ∈ scs, (ctorSetScalarShim? x.1).isSome) (he : lvs = objs.map el) (ho : ∀ v ∈ objs, dl (el v) = nv v)
    (h1 : step sig F f ls (nh h) =
      some (some (el (.ptr p)), (nh B0).writeCell p ⟨1, tag, List.replicate objs.length (.imm 0), []⟩))
    (hp : p < B0.nextAddr) (hle : h.nextAddr ≤ B0.nextAddr) (hv : v = .ptr p)
    (hh : h' = B0.writeCell p ⟨1, tag, objs, scs⟩) (hI : Inv h') :
    Answers (model sig F) (Limits sig F) f ls (enc (nh h)) fun er =>
      ∃ p, er.dst = some (.ptr p) ∧ CallsThen (model sig F) (Limits sig F) (ctorWrites p lvs scs) er.mem fun m' =>
        ∃ φ', After Holds at8 h φ' h' m' ∧ (∀ a, v = .ptr a → a < h'.nextAddr) ∧
          LeanNative.Proofs.Lowering.ObjRel.ValRel φ' v (.ptr p) := by
  subst hv hh he
  refine answers h1 fun hc => ⟨_, rfl, fill E (B := nh B0) hc hp hl ho hs ?_⟩
  exact ⟨at8, ⟨⟨rfl, by rw [nh_write], hI, hc⟩, hle, fun _ _ => rfl⟩, by rintro _ ⟨⟩; exact hp, _, rfl, rfl⟩

theorem law_ctor (h : Heap) (m : ByteMem) (φ : AddrMap) (slot? : Option (Val × LLVMVal)) (objs lvs scs v h')
    (hr : Holds φ h m) (ht : tag < 245) (hl : objs.length < 256) (hz : scBytes scs < 1024)
    (hs : ∀ x ∈ scs, (ctorSetScalarShim? x.1).isSome) (ho : TysO φ (objs.map fun _ => .obj) objs lvs)
    (hb : ValsBelow h.nextAddr objs)
    (hsl : ∀ s ∈ slot?, LeanNative.Proofs.Lowering.ObjRel.ValRel φ s.1 s.2 ∧ ValsBelow h.nextAddr [s.1])
    (he : ctorSem h (slot?.map (·.1)) tag objs scs = some (v, h')) :
    Answers (model sig F) (Limits sig F) (ctorFirst (slot?.map (·.2)) tag objs.length (scBytes scs)).1
        (ctorFirst (slot?.map (·.2)) tag objs.length (scBytes scs)).2 m fun er =>
      ∃ p, er.dst = some (.ptr p) ∧ CallsThen (model sig F) (Limits sig F) (ctorWrites p lvs scs) er.mem fun m' =>
        ∃ φ', After Holds φ h φ' h' m' ∧ (∀ a, v = .ptr a → a < h'.nextAddr) ∧
          LeanNative.Proofs.Lowering.ObjRel.ValRel φ' v (.ptr p) := by
  obtain ⟨rfl, rfl, H, hn⟩ := hr
  obtain ⟨hlv, -, hf⟩ := args_dl hn ho (by simp) hb
  have hf' : ∀ w ∈ objs, Field w := fun w hw => by
    obtain ⟨t, ht, hf⟩ := hf w hw
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ht
    exact hf
  have hd : ∀ w ∈ objs, dl (el w) = nv w := fun w hw =>
    dl_el (ty := .obj) (hf' w hw) fun a ha => Nat.lt_of_lt_of_le (hb w hw a ha) hn
  have t1 := idx_nat (show tag < 2 ^ 32 by omega)
  have t2 := idx_nat (show objs.length < 2 ^ 32 by omega)
  have t3 := idx_nat (show scBytes scs < 2 ^ 32 by omega)
  have b1 := idx_back (show tag < 2 ^ 32 by omega)
  have b2 := idx_back (show objs.length < 2 ^ 32 by omega)
  have b3 := idx_back (show scBytes scs < 2 ^ 32 by omega)
  -- A new cell in a heap `h1` that follows `h`.
  have new : ∀ {f ls h1}, step sig F f ls (nh h) = fresh (nh h1) tag objs.length → Inv h1 → h1.nextAddr = h.nextAddr →
      heapAlloc h1 tag objs scs = some (v, h') → _ := fun {f ls h1} hst H1 hn1 ha =>
    have ⟨_, hv, hh⟩ := alloc_eq ha
    ctor_of E (tag := tag) (B0 := { h1 with nextAddr := h1.nextAddr + 1 }) hl hs hlv hd hst (Nat.lt_succ_self _)
      (Nat.le_succ_of_le (Nat.le_of_eq hn1.symm)) hv hh (alloc_nh ha H1 hf').2.1
  cases slot? with
  | none =>
    refine new ?_ H rfl he
    rw [step_shim (by simp only [ctorFirst, Option.map_none]; exact E.shims _ (by decide))]
    simp only [ctorFirst, Option.map_none, List.map_cons, List.map_nil, b1, b2, b3]
    show fresh _ (BitVec.ofNat 64 tag).toNat (BitVec.ofNat 64 objs.length).toNat = _
    rw [t1, t2]
  | some x =>
    obtain ⟨s, ls⟩ := x
    obtain ⟨hsv, hsb⟩ := hsl _ rfl
    dsimp only at hsv hsb
    obtain ⟨hsf, rfl⟩ := vrel_fits (ty := .obj) hsv (by simp)
    have hsd := dl_el (ty := .obj) hsf fun a ha => Nat.lt_of_lt_of_le (hsb s (by simp) a ha) hn
    have hst : ∀ R, shim "lean_native_rt_reuse_or_alloc_ctor" [nv s, .word .i32 (BitVec.ofNat 64 tag),
          .word .i32 (BitVec.ofNat 64 objs.length), .word .i32 (BitVec.ofNat 64 (scBytes scs))] (nh h) = R →
        step sig F (ctorFirst (some (el s)) tag objs.length (scBytes scs)).1
          (ctorFirst (some (el s)) tag objs.length (scBytes scs)).2 (nh h) = R := fun R hR => by
      rw [step_shim (by simp only [ctorFirst]; exact E.shims _ (by decide))]
      simp only [ctorFirst, List.map_cons, List.map_nil, b1, b2, b3, hsd]
      exact hR
    simp only [Option.map_some] at he ⊢
    cases s with
    | word _ _ => exact hsf.elim
    | unit => simp [ctorSem, heapReuse] at he
    | imm n =>
      refine new (hst _ ?_) H rfl he
      show fresh _ (BitVec.ofNat 64 tag).toNat (BitVec.ofNat 64 objs.length).toNat = _
      rw [t1, t2]
    | ptr a =>
      simp only [ctorSem, heapReuse, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨o, hlk, he⟩ := he
      have hlk' : (nh h).lookup? a = some (no o) := by simp [nh_lookup, hlk]
      split at he
      · rename_i hrc
        have hrc : o.rc = 1 := by simpa using hrc
        simp only [Option.bind_eq_some_iff] at he
        obtain ⟨h1, hdr, he⟩ := he
        obtain ⟨hdr', H1, hn1⟩ := drop_nh hdr (H.erase a)
        have hn1 : h1.nextAddr = h.nextAddr := hn1
        split at he
        · cases he
        rename_i hw
        have hdr' : heapRcDecList (nh h).cells.length ((nh h).eraseCell a) (o.objs.map nv) = some (nh h1) := by
          rw [nh_length, ← nh_erase]; exact hdr'
        have hval : ∀ R, (if reusable (nh h) a objs.length (scBytes scs) then
              if BitVec.ofNat 64 (scBytes scs) = 0 then
                some (some (el (.ptr a)), (nh h1).writeCell a ⟨1, tag, List.replicate objs.length (.imm 0), []⟩)
              else none
            else fresh (nh h1) tag objs.length) = R → shim "lean_native_rt_reuse_or_alloc_ctor" [nv (.ptr a),
              .word .i32 (BitVec.ofNat 64 tag), .word .i32 (BitVec.ofNat 64 objs.length),
              .word .i32 (BitVec.ofNat 64 (scBytes scs))] (nh h) = R := by
          rintro R rfl
          show (match (nh h).lookup? a with
            | none => none
            | some o => if o.rc = 1 then _ else _) = _
          rw [hlk']
          simp only [show (no o).rc = 1 from hrc, ↓reduceIte, show (no o).objs = o.objs.map nv from rfl, hdr', t1, t2, t3]
        have hre : reusable (nh h) a objs.length (scBytes scs) =
            (o.objs.length == objs.length && scBytes o.scalars == scBytes scs) := by
          simp [reusable, hlk', no, hrc, scBytes_nf]
        by_cases hR : reusable (nh h) a objs.length (scBytes scs) = true
        · by_cases hz0 : scBytes scs = 0
          · have hR' := hR
            simp only [hre, Bool.and_eq_true, beq_iff_eq] at hR'
            have e1 := scBytes_zero hz0
            have e2 := scBytes_zero (hR'.2.trans hz0)
            simp only [hR'.1, e1, e2, List.map_nil, BEq.rfl, Bool.and_self, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at he
            have ha : a < h1.nextAddr := hn1 ▸ (H.look hlk).1
            refine ctor_of E (tag := tag) (B0 := h1) hl hs hlv hd (hst _ (hval _ ?_)) ha (Nat.le_of_eq hn1.symm)
              he.1.symm (e1 ▸ he.2.symm) (he.2 ▸ H1.write ha fun w hw => ⟨hf' w hw, fun c hc => ?_⟩)
            · rw [ite_eq_left hR, ite_eq_left (by rw [hz0]; rfl)]
            · exact hn1 ▸ hb w hw c hc
          · refine Or.inr ⟨?_, nh h, rfl, Or.inr ⟨rfl, a, .i32, BitVec.ofNat 64 tag, .i32, BitVec.ofNat 64 objs.length, .i32,
              BitVec.ofNat 64 (scBytes scs), ?_, ?_, by rw [t2, t3]; exact hR⟩⟩
            · rw [model_enc, hst none (hval _ ?_)]
              have : BitVec.ofNat 64 (scBytes scs) ≠ 0 := fun h => hz0 (by rw [← t3, h]; rfl)
              rw [ite_eq_left hR, ite_eq_right this]
            · simp only [ctorFirst, List.map_cons, List.map_nil, b1, b2, b3, hsd]; rfl
            · exact fun h => hz0 (by rw [← t3, h]; rfl)
        · refine new (hst _ (hval _ (by simp [hR]))) H1 hn1 ?_
          split at he
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact absurd (by rw [hre]; simp [hc.1, scBytes_types hc.2]) hR
          · exact he
      · rename_i hrc
        have hrc : ¬ o.rc = 1 := by simpa using hrc
        obtain ⟨h1, hdr, he⟩ := Option.bind_eq_some_iff.1 he
        obtain ⟨hdr', H1, hn1⟩ := dec_nh hdr H
        refine new (hst _ ?_) H1 hn1 he
        show (match (nh h).lookup? a with
            | none => none
            | some o => if o.rc = 1 then _ else (heapRcDec (nh h) (nv (.ptr a)) 1).bind _) = _
        rw [hlk']
        simp only [show (no o).rc = o.rc from rfl, hrc, ↓reduceIte, hdr', Option.bind_some, t1, t2]

end Alloc

/-- **The laws hold together**: the model meets each of them, for every table and meaning with `ExtFits`. -/
theorem model_laws {sig : Table} {F : Meaning} (E : ExtFits sig F) :
    RtLaws (model sig F) (Limits sig F) Holds sig fun f vs h Q => ∃ r, F f vs h = some r ∧ Q r.1 r.2 where
  wf := by rintro φ h m ⟨-, -, H, -⟩; exact ⟨H.ptrs, H.keys⟩
  inj := by rintro φ h m ⟨rfl, -, H, hn⟩; exact live_inj H hn
  ext := law_ext E
  inc := law_inc E
  dec := law_dec E
  get := law_get E
  getScalar := law_getScalar E
  tag := law_tag E
  exclusive := law_exclusive E
  isScalar := law_isScalar E
  box := law_box E
  unbox := law_unbox E
  box32 := law_box32 E
  unbox32 := law_unbox32 E
  ctor φ h m slot? tag objs lvs scs v h' hr ht hl hz hs _ ho hb hsl he :=
    law_ctor E h m φ slot? objs lvs scs v h' hr ht hl hz hs ho hb hsl he

end LeanNative.Proofs.Continuity.RtModel
