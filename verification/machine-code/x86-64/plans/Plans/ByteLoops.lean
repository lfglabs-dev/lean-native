import Plans.ByteSource

/-!
# Functions on bytes, and the loops of the class that they are

Functions as one writes them, none of them in `benchmarks/`: table-driven (`crc32`, with a table that is computed), multiplying (`hashLower`), and with two
state words and conditionals (`adler`). `crc32c` has another polynomial than `crc32`; both are instances of `tableFold`, for any table.
-/

namespace Entry

open X86Lower LeanNative.Backend.TargetIR LeanNative.Loop

/-! ## Table-driven -/

/-- The table of a reflected polynomial: eight times one bit. -/
def polyTable (poly : UInt32) : Array UInt32 :=
  ((List.range 256).map fun i => (List.range 8).foldl (fun (c : UInt32) _ => if c &&& 1 = 1 then (c >>> 1) ^^^ poly else c >>> 1) (UInt32.ofNat i)).toArray

def tableStep (T : Array UInt32) (c : UInt32) (b : UInt8) : UInt32 := T[((c ^^^ b.toUInt32) &&& 0xff).toNat]! ^^^ (c >>> 8)

def tableFold (T : Array UInt32) (a z : UInt32) (xs : ByteArray) : UInt32 := xs.foldl (tableStep T) a ^^^ z

/-- CRC-32 as in zip and PNG. -/
def crc32 (xs : ByteArray) : UInt32 := Id.run do
  let table := polyTable 0xedb88320
  let mut c : UInt32 := 0xffffffff
  for b in xs do
    c := table[((c ^^^ b.toUInt32) &&& 0xff).toNat]! ^^^ (c >>> 8)
  return c ^^^ 0xffffffff

/-- CRC-32C as in iSCSI and ext4. -/
def crc32c (xs : ByteArray) : UInt32 := tableFold (polyTable 0x82f63b78) 0xffffffff 0xffffffff xs

/-- The loop for a table and the two constants. -/
def tableLoop (T : List Nat) (a z : Nat) : BFold .i32 where
  init := [a]
  step := [(0, .bin .xor (.tab T (.bin .and (.bin .xor (.st 0) .byte) (.lit 255))) (.bin .shr (.st 0) (.lit 8)))]
  out := .bin .xor (.st 0) (.lit z)

theorem table_is (T : Array UInt32) (a z : UInt32) : (tableLoop (T.toList.map UInt32.toNat) a.toNat z.toNat).Is (tableFold T a z) := by
  refine is_fold_one (γ := UInt32) (out := (· ^^^ z)) (fun xs => congrArg (· ^^^ z) (foldl_bytes _ a xs)) ?_ (fun s b σ h => ?_) fun s σ h => ?_
  · exact (BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _)
  · have h : σ 0 = s.toBitVec := h
    simp only [BTerm.den, h]
    exact congrArg (· ^^^ _) (entry32 T _).symm
  · have h : σ 0 = s.toBitVec := h
    refine congrArg (BitVec.setWidth 64) ?_
    simp only [BTerm.den, h]
    exact congrArg (s.toBitVec ^^^ ·) ((BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _))

theorem crc32_fold (xs : ByteArray) : crc32 xs = tableFold (polyTable 0xedb88320) 0xffffffff 0xffffffff xs :=
  congrArg (· ^^^ (0xffffffff : UInt32)) ((forIn_bytes (fun b c => tableStep (polyTable 0xedb88320) c b) 0xffffffff xs).trans (foldl_bytes _ _ xs).symm)

def crcTable : List Nat := (polyTable 0xedb88320).toList.map UInt32.toNat
def crcLoop : BFold .i32 := tableLoop crcTable 0xffffffff 0xffffffff
def castagnoliLoop : BFold .i32 := tableLoop ((polyTable 0x82f63b78).toList.map UInt32.toNat) 0xffffffff 0xffffffff

theorem crc32_is : crcLoop.Is crc32 := by
  rw [show crc32 = tableFold _ _ _ from funext crc32_fold]; exact table_is _ 0xffffffff 0xffffffff
theorem crc32c_is : castagnoliLoop.Is crc32c := table_is _ 0xffffffff 0xffffffff

/-! ## Multiplying -/

/-- A hash of a text in which capital letters count as small ones. -/
def hashLower (xs : ByteArray) : UInt32 :=
  xs.foldl (fun h b => h * 33 + (if 65 ≤ b ∧ b ≤ 90 then b.toUInt32 + 32 else b.toUInt32)) 5381

def hashLoop : BFold .i32 where
  init := [5381]
  step := [(0, .bin .add (.bin .mul (.st 0) (.lit 33))
    (.ite (.and (.cmp .le (.lit 65) .byte) (.cmp .le .byte (.lit 90))) (.bin .add .byte (.lit 32)) .byte))]
  out := .st 0

theorem le_wide (a b : UInt8) : (a.toBitVec.setWidth 32).ule (b.toBitVec.setWidth 32) = decide (a ≤ b) := by
  have ha := a.toBitVec.isLt
  have hb := b.toBitVec.isLt
  rw [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rfl

theorem hash_is : hashLoop.Is hashLower := by
  refine is_fold_one (γ := UInt32) (out := id) (fun xs => foldl_bytes _ _ xs) rfl (fun s b σ h => ?_) fun s σ h => congrArg (BitVec.setWidth 64) h
  have h : σ 0 = s.toBitVec := h
  have l : (BitVec.ofNat 32 65).ule (b.toBitVec.setWidth 32) = decide ((65 : UInt8) ≤ b) := le_wide 65 b
  have r : (b.toBitVec.setWidth 32).ule (BitVec.ofNat 32 90) = decide (b ≤ (90 : UInt8)) := le_wide b 90
  simp only [BTerm.den, Op.den, Cmp.den, h, IntWidth.bits, l, r, ← Bool.decide_and]
  by_cases c : 65 ≤ b ∧ b ≤ 90
  · rw [decide_eq_true c, ite_eq_left c]; rfl
  · rw [decide_eq_false c, ite_eq_right c]; rfl

/-! ## Two state words -/

def reduce (a : UInt32) : UInt32 := if 65521 ≤ a then a - 65521 else a

/-- Adler-32 as in zlib, with the two remainders taken by comparisons. -/
def adler (xs : ByteArray) : UInt32 := Id.run do
  let mut a : UInt32 := 1
  let mut s : UInt32 := 0
  for i in [0:xs.size] do
    a := a + xs[i]!.toUInt32
    if 65521 ≤ a then a := a - 65521
    s := s + a
    if 65521 ≤ s then s := s - 65521
  return (s <<< 16) ||| a

def reduceTerm (i : Nat) : BTerm 32 .word := .ite (.cmp .le (.lit 65521) (.st i)) (.bin .sub (.st i) (.lit 65521)) (.st i)

def adlerLoop : BFold .i32 where
  init := [1, 0]
  step := [(0, .bin .add (.st 0) .byte), (0, reduceTerm 0), (1, .bin .add (.st 1) (.st 0)), (1, reduceTerm 1)]
  out := .bin .or (.bin .shl (.st 1) (.lit 16)) (.st 0)

def adlerStep (p : UInt32 × UInt32) (b : UInt8) : UInt32 × UInt32 :=
  (reduce (p.1 + b.toUInt32), reduce (p.2 + reduce (p.1 + b.toUInt32)))

theorem reduce_den (σ : Nat → BitVec 32) (x : BitVec 8) {i : Nat} {a : UInt32} (h : σ i = a.toBitVec) : (reduceTerm i).den σ x = (reduce a).toBitVec := by
  have l : (BitVec.ofNat 32 65521).ule a.toBitVec = decide ((65521 : UInt32) ≤ a) := rfl
  simp only [reduceTerm, BTerm.den, Op.den, Cmp.den, h, l, reduce]
  by_cases c : 65521 ≤ a
  · rw [decide_eq_true c, ite_eq_left c]; rfl
  · rw [decide_eq_false c, ite_eq_right c]; rfl

theorem assign_cons {w : IntWidth} {σ : BFold.State w} {b : BitVec 8} {i : Nat} {t : BTerm w.bits .word} {ts : List (Nat × BTerm w.bits .word)}
    {v : BitVec w.bits} (h : t.den σ b = v) : BFold.assign σ b ((i, t) :: ts) = BFold.assign (BFold.put σ i v) b ts := by
  rw [BFold.assign, h]

theorem adler_step (p : UInt32 × UInt32) (σ : BFold.State .i32) (b : UInt8) (h : σ 0 = p.1.toBitVec ∧ σ 1 = p.2.toBitVec) :
    adlerLoop.next σ b.toBitVec 0 = (adlerStep p b).1.toBitVec ∧ adlerLoop.next σ b.toBitVec 1 = (adlerStep p b).2.toBitVec := by
  have here (σ : BFold.State .i32) i v : BFold.put σ i v i = v := ite_eq_left rfl
  have other (σ : BFold.State .i32) {i j} v (e : j ≠ i) : BFold.put σ i v j = σ j := ite_eq_right e
  let a := p.1 + b.toUInt32
  let s := p.2 + reduce a
  let σ₁ := BFold.put σ 0 a.toBitVec
  let σ₂ := BFold.put σ₁ 0 (reduce a).toBitVec
  let σ₃ := BFold.put σ₂ 1 s.toBitVec
  have h₁ : (BTerm.bin .add (.st 0) .byte : BTerm 32 .word).den σ b.toBitVec = a.toBitVec := congrArg (· + b.toBitVec.setWidth 32) h.1
  have h₂ : (reduceTerm 0).den σ₁ b.toBitVec = (reduce a).toBitVec := reduce_den _ _ (here ..)
  have h₃ : (BTerm.bin .add (.st 1) (.st 0) : BTerm 32 .word).den σ₂ b.toBitVec = s.toBitVec := by
    have e₁ : σ₂ 1 = p.2.toBitVec := (other _ _ (by decide)).trans ((other _ _ (by decide)).trans h.2)
    have e₀ : σ₂ 0 = (reduce a).toBitVec := here ..
    simp only [BTerm.den, e₀, e₁]; rfl
  have h₄ : (reduceTerm 1).den σ₃ b.toBitVec = (reduce s).toBitVec := reduce_den _ _ (here ..)
  have e : adlerLoop.next σ b.toBitVec = BFold.put σ₃ 1 (reduce s).toBitVec :=
    (assign_cons h₁).trans ((assign_cons h₂).trans ((assign_cons h₃).trans (assign_cons h₄)))
  rw [e]
  exact ⟨(other _ _ (by decide)).trans ((other _ _ (by decide)).trans (here ..)), here ..⟩

theorem adler_fold (xs : ByteArray) :
    adler xs = (fun p : UInt32 × UInt32 => (p.2 <<< 16) ||| p.1) (xs.data.toList.foldl adlerStep (1, 0)) := by
  rw [← range_bytes adlerStep (1, 0) xs (xs[·]!) fun i h => getElem!_pos xs i h]
  have body : (fun (i : Nat) (p : UInt32 × UInt32) => (pure (ForInStep.yield (adlerStep p xs[i]!)) : Id _)) = fun i p =>
      if 65521 ≤ p.1 + xs[i]!.toUInt32 then
        if 65521 ≤ p.2 + (p.1 + xs[i]!.toUInt32 - 65521) then
          pure (.yield (p.1 + xs[i]!.toUInt32 - 65521, p.2 + (p.1 + xs[i]!.toUInt32 - 65521) - 65521))
        else pure (.yield (p.1 + xs[i]!.toUInt32 - 65521, p.2 + (p.1 + xs[i]!.toUInt32 - 65521)))
      else
        if 65521 ≤ p.2 + (p.1 + xs[i]!.toUInt32) then
          pure (.yield (p.1 + xs[i]!.toUInt32, p.2 + (p.1 + xs[i]!.toUInt32) - 65521))
        else pure (.yield (p.1 + xs[i]!.toUInt32, p.2 + (p.1 + xs[i]!.toUInt32))) := by
    funext i p
    unfold adlerStep reduce
    repeat' split
    all_goals rfl
  rw [body]
  rfl

theorem adler_is : adlerLoop.Is adler := by
  refine is_fold (γ := UInt32 × UInt32) (a := (1, 0)) (next := adlerStep) (out := fun p => (p.2 <<< 16) ||| p.1) (fun p σ => σ 0 = p.1.toBitVec ∧ σ 1 = p.2.toBitVec) adler_fold ⟨rfl, rfl⟩
    (fun p σ b h => adler_step p σ b h) fun p σ h => congrArg (BitVec.setWidth 64) ?_
  simp only [adlerLoop, BTerm.den, h.1, h.2]; rfl

end Entry
