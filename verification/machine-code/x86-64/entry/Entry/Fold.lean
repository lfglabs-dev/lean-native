import Entry.Emit
import Entry.Sum
import Entry.Total

/-!
# One loop for every sum over an array

`foldRule g i`: for every body `g` in the language of `Term.lean` on 64 bits, a kernel that adds `g` of all elements to `i`. It reads the
elements as Lean has them, each a word of 8 bytes that holds `2 * v + 1`, so nothing is unpacked or allocated. The version with vectors is that of
`compileFast`, as in `Sum.lean`, and its proof is the one for all kernels.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

namespace Term

/-! ## Division by constants, where the numerator is small

There is no vector division. A numerator below `2^32` has room for its product with a constant in 64 bits. -/

/-- No value of the term is larger, if the element is not larger than `k`. -/
def most (k : Nat) : {j : Kind} → Term 64 j → Nat
  | _, .x => k
  | _, .lit v => v % 2 ^ 64
  | _, .bin op a b => match op, a.most k, b.most k with
    | .add, u, v => if u + v < 2 ^ 64 then u + v else 2 ^ 64 - 1
    | .mul, u, v => if u * v < 2 ^ 64 then u * v else 2 ^ 64 - 1
    | .and, u, v => min u v
    | .div, u, _ | .mod, u, _ | .shr, u, _ => u
    | _, _, _ => 2 ^ 64 - 1
  | _, .ite _ a b => max (a.most k) (b.most k)
  | _, _ => 0

def Low (u : Nat) : {j : Kind} → j.T 64 → Prop
  | .word, v => v.toNat ≤ u
  | .cond, _ => True

theorem most_low {k : Nat} {x : BitVec 64} (hx : x.toNat ≤ k) {j : Kind} (t : Term 64 j) : Low (t.most k) (t.den x) := by
  induction t with
  | x => exact hx
  | lit v => exact Nat.le_of_eq (BitVec.toNat_ofNat ..)
  | ite c a b _ ha hb =>
    show (bif c.den x then a.den x else b.den x).toNat ≤ max _ _
    cases c.den x
    · exact Nat.le_trans hb (Nat.le_max_right ..)
    · exact Nat.le_trans ha (Nat.le_max_left ..)
  | bin op a b ha hb =>
    have ha : (a.den x).toNat ≤ a.most k := ha
    have hb : (b.den x).toNat ≤ b.most k := hb
    have all := (op.den (a.den x) (b.den x)).isLt
    show (op.den (a.den x) (b.den x)).toNat ≤ _
    unfold most
    cases op with
    | sub | or | xor | shl => simp only; omega
    | add =>
      simp only
      split
      · rw [Op.den, BitVec.toNat_add]; exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add ha hb)
      · omega
    | mul =>
      simp only
      split
      · rw [Op.den, BitVec.toNat_mul]; exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul ha hb)
      · omega
    | and =>
      simp only [Op.den, BitVec.toNat_and]
      exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left ha, Nat.le_trans Nat.and_le_right hb⟩
    | div => simp only [Op.den, BitVec.toNat_udiv]; exact Nat.le_trans (Nat.div_le_self ..) ha
    | mod => simp only [Op.den, BitVec.toNat_umod]; exact Nat.le_trans (Nat.mod_le ..) ha
    | shr =>
      simp only [Op.den, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.le_trans (Nat.div_le_self ..) ha
  | _ => trivial

theorem most_le {k : Nat} {x : BitVec 64} (hx : x.toNat ≤ k) (t : Term 64 .word) : (t.den x).toNat ≤ t.most k := most_low hx t

/-- `a / d` for `a < 2^b`, by the factor `m`: if the product may be too long, the factor is `2^32 + m'`, and `a` is added after the shift. -/
def quot (a : Term 64 .word) (b d s : Nat) : Option (Term 64 .word) :=
  let m := 2 ^ s / d + 1
  if b ≤ 32 ∧ 32 ≤ s ∧ s < 64 ∧ 0 < d ∧ d < 2 ^ 64 ∧ 2 ^ s ≤ m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - b) then
    if 2 ^ b * m ≤ 2 ^ 64 then some (.bin .shr (.bin .mul a (.lit m)) (.lit s))
    else if 2 ^ 32 ≤ m ∧ m < 2 ^ 33 then
      some (.bin .shr (.bin .add (.bin .shr (.bin .mul a (.lit (m - 2 ^ 32))) (.lit 32)) a) (.lit (s - 32)))
    else none
  else none

theorem quot_den {a e : Term 64 .word} {b d s : Nat} (h : quot a b d s = some e) {x : BitVec 64} (ha : (a.den x).toNat < 2 ^ b) :
    e.den x = a.den x / BitVec.ofNat 64 d := by
  unfold quot at h
  simp only at h
  generalize 2 ^ s / d + 1 = m at h
  split at h
  · rename_i c
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
    have key := magic ha (by omega) c4 c6 c7
    split at h
    · rename_i lt
      cases h
      have hm : 0 < m := Nat.pos_of_ne_zero fun e => by subst e; have := Nat.two_pow_pos s; omega
      have prod : (a.den x).toNat * m < 2 ^ 64 := Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_right hm).mpr ha) lt
      have small : m < 2 ^ 64 + 1 := by
        have := Nat.mul_le_mul_right m (Nat.two_pow_pos b); omega
      apply BitVec.eq_of_toNat_eq
      show (Op.den .shr (a.den x * BitVec.ofNat 64 m) (BitVec.ofNat 64 s)).toNat = _
      rw [shr_den _ c3, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_eq_of_lt prod, key, BitVec.toNat_udiv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt c5]
    · split at h
      · rename_i c8
        cases h
        have ha : (a.den x).toNat < 2 ^ 32 := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) c1)
        have prod : (a.den x).toNat * (m - 2 ^ 32) < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha (by omega)
        apply BitVec.eq_of_toNat_eq
        show (Op.den .shr (Op.den .shr (a.den x * BitVec.ofNat 64 (m - 2 ^ 32)) (BitVec.ofNat 64 32) + a.den x) (BitVec.ofNat 64 (s - 32))).toNat = _
        rw [shr_den _ (by omega), BitVec.toNat_add, shr_den _ (by omega), BitVec.toNat_mul, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show m - 2 ^ 32 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show _ * (m - 2 ^ 32) < 2 ^ 64 by omega),
          BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c5, ← key]
        have e : (a.den x).toNat * m = (a.den x).toNat * (m - 2 ^ 32) + 2 ^ 32 * (a.den x).toNat := by
          rw [Nat.mul_comm (2 ^ 32), ← Nat.mul_add]; congr 1; omega
        have low : (a.den x).toNat * (m - 2 ^ 32) / 2 ^ 32 + (a.den x).toNat = (a.den x).toNat * m / 2 ^ 32 := by
          rw [e, Nat.add_mul_div_left _ _ (by omega)]
        rw [low, Nat.mod_eq_of_lt (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add, show 32 + (s - 32) = s by omega]
      · cases h
  · cases h

/-- `a / d` for a constant `d`, by multiplication if `a` is not larger than `u`. -/
def quotBy (a : Term 64 .word) (u d : Nat) : Option (Term 64 .word) :=
  if u < 2 ^ 32 then
    let b := Nat.log2 u + 1
    if u < 2 ^ b then (List.range 32).firstM fun i => quot a b d (32 + i) else none
  else none

theorem quotBy_den {a e : Term 64 .word} {u d : Nat} (h : quotBy a u d = some e) {x : BitVec 64} (ha : (a.den x).toNat ≤ u) :
    e.den x = a.den x / BitVec.ofNat 64 d := by
  unfold quotBy at h
  split at h
  · simp only at h
    split at h
    · rename_i lt
      obtain ⟨i, hi⟩ := firstM_some h
      exact quot_den hi (Nat.lt_of_le_of_lt ha lt)
    · cases h
  · cases h

/-- The term without the divisions that can be products. The element is not larger than `k`. -/
def thin (k : Nat) : {j : Kind} → Term 64 j → Term 64 j
  | _, .x => .x
  | _, .lit v => .lit v
  | _, .bin op a b =>
    let a' := a.thin k
    match op, b with
    | .div, .lit d => (quotBy a' (a.most k) d).getD (.bin .div a' (.lit d))
    | .mod, .lit d => match quotBy a' (a.most k) d with
      | some q => .bin .sub a' (.bin .mul q (.lit d))
      | none => .bin .mod a' (.lit d)
    | op, b => .bin op a' (b.thin k)
  | _, .ite c a b => .ite (c.thin k) (a.thin k) (b.thin k)
  | _, .bool b => .bool b
  | _, .cmp op a b => .cmp op (a.thin k) (b.thin k)
  | _, .and a b => .and (a.thin k) (b.thin k)
  | _, .or a b => .or (a.thin k) (b.thin k)
  | _, .not a => .not (a.thin k)

theorem thin_den {k : Nat} {x : BitVec 64} (hx : x.toNat ≤ k) {j : Kind} (t : Term 64 j) : (t.thin k).den x = t.den x := by
  induction t with
  | x | lit | bool => rfl
  | ite c a b hc ha hb => simp only [thin, den, hc, ha, hb]
  | cmp op a b ha hb | and a b ha hb | or a b ha hb => simp only [thin, den, ha, hb]
  | not a ha => simp only [thin, den, ha]
  | bin op a b ha hb =>
    have le : ((a.thin k).den x).toNat ≤ a.most k := ha ▸ most_le hx a
    unfold thin
    simp only
    split
    · rename_i d
      cases h : quotBy (a.thin k) (a.most k) d with
      | none => simp only [Option.getD_none, den, ha]
      | some q => simp only [Option.getD_some]; rw [quotBy_den h le, ha]; rfl
    · rename_i d
      split
      · rename_i q h
        simp only [den, quotBy_den h le, ha, Op.den]
        exact (mod_eq _ _).symm
      · simp only [den, ha]
    · simp only [den, ha, hb]

/-! ## Bodies as expressions with one kind of choice -/

/-- An expression, or a choice between two. -/
abbrev Flat : Kind → Type
  | .word => Exp .i64
  | .cond => Exp .i64 → Exp .i64 → Exp .i64

/-- A term where `e` is the element. All choices are between two words, by a comparison of two words. -/
def flat (e : Exp .i64) : {j : Kind} → Term 64 j → Flat j
  | _, .x => e
  | _, .lit v => .lit (w := .i64) (BitVec.ofNat 64 v)
  | _, .bin op a b => .bin (w := .i64) op.bin (a.flat e) (b.flat e)
  | _, .ite c a b => c.flat e (a.flat e) (b.flat e)
  | _, .bool t => fun a b => if t then a else b
  | _, .cmp op s t => .sel (.cmp (w := .i64) op.op (s.flat e) (t.flat e))
  | _, .and c d => fun a b => c.flat e (d.flat e a b) b
  | _, .or c d => .sel (.cmp (w := .i64) .ne (.bin (w := .i64) .or_ (c.flat e (c64 1) (c64 0)) (d.flat e (c64 1) (c64 0))) (c64 0))
  | _, .not c => fun a b => c.flat e b a

/-- What `flat` means. -/
def Flat.Is (env : Env) : {j : Kind} → Flat j → j.T 64 → Prop
  | .word, e, v => e.eval env = v
  | .cond, f, c => ∀ a b, (f a b).eval env = if c then a.eval env else b.eval env

theorem flat_eval (env : Env) (e : Exp .i64) {j : Kind} (t : Term 64 j) : Flat.Is env (t.flat e) (t.den (e.eval env)) := by
  induction t with
  | x | lit => rfl
  | bool t => intro a b; cases t <;> rfl
  | bin op a b ha hb =>
    have ha : (a.flat e).eval env = _ := ha
    have hb : (b.flat e).eval env = _ := hb
    show op.bin.eval ((a.flat e).eval env) ((b.flat e).eval env) = _
    rw [ha, hb]; exact op.bin_eval _ _
  | ite c a b hc ha hb =>
    have ha : (a.flat e).eval env = _ := ha
    have hb : (b.flat e).eval env = _ := hb
    refine (hc _ _).trans ?_
    rw [ha, hb]
    show _ = bif c.den (e.eval env) then _ else _
    cases c.den (e.eval env) <;> rfl
  | cmp op s t hs ht =>
    intro a b
    have hs : (s.flat e).eval env = _ := hs
    have ht : (t.flat e).eval env = _ := ht
    refine sel_eval ?_
    show BitVec.ofBool (op.op.eval ((s.flat e).eval env) ((t.flat e).eval env)) = _
    rw [hs, ht]; exact congrArg _ (op.op_eval _ _)
  | and c d hc hd =>
    intro a b
    refine (hc _ _).trans ?_
    rw [hd a b]
    show _ = if (c.den (e.eval env) && d.den (e.eval env)) = true then _ else _
    cases c.den (e.eval env) <;> rfl
  | or c d hc hd =>
    intro a b
    refine sel_eval ?_
    show BitVec.ofBool (CmpOp.ne.eval (BinOp.or_.eval ((c.flat e (c64 1) (c64 0)).eval env) ((d.flat e (c64 1) (c64 0)).eval env)) 0#64) = _
    rw [hc, hd]
    have all : ∀ p q : Bool, BitVec.ofBool (CmpOp.ne.eval (BinOp.or_.eval (if p then 1#64 else 0#64) (if q then 1#64 else 0#64)) 0#64) =
      BitVec.ofBool (p || q) := by decide
    exact all _ _
  | not c hc =>
    intro a b
    refine (hc _ _).trans ?_
    show _ = if (!c.den (e.eval env)) = true then _ else _
    cases c.den (e.eval env) <;> rfl

end Term

/-! ## The kernel -/

/-- 64-bit variables: 0 size in bytes, 1 number of the element, 2 as Lean has it, 4 the element, 3 the sum. -/
def foldBody (e : Exp .i64) : Stmt :=
  .seq (.load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3))) (.seq (set 4 (lshr (v64 2) 1)) (set 3 (v64 3 + e)))

def foldK (name : String) (e : Exp .i64) (i : Nat) : K where
  name := name
  params := [.bytes]
  body := .for_ 1 (c64 0) (lshr (v64 0) 3) (c64 1) (foldBody e)
  out := .word .i64 (v64 3 + c64 i)

/-- The word at place `i`. -/
def boxedAt (b : ByteArray) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (readLE b (8 * i) 8)

/-- The sum after `k` elements, by one round after the other. -/
def summed (g : BitVec 64 → BitVec 64) (b : ByteArray) (k : Nat) : BitVec 64 :=
  (List.range k).foldl (fun a i => a + g (boxedAt b i >>> 1)) 0

theorem fold_run {name : String} {e : Exp .i64} {g : BitVec 64 → BitVec 64} (he : ∀ env : Env, e.eval env = g (env.get (.i64, 4))) (i : Nat)
    {b : ByteArray} (hb : b.size < 2 ^ 64) : (foldK name e i).inBounds [.bytes b] = true ∧
      (foldK name e i).denote [.bytes b] = .word .i64 (summed g b (b.size / 8) + BitVec.ofNat 64 i) := by
  let inp := inputBuf [.bytes b]
  let s : LeanNative.Loop.St := { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩] }
  have h0 : inp 0 = b := rfl
  have hi : (lshr (v64 0) 3).eval s.vars = BitVec.ofNat 64 (0 + b.size / 8 * 1) := by
    show BitVec.ofNat 64 b.size >>> 3 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  let P : Nat → LeanNative.Loop.St → Prop := fun k t => t.ok = true ∧ t.vars.get (.i64, 3) = summed g b k
  have main : P (b.size / 8) ((foldK name e i).run [.bytes b]) := by
    show P _ ((Stmt.for_ 1 (c64 0) (lshr (v64 0) 3) (c64 1) (foldBody e)).exec inp s)
    rw [for_exec (l := 0) (n := b.size / 8) (d := 1) rfl hi rfl (by omega) (by omega) rfl]
    have := loop_inv (f := fun i t => (foldBody e).exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 1) P
      (b.size / 8) 0 s 0 ⟨rfl, rfl⟩ fun j t hj ht => by
      rw [show 0 + j * 1 = j by omega, show 0 + j = j by omega] at *
      let t1 := t.setVar (.i64, 1) (BitVec.ofNat 64 j)
      have g1 : t1.vars.get (.i64, 1) = BitVec.ofNat 64 j := get_setVar _ _ _
      have ho : (Exp.bin .shl (v64 1) (c64 3)).eval t1.vars = BitVec.ofNat 64 (8 * j) := by
        show (show BitVec 64 from t1.vars.get (.i64, 1)) <<< 3 = _
        rw [g1]; exact shift3 j
      have ok := load64_ok (x := 2) h0 ho hj hb ht.1
      let t2 := (Stmt.load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3))).exec inp t1
      have g2 : t2.vars.get (.i64, 2) = boxedAt b j := by
        refine (Env.get_set_same _ _ _).trans ?_
        rw [at_ ho (by omega)]; rfl
      have g3 : t2.vars.get (.i64, 3) = summed g b j :=
        (Env.get_set_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans ht.2)
      let t3 := (set 4 (lshr (v64 2) 1)).exec inp t2
      have g4 : t3.vars.get (.i64, 4) = boxedAt b j >>> 1 := by
        refine (get_setVar _ _ _).trans ?_
        show (show BitVec 64 from t2.vars.get (.i64, 2)) >>> 1 = _
        rw [g2]
      have g5 : t3.vars.get (.i64, 3) = summed g b j := (get_setVar_ne _ _ (by decide)).trans g3
      refine ⟨ok, (get_setVar t3 (.i64, 3) _).trans ?_⟩
      show BitVec.add (t3.vars.get (.i64, 3)) (e.eval t3.vars) = _
      rw [g5, he, g4, summed, summed, List.range_succ, List.foldl_append]; rfl
    rw [Nat.zero_add] at this
    exact ⟨this.1, (get_setVar_ne _ _ (by decide)).trans this.2⟩
  refine ⟨main.1, ?_⟩
  show Res.word .i64 (BitVec.add (((foldK name e i).run [.bytes b]).vars.get (.i64, 3)) _) = _
  rw [main.2]; rfl

/-! ## The plan and its rule -/

/-- The body as the kernel has it, for elements of `n` bits. -/
def foldTerm (n : Nat) (g : Term 64 .word) : Term 64 .word := g.simp.thin (2 ^ n - 1)

def foldExp (n : Nat) (g : Term 64 .word) : Exp .i64 := (foldTerm n g).flat (v64 4)

/-- Whether a sum may be worth it one word at a time, and with four vectors in a round. Measured (`test/buildexe/kinds.py`): the ordinary
code of a long body shares divisions and jumps over what is not needed; and what is left after the rounds is done one word at a time. -/
def shortBody (n : Nat) (g : Term 64 .word) : Bool := (foldTerm n g).ops ≤ 8

/-- The plan for `total g i` with elements of `n` bits, with the choice `v` of the vectors. -/
def foldPlan (name : String) (n : Nat) (g : Term 64 .word) (i : Nat) (v : Nat × Nat) : Plan where
  name := name
  guard := []
  base := foldK name (foldExp n g) i
  needs := if shortBody n g then [.sse2, .cmov] else [.sse2, .cmov, .avx512f, .avx512dq]
  fast := some (X86Lower.vectors v.1 v.2 (foldK name (foldExp n g) i), [.sse2, .cmov, .avx512f, .avx512dq])

theorem foldExp_eval (n : Nat) (g : Term 64 .word) (env : Env) : (foldExp n g).eval env = (foldTerm n g).den (env.get (.i64, 4)) :=
  Term.flat_eval env (v64 4) (foldTerm n g)

def foldRule (name : String) (n : Nat) (g : Term 64 .word) (i : Nat) (v : Nat × Nat) : Rule where
  toPlan := foldPlan name n g i v
  bounds h _ := by
    obtain ⟨b, rfl, hb⟩ := typed_bytes h
    exact (fold_run (g := (foldTerm n g).den) (foldExp_eval n g) i hb).1
  same k fs hk := by
    have e := vectors_same v.1 v.2 (foldK name (foldExp n g) i)
    simp only [foldPlan, Option.some.injEq, Prod.mk.injEq] at hk
    rw [← hk.1]
    refine ⟨e.1, e.2.1, fun h _ => e.2.2 ?_⟩
    obtain ⟨b, rfl, hb⟩ := typed_bytes h
    exact (fold_run (g := (foldTerm n g).den) (foldExp_eval n g) i hb).1

end Entry
