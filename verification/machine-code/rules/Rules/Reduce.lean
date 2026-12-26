import Rules.Fold
import Rules.Join

/-!
# One loop for every minimum, maximum, and fold of bits over an array

`joinK`: for every operation of `Join` and every body `g` on 64 bits, a kernel that joins `g` of all elements to `i`.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

def Join.exp : Join → Exp .i64 → Exp .i64 → Exp .i64
  | .xor, a, b => .bin .xor a b
  | .and, a, b => .bin .and_ a b
  | .or, a, b => .bin .or_ a b
  | .min, a, b => .sel (.cmp .ult a b) a b
  | .max, a, b => .sel (.cmp .ult a b) b a

theorem Join.exp_eval (op : Join) (a b : Exp .i64) (env : Env) : (op.exp a b).eval env = op.den (a.eval env) (b.eval env) := by
  cases op with
  | xor | and | or => rfl
  | min | max => exact sel_eval rfl

/-- 64-bit variables: 0 size in bytes, 1 number of the element, 2 as Lean has it, 4 the element and then what the body makes of it,
3 the result so far, 10 end of the whole blocks, 5 the result of the blocks. -/
def joinBody (op : Join) (e : Exp .i64) : Stmt := block [
  .load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3)),
  set 4 (lshr (v64 2) 1), set 4 e, set 3 (op.exp (v64 3) (v64 4))]

def joinK (name : String) (op : Join) (e : Exp .i64) (i : Nat) : K where
  name := name
  params := [.bytes]
  body := block [set 3 (c64 i), .for_ 1 (c64 0) (lshr (v64 0) 3) (c64 1) (joinBody op e)]
  out := .word .i64 (v64 3)

/-- The result after `k` elements. -/
def met (op : Join) (g : BitVec 64 → BitVec 64) (i : Nat) (b : ByteArray) (k : Nat) : BitVec 64 :=
  (List.range k).foldl (fun a j => op.den a (g (boxedAt b j >>> 1))) (BitVec.ofNat 64 i)

variable {op : Join} {g : BitVec 64 → BitVec 64} {i : Nat} {b : ByteArray} {inp : Nat → ByteArray} {s : St} {e : Exp .i64}

theorem met_succ (k : Nat) : met op g i b (k + 1) = op.den (met op g i b k) (g (boxedAt b k >>> 1)) := by
  rw [met, List.range_succ, List.foldl_append]; rfl

structure Met (op : Join) (g : BitVec 64 → BitVec 64) (i : Nat) (b : ByteArray) (k : Nat) (s : St) : Prop where
  ok : s.ok = true
  v0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size
  v3 : s.vars.get (.i64, 3) = met op g i b k

theorem offset {k : Nat} (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 k) : (Exp.bin .shl (v64 1) (c64 3)).eval s.vars = BitVec.ofNat 64 (8 * k) := by
  show (show BitVec 64 from s.vars.get (.i64, 1)) <<< 3 = _
  rw [h1]; exact shift3 k

theorem joinBody_inv (he : ∀ env : Env, e.eval env = g (env.get (.i64, 4))) (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {k : Nat}
    (hk : k < b.size / 8) (h : Met op g i b k s) (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 k) :
    Met op g i b (k + 1) ((joinBody op e).exec inp s) := by
  have ho := offset h1
  let s1 := (Stmt.load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3))).exec inp s
  have ok : s1.ok = true := load64_ok (x := 2) h0 ho hk hb h.ok
  have g2 : s1.vars.get (.i64, 2) = boxedAt b k := by
    refine (Env.get_set_same _ _ _).trans ?_
    rw [at_ ho (by omega)]; exact congrArg (fun c => BitVec.ofNat 64 (readLE c (8 * k) 8)) h0
  have g3 : s1.vars.get (.i64, 3) = met op g i b k := (Env.get_set_ne _ _ (by decide)).trans h.v3
  have g0 : s1.vars.get (.i64, 0) = BitVec.ofNat 64 b.size := (Env.get_set_ne _ _ (by decide)).trans h.v0
  let s2 := s1.setVar (.i64, 4) (boxedAt b k >>> 1)
  have x2 : (set 4 (lshr (v64 2) 1)).exec inp s1 = s2 := by
    show s1.setVar (.i64, 4) ((show BitVec 64 from s1.vars.get (.i64, 2)) >>> 1) = _
    rw [g2]
  let s3 := s2.setVar (.i64, 4) (g (boxedAt b k >>> 1))
  have x3 : (set 4 e).exec inp s2 = s3 := by
    show s2.setVar (.i64, 4) (e.eval s2.vars) = _
    rw [he]; exact congrArg (fun a => s2.setVar (.i64, 4) (g a)) (get_setVar _ _ _)
  have keep : ∀ v : Var, v ≠ (.i64, 4) → s3.vars.get v = s1.vars.get v := fun v hv => (get_setVar_ne _ _ hv).trans (get_setVar_ne _ _ hv)
  have : (joinBody op e).exec inp s = s3.setVar (.i64, 3) (met op g i b (k + 1)) := by
    show (set 3 (op.exp (v64 3) (v64 4))).exec inp ((set 4 e).exec inp ((set 4 (lshr (v64 2) 1)).exec inp s1)) = _
    rw [x2, x3, met_succ]
    show s3.setVar (.i64, 3) ((op.exp (v64 3) (v64 4)).eval s3.vars) = _
    rw [op.exp_eval]
    show s3.setVar (.i64, 3) (op.den (s3.vars.get (.i64, 3)) (s3.vars.get (.i64, 4))) = _
    have g4 : s3.vars.get (.i64, 4) = g (boxedAt b k >>> 1) := get_setVar _ _ _
    rw [show s3.vars.get (.i64, 3) = met op g i b k from (keep _ (by decide)).trans g3, g4]; rfl
  rw [this]
  exact ⟨ok, (get_setVar_ne _ _ (by decide)).trans ((keep _ (by decide)).trans g0), get_setVar _ _ _⟩

theorem count8 (hb : b.size < 2 ^ 64) (h : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size) :
    (lshr (v64 0) 3).eval s.vars = BitVec.ofNat 64 (b.size / 8) := by
  show (show BitVec 64 from s.vars.get (.i64, 0)) >>> 3 = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The loop over the elements from `k` on. -/
theorem join_words (he : ∀ env : Env, e.eval env = g (env.get (.i64, 4))) (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {lo : Exp .i64} {k : Nat}
    (hk : k ≤ b.size / 8) (hlo : lo.eval s.vars = BitVec.ofNat 64 k) (h : Met op g i b k s) :
    Met op g i b (b.size / 8) ((Stmt.for_ 1 lo (lshr (v64 0) 3) (c64 1) (joinBody op e)).exec inp s) := by
  rw [for_exec (l := k) (n := b.size / 8 - k) (d := 1) hlo ((count8 hb h.v0).trans (by congr 1; omega)) rfl (by omega) (by omega) h.ok]
  have := loop_inv (f := fun i t => (joinBody op e).exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 1) (Met op g i b)
    (b.size / 8 - k) k s k h fun j t hj ht =>
      joinBody_inv he h0 hb (by omega) ⟨ht.ok, (get_setVar_ne _ _ (by decide)).trans ht.v0, (get_setVar_ne _ _ (by decide)).trans ht.v3⟩
        ((get_setVar _ _ _).trans (by congr 1; omega))
  rw [show k + (b.size / 8 - k) = b.size / 8 by omega] at this
  exact ⟨this.ok, (get_setVar_ne _ _ (by decide)).trans this.v0, (get_setVar_ne _ _ (by decide)).trans this.v3⟩

theorem run_word {k : K} {x : Exp .i64} {xs : List Arg} {u : St} {r : BitVec 64} (ho : k.out = .word .i64 x)
    (hr : k.run xs = u) (hu : u.ok = true ∧ x.eval u.vars = r) : k.inBounds xs = true ∧ k.denote xs = .word .i64 r := by
  refine ⟨(congrArg St.ok hr).trans hu.1, ?_⟩
  rw [K.denote, ho, hr, ← hu.2]

theorem join_base {name : String} (he : ∀ env : Env, e.eval env = g (env.get (.i64, 4))) (hb : b.size < 2 ^ 64) :
    (joinK name op e i).inBounds [.bytes b] = true ∧ (joinK name op e i).denote [.bytes b] = .word .i64 (met op g i b (b.size / 8)) := by
  have := join_words (op := op) (i := i) (inp := inputBuf [.bytes b]) (lo := c64 0) (k := 0) he rfl hb (Nat.zero_le _) rfl
    (s := (set 3 (c64 i)).exec (inputBuf [.bytes b]) { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩] }) ⟨rfl, rfl, rfl⟩
  exact run_word rfl rfl ⟨this.ok, this.v3⟩

theorem met_add (n k : Nat) :
    met op g i b (n + k) = (List.range k).foldl (fun a j => op.den a (g (boxedAt b (n + j) >>> 1))) (met op g i b n) := by
  unfold met
  rw [List.range_add, List.foldl_append, List.foldl_map]

end Entry
