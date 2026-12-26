import Rules.Words

/-!
# Loops of the language of `K`, step by step

Short names for programs, in the namespace `Entry.Loops`, and what a loop, an assignment and a load of a word of 8 bytes do. No CPU is named.
-/

namespace Entry.Loops

open LeanNative.Backend.TargetIR LeanNative.Loop

def v64 (i : Nat) : Exp .i64 := .var i
def c64 (n : Nat) : Exp .i64 := .lit (BitVec.ofNat 64 n)
def block : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (block ss)
def set (x : Nat) (e : Exp .i64) : Stmt := .set .i64 x e

scoped instance : Add (Exp .i64) := ⟨.bin .add⟩
scoped instance : Sub (Exp .i64) := ⟨.bin .sub⟩
scoped instance : Mul (Exp .i64) := ⟨.bin .mul⟩
def lshr (a : Exp .i64) (k : Nat) : Exp .i64 := .bin .lshr a (c64 k)

variable {b : ByteArray} {inp : Nat → ByteArray} {s : St}

theorem get_setVar_ne (s : St) {v u : Var} (a : v.1.Val) (h : u ≠ v) : (s.setVar v a).vars.get u = s.vars.get u :=
  Env.get_set_ne _ _ h

theorem get_setVar (s : St) (v : Var) (a : v.1.Val) : (s.setVar v a).vars.get v = a := Env.get_set_same _ _ _

theorem small {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem at_ {e : Exp .i64} {n : Nat} (h : e.eval s.vars = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (e.eval s.vars).toNat = n := (congrArg BitVec.toNat h).trans (small hn)

theorem sel_eval {env : Env} {w : IntWidth} {c : Exp .i1} {x y : Exp w} {t : Bool} (h : c.eval env = BitVec.ofBool t) :
    (Exp.sel c x y).eval env = if t then x.eval env else y.eval env := by
  simp only [Exp.eval, h]; cases t <;> rfl

theorem load64_ok {b : ByteArray} {inp : Nat → ByteArray} {s : St} {x : Nat} {off : Exp .i64} {i : Nat} (h0 : inp 0 = b)
    (ho : off.eval s.vars = BitVec.ofNat 64 (8 * i)) (hi : i < b.size / 8) (hb : b.size < 2 ^ 64) (hk : s.ok = true) :
    ((Stmt.load .i64 x (.inp 0) off).exec inp s).ok = true := by
  show (s.ok && decide ((off.eval s.vars).toNat + 8 ≤ (inp 0).size)) = true
  rw [hk, h0, at_ ho (by omega), decide_eq_true (by omega)]; rfl

theorem shift3 (i : Nat) : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

end Entry.Loops
