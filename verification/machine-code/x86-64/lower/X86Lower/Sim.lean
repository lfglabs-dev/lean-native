import X86Lower.OpProof

/-!
# The relation between the machine and `Mach`
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {C : Ctx} {D : List Nat} {W : Nat} {t t' : MSt W Nat} {s u v : St} {is js : Items}

/-- The machine holds the registers and the memory of `t`. -/
structure Sim {W : Nat} (C : Ctx) (t : MSt W Nat) (s : St) : Prop where
  x : ∀ n, n < 12 → rg s n = t.x n
  v : ∀ n, n < 15 → (s.vec.get (V n)).setWidth W = t.v n
  m : t.m = C.flat s.mem

/-- What code with the word registers `D` leaves as it is. XMM0 to XMM5 hold saved registers. -/
structure Stay (D : List Nat) (s u : St) : Prop where
  gpr : ∀ g, g ∉ scr → g ∉ D.map R → u.gpr.get g = s.gpr.get g
  vec : ∀ v : VReg, v.toNat < 6 → u.vec.get v = s.vec.get v
  clean : ∀ v : VReg, v.toNat < 16 → u.vec.get v = s.vec.get v ∨ (u.vec.get v).extractLsb' 128 384 = 0
  df : u.flags.df = s.flags.df

theorem Stay.refl (s : St) : Stay D s s := ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => .inl rfl, rfl⟩

theorem Stay.trans (h : Stay D s u) (k : Stay D u v) : Stay D s v where
  gpr g a b := (k.gpr g a b).trans (h.gpr g a b)
  vec w a := (k.vec w a).trans (h.vec w a)
  clean w a := by
    rcases k.clean w a with e | e
    · rw [e]; exact h.clean w a
    · exact .inr e
  df := k.df.trans h.df

theorem Keep.stay {K : List Gpr} {vs : List VReg} (h : Keep K vs s u) (hK : ∀ g ∈ K, g ∈ scr ∨ g ∈ D.map R)
    (hv : ∀ v ∈ vs, 16 ≤ v.toNat) : Stay D s u where
  gpr g a b := h.gpr g fun m => (hK g m).elim a b
  vec v l := h.vec v fun m => by have := hv v m; omega
  clean v l := .inl (h.vec v fun m => by have := hv v m; omega)
  df := h.df

theorem Sim.ov (h : Sim C t s) {o : Opd Nat} (ho : okO o = true) : ov s o = o.eval t := by
  cases o with
  | imm v => rfl
  | reg n => exact h.x n (of_decide_eq_true ho)

theorem Sim.off (h : Sim C t s) {o : Off Nat} (ho : okF o = true) : off s o = o.eval t := by
  cases o with
  | opd a => exact h.ov ho
  | idx i k d =>
    simp only [okF, Bool.and_eq_true, decide_eq_true_eq] at ho
    exact congrArg (fun z : BitVec 64 => (z <<< k) + d) (h.x i ho.1.1)

theorem V_toNat {n : Nat} (h : n < 16) : (V n).toNat = 16 + n := Nat.mod_eq_of_lt (by omega)

theorem V_ne {n m : Nat} (hn : n < 16) (hm : m < 16) (h : n ≠ m) : V n ≠ V m := fun e => by
  have := congrArg Bits.toNat e
  rw [V_toNat hn, V_toNat hm] at this; omega

/-- Scratch registers do not matter. -/
theorem Sim.keep {K : List Gpr} (h : Sim C t s) (k : Keep K [] s u) (hK : ∀ g ∈ K, g ∈ scr) : Sim C t u where
  x n hn := (k.rg hK n).trans (h.x n hn)
  v n hn := by rw [k.vec _ (by simp)]; exact h.v n hn
  m := by rw [k.mem]; exact h.m

theorem Sim.cond (h : Sim C t s) {c : Mach.Cond Nat} (hc : okC c = true) :
    c.op.eval (X86Lower.ov s c.a) (X86Lower.ov s c.b) = c.eval t := by
  simp only [okC, Bool.and_eq_true] at hc
  rw [h.ov hc.1, h.ov hc.2]; rfl

/-- When `both` takes two instructions, and what it makes of them. -/
theorem both_is {L : Option Length} {a b : Mach.Code Nat} {is : Items} (h : both L a b = some is) : ∃ L', L = some L' ∧
    ∃ d r n q m c, a = .ins (.set d r) ∧ b = .ins (.vset n q) ∧ counts r = some m ∧ packs q = some (m, c) ∧ is = together L' m d n c := by
  unfold both at h
  split at h
  · split at h
    · split at h
      · rename_i e1 e2 e
        subst e
        cases h
        exact ⟨_, rfl, _, _, _, _, _, _, rfl, rfl, e1, e2, rfl⟩
      · cases h
    · cases h
  · cases h

end X86Lower
