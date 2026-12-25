import X86Lower.OpProof

/-!
# One operation

`ins i` does on the machine what `i.exec` does on registers and flat memory.
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {C : Ctx} {D : List Nat} {t t' : MSt Nat} {s u v : St} {is js : Items}

/-- The vector register `n < 16`. -/
def V (n : Nat) : VReg := BitVec.ofNat 5 (16 + n)

/-- The machine holds the registers and the memory of `t`. -/
structure Sim (C : Ctx) (t : MSt Nat) (s : St) : Prop where
  x : ∀ n, n < 12 → rg s n = t.x n
  v : ∀ n, n < 16 → (s.vec.get (V n)).setWidth 128 = t.v n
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

theorem Keep.stay {K : List Gpr} (h : Keep K [] s u) (hK : ∀ g ∈ K, g ∈ scr ∨ g ∈ D.map R) : Stay D s u where
  gpr g a b := h.gpr g fun m => (hK g m).elim a b
  vec v _ := h.vec v (by simp)
  clean v _ := .inl (h.vec v (by simp))
  df := h.df

theorem Sim.ov (h : Sim C t s) {o : Opd Nat} (ho : okO o = true) : ov s o = o.eval t := by
  cases o with
  | imm v => rfl
  | reg n => exact h.x n (of_decide_eq_true ho)

/-- Scratch registers do not matter. -/
theorem Sim.keep {K : List Gpr} (h : Sim C t s) (k : Keep K [] s u) (hK : ∀ g ∈ K, g ∈ scr) : Sim C t u where
  x n hn := (k.rg hK n).trans (h.x n hn)
  v n hn := by rw [k.vec _ (by simp)]; exact h.v n hn
  m := by rw [k.mem]; exact h.m

theorem Sim.cond (h : Sim C t s) {c : Mach.Cond Nat} (hc : okC c = true) :
    c.op.eval (X86Lower.ov s c.a) (X86Lower.ov s c.b) = c.eval t := by
  simp only [okC, Bool.and_eq_true] at hc
  rw [h.ov hc.1, h.ov hc.2]; rfl

theorem rhs_sets {d : Nat} {r : Rhs Nat} (hd : d < 12) (hr : okR r = true) (hs : Sim C t s) (ho : r.Ok C.rd C.wr t) :
    Sets C (ins (.set d r)) s (may d) fun u => rg u d = r.eval t := by
  cases r with
  | opd a =>
    refine (put_sets _).imp (by simp) fun u _ hu => ?_
    rw [Rhs.eval, ← hs.ov hr]; exact hu.2
  | bin op a b =>
    simp only [okR, Bool.and_eq_true] at hr
    rw [Rhs.eval, ← hs.ov hr.1, ← hs.ov hr.2]
    exact bin_sets hd hr.1 hr.2
  | ext sg w a =>
    simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at hr
    rw [Rhs.eval, ← hs.ov hr.2]
    exact extW_sets hr.1
  | cset c =>
    refine (cmp_sets c).after (by simp) fun u hu h => ?_
    refine (choose_sets hd rfl (by rw [h.1, h.2])).imp (fun _ h => h) fun w _ hw => ?_
    rw [hw, h.1, hs.cond hr, Rhs.eval]
    cases c.eval t <;> rfl
  | csel c a b =>
    simp only [okR, Bool.and_eq_true] at hr
    refine (cmp_sets c).after (by simp) fun u hu h => ?_
    refine (choose_sets hd hr.1.2 (by rw [h.1, h.2])).imp (fun _ h => h) fun w _ hw => ?_
    have hK : ∀ g ∈ [Gpr.rax, .rcx], g ∈ scr := by simp
    rw [hw, h.1, hs.cond hr.1.1, Rhs.eval, hu.ov hK, hu.ov hK, hs.ov hr.1.2, hs.ov hr.2]
  | pop a =>
    rw [Rhs.eval, ← hs.ov hr]
    exact pop_sets
  | lane k i a => cases hr
  | load w b o =>
    simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine (address_sets o).after (by simp) fun u ku ⟨b', x, d', e, hu⟩ => ?_
    have ha : rg s b + X86Lower.ov s o = t.x b + o.eval t := by rw [hs.x b hr.1.2, hs.ov hr.2]
    rw [ha] at hu
    rw [e]
    refine Do.one fun g => (load_ex hr.1.1 (by rw [hu]; exact ho) g).mono fun w kw => ⟨kw.1.weaken (by simp) (by simp), ?_⟩
    refine kw.2.1.trans ?_
    rw [hu, ku.mem, ← hs.m]; rfl

theorem ins_do {i : Mach.Instr Nat} (hi : okI D i = true) (hs : Sim C t s) (ho : i.Ok C.rd C.wr t) :
    Do C (ins i) s fun u => Sim C (i.exec t) u ∧ Stay D s u := by
  cases i with
  | set d r =>
    simp only [okI, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hi
    refine (rhs_sets hi.1.1 hi.2 hs ho).mono fun u ⟨h2, h3⟩ => ⟨⟨fun n hn => ?_, fun n hn => ?_, ?_⟩, h2.stay ?_⟩
    · by_cases e : n = d
      · subst e; exact h3.trans (Mach.upd_same t.x n _).symm
      · refine Eq.trans ?_ (Mach.upd_ne t.x _ e).symm
        rw [← hs.x n hn]
        refine h2.gpr _ ?_
        intro m
        rcases List.mem_cons.1 m with e' | m
        · exact e (R_inj hn hi.1.1 e')
        · exact R_scr n m
    · rw [h2.vec _ (by simp)]; exact hs.v n hn
    · rw [h2.mem]; exact hs.m
    · intro g m
      rcases List.mem_cons.1 m with e | m
      · exact .inr (e ▸ List.mem_map_of_mem hi.1.2)
      · exact .inl m
  | store w b o a =>
    simp only [okI, Bool.and_eq_true, decide_eq_true_eq] at hi
    refine Do.append (reg_sets (g := .rax) a) fun u ⟨ku, _, hu⟩ => ?_
    refine Do.append (address_sets o) fun v ⟨kv, b', x, d', e, hv⟩ => ?_
    have ha : rg u b + X86Lower.ov u o = t.x b + o.eval t := by
      rw [ku.rg (one_scr (by simp)), ku.ov (one_scr (by simp)), hs.x b hi.1.1.2, hs.ov hi.1.2]
    rw [ha] at hv
    rw [e]
    have hw : v.gpr.get (reg .rax a).2 = a.eval t := by
      rw [reg_keep (by simp) (by simp) kv, hu, hs.ov hi.2]
    refine Do.one fun g => (store_ex hi.1.1.1 (by rw [hv]; exact ho) g).mono fun w ⟨h1, h2, h3, h4⟩ => ?_
    have k := (ku.weaken (hs := scr) (by simp) (by simp)).trans (kv.weaken (hs := scr) (ws := []) (by simp) (by simp))
    refine ⟨⟨fun n hn => ?_, fun n hn => ?_, ?_⟩, ⟨fun g m _ => ?_, fun v _ => ?_, fun v _ => .inl ?_, ?_⟩⟩
    · rw [rg, h1]; exact (k.rg (fun _ h => h) n).trans (hs.x n hn)
    · rw [h2, k.vec _ (by simp)]; exact hs.v n hn
    · rw [h4, hv, hw, k.mem, ← hs.m]; rfl
    · rw [h1]; exact k.gpr g m
    · rw [h2]; exact k.vec v (by simp)
    · rw [h2]; exact k.vec v (by simp)
    · rw [h3]; exact k.df
  | vset d r => cases hi
  | vstore b o a => cases hi

end X86Lower
