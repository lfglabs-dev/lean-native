import X86Lower.VecProof

/-!
# One operation

`ins i` does on the machine what `i.exec` does on registers and flat memory.
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {C : Ctx} {D : List Nat} {L : Option Length} {t t' : MSt (width L) Nat} {s u v : St} {is js : Items}

/-- Does the operation read a vector? -/
def ofVector : Rhs Nat → Bool
  | .lane .. | .count .. | .countOp .. => true
  | _ => false

theorem rhs_sets {d : Nat} {r : Rhs Nat} (hd : d < 12) (hv : ofVector r = false) (hr : okR L r = true) (hs : Sim C t s) (ho : r.Ok C.rd C.wr t) :
    Sets C (ins L (.set d r)) s (may d) fun u => rg u d = r.eval t := by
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
  | lane | count | countOp => cases hv
  | load w b o =>
    simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine (address_sets o hr.2).after (by simp) fun u ku ⟨b', x, d', e, hu⟩ => ?_
    have ha : rg s b + X86Lower.off s o = t.x b + o.eval t := by rw [hs.x b hr.1.2, hs.off hr.2]
    rw [ha] at hu
    rw [e]
    refine Do.one fun g => (load_ex hr.1.1 (by rw [hu]; exact ho) g).mono fun w kw => ⟨kw.1.weaken (by simp) (by simp), ?_⟩
    refine kw.2.1.trans ?_
    rw [hu, ku.mem, ← hs.m]; rfl

theorem rhs_do {d : Nat} {r : Rhs Nat} (hd : d < 12) (hA : L.isSome = true → Avx512 C.h) (hr : okR L r = true)
    (hs : Sim C t s) (ho : r.Ok C.rd C.wr t) :
    Do C (ins L (.set d r)) s fun u => Keep (may d) [T] s u ∧ rg u d = r.eval t := by
  cases hv : ofVector r with
  | false =>
    exact (rhs_sets hd hv hr hs ho).mono fun u ⟨a, b⟩ => ⟨a.weaken (fun _ h => h) (by simp), b⟩
  | true =>
  cases r with
  | lane k i a =>
    cases L with
    | none => cases hr
    | some L =>
      simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at hr
      exact lane_do (hA rfl) hr.1.1 hr.1.2 hr.2 hs
  | count k a =>
    cases L with
    | none => cases hr
    | some L =>
      simp only [okR, Bool.and_eq_true] at hr
      exact count_do (hA rfl) hr.1 hr.2 hs
  | countOp k op a b =>
    cases L with
    | none => cases hr
    | some L =>
      simp only [okR, Bool.and_eq_true] at hr
      exact countOp_do (hA rfl) hr.1.1 hr.1.2 hr.2 hs
  | _ => cases hv

/-- A word register is written. -/
theorem set_sim {d : Nat} {y : BitVec 64} (hd : d < 12) (hD : d ∈ D) (hs : Sim C t s) (h2 : Keep (may d) [T] s u) (h3 : rg u d = y) :
    Sim C { t with x := Mach.upd t.x d y } u ∧ Stay D s u := by
  refine ⟨⟨fun n hn => ?_, fun n hn => ?_, ?_⟩, h2.stay ?_ ?_⟩
  · by_cases e : n = d
    · subst e; exact h3.trans (Mach.upd_same t.x n _).symm
    · refine Eq.trans ?_ (Mach.upd_ne t.x _ e).symm
      rw [← hs.x n hn]
      refine h2.gpr _ ?_
      intro m
      rcases List.mem_cons.1 m with e' | m
      · exact e (R_inj hn hd e')
      · exact R_scr n m
  · rw [h2.vec _ (by simpa using V_ne (by omega) (by omega) (by omega))]; exact hs.v n hn
  · rw [h2.mem]; exact hs.m
  · intro g m
    rcases List.mem_cons.1 m with e | m
    · exact .inr (e ▸ List.mem_map_of_mem hD)
    · exact .inl m
  · intro v m
    rw [List.mem_singleton.1 m]; decide

/-- A vector register is written. -/
theorem vset_sim {L : Length} {t : MSt L.bits Nat} {d : Nat} {y : BitVec L.bits} (hd : d < 15) (hs : Sim C t s) (k : Keep scr [V d, T] s u)
    (e : (u.vec.get (V d)).setWidth L.bits = y) : Sim C { t with v := Mach.upd t.v d y } u ∧ Stay D s u := by
  refine ⟨⟨fun n hn => (k.rg (fun _ h => h) n).trans (hs.x n hn), fun n hn => ?_, by rw [k.mem]; exact hs.m⟩, k.stay (fun _ h => .inl h) ?_⟩
  · by_cases c : n = d
    · subst c; exact e.trans (Mach.upd_same t.v n _).symm
    · refine Eq.trans ?_ (Mach.upd_ne t.v _ c).symm
      rw [k.vec _ fun m => ?_]
      · exact hs.v n hn
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        exact m.elim (V_ne (by omega) (by omega) c) (V_ne (by omega) (by omega) (by omega))
  · intro v m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> rw [V_toNat (by omega)] <;> omega

theorem ins_do {i : Mach.Instr Nat} (hA : L.isSome = true → Avx512 C.h) (hi : okI L D i = true) (hs : Sim C t s) (ho : i.Ok C.rd C.wr t) :
    Do C (ins L i) s fun u => Sim C (i.exec t) u ∧ Stay D s u := by
  cases i with
  | set d r =>
    simp only [okI, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hi
    exact (rhs_do hi.1.1 hA hi.2 hs ho).mono fun u ⟨h2, h3⟩ => set_sim hi.1.1 hi.1.2 hs h2 h3
  | store w b o a =>
    simp only [okI, Bool.and_eq_true, decide_eq_true_eq] at hi
    refine Do.append (reg_sets (g := .rax) a) fun u ⟨ku, _, hu⟩ => ?_
    refine Do.append (address_sets o hi.1.2) fun v ⟨kv, b', x, d', e, hv⟩ => ?_
    have ha : rg u b + X86Lower.off u o = t.x b + o.eval t := by
      rw [ku.rg (one_scr (by simp)), ku.off (one_scr (by simp)), hs.x b hi.1.1.2, hs.off hi.1.2]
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
  | vset d r =>
    cases L with
    | none => cases hi
    | some L =>
      simp only [okI, okV, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact (vset_do (hA rfl) hi.1 hi.2 hs ho).mono fun u ⟨k, e⟩ => vset_sim hi.1 hs k e
  | vstore b o a =>
    cases L with
    | none => cases hi
    | some L =>
      simp only [okI, okV, Bool.and_eq_true, decide_eq_true_eq] at hi
      refine Do.append (address_sets o hi.1.2) fun v ⟨kv, b', x, d', e, hv⟩ => ?_
      have ha : rg s b + X86Lower.off s o = t.x b + o.eval t := by rw [hs.x b hi.1.1.2, hs.off hi.1.2]
      rw [ha] at hv
      rw [e]
      have hw : (v.vec.get (V a)).setWidth L.bits = t.v a := by rw [kv.vec _ (by simp)]; exact hs.v a hi.2
      refine Do.one fun g => (vstore_ex (hA rfl) (by rw [hv]; exact ho) g).mono fun w ⟨h1, h2, h3, h4⟩ => ?_
      have k := kv.weaken (hs := scr) (ws := []) (by simp) (by simp)
      refine ⟨⟨fun n hn => ?_, fun n hn => ?_, ?_⟩, ⟨fun g m _ => ?_, fun v _ => ?_, fun v _ => .inl ?_, ?_⟩⟩
      · rw [rg, h1]; exact (k.rg (fun _ h => h) n).trans (hs.x n hn)
      · rw [h2, k.vec _ (by simp)]; exact hs.v n hn
      · rw [h4, hv, hw, k.mem, ← hs.m]; rfl
      · rw [h1]; exact k.gpr g m
      · rw [h2]; exact k.vec v (by simp)
      · rw [h2]; exact k.vec v (by simp)
      · rw [h3]; exact k.df

theorem both_do {a b : Mach.Code Nat} (h : both L a b = some is) (hA : L.isSome = true → Avx512 C.h) (ha : fit L D a = true)
    (hb : fit L D b = true) (hs : Sim C t s) (h1 : Runs C.rd C.wr a t t') {w : MSt (width L) Nat} (h2 : Runs C.rd C.wr b t' w) :
    Do C is s fun u => Sim C w u ∧ Stay D s u := by
  obtain ⟨L, rfl, d, r, n, q, m, c, rfl, rfl, e1, e2, rfl⟩ := both_is h
  cases h1
  cases h2
  simp only [fit, okI, okV, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ha hb
  refine (together_do (n := n) (d := d) (hA rfl) e1 e2 ha.2 hb.2 hs).mono fun u ⟨v, ⟨k1, y1⟩, k2, y2⟩ => ?_
  obtain ⟨s1, z1⟩ := vset_sim (D := D) hb.1 hs k1 y1
  obtain ⟨s2, z2⟩ := set_sim (L := some L) ha.1.1 ha.1.2 s1 k2 y2
  have e : ∀ x, q.eval { t with x := x } = q.eval t := by cases q <;> first | (cases e2; done) | exact fun _ => rfl
  simp only [Mach.Instr.exec, e]
  exact ⟨s2, z1.trans z2⟩

end X86Lower
