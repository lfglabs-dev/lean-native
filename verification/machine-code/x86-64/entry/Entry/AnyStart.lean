import Entry.Guard
import X86Lower.Main

/-!
# Code that does not clear the output buffer

`comp_runs` of the loop compiler asks that the start contents of the buffer have no influence on the final contents.
`comp_runs_any` does not: the program starts from what the memory holds, and the result is the one that it has from there.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.Mach

variable {W : Nat} {rd wr : BitVec 64 → Prop} {A : Nat → BitVec 64} {m : FlatMem}

theorem comp_runs_any {k : K} (hk : sup W k = true) {xs : List Arg} (zs : Live VR) {size : Exp .i64} (ho' : k.out = .into size)
    {post : Res → Prop} (hp : Meets true k xs post)
    (hz : ∀ r ∈ zs, ∀ p, r ≠ (false, .arg p)) (ha : Args rd wr A m 0 k.params xs)
    (ho : Mach.Span wr (A (argCount k.params)) (k.outSize xs).toNat) :
    ∃ t' : VSt W, Runs rd wr (comp W zs k true) ⟨initX A, fun _ => 0, m⟩ t' ∧
      ∃ b, b.size = (k.outSize xs).toNat ∧ post (.buf b) ∧ Result (A (argCount k.params)) (t'.x .res) t'.m (.buf b) := by
  have hb := hp.bounds
  simp only [sup, Bool.and_eq_true] at hk
  obtain ⟨⟨hps, hs⟩, hout⟩ := hk
  have r0 := zero_runs (W := W) (rd := rd) (wr := wr) zs ⟨initX A, fun _ => 0, m⟩ fun r hr => by
    obtain ⟨f, r⟩ := r
    refine ⟨fun h => ?_, fun _ => rfl⟩
    cases h
    cases r with
    | arg p => exact absurd rfl (hz _ hr p)
    | _ => rfl
  obtain ⟨t, r1, hm, hA, hr, _, hi⟩ := entry_runs (W := W) ha 0 [] ⟨initX A, fun _ => 0, m⟩ hps (fun _ => rfl) rfl
    ⟨fun w i _ => by simp [initX, nm, Env.get, Ty.zero], fun n w i => (rep_zero n w).symm⟩
  have hl : ∀ i, (fun _ => 0 : Lv) i ≤ 0 := fun _ => Nat.le_refl _
  have hb' := (exec_later (inputBuf xs) k.body (k.start xs)).1 hb
  subst hm
  have hsz : k.outSize xs = size.eval (initVars 0 k.params xs []).1 := by
    simp only [K.outSize, ho']; rfl
  have hst : k.start xs = St.lend
      { vars := (initVars 0 k.params xs []).1
        ok := (initVars 0 k.params xs []).2 } 0 (k.outSize xs).toNat := by
    simp only [K.start, ho', hsz]; rfl
  generalize hn : (k.outSize xs).toNat = n at ho hst
  have hn' : n < 2 ^ 63 := by
    rw [hst] at hb'
    simp only [St.lend, Bool.and_eq_true, decide_eq_true_eq] at hb'; exact hb'.2
  have r1' := runs_append r1 (runs_one (rd := rd) (wr := wr)
    (i := .set .out (.opd (.reg (.arg (argCount k.params))))) trivial)
  have hout' : (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).x .out =
      A (argCount k.params) := by simp only [Instr.exec, upd_same, Rhs.eval, Opd.eval_reg, hA]
  have hfr : ∀ r, r ≠ VR.out →
      (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).x r = t.x r :=
    fun r h => upd_ne _ _ h
  have hmem : (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).m = t.m := rfl
  have hvec : (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).v = t.v := rfl
  generalize Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params))))) = t1 at *
  have hz0 : (k.start xs).bufs.get 0 = zeros n := by rw [hst]; exact Bufs.get_put_same _ _ _
  obtain ⟨o, e⟩ := hp.start rfl (bytesAt t.m (A (argCount k.params)) n) (by rw [hz0, size_zeros, size_bytesAt])
  have hs1 : ({ k.start xs with bufs := Bufs.put #[] 0 (bytesAt t.m (A (argCount k.params)) n) } : St).bufs.get 0 =
      bytesAt t.m (A (argCount k.params)) n := Bufs.get_put_same _ _ _
  obtain ⟨w, r3, _, hm3, k3⟩ := compStmt_sound k.body hs (fun _ => 0) 0 hl _ t1
    ⟨fun w i hw => ((hfr _ (by simp [nm])).trans (hr.x w i hw)).trans (by rw [hst]; rfl),
      fun n w i => ((congrFun hvec _).trans (hr.v n w i)).trans (by rw [hst]; rfl)⟩
    (inputs_sim (fun i b h => by rw [hmem, hfr _ (by simp)]; exact hi i b h)
      (by rw [hmem, hout', hs1]; exact holds_bytesAt _ _ _) (by rw [hout', hs1, size_bytesAt]; exact ho)
      (by rw [hs1, size_bytesAt]; omega)) o
  have hw : w.x .out = A (argCount k.params) := (k3 _ (not_own_out _ _)).trans hout'
  simp only [comp, ho', ite_true]
  refine ⟨_, .seq (Runs.block _ _ _ _ _ r0 r1') (.seq r3 (.ins trivial)), _, ?_, e, ?_⟩
  · rw [exec_size, hs1, size_bytesAt]
  · simp only [Result, Instr.exec, upd_same, Rhs.eval, Opd.eval_reg]
    exact ⟨hw, hw ▸ hm3.out⟩

/-- `comp_runs`, or `comp_runs_any` if that is allowed. -/
theorem comp_meets {any : Bool} {k : K} (hk : sup W k = true) {xs : List Arg} (zs : Live VR) {keep : Bool}
    (full : keep = true → any = true ∨ fills k = true) {post : Res → Prop} (hp : Meets any k xs post)
    (hz : ∀ r ∈ zs, ∀ p, r ≠ (false, .arg p)) (ha : Args rd wr A m 0 k.params xs)
    (ho : Mach.Span wr (A (argCount k.params)) (k.outSize xs).toNat) :
    ∃ t' : VSt W, Runs rd wr (comp W zs k keep) ⟨initX A, fun _ => 0, m⟩ t' ∧
      ∃ r, (∀ b, r = .buf b → b.size = (k.outSize xs).toNat) ∧ post r ∧
        Result (A (argCount k.params)) (t'.x .res) t'.m r := by
  have classic (full : keep = true → AnyStart k xs) := comp_runs hk zs full hz hp.bounds ha ho
  have size : ∀ b, k.denote xs = .buf b → b.size = (k.outSize xs).toNat := fun b h => X86Lower.denote_size hk h
  by_cases h : any = true ∧ keep = true
  · obtain ⟨rfl, rfl⟩ := h
    cases ho' : k.out with
    | into size =>
      obtain ⟨t, r, b, s, p, q⟩ := comp_runs_any hk zs ho' hp hz ha ho
      exact ⟨t, r, .buf b, fun _ e => by cases e; exact s, p, q⟩
    | word w e =>
      have : comp W zs k true = comp W zs k false := by simp only [comp, ho']
      obtain ⟨t, r, q⟩ := comp_runs hk zs (keep := false) nofun hz hp.bounds ha ho
      exact ⟨t, this ▸ r, _, size, hp.denote, q⟩
    | buf _ => simp only [sup, ho'] at hk; simp at hk
  · obtain ⟨t, r, q⟩ := classic fun e => by
      rcases full e with a | f
      · exact absurd ⟨a, e⟩ h
      · exact fills_sound f hp.bounds
    exact ⟨t, r, _, size, hp.denote, q⟩

end Entry
