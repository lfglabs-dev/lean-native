import LeanNative.Roadmap.Loop.Mach.Main
import LeanNative.Roadmap.Loop.Own

/-!
# Code for a caller's buffer of any content

`comp` writes zeros into the buffer before it runs the body. `compOn` leaves this out. Its code computes `K.denoteOn`: the
body runs on the bytes that the buffer has at the call.
-/

namespace LeanNative.Loop.Mach

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop

/-- As `comp` for a program with a caller's buffer, without the loop that clears it. Other programs have no code here. -/
def compOn (zs : Live VR) (k : K) : Code VR :=
  match k.out with
  | .into _ =>
    .seq (block (zs.map clean ++ (entry 0 0 k.params ++ [.set .out (.opd (.reg (.arg (argCount k.params))))])))
      (.seq (compStmt (fun _ => 0) 0 k.body) (.ins (.set .res (.opd (.reg .out)))))
  | _ => .skip

variable {rd wr : BitVec 64 → Prop} {A : Nat → BitVec 64} {m : FlatMem}

/-- The code runs on the bytes `b` that are in the buffer, if the body stays in bounds on them. -/
theorem compOn_runs {k : K} (hk : sup k = true) (hi : k.out.isInto = true) {xs : List Arg} (zs : Live VR)
    (hz : ∀ r ∈ zs, ∀ p, r ≠ (false, .arg p)) {n : Nat}
    (hb : (k.runOn xs (bytesAt m (A (argCount k.params)) n)).ok = true)
    (ha : Args rd wr A m 0 k.params xs) (ho : Span wr (A (argCount k.params)) n) :
    ∃ t', Runs rd wr (compOn zs k) ⟨initX A, fun _ => 0, m⟩ t' ∧
      Result (A (argCount k.params)) (t'.x .res) t'.m
        (.buf (k.denoteOn xs (bytesAt m (A (argCount k.params)) n))) := by
  simp only [sup, Bool.and_eq_true] at hk
  obtain ⟨⟨hp, hs⟩, -⟩ := hk
  have r0 := zero_runs (rd := rd) (wr := wr) zs ⟨initX A, fun _ => 0, m⟩ fun r hr => by
    obtain ⟨f, r⟩ := r
    refine ⟨fun h => ?_, fun _ => rfl⟩
    cases h
    cases r with
    | arg p => exact absurd rfl (hz _ hr p)
    | _ => rfl
  obtain ⟨t, r1, hm, hA, hr, _, hin⟩ := entry_runs ha 0 [] ⟨initX A, fun _ => 0, m⟩ hp (fun _ => rfl) rfl
    ⟨fun w i _ => by simp [initX, nm, Env.get, Ty.zero], fun n w i => (rep_zero n w).symm⟩
  have hl : ∀ i, (fun _ => 0 : Lv) i ≤ 0 := fun _ => Nat.le_refl _
  subst hm
  have hb' := (exec_later (inputBuf xs) k.body (k.startOn xs (bytesAt t.m (A (argCount k.params)) n))).1 hb
  simp only [K.startOn, Bool.and_eq_true, decide_eq_true_eq, size_bytesAt] at hb'
  have hn' := hb'.2
  cases ho' : k.out with
  | buf size => rw [ho'] at hi; cases hi
  | word w e => rw [ho'] at hi; cases hi
  | into size =>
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
    have hg0 : (k.startOn xs (bytesAt t.m (A (argCount k.params)) n)).bufs.get 0 =
        bytesAt t.m (A (argCount k.params)) n := Bufs.get_put_same _ _ _
    obtain ⟨w, r3, _, hm3, k3⟩ := compStmt_sound k.body hs (fun _ => 0) 0 hl
      (k.startOn xs (bytesAt t.m (A (argCount k.params)) n)) t1
      ⟨fun w i hw => (hfr _ (by simp [nm])).trans (hr.x w i hw), fun n w i => (congrFun hvec _).trans (hr.v n w i)⟩
      (inputs_sim (fun i b h => by rw [hmem, hfr _ (by simp)]; exact hin i b h)
        (by rw [hmem, hout', hg0]; exact holds_bytesAt _ _ _) (by rw [hout', hg0, size_bytesAt]; exact ho)
        (by rw [hg0, size_bytesAt]; omega)) hb
    have hw : w.x .out = A (argCount k.params) := (k3 _ (not_own_out _ _)).trans hout'
    simp only [compOn, ho']
    refine ⟨_, .seq (Runs.block _ _ _ _ _ r0 r1') (.seq r3 (.ins trivial)), ?_⟩
    simp only [Result, Instr.exec, upd_same, Rhs.eval, Opd.eval_reg]
    exact ⟨hw, hw ▸ hm3.out⟩

end LeanNative.Loop.Mach
