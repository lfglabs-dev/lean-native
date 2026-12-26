import ArmLower.FormsProof
import ArmLower.Search
import Entry.Rule

/-!
# Code that does not clear the output buffer

`K.denote` starts from a buffer of zeros, and `comp` of the loop compiler clears the caller's buffer before it runs the body. A body that writes
each byte of its result does not need this. `Keep.comp` leaves the clearing out, and `Keep.comp_runs` says what is true then: the body starts
from what the memory holds. So a rule for such code has to prove its result from every start contents (`Keep.body_kernel`).
The check and the search are those of `Entry/Rule.lean` with this code; for a kernel that returns a word nothing changes.
-/

namespace Entry.Keep

open Arm64 AsmCore Feas ArmLower LeanNative.Backend.TargetIR LeanNative.Loop.Mach
open LeanNative.Loop hiding St

/-- `comp` without the statement that clears the buffer. -/
def comp (W : Nat) (zs : Live VR) (k : K) : Code VR :=
  match k.out with
  | .into _ =>
    .seq (block (zs.map clean ++ (entry 0 0 k.params ++ [.set .out (.opd (.reg (.arg (argCount k.params))))])))
      (.seq (compStmt W (fun _ => 0) 0 k.body) (.ins (.set .res (.opd (.reg .out)))))
  | _ => Mach.comp W zs k

/-- The start of `k` with `b` in the buffer. -/
def start (k : K) (xs : List Arg) (b : ByteArray) : LeanNative.Loop.St := { k.start xs with bufs := Bufs.put #[] 0 b }

variable {W : Nat} {rd wr : BitVec 64 → Prop} {A : Nat → BitVec 64} {m : FlatMem}

/-- Some contents of the buffer are there at the start, and the code does what the body does with them. -/
theorem comp_runs {k : K} (hk : sup W k = true) {xs : List Arg} (zs : Live VR) {size : Exp .i64} (ho' : k.out = .into size)
    (hz : ∀ r ∈ zs, ∀ p, r ≠ (false, .arg p)) (hb : ∀ b, b.size = (k.outSize xs).toNat → (k.body.exec (inputBuf xs) (start k xs b)).ok = true)
    (ha : Args rd wr A m 0 k.params xs) (ho : Span wr (A (argCount k.params)) (k.outSize xs).toNat) :
    ∃ t' : VSt W, Runs rd wr (comp W zs k) ⟨initX A, fun _ => 0, m⟩ t' ∧ ∃ b, b.size = (k.outSize xs).toNat ∧
      Result (A (argCount k.params)) (t'.x .res) t'.m (.buf ((k.body.exec (inputBuf xs) (start k xs b)).bufs.get 0)) := by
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
  subst hm
  have hsz : k.outSize xs = size.eval (initVars 0 k.params xs []).1 := by simp only [K.outSize, ho']; rfl
  have hst : k.start xs = St.lend { vars := (initVars 0 k.params xs []).1, ok := (initVars 0 k.params xs []).2 } 0 (k.outSize xs).toNat := by
    simp only [K.start, ho', hsz]; rfl
  generalize hn : (k.outSize xs).toNat = n at ho hst hb
  have o := hb (bytesAt t.m (A (argCount k.params)) n) (size_bytesAt _ _ _)
  have hn' : n < 2 ^ 63 := by
    have h : (start k xs (bytesAt t.m (A (argCount k.params)) n)).ok = true := (exec_later (inputBuf xs) k.body _).1 o
    rw [start, hst] at h
    simp only [St.lend, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  have r1' := runs_append r1 (runs_one (rd := rd) (wr := wr) (i := .set .out (.opd (.reg (.arg (argCount k.params))))) trivial)
  have hout' : (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).x .out = A (argCount k.params) := by
    simp only [Instr.exec, upd_same, Rhs.eval, Opd.eval_reg, hA]
  have hfr : ∀ r, r ≠ VR.out → (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).x r = t.x r := fun r h => upd_ne _ _ h
  have hmem : (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).m = t.m := rfl
  have hvec : (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).v = t.v := rfl
  generalize Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params))))) = t1 at *
  have hs1 : (start k xs (bytesAt t.m (A (argCount k.params)) n)).bufs.get 0 = bytesAt t.m (A (argCount k.params)) n := Bufs.get_put_same _ _ _
  obtain ⟨w, r3, _, hm3, k3⟩ := compStmt_sound k.body hs (fun _ => 0) 0 hl _ t1
    ⟨fun w i hw => ((hfr _ (by simp [nm])).trans (hr.x w i hw)).trans (by rw [start, hst]; rfl),
      fun n w i => ((congrFun hvec _).trans (hr.v n w i)).trans (by rw [start, hst]; rfl)⟩
    (inputs_sim (fun i b h => by rw [hmem, hfr _ (by simp)]; exact hi i b h)
      (by rw [hmem, hout', hs1]; exact holds_bytesAt _ _ _) (by rw [hout', hs1, size_bytesAt]; exact ho)
      (by rw [hs1, size_bytesAt]; omega)) o
  have hw : w.x .out = A (argCount k.params) := (k3 _ (not_own_out _ _)).trans hout'
  simp only [comp, ho']
  refine ⟨_, .seq (Runs.block _ _ _ _ _ r0 r1') (.seq r3 (.ins trivial)), _, size_bytesAt t.m (A (argCount k.params)) n, ?_⟩
  simp only [Result, Instr.exec, upd_same, Rhs.eval, Opd.eval_reg]
  exact ⟨hw, hw ▸ hm3.out⟩

/-! ## The check -/

/-- `Entry.body` with this code. -/
def body (k : K) (f : Found) : Option Arm :=
  match assign f.at (comp 128 f.zero k) f.heads [(false, .res)] with
  | some (c, L) =>
    if sup 128 k && !f.zero.any (fun r => !r.1 && isArg r.2) && f.at .res == 0 && fit c && entryOk f.at L then some (emit c) else none
  | none => none

theorem body_word {k : K} {w : IntWidth} {e : Exp w} (h : k.out = .word w e) (f : Found) : body k f = Entry.body k f := by
  have e : comp 128 f.zero k = Mach.comp 128 f.zero k := by unfold comp; rw [h]
  unfold body Entry.body; rw [e]; rfl

def bodies (p : Plan) (f g : Found) : Option (Arm × Option Arm) := do
  let b ← body p.base f
  match p.sve with
  | none => return (b, none)
  | some k => return (b, some (← body k g))

/-- **The checker.** The hints `f` and `g` are not trusted. -/
def check (p : Plan) (f g : Found) (bytes : List (BitVec 8)) : Bool :=
  match bodies p f g with
  | some (b, s) => accepts p.task b s bytes
  | none => false

/-- One accepted string of bytes for a plan and its hints. -/
theorem check_unique {p : Plan} {f g : Found} {b1 b2 : List (BitVec 8)} (h1 : check p f g b1 = true)
    (h2 : check p f g b2 = true) : b1 = b2 := by
  unfold check at h1 h2
  cases hb : bodies p f g with
  | none => rw [hb] at h1; cases h1
  | some b => rw [hb] at h1 h2; exact accepts_unique h1 h2

theorem check_word {name : String} {g : Guard} {k : K} {w : IntWidth} {e : Exp w} (h : k.out = .word w e) :
    check { name, guard := g, base := k } = Entry.check { name, guard := g, base := k } := by
  funext f g b
  simp only [check, Entry.check, bodies, Plan.bodies, body_word h]; rfl

/-- `ArmLower.search` for this code. -/
def search (k : K) : Found :=
  let zero := ((live (comp 128 [] k) [(false, .res)]).2).filter fun r => r.1 || !isArg r.2
  let c := comp 128 zero k
  let h := (live c [(false, .res)]).1
  let g := (graph c h [(false, .res)] {}).1
  let rest := g.nodes.filter fun r => (fixed r).isNone
  let place := g.nodes.filterMap fun r => (fixed r).map (r, ·)
  let place := if .res ∈ g.nodes then place else (.res, 0) :: place
  ⟨zero, colour g (order rest.length (rest.map fun r => (r, neighbours g.edges r |>.filter (· ∈ rest))) []) place, h⟩

/-- Search registers, assemble, check. -/
def compile (p : Plan) : Option Built := do
  let f := search p.base
  let g := match p.sve with | some k => search k | none => default
  let (b, s) ← bodies p f g
  let bytes := (← (p.task.instrs b s).mapM encode).flatMap bytesOf
  if check p f g bytes then some ⟨f, g, bytes⟩ else none

theorem compile_check {p : Plan} {b : Built} (h : compile p = some b) : check p b.base b.sve b.bytes = true := by
  simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨_, _, _, _, h, rfl⟩ := h
  exact h

/-- **The code keeps the contract of a task**, if the body does from every start contents of the buffer. -/
theorem body_kernel {k : K} {f : Found} {is : Arm} (h : body k f = some is) {T : Task} (hT : T.params = k.params) {size : Exp .i64}
    (ho' : k.out = .into size) (hs : ∀ {xs}, Typed k.params xs → T.guard.holds xs = true → (k.outSize xs).toNat = T.size xs)
    (hb : ∀ {xs}, Typed k.params xs → T.guard.holds xs = true → ∀ b, b.size = T.size xs →
      (k.body.exec (inputBuf xs) (start k xs b)).ok = true ∧ ∀ {o v : BitVec 64} {m : FlatMem},
        Result o v m (.buf ((k.body.exec (inputBuf xs) (start k xs b)).bufs.get 0)) → T.post xs o v m) : Kernel T is := by
  intro rd wr cpu prog done xs t ty hg hv ha ho
  rw [hT] at ty ha ho ⊢
  rw [← hs ty hg] at ho
  have hb := hb ty hg
  rw [← hs ty hg] at hb
  simp only [body] at h
  split at h
  case h_2 => cases h
  rename_i c' L hc
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.some.injEq] at h
  obtain ⟨⟨⟨⟨⟨hk, hz⟩, hres⟩, hfit⟩, hent⟩, rfl⟩ := h
  obtain ⟨t', hr, b, sb, hres'⟩ := comp_runs hk f.zero ho' (fun r hr p e => by
    rw [List.any_eq_false] at hz
    exact hz r hr (by rw [e]; rfl)) (fun b sb => (hb b sb).1) ha ho
  have ha' : Agree f.at L ⟨initX t.x, fun _ => 0, t.m⟩ t := by
    have hent := List.all_eq_true.1 hent
    refine ⟨fun r hr => ?_, fun r hr => ?_, rfl⟩
    · have := hent _ hr
      cases r <;> simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      rename_i p
      show t.x (f.at (.arg p)) = t.x p
      rw [this.1]
    · have := hent _ hr
      simp at this
  obtain ⟨u', hu', ha''⟩ := assign_runs hr hc ha'
  refine .of_does (emit_reaches hu' hfit hv) ((hb b sb).2 ?_)
  have e : u'.x (f.at .res) = t'.x .res := ha''.x .res (by simp)
  rw [hres] at e
  rw [e, ha''.m]
  exact hres'

/-- The code of a plan has no instruction of a form that is not in the list of `ArmLower/Forms.lean`. -/
theorem body_forms {k : K} {f : Found} {is : Arm} (h : body k f = some is) : Listed is := by
  unfold body at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      exact emit_forms hc.1.2
    · cases h
  · cases h

end Entry.Keep
