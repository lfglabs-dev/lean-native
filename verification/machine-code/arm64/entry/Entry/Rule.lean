import ArmLower.Search
import Entry.Correct

/-!
# Kernels from the lowering

Here the kernels of an entry are the code of `emit` for programs `K`. A `Rule` is a program in one or two versions with a
guard, and with proofs that the guard is enough. `check` compares bytes with the entry, `compile` makes the bytes and calls
`check`, and `check_fits` gives what the theorems of `Correct.lean` and `Call.lean` need. They do not know this file.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Backend.TargetIR LeanNative.Loop.Mach
open LeanNative.Loop hiding St

/-- What the stub is made from: a kernel for every CPU, and perhaps one for CPUs with SVE. -/
structure Plan where
  name : String
  guard : Guard
  base : K
  sve : Option K := none

/-- A plan with its proofs. `bounds` cannot be left out: no rule without a guard that is enough. -/
structure Rule extends Plan where
  /-- **Guard true → in bounds.** -/
  bounds : ∀ {xs}, Typed base.params xs → guard.holds xs = true → base.inBounds xs = true
  /-- The version for SVE has the same interface, is in bounds too, and means the same. -/
  same : ∀ k, sve = some k → k.params = base.params ∧ k.out = base.out ∧
    ∀ {xs}, Typed base.params xs → guard.holds xs = true → k.inBounds xs = true ∧ k.denote xs = base.denote xs

/-- The task of a program: what `K.denote` says. -/
def K.task (k : K) (g : Guard) : Task where
  params := k.params
  guard := g
  into := match k.out with | .into _ => true | _ => false
  size xs := (k.outSize xs).toNat
  post xs o v m := Result o v m (k.denote xs)

def Plan.task (p : Plan) : Task := K.task p.base p.guard

/-- The code of a kernel with the registers of `f`, if these are right. -/
def body (k : K) (f : Found) : Option Arm :=
  match assign f.at (optimize 128 true f.level (comp 128 f.zero k (fills k))) f.heads [(false, .res)] with
  | some (c, L) =>
    if sup 128 k && !f.zero.any (fun r => !r.1 && isArg r.2) && f.at .res == 0 && fit (preds c) c && entryOk f.at L then
      some (emitAll c)
    else none
  | none => none

/-- The versions, and the hints for them. -/
def Plan.bodies (p : Plan) (f g : Found) : Option (Arm × Option Arm) := do
  let b ← body p.base f
  match p.sve with
  | none => return (b, none)
  | some k => return (b, some (← body k g))

/-- **The checker.** The hints `f` and `g` are not trusted. -/
def check (p : Plan) (f g : Found) (bytes : List (BitVec 8)) : Bool :=
  match p.bodies f g with
  | some (b, s) => accepts p.task b s bytes
  | none => false

/-- One accepted string of bytes for a plan and its hints. -/
theorem check_unique {p : Plan} {f g : Found} {b1 b2 : List (BitVec 8)} (h1 : check p f g b1 = true)
    (h2 : check p f g b2 = true) : b1 = b2 := by
  unfold check at h1 h2
  cases hb : p.bodies f g with
  | none => rw [hb] at h1; cases h1
  | some b => rw [hb] at h1 h2; exact accepts_unique h1 h2

/-- Registers for the best level of the optimizer that finds enough of them. -/
def hint (k : K) : Found := (([2, 1].map fun l => search k l).find? fun f => (body k f).isSome).getD (search k 0)

structure Built where
  base : Found
  sve : Found
  bytes : List (BitVec 8)

/-- Search registers, assemble, check. -/
def compile (p : Plan) : Option Built := do
  let f := hint p.base
  let g := match p.sve with | some k => hint k | none => default
  let (b, s) ← p.bodies f g
  let bytes := (← (p.task.instrs b s).mapM encode).flatMap bytesOf
  if check p f g bytes then some ⟨f, g, bytes⟩ else none

theorem compile_check {p : Plan} {b : Built} (h : compile p = some b) : check p b.base b.sve b.bytes = true := by
  simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨_, _, _, _, h, rfl⟩ := h
  exact h

/-- **The lowering keeps the contract.** -/
theorem body_kernel {k : K} {f : Found} {is : Arm} (h : body k f = some is) {g : Guard}
    (hb : ∀ {xs}, Typed k.params xs → g.holds xs = true → k.inBounds xs = true) : Kernel (K.task k g) is := by
  intro rd wr cpu prog done xs t ty hg hv ha ho
  simp only [body] at h
  split at h
  case h_2 => cases h
  rename_i c' L hc
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.some.injEq] at h
  obtain ⟨⟨⟨⟨⟨hk, hz⟩, hres⟩, hfit⟩, hent⟩, rfl⟩ := h
  obtain ⟨t0, hr, hres'⟩ := comp_runs hk f.zero (fills_sound · (hb ty hg)) (fun r hr p e => by
    rw [List.any_eq_false] at hz
    exact hz r hr (by rw [e]; rfl)) (hb ty hg) ha ho
  obtain ⟨t', hr, hres0, hmem0⟩ := optimize_runs true f.level hr
  let t1 : MSt 128 Nat := ⟨t.x, fun n => if n < 16 then t.v n else BitVec.allOnes 128, t.m⟩
  have ha' : Agree f.at L ⟨initX t.x, fun _ => 0, t.m⟩ t1 := by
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
  intro s hs hr hp hat k'
  refine emitAll_reaches hu' hfit hv hs.x (fun n hn => (hs.v n hn).trans (ite_eq_left hn).symm)
    (fun _ hn => ite_eq_right (Nat.not_lt.2 hn)) hs.m hr hp hat fun u h1 h2 h3 =>
      k' u u' ?_ ⟨h1.x, h1.v, nofun, h1.m⟩ h2 h3
  show Result _ (u'.x 0) u'.m _
  rw [← hres, ha''.x .res (by simp), ha''.m, hres0, hmem0]
  exact hres'

/-- The versions of a rule keep the contract of one task. -/
theorem bodies_kernel {r : Rule} {f g : Found} {b : Arm} {sv : Option Arm} (h : r.toPlan.bodies f g = some (b, sv)) :
    Kernel r.toPlan.task b ∧ ∀ is, sv = some is → Kernel r.toPlan.task is := by
  simp only [Plan.bodies, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b', hb', h⟩ := h
  have base : Kernel r.toPlan.task b' := body_kernel hb' r.bounds
  split at h
  · cases h; exact ⟨base, fun _ e => by cases e⟩
  · rename_i k hk
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    cases h
    refine ⟨base, fun _ e => ?_⟩
    cases e
    obtain ⟨e1, e2, e3⟩ := r.same k hk
    intro rd wr cpu prog done xs t ty hg hv ha ho
    have ks : Kernel (K.task k r.guard) c := body_kernel hc fun ty hg => (e3 (e1 ▸ ty) hg).1
    have es : k.outSize xs = r.base.outSize xs := by simp only [K.outSize, e1, e2]
    have := ks (prog := prog) (done := done) (xs := xs) (t := t) (by show Typed k.params xs; rw [e1]; exact ty) hg hv
      (by show Args _ _ _ _ _ k.params _; rw [e1]; exact ha)
      (by show Span _ (t.x (argCount k.params)) (k.outSize xs).toNat; rw [e1, es]; exact ho)
    refine this.mono fun t' q => ?_
    have q : Result (t.x (argCount k.params)) (t'.x 0) t'.m (k.denote xs) := q
    rw [e1, (e3 ty hg).2] at q
    exact q

/-- **Accepted bytes fit the task.** -/
theorem check_fits {r : Rule} {f g : Found} {bytes : List (BitVec 8)} (h : check r.toPlan f g bytes = true) :
    Fits r.toPlan.task bytes := by
  unfold check at h
  split at h
  case h_2 => cases h
  rename_i b sv hb
  exact ⟨b, sv, (bodies_kernel hb).1, (bodies_kernel hb).2, h⟩

end Entry
