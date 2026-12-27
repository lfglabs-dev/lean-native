import LeanNative.Proofs.Passes.OwnClosure2
import LeanNative.Proofs.Passes.SmallLoopProofs

/-! The loop copy and the ownership fragment.

`smallLoop_passSound` needs the runtime laws of the tag test, `unbox` and `box`, because a copied
loop calls them. `calls_refines` needs no law: a set of names that is closed under calls in the
output and does not contain the tag test has no copied loop, so the pass left it as it was.
`LoopOK` is the premise that the pipeline theorem takes: the laws, or the check `quiet`. -/
namespace LeanNative.Proofs.Passes.SmallLoopOwn
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.SmallLoop
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.SmallLoopProofs
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec)

variable {P A B : String → Bool}

/-- `P` is closed under the calls of `m`. -/
def Closed (P : String → Bool) (m : Module) : Prop :=
  ∀ f d, P f = true → m.decls.find? (·.name == f) = some d → callsIn P d.body = true

/-- A run whose calls stay in a closed set is a run of every module that agrees on the set. -/
theorem calls_sim {ext : ExtOracle} {m m' : Module} {e : VarEnv} {js : JPEnv} {h : Heap} {c : Code}
    {Q : Val → Heap → Prop} (same : ∀ f, P f = true → m'.decls.find? (·.name == f) = m.decls.find? (·.name == f))
    (cl : Closed P m) (he : OmniEval (progOf ext m) e js h c Q) :
    callsIn P c = true → JsCalls P js → OmniEval (progOf ext m') e js h c Q := by
  induction he with
  | ret h1 h2 h3 => exact fun _ _ => .ret h1 h2 h3
  | letLit _ ih => exact fun hc hj => .letLit (ih hc hj)
  | letOp h1 h2 _ ih => exact fun hc hj => .letOp h1 h2 (ih hc hj)
  | alloc h1 h2 h3 _ ih => exact fun hc hj => .alloc h1 h2 h3 (ih hc hj)
  | reuse h1 h2 h3 h4 _ ih => exact fun hc hj => .reuse h1 h2 h3 h4 (ih hc hj)
  | rcInc h1 h2 _ ih => exact fun hc hj => .rcInc h1 h2 (ih hc hj)
  | rcDec h1 h2 _ ih => exact fun hc hj => .rcDec h1 h2 (ih hc hj)
  | callInternal h1 h2 h3 _ _ ih1 ih2 =>
    intro hc hj
    simp only [callsIn, Bool.and_eq_true] at hc
    exact .callInternal h1 ((same _ hc.1).trans h2) h3 (ih1 (cl _ _ hc.1 h2) trivial)
      fun v hm hq => ih2 v hm hq hc.2 hj
  | callExtern h1 h2 h3 _ ih =>
    intro hc hj
    simp only [callsIn, Bool.and_eq_true] at hc
    exact .callExtern h1 ((same _ hc.1).trans h2) h3 fun v hm hq => ih v hm hq hc.2 hj
  | cases h1 h2 _ ih =>
    intro hc hj
    simp only [callsIn, Bool.and_eq_true] at hc
    exact .cases h1 h2 (ih (callsIn_branch hc.1 hc.2 h2) hj)
  | jp _ ih =>
    intro hc hj
    simp only [callsIn, Bool.and_eq_true] at hc
    exact .jp (ih hc.2 ⟨⟨hc.1, hj⟩, jsCalls_filter _ hj⟩)
  | jmp h1 h2 h3 _ ih =>
    intro _ hj
    have hr := jsCalls_find hj h2
    simp only [JCalls] at hr
    exact .jmp h1 h2 h3 (ih hr.1 ⟨⟨hr.1, hr.2⟩, jsCalls_filter _ hr.2⟩)
  | guardTrue h1 _ ih =>
    intro hc hj
    simp only [callsIn, Bool.and_eq_true] at hc
    exact .guardTrue h1 (ih hc.1 hj)
  | guardFalse h1 _ ih =>
    intro hc hj
    simp only [callsIn, Bool.and_eq_true] at hc
    exact .guardFalse h1 (ih hc.2 hj)

mutual
theorem callsIn_and (hP : ∀ f, A f = true → B f = true → P f = true) : ∀ c, callsIn A c = true → callsIn B c = true → callsIn P c = true
  | .letLit _ _ _ k, a, b | .letOp _ _ _ _ k, a, b | .alloc _ _ _ _ k, a, b | .reuse _ _ _ _ _ k, a, b
  | .rcInc _ _ k, a, b | .rcDec _ _ k, a, b => callsIn_and hP k a b
  | .call _ _ f _ k, a, b => by
    simp only [callsIn, Bool.and_eq_true] at a b ⊢
    exact ⟨hP f a.1 b.1, callsIn_and hP k a.2 b.2⟩
  | .cases _ as d, a, b => by
    simp only [callsIn, Bool.and_eq_true] at a b ⊢
    exact ⟨callsInAlts_and hP as a.1 b.1, callsInOpt_and hP d a.2 b.2⟩
  | .jp _ _ b' k, a, b | .guard _ b' k, a, b => by
    simp only [callsIn, Bool.and_eq_true] at a b ⊢
    exact ⟨callsIn_and hP b' a.1 b.1, callsIn_and hP k a.2 b.2⟩
  | .jmp _ _, _, _ | .ret _, _, _ | .unreachable, _, _ => rfl
theorem callsInAlts_and (hP : ∀ f, A f = true → B f = true → P f = true) : ∀ as, callsInAlts A as = true → callsInAlts B as = true →
    callsInAlts P as = true
  | [], _, _ => rfl
  | .litAlt _ c :: as, a, b | .ctorAlt _ _ _ c :: as, a, b => by
    simp only [callsInAlts, Bool.and_eq_true] at a b ⊢
    exact ⟨callsIn_and hP c a.1 b.1, callsInAlts_and hP as a.2 b.2⟩
theorem callsInOpt_and (hP : ∀ f, A f = true → B f = true → P f = true) : ∀ d, callsInOpt A d = true → callsInOpt B d = true →
    callsInOpt P d = true
  | none, _, _ => rfl
  | some c, a, b => callsIn_and hP c a b
end

/-- The loop entry calls the tag test. -/
private theorem enter_test (hP : P "lean_native_rt_is_scalar" = false) {w : Nat} {le : List (VarId × VarId)} {j : JoinPointId} {c : Code} :
    ∀ {ms : List (Bool × VarId)} {n : Nat} {acc : List VarId}, callsIn P (enter w [] le j c n ms acc) = true →
      ms.any (·.1) = false
  | [], _, _, _ => rfl
  | (false, _) :: r, _, _, hc => enter_test hP (ms := r) hc
  | (true, _) :: _, _, _, hc => by simp [enter, callsIn, hP] at hc

private theorem looped_test (hP : P "lean_native_rt_is_scalar" = false) {d : Decl} (on : fires d = true) :
    callsIn P (looped d) = false := by
  refine Bool.eq_false_iff.mpr fun hc => ?_
  simp only [looped, callsIn, Bool.and_eq_true] at hc
  have off := enter_test hP hc.2.2
  rw [List.any_map] at off
  exact Bool.false_ne_true (off.symm.trans (fires_spec on).1)

/-- The runtime's tag test: declared nowhere in `m`, or not in `P`. -/
def NoTest (P : String → Bool) (m : Module) : Prop :=
  m.decls.find? (·.name == "lean_native_rt_is_scalar") = none → P "lean_native_rt_is_scalar" = false

/-- **No runtime law needed.** A closed set without the tag test has no copied loop. -/
theorem calls_refines {ext : ExtOracle} {Adm : DeclAdmitted} {m : Module}
    (noTest : NoTest P (runModule m)) (cl : Closed P (runModule m)) :
    ModRefinesOn (P · = true) ext Adm m (runModule m) := by
  unfold runModule at noTest cl ⊢
  split
  case isFalse => exact fun _ d hd _ => ⟨d, hd, rfl, RefinesOn.refl _ _ _⟩
  rename_i on
  rw [ite_eq_left on] at noTest cl
  have hP := noTest ((find_runDecl m _).trans
    (by rw [blocked_spec (Bool.and_eq_true_iff.mp on).2 (List.mem_cons_self ..)]; rfl))
  have keep : ∀ f d, P f = true → m.decls.find? (·.name == f) = some d → runDecl d = d := by
    intro f d hf hd
    unfold runDecl
    split
    case isFalse => rfl
    rename_i on
    have := cl f (runDecl d) hf ((find_runDecl m f).trans (by rw [hd]; rfl))
    rw [runDecl, ite_eq_left on, looped_test hP on] at this
    cases this
  have same : ∀ f, P f = true → (m.decls.map runDecl).find? (·.name == f) = m.decls.find? (·.name == f) := by
    intro f hf
    rw [find_runDecl]
    cases hd : m.decls.find? (·.name == f) with
    | none => rfl
    | some d => exact congrArg some (keep f d hf hd)
  have cl' : Closed P m := fun f d hf hd => cl f d hf ((same f hf).trans hd)
  exact fun f d hd hf => ⟨d, (same f hf).trans hd, rfl, fun _ _ _ _ _ _ he =>
    calls_sim same cl' he (cl' f d hf hd) trivial⟩

/-- Not a runtime function. The lowering fragments admit only calls of this kind. -/
def notRt (f : String) : Bool := !f.startsWith "lean_native_rt_"

/-- A set closed under calls, none of them to the runtime. -/
theorem notRt_refines {ext : ExtOracle} {Adm : DeclAdmitted} {m : Module}
    (cl : Closed P (runModule m))
    (rt : ∀ f d, P f = true → (runModule m).decls.find? (·.name == f) = some d → callsIn notRt d.body = true) :
    ModRefinesOn (P · = true) ext Adm m (runModule m) := by
  let R : String → Bool := fun f => P f && (notRt f || ((runModule m).decls.find? (·.name == f)).isSome)
  have r : ModRefinesOn (R · = true) ext Adm m (runModule m) := by
    refine calls_refines (fun none => ?_) fun f d hf hd => ?_
    · simp only [R, none]
      rw [show notRt "lean_native_rt_is_scalar" = false by decide +kernel]
      simp
    · have hf := (Bool.and_eq_true_iff.mp hf).1
      exact callsIn_and (fun g a b => by simp [R, a, b]) _ (cl f d hf hd) (rt f d hf hd)
  intro f d hd hf
  refine r f d hd ?_
  have : ((runModule m).decls.find? (·.name == f)).isSome = true := by
    unfold runModule; split
    · show ((m.decls.map runDecl).find? _).isSome = true
      rw [find_runDecl, hd]; rfl
    · rw [hd]; rfl
  simp [R, hf, this]

/-- No declaration in `S` calls the tag test, and `S` is closed under calls up to runtime names. -/
def quiet (m : Module) (S : List String) : Bool :=
  !S.contains "lean_native_rt_is_scalar" && S.all fun f => match m.decls.find? (·.name == f) with
    | some d => callsIn (fun g => inOrExt m S g && g != "lean_native_rt_is_scalar") d.body
    | none => true

/-- What the last stage needs for the names in `S`: the runtime laws of the calls it adds, or that
    the optimized module `m'` has no such call in reach. -/
def LoopOK (ext : ExtOracle) (m' : Module) (S : List String) : Prop :=
  (NatShimSpec ext ∧ WordSpec ext) ∨ quiet m' S = true

theorem runModule_refinesOn {ext : ExtOracle} {m : Module} {S : List String}
    (ok : LoopOK ext (runModule m) S) : ModRefinesOn (· ∈ S) ext admitted m (runModule m) := by
  rcases ok with ⟨nat, word⟩ | off
  · exact fun f d hd _ => (smallLoop_passSound nat word m trivial).2 f d hd
  simp only [quiet, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at off
  refine fun f d hd hf => calls_refines (P := fun g => inOrExt (runModule m) S g && g != "lean_native_rt_is_scalar")
    (fun _ => by simp) (fun g d' hg hd' => ?_) f d hd ?_
  · have hS : g ∈ S := by simpa [inOrExt, hd'] using (Bool.and_eq_true_iff.mp hg).1
    have := off.2 g hS
    rwa [hd'] at this
  · have ne : f ≠ "lean_native_rt_is_scalar" := by
      rintro rfl
      exact Bool.false_ne_true (off.1.symm.trans (List.contains_iff_mem.mpr hf))
    simp [inOrExt, hf, ne]

end LeanNative.Proofs.Passes.SmallLoopOwn
