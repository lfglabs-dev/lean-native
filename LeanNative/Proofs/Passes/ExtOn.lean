import LeanNative.Proofs.Passes.OwnClosure2

/-!
# The address law, only for the external functions a module calls (`LeanNative.Proofs.Passes.ExtOn`)

`ExtRename` says that an external oracle commutes with a renaming of heap addresses. A C function that returns or
hashes an address does not, so the law is false of an oracle that contains one. The top theorems therefore assume
`ExtRenameOn A ext`, the law for the functions named by `A`, together with the decided check `extCallsIn A m`: `m`
calls no external function outside `A`.

The pass theorems hold for every oracle, so they hold for `extOn A ext`, which offers only the functions in `A`. For
it `ExtRename` follows from `ExtRenameOn A ext` (`extRename_extOn`). A run of a checked module needs nothing else of
the oracle (`omni_extOn`), and a run under `extOn A ext` is a run under `ext` (`omni_of_extOn`). So a refinement
proved for `extOn A ext` is one for `ext` (`modRefinesOn_of_extOn`, `modRefines_of_extOn`).
-/

namespace LeanNative.Proofs.Passes.ExtOn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm (ExtNorm)
open LeanNative.Proofs.Passes.Own

/-- **Address-insensitive external functions.** Those named by `A` commute with heap renaming. -/
def ExtRenameOn (A : String → Bool) (ext : ExtOracle) (n₀ : Nat) : Prop :=
  ∀ (fn : String) (args args' : List Val) (hR hO : Heap) (ρ : AMap) (Q : Val → Heap → Prop), A fn = true →
    ext fn args hR Q → HeapRel n₀ ρ hR hO → ValsRel ρ args args' → ext fn args' hO (Lift n₀ ρ Q)

/-- Declared in `m`, or one of the external functions `A`. -/
def declOr (A : String → Bool) (m : Module) (fn : String) : Bool :=
  (m.decls.find? (·.name == fn)).isSome || A fn

/-- **Checked**: `m` calls no external function outside `A`. -/
def extCallsIn (A : String → Bool) (m : Module) : Bool := m.decls.all fun d => callsIn (declOr A m) d.body

/-- The oracle `ext`, offering only the functions named by `A`. -/
def extOn (A : String → Bool) (ext : ExtOracle) : ExtOracle := fun fn args h Q => A fn = true ∧ ext fn args h Q

theorem extCallsIn_mem {A : String → Bool} {m : Module} (hA : extCallsIn A m = true) {d : Decl} (hd : d ∈ m.decls) :
    callsIn (declOr A m) d.body = true := List.all_eq_true.mp hA d hd

/-! ## The premises of the pass theorems, for `extOn A ext` -/

theorem extRename_extOn {A : String → Bool} {ext : ExtOracle} {n₀ : Nat} (hX : ExtRenameOn A ext n₀) (m : Module) :
    ExtRename n₀ (progOf (extOn A ext) m) :=
  fun fn args args' hR hO ρ Q hx H hv => ⟨hx.1, hX fn args args' hR hO ρ Q hx.1 hx.2 H hv⟩

theorem extNorm_extOn {ext : ExtOracle} (A : String → Bool) (hN : ∀ m, ExtNorm (progOf ext m)) (m : Module) :
    ExtNorm (progOf (extOn A ext) m) :=
  fun fn args h Q hx ha hh => ⟨hx.1, hN m fn args h Q hx.2 ha hh⟩

theorem externDet_extOn {ext : ExtOracle} (A : String → Bool) (hD : ∀ m, ExternDet (progOf ext m)) (m : Module) :
    ExternDet (progOf (extOn A ext) m) :=
  fun fn args h Q1 Q2 h1 h2 => ⟨h1.1, hD m fn args h Q1 Q2 h1.2 h2.2⟩

theorem extOwnSig_extOn {extSig : Sig} {ext : ExtOracle} (A : String → Bool) (hE : ExtOwnSig extSig ext) :
    ExtOwnSig extSig (extOn A ext) :=
  fun fn args h Q R hx hC => ⟨hx.1, hE fn args h Q R hx.2 hC⟩

/-! ## Runs -/

/-- A run whose calls pass the check needs only the external functions in `A`. -/
theorem omni_extOn {A : String → Bool} {ext : ExtOracle} {m : Module} (hA : extCallsIn A m = true)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hev : OmniEval (progOf ext m) env jps h c Q) (hc : callsIn (declOr A m) c = true)
    (hj : JsCalls (declOr A m) jps) : OmniEval (progOf (extOn A ext) m) env jps h c Q := by
  induction hev with
  | ret a b q => exact .ret a b q
  | letLit _ ih => exact .letLit (ih hc hj)
  | letOp a b _ ih => exact .letOp a b (ih hc hj)
  | alloc a b d _ ih => exact .alloc a b d (ih hc hj)
  | reuse a b d e _ ih => exact .reuse a b d e (ih hc hj)
  | rcInc a b _ ih => exact .rcInc a b (ih hc hj)
  | rcDec a b _ ih => exact .rcDec a b (ih hc hj)
  | callInternal a hf b _ _ ihb ihk =>
    simp only [callsIn, Bool.and_eq_true] at hc
    exact .callInternal a hf b (ihb (extCallsIn_mem hA (List.mem_of_find?_eq_some hf)) trivial)
      fun v h' q => ihk v h' q hc.2 hj
  | callExtern a hf hx _ ihk =>
    simp only [callsIn, Bool.and_eq_true] at hc
    have hf' := hf
    simp only [progOf] at hf'
    exact .callExtern a hf ⟨by simpa [declOr, hf'] using hc.1, hx⟩ fun v h' q => ihk v h' q hc.2 hj
  | cases a hm _ ih =>
    simp only [callsIn, Bool.and_eq_true] at hc
    exact .cases a hm (ih (callsIn_branch hc.1 hc.2 hm) hj)
  | jp _ ih =>
    simp only [callsIn, Bool.and_eq_true] at hc
    exact .jp (ih hc.2 ⟨⟨hc.1, hj⟩, jsCalls_filter _ hj⟩)
  | jmp a hf b _ ih =>
    have hb := jsCalls_find hj hf
    simp only [JCalls] at hb
    exact .jmp a hf b (ih hb.1 ⟨⟨hb.1, hb.2⟩, jsCalls_filter _ hb.2⟩)
  | guardTrue a _ ih =>
    simp only [callsIn, Bool.and_eq_true] at hc
    exact .guardTrue a (ih hc.1 hj)
  | guardFalse a _ ih =>
    simp only [callsIn, Bool.and_eq_true] at hc
    exact .guardFalse a (ih hc.2 hj)

/-- An oracle that offers more keeps every run. -/
theorem omni_ext_mono {ds : List Decl} {E E' : ExtOracle} (hE : ∀ fn args h Q, E fn args h Q → E' fn args h Q)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hev : OmniEval { decls := ds, extCall := E } env jps h c Q) :
    OmniEval { decls := ds, extCall := E' } env jps h c Q := by
  induction hev with
  | ret a b q => exact .ret a b q
  | letLit _ ih => exact .letLit ih
  | letOp a b _ ih => exact .letOp a b ih
  | alloc a b d _ ih => exact .alloc a b d ih
  | reuse a b d e _ ih => exact .reuse a b d e ih
  | rcInc a b _ ih => exact .rcInc a b ih
  | rcDec a b _ ih => exact .rcDec a b ih
  | callInternal a hf b _ _ ihb ihk => exact .callInternal a hf b ihb ihk
  | callExtern a hf hx _ ihk => exact .callExtern a hf (hE _ _ _ _ hx) ihk
  | cases a hm _ ih => exact .cases a hm ih
  | jp _ ih => exact .jp ih
  | jmp a hf b _ ih => exact .jmp a hf b ih
  | guardTrue a _ ih => exact .guardTrue a ih
  | guardFalse a _ ih => exact .guardFalse a ih

theorem omni_of_extOn {A : String → Bool} {ext : ExtOracle} {m : Module} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {c : Code} {Q : Val → Heap → Prop} (hev : OmniEval (progOf (extOn A ext) m) env jps h c Q) :
    OmniEval (progOf ext m) env jps h c Q :=
  omni_ext_mono (fun _ _ _ _ hx => hx.2) hev

/-! ## Refinements -/

theorem modRefinesOn_of_extOn {A : String → Bool} {P : String → Prop} {ext : ExtOracle} {Adm : DeclAdmitted}
    {m m' : Module} (hA : extCallsIn A m = true) (hR : ModRefinesOn P (extOn A ext) Adm m m') :
    ModRefinesOn P ext Adm m m' := by
  intro fn d hd hP
  obtain ⟨d', hd', hps, hr⟩ := hR fn d hd hP
  exact ⟨d', hd', hps, fun roots env h Q hAd hQ hE => omni_of_extOn
    (hr roots env h Q hAd hQ (omni_extOn hA hE (extCallsIn_mem hA (List.mem_of_find?_eq_some hd)) trivial))⟩

theorem modRefines_of_extOn {A : String → Bool} {ext : ExtOracle} {Adm : DeclAdmitted} {m m' : Module}
    (hA : extCallsIn A m = true) (hR : ModRefines (extOn A ext) Adm m m') : ModRefines ext Adm m m' :=
  fun fn d hd => modRefinesOn_of_extOn (P := fun _ => True) hA (fun fn d hd _ => hR fn d hd) fn d hd trivial

/-! ## An oracle that obeys the law for every name -/

mutual
theorem callsIn_all {P : String → Bool} (hP : ∀ fn, P fn = true) : ∀ c : Code, callsIn P c = true
  | .letLit _ _ _ k => by simpa only [callsIn] using callsIn_all hP k
  | .letOp _ _ _ _ k => by simpa only [callsIn] using callsIn_all hP k
  | .alloc _ _ _ _ k => by simpa only [callsIn] using callsIn_all hP k
  | .reuse _ _ _ _ _ k => by simpa only [callsIn] using callsIn_all hP k
  | .rcInc _ _ k => by simpa only [callsIn] using callsIn_all hP k
  | .rcDec _ _ k => by simpa only [callsIn] using callsIn_all hP k
  | .call _ _ fn _ k => by simp only [callsIn, hP fn, callsIn_all hP k, Bool.and_self]
  | .cases _ alts d => by simp only [callsIn, callsInAlts_all hP alts, callsInOpt_all hP d, Bool.and_self]
  | .jp _ _ b k => by simp only [callsIn, callsIn_all hP b, callsIn_all hP k, Bool.and_self]
  | .guard _ f r => by simp only [callsIn, callsIn_all hP f, callsIn_all hP r, Bool.and_self]
  | .jmp _ _ => by simp only [callsIn]
  | .ret _ => by simp only [callsIn]
  | .unreachable => by simp only [callsIn]

theorem callsInAlts_all {P : String → Bool} (hP : ∀ fn, P fn = true) :
    ∀ alts : List (Alt Code), callsInAlts P alts = true
  | [] => by simp only [callsInAlts]
  | .ctorAlt _ _ _ b :: rest => by simp only [callsInAlts, callsIn_all hP b, callsInAlts_all hP rest, Bool.and_self]
  | .litAlt _ b :: rest => by simp only [callsInAlts, callsIn_all hP b, callsInAlts_all hP rest, Bool.and_self]

theorem callsInOpt_all {P : String → Bool} (hP : ∀ fn, P fn = true) : ∀ d : Option Code, callsInOpt P d = true
  | none => by simp only [callsInOpt]
  | some d => by simp only [callsInOpt, callsIn_all hP d]
end

theorem extCallsIn_all (m : Module) : extCallsIn (fun _ => true) m = true :=
  List.all_eq_true.mpr fun d _ => callsIn_all (fun _ => by simp [declOr]) d.body

theorem extRenameOn_all {ext : ExtOracle} (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (n₀ : Nat) :
    ExtRenameOn (fun _ => true) ext n₀ :=
  fun fn args args' hR hO ρ Q _ => hX n₀ { moduleName := "", decls := [] } fn args args' hR hO ρ Q

/-! ## A function that returns an address, and one that does not -/

/-- The external functions `wit_addr` (`return lean_box((size_t)x);`) and `wit_tag`
    (`return lean_box(lean_obj_tag(x));`), both with a borrowed parameter. Addresses here are the model's. -/
def addrTagExt : ExtOracle := fun fn args h Q =>
  (fn = "wit_addr" ∧ ∃ a, args = [.ptr a] ∧ Q (.imm a) h) ∨
  (fn = "wit_tag" ∧ ∃ a o, args = [.ptr a] ∧ h.lookup? a = some o ∧ Q (.imm o.tag) h)

theorem addrTag_extRenameOn (n₀ : Nat) : ExtRenameOn (· == "wit_tag") addrTagExt n₀ := by
  intro fn args args' hR hO ρ Q hA hx H hv
  have hf : fn = "wit_tag" := beq_iff_eq.1 hA
  rcases hx with ⟨rfl, -⟩ | ⟨-, a, o, rfl, hl, hQ⟩
  · exact absurd hf (by decide)
  · obtain ⟨b, hab, rfl⟩ : ∃ b, ρ a = some b ∧ args' = [.ptr b] := by
      match args', hv with
      | [w], hv =>
        simp only [ValsRel, ValRel, and_true] at hv
        obtain ⟨b, hab, rfl⟩ := hv
        exact ⟨b, hab, rfl⟩
    obtain ⟨o', hl', hr⟩ := lookup_rel H hab hl
    refine .inr ⟨hf, b, o', rfl, hl', ρ, aext_refl ρ, .imm o.tag, hR, hQ, ?_, H⟩
    show Val.imm o'.tag = Val.imm o.tag
    rw [hr.2.1]

/-- Address 1 renamed to 0: `wit_addr` answers 1 before and 0 after. -/
theorem addrTag_not_extRename (m : Module) : ¬ ExtRename 0 (progOf addrTagExt m) := by
  intro hX
  let ρ : AMap := fun a => if a = 1 then some 0 else none
  have hρ : ∀ a b, ρ a = some b → a = 1 ∧ b = 0 := by
    intro a b h
    simp only [ρ] at h
    split at h
    · exact ⟨by assumption, (Option.some.inj h).symm⟩
    · cases h
  have H : HeapRel 0 ρ { nextAddr := 2 } { nextAddr := 1 } := by
    refine ⟨?_, ?_, Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a a' b h h'
      rw [(hρ _ _ h).1, (hρ _ _ h').1]
    · exact fun a b _ h => (h.elim (Nat.not_lt_zero a) (Nat.not_lt_zero b)).elim
    · intro a b h
      obtain ⟨rfl, rfl⟩ := hρ a b h
      exact ⟨Nat.lt_succ_self 1, Nat.lt_succ_self 0⟩
    · intro a ha; simp [Heap.isLive, Heap.lookup?] at ha
    · intro a ha; simp [Heap.isLive, Heap.lookup?] at ha
    · intro a b _; simp [Heap.lookup?, OptObjRel]
    all_goals simp [CellsPos, KeysNodup]
  have hE := hX "wit_addr" [.ptr 1] [.ptr 0] _ _ ρ (fun v _ => v = .imm 1) (.inl ⟨rfl, 1, rfl, rfl⟩) H
    ⟨⟨0, rfl, rfl⟩, trivial⟩
  rcases hE with ⟨-, a, ha, ρ', -, v, _, rfl, hv, -⟩ | ⟨hf, -⟩
  · simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha
    subst ha
    simp [ValRel] at hv
  · exact absurd hf (by decide)

theorem addrTag_extNorm (m : Module) : ExtNorm (progOf addrTagExt m) := by
  intro fn args h Q hx _ hh
  rcases hx with ⟨hf, a, ha, hQ⟩ | ⟨hf, a, o, ha, hl, hQ⟩
  · exact .inl ⟨hf, a, ha, hQ, trivial, hh⟩
  · exact .inr ⟨hf, a, o, ha, hl, hQ, trivial, hh⟩

theorem addrTag_externDet (m : Module) : ExternDet (progOf addrTagExt m) := by
  intro fn args h Q1 Q2 h1 h2
  rcases h1 with ⟨rfl, a, rfl, q1⟩ | ⟨rfl, a, o, rfl, hl, q1⟩
  · rcases h2 with ⟨-, a', ha, q2⟩ | ⟨hf, -⟩
    · simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha
      subst ha
      exact .inl ⟨rfl, a, rfl, q1, q2⟩
    · exact absurd hf (by decide)
  · rcases h2 with ⟨hf, -⟩ | ⟨-, a', o', ha, hl', q2⟩
    · exact absurd hf (by decide)
    · simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha
      subst ha
      rw [hl] at hl'
      cases hl'
      exact .inr ⟨rfl, a, o, rfl, hl, q1, q2⟩

theorem addrTag_extOwnSig (extSig : Sig) : ExtOwnSig extSig addrTagExt := by
  intro fn args h Q R hx hC
  have post (n : Nat) : OPost (extSig fn args.length).2 R h (.imm n) h := by
    have hI : RcInv h R := rcInv_sub hC.2.1 (fun a => by simp only [pc_append]; omega)
    refine ⟨rcInv_sub hC.2.1 (fun a => ?_), pres_refl hI, hC.2.2.1, fun _ _ e => Val.noConfusion e, fun _ => trivial⟩
    have : pc a [Val.imm n] = 0 := rfl
    simp only [pc_append]; omega
  rcases hx with ⟨hf, a, ha, hQ⟩ | ⟨hf, a, o, ha, hl, hQ⟩
  · exact .inl ⟨hf, a, ha, hQ, post a⟩
  · exact .inr ⟨hf, a, o, ha, hl, hQ, post o.tag⟩

/-- `main x := y := g(x); dec x; ret y`, for an external `g`. -/
def callOne (g : String) : Module :=
  { moduleName := "callOne", decls := [{
      name := "main", params := [{ id := 0, ty := .obj }], retTy := .obj,
      body := .call 1 .obj g [0] (.rcDec 0 1 (.ret 1)) }] }

theorem callOne_tag : extCallsIn (· == "wit_tag") (callOne "wit_tag") = true := by decide

theorem callOne_addr : extCallsIn (· == "wit_tag") (callOne "wit_addr") = false := by decide

end LeanNative.Proofs.Passes.ExtOn
