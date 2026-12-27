import LeanNative.IR.KnownCalls
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.OmniEvalRename
import LeanNative.Proofs.Passes.ObjTypesProofs

/-!
# What a module that passes the check may call (`LeanNative.Proofs.Passes.KnownCallsProofs`)

A law about the functions outside a module, such as `ExtRename`, is false for one that returns an address. `narrow p ext`
is `ext` cut down to the names in `p`. A module that passes `ObjTypes.typed` runs alike with both when `p` is
"has a known signature" (`eval_narrow`, `eval_widen`). So a refinement proved for the cut-down functions holds
for all of them (`refines_of_narrow`), and the laws are needed only for known names.
-/

namespace LeanNative.Proofs.Passes.KnownCallsProofs

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Analysis
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.ObjTypes

mutual
/-- Every function that the code calls is in `p`. -/
def calls (p : String → Bool) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => calls p k
  | .call _ _ f _ k => p f && calls p k
  | .cases _ as none => callsAlts p as
  | .cases _ as (some k) => callsAlts p as && calls p k
  | .jp _ _ b k => calls p b && calls p k
  | .guard _ a b => calls p a && calls p b
  | .jmp _ _ | .ret _ | .unreachable => true
def callsAlts (p : String → Bool) : List (Alt Code) → Bool
  | [] => true
  | .litAlt _ k :: as | .ctorAlt _ _ _ k :: as => calls p k && callsAlts p as
end

mutual
/-- Every body among the join points in scope, too. -/
def joinCalls (p : String → Bool) : JPEntry → Bool
  | .mk _ _ _ js b => joinsCall p js && calls p b
def joinsCall (p : String → Bool) : List JPEntry → Bool
  | [] => true
  | e :: es => joinCalls p e && joinsCall p es
end

mutual
theorem check_calls {sg : String → Option ObjTypes.Sig} {ret : Bool} : ∀ (c : Code) {js : ObjTypes.Joins} {G : List VarId},
    ObjTypes.check sg ret js G c = true → calls (fun f => (sg f).isSome) c = true
  | .letLit _ _ l k, _, _, h => by
    simp only [ObjTypes.check, Bool.and_eq_true] at h; rw [calls]; exact check_calls k h.2
  | .letOp _ _ _ _ k, _, _, h | .alloc _ _ _ _ k, _, _, h | .reuse _ _ _ _ _ k, _, _, h => by
    rw [ObjTypes.check, Bool.and_eq_true] at h; rw [calls]; exact check_calls k h.2
  | .rcInc _ _ k, _, _, h | .rcDec _ _ k, _, _, h => by rw [ObjTypes.check] at h; rw [calls]; exact check_calls k h
  | .call _ _ f _ k, _, _, h => by
    rw [ObjTypes.check, Bool.and_eq_true] at h
    rw [calls, Bool.and_eq_true]
    refine ⟨?_, check_calls k h.2⟩
    cases e : sg f with
    | none => rw [e] at h; exact absurd h.1 (by simp)
    | some _ => rfl
  | .cases _ as none, _, _, h => by rw [ObjTypes.check] at h; rw [calls]; exact checkAlts_calls as h
  | .cases _ as (some k), _, _, h => by
    rw [ObjTypes.check, Bool.and_eq_true] at h
    rw [calls, Bool.and_eq_true]; exact ⟨checkAlts_calls as h.1, check_calls k h.2⟩
  | .jp _ _ b k, _, _, h | .guard _ b k, _, _, h => by
    simp only [ObjTypes.check, Bool.and_eq_true] at h
    rw [calls, Bool.and_eq_true]; exact ⟨check_calls b h.1, check_calls k h.2⟩
  | .jmp _ _, _, _, _ | .ret _, _, _, _ | .unreachable, _, _, _ => by rw [calls]
theorem checkAlts_calls {sg : String → Option ObjTypes.Sig} {ret : Bool} : ∀ (as : List (Alt Code)) {js : ObjTypes.Joins}
    {G : List VarId}, ObjTypes.checkAlts sg ret js G as = true → callsAlts (fun f => (sg f).isSome) as = true
  | [], _, _, _ => by rw [callsAlts]
  | .litAlt _ k :: as, _, _, h | .ctorAlt _ _ _ k :: as, _, _, h => by
    rw [ObjTypes.checkAlts, Bool.and_eq_true] at h
    rw [callsAlts, Bool.and_eq_true]; exact ⟨check_calls k h.1, checkAlts_calls as h.2⟩
end

theorem matched_calls {p : String → Bool} {s : Val} {h : Heap} {env env' : VarEnv} {b : Code} {df : Option Code}
    (hd : ∀ d, df = some d → calls p d = true) : ∀ {as : List (Alt Code)}, callsAlts p as = true →
      matchCases s h env as df = some (env', b) → calls p b = true
  | [], _, hm => by
    simp only [matchCases, Option.map_eq_some_iff, Prod.mk.injEq] at hm
    obtain ⟨c, hc, -, rfl⟩ := hm; exact hd c hc
  | .litAlt l c :: as, ha, hm => by
    rw [callsAlts, Bool.and_eq_true] at ha
    simp only [matchCases] at hm
    split at hm
    · cases hm; exact ha.1
    · exact matched_calls hd ha.2 hm
  | .ctorAlt t os ss c :: as, ha, hm => by
    rw [callsAlts, Bool.and_eq_true] at ha
    simp only [matchCases] at hm
    repeat' split at hm
    all_goals first
      | (cases hm; done)
      | (cases hm; exact ha.1)
      | exact matched_calls hd ha.2 hm

theorem joinsCall_filter {p : String → Bool} (q : JPEntry → Bool) : ∀ {l : List JPEntry},
    joinsCall p l = true → joinsCall p (l.filter q) = true
  | [], h => h
  | e :: l, h => by
    rw [joinsCall, Bool.and_eq_true] at h
    rw [List.filter_cons]
    split
    · rw [joinsCall, Bool.and_eq_true]; exact ⟨h.1, joinsCall_filter q h.2⟩
    · exact joinsCall_filter q h.2

theorem joinsCall_find {p : String → Bool} {q : JPEntry → Bool} {e : JPEntry} : ∀ {l : List JPEntry},
    joinsCall p l = true → l.find? q = some e → joinCalls p e = true
  | [], _, hf => by cases hf
  | a :: l, h, hf => by
    rw [joinsCall, Bool.and_eq_true] at h
    rw [List.find?_cons] at hf
    split at hf
    · cases hf; exact h.1
    · exact joinsCall_find h.2 hf

/-- `ext` cut down to the names in `p`. -/
def narrow (p : String → Bool) (ext : ExtOracle) : ExtOracle := fun f vs h Q => p f = true ∧ ext f vs h Q

theorem eval_widen {p : String → Bool} {ext : ExtOracle} {m : Module} {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code}
    {Q : Val → Heap → Prop} (hE : OmniEval (progOf (narrow p ext) m) env jps h c Q) :
    OmniEval (progOf ext m) env jps h c Q := by
  induction hE with
  | ret h1 h2 h3 => exact .ret h1 h2 h3
  | letLit _ ih => exact .letLit ih
  | letOp h1 h2 _ ih => exact .letOp h1 h2 ih
  | alloc h1 h2 h3 _ ih => exact .alloc h1 h2 h3 ih
  | reuse h1 h2 h3 h4 _ ih => exact .reuse h1 h2 h3 h4 ih
  | rcInc h1 h2 _ ih => exact .rcInc h1 h2 ih
  | rcDec h1 h2 _ ih => exact .rcDec h1 h2 ih
  | callInternal h1 h2 h3 _ _ ih1 ih2 => exact .callInternal h1 h2 h3 ih1 ih2
  | callExtern h1 h2 h3 _ ih => exact .callExtern h1 h2 h3.2 ih
  | cases h1 h2 _ ih => exact .cases h1 h2 ih
  | jp _ ih => exact .jp ih
  | jmp h1 h2 h3 _ ih => exact .jmp h1 h2 h3 ih
  | guardTrue h1 _ ih => exact .guardTrue h1 ih
  | guardFalse h1 _ ih => exact .guardFalse h1 ih

/-- The names outside `m` with a known signature. -/
def known (m : Module) (f : String) : Bool := (ObjTypes.outside m.externSigs f).isSome

theorem eval_narrow {ext : ExtOracle} {m : Module} (T : ObjTypes.typed m = true) {env : VarEnv} {jps : JPEnv} {h : Heap}
    {c : Code} {Q : Val → Heap → Prop} (hE : OmniEval (progOf ext m) env jps h c Q) :
    calls (fun f => (ObjTypes.sigOf m f).isSome) c = true → joinsCall (fun f => (ObjTypes.sigOf m f).isSome) jps = true →
    OmniEval (progOf (narrow (known m) ext) m) env jps h c Q := by
  induction hE with
  | ret h1 h2 h3 => exact fun _ _ => .ret h1 h2 h3
  | letLit _ ih => intro hc hj; rw [calls] at hc; exact .letLit (ih hc hj)
  | letOp h1 h2 _ ih => intro hc hj; rw [calls] at hc; exact .letOp h1 h2 (ih hc hj)
  | alloc h1 h2 h3 _ ih => intro hc hj; rw [calls] at hc; exact .alloc h1 h2 h3 (ih hc hj)
  | reuse h1 h2 h3 h4 _ ih => intro hc hj; rw [calls] at hc; exact .reuse h1 h2 h3 h4 (ih hc hj)
  | rcInc h1 h2 _ ih => intro hc hj; rw [calls] at hc; exact .rcInc h1 h2 (ih hc hj)
  | rcDec h1 h2 _ ih => intro hc hj; rw [calls] at hc; exact .rcDec h1 h2 (ih hc hj)
  | callInternal h1 h2 h3 _ _ ih1 ih2 =>
    intro hc hj
    rw [calls, Bool.and_eq_true] at hc
    exact .callInternal h1 h2 h3
      (ih1 (check_calls _ (List.all_eq_true.mp T _ (List.mem_of_find?_eq_some h2))) (by rw [joinsCall]))
      fun v h' q => ih2 v h' q hc.2 hj
  | callExtern h1 h2 h3 _ ih =>
    intro hc hj
    rw [calls, Bool.and_eq_true] at hc
    have hk := hc.1
    simp only [ObjTypes.sigOf, show m.decls.find? _ = none from h2] at hk
    exact .callExtern h1 h2 ⟨hk, h3⟩ fun v h' q => ih v h' q hc.2 hj
  | @cases env jps h x v as df env' b Q h1 h2 _ ih =>
    intro hc hj
    cases df with
    | none => rw [calls] at hc; exact .cases h1 h2 (ih (matched_calls (by simp) hc h2) hj)
    | some d =>
      rw [calls, Bool.and_eq_true] at hc
      exact .cases h1 h2 (ih (matched_calls (by simpa using hc.2) hc.1 h2) hj)
  | jp _ ih =>
    intro hc hj
    rw [calls, Bool.and_eq_true] at hc
    exact .jp (ih hc.2 (by
      rw [joinsCall, joinCalls, Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨hj, hc.1⟩, joinsCall_filter _ hj⟩))
  | jmp h1 h2 h3 _ ih =>
    intro _ hj
    have he := joinsCall_find hj h2
    have hb := he
    rw [joinCalls, Bool.and_eq_true] at hb
    exact .jmp h1 h2 h3 (ih hb.2 (by rw [joinsCall, Bool.and_eq_true]; exact ⟨he, joinsCall_filter _ hb.1⟩))
  | guardTrue h1 _ ih => intro hc hj; rw [calls, Bool.and_eq_true] at hc; exact .guardTrue h1 (ih hc.1 hj)
  | guardFalse h1 _ ih => intro hc hj; rw [calls, Bool.and_eq_true] at hc; exact .guardFalse h1 (ih hc.2 hj)

/-- **What the check buys.** If the source passes, a refinement needs the laws only for functions with a known
signature. Nothing is asked of the others, since the module does not call them. -/
theorem refines_of_narrow {ext : ExtOracle} {Adm : DeclAdmitted} {m m' : Module} (T : ObjTypes.typed m = true)
    (hR : ModRefines (narrow (known m) ext) Adm m m') : ModRefines ext Adm m m' := by
  intro fn d hd
  obtain ⟨d', hd', hp, hr⟩ := hR fn d hd
  exact ⟨d', hd', hp, fun roots env h Q hA hQ hE => eval_widen (hr roots env h Q hA hQ (eval_narrow T hE
    (check_calls _ (List.all_eq_true.mp T _ (List.mem_of_find?_eq_some hd))) (by rw [joinsCall])))⟩

/-- `ObjExt` speaks of known names only, so cutting down keeps it. -/
theorem objExt_narrow {sigs : List (String × List LNIRType × LNIRType)} {ext : ExtOracle} {p : String → Bool}
    (hX : ObjExt sigs ext) : ObjExt sigs (narrow p ext) :=
  fun f s hs vs h Q hf hh hE => ⟨hE.1, hX f s hs vs h Q hf hh hE.2⟩

/-- What the ingest keeps passes the check. -/
theorem keep_typed : ∀ (fuel : Nat) (m : Module), ObjTypes.typed (KnownCalls.keep fuel m) = true
  | 0, _ => rfl
  | fuel + 1, m => by
    rw [KnownCalls.keep]; split
    · assumption
    · exact keep_typed fuel _

/-! ## The address of an object -/

/-- Returns the address of its argument, as `ptrAddrUnsafe` does. -/
def address : ExtOracle := fun f vs h Q =>
  f = "lean_native_rt_ptr_addr" ∧ ∃ a, vs = [.ptr a] ∧ Q (.word .i64 (BitVec.ofNat 64 a)) h

/-- The law `ExtRename` is false for it: an equal object at another address gives another result. -/
theorem address_not_rename (m : Module) : ¬ HeapRename.ExtRename 0 (progOf address m) := by
  intro hX
  have hρ : ∀ {a b : Addr}, (fun a => if a = 0 then some 1 else none : HeapRename.AMap) a = some b → a = 0 ∧ b = 1 := by
    intro a b h; simp only at h; split at h <;> simp_all
  have hrel : HeapRename.HeapRel 0 (fun a => if a = 0 then some 1 else none) ⟨[], 1⟩ ⟨[], 2⟩ := by
    refine ⟨?_, ?_, Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, List.nodup_nil, List.nodup_nil⟩
    · intro a a' b h h'; rw [(hρ h).1, (hρ h').1]
    · rintro a b _ (h | h) <;> exact absurd h (Nat.not_lt_zero _)
    · intro a b h; rw [(hρ h).1, (hρ h).2]; exact ⟨Nat.zero_lt_one, Nat.one_lt_two⟩
    · intro a h; simp [Heap.isLive, Heap.lookup?] at h
    · intro a h; simp [Heap.isLive, Heap.lookup?] at h
    · intro a b _; simp [Heap.lookup?, HeapRename.OptObjRel]
    · intro c h; simp at h
    · intro c h; simp at h
  obtain ⟨-, a, ha, h⟩ := hX "lean_native_rt_ptr_addr" [.ptr 0] [.ptr 1] _ _ _ (fun v _ => v = .word .i64 0#64)
    ⟨rfl, 0, rfl, rfl⟩ hrel ⟨⟨1, rfl, rfl⟩, trivial⟩
  cases ha
  obtain ⟨_, -, _, _, rfl, hv, -⟩ := h
  exact absurd hv (by simp [HeapRename.ValRel])

theorem address_unknown : ObjTypes.outside [] "lean_native_rt_ptr_addr" = none := by decide

/-- A caller of it does not pass, whatever its mark says. -/
theorem address_refused (x y : VarId) (k : Code) (name : String) (hn : name ≠ "lean_native_rt_ptr_addr") :
    ObjTypes.typed { moduleName := "M", decls := [{ name, params := [{ id := x, ty := .obj }], retTy := .scalar .i64, body := .call y (.scalar .i64) "lean_native_rt_ptr_addr" [x] k }] } = false := by
  have h : ObjTypes.sigOf { moduleName := "M", decls := [{ name, params := [{ id := x, ty := .obj }], retTy := .scalar .i64, body := .call y (.scalar .i64) "lean_native_rt_ptr_addr" [x] k }] } "lean_native_rt_ptr_addr" = none := by
    simp only [ObjTypes.sigOf, List.find?_cons, List.find?_nil, beq_eq_false_iff_ne.mpr hn]
    exact address_unknown
  simp only [ObjTypes.typed, List.all_cons, List.all_nil, ObjTypes.check, h, Bool.false_and]

end LeanNative.Proofs.Passes.KnownCallsProofs
