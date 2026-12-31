import LeanNative.Proofs.Ingest.IngestSoundFinal
import LeanNative.Proofs.Ingest.IngestCert

/-!
# Ingestion of a part of a program (`LeanNative.Proofs.Ingest.IngestPart`)

`ingest_sound_final` speaks about a whole module: one declaration outside the fragment, and it says nothing about any
other. `main` always is one, because it takes the world token. Production keeps such a declaration in stock C and goes
on with the rest.

Here the conditions concern only the declarations `keep` and the calls that leave them.

* `ingest_sound_part`: the other functions of the program may be called. What is needed of them is a premise about
  their runs (`OracleAgree`, `ExtResultsConform` for `srcOutOn` and `tgtRuns`).
* `ingest_sound_closed`: no direct call goes to a function of the program outside `keep` (`closedOut`). The premises are those of
  `ingest_sound_final` about the runtime, and nothing is asked of the other declarations.

Both ask that no parameter and no variable is a world token. `ingest_sound_part_world` and `ingest_sound_closed_world` do
not, and the lowered function gets the arguments that are no world tokens (`eraseWorld`). The others follow from them.

The theorems `_on` hold for runs whose in-place stores go into objects with `ok` (`LCNFEvalOn ok`), and ask the store laws
of the runtime for such objects only (`ShimAgreeOn ok`). The names without `_on` are the case `CtorObj`: stores into
constructors.

`loweredIn` compares the module with the sources through `IngestValidate.validateDecl`, the validator `build-exe` runs.
-/

namespace LeanNative.Proofs.Ingest

open Lean.Compiler.LCNF (Code Decl Alt Param LetValue Arg LetDecl)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-! ## The part and what lies outside -/

/-- The declarations named by `keep` that have a parameter. -/
def part (keep : List Lean.Name) (ds : List (Decl .impure)) : List (Decl .impure) :=
  ds.filter fun d => keep.contains d.name && !d.params.isEmpty

/-- A call of `f` in the source program: its body, or the outside world. -/
def srcRunsOn (ok : HeapObj → Prop) (lp : LProg) (f : Lean.Name) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  (∃ dd body ρ, findLocal lp f = some dd ∧ dd.value = .code body ∧ bindL? dd.params.toList args [] = some ρ ∧
    LCNFEvalOn ok lp ρ [] h body Q) ∨ (findLocal lp f = none ∧ lp.extCall f args h Q)

/-- `srcRunsOn`, for the callees that `out` allows. -/
def srcOutOn (ok : HeapObj → Prop) (out : Lean.Name → Bool) (lp : LProg) (f : Lean.Name) (args : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop := out f = true ∧ srcRunsOn ok lp f args h Q

/-- `srcOutOn` without a condition on stores. -/
abbrev srcOut : (Lean.Name → Bool) → LProg → Lean.Name → List Val → Heap → (Val → Heap → Prop) → Prop := srcOutOn AnyObj

/-- A call of the symbol `s` in the module: its body, or the outside world. -/
def tgtRuns (p : ProgEnv) (s : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  (∃ d env, p.decls.find? (·.name == s) = some d ∧ bindParamList d.params args [] = some env ∧
    OmniEval p env [] h d.body Q) ∨ (p.decls.find? (·.name == s) = none ∧ p.extCall s args h Q)

theorem findLocalIn_part (keep : List Lean.Name) (ds : List (Decl .impure)) (f : Lean.Name) :
    findLocalIn (part keep ds) f = if keep.contains f then findLocalIn ds f else none := by
  unfold findLocalIn part
  rw [List.find?_filter]
  split
  · rename_i hk
    congr 1; funext d
    by_cases hd : d.name = f
    · subst hd; rw [hk]; cases d.params.isEmpty <;> simp
    · simp [hd]
  · rename_i hk
    rw [List.find?_eq_none]
    intro d _ hd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    exact hk (hd.2.1 ▸ hd.1.1)

/-- The callees that a function of the part `S` may have: `S` itself, and what `out` allows. -/
def callable (out : Lean.Name → Bool) (S : List (Decl .impure)) (f : Lean.Name) : Bool :=
  out f || (findLocalIn S f).isSome

theorem callable_out {out S f} (h : callable out S f = true) (hS : findLocalIn S f = none) : out f = true := by
  simpa [callable, hS] using h

theorem tabled_filter {callees : List (Lean.Name × CalleeInfo)} {out : Lean.Name → Bool} {f : Lean.Name} {info}
    (h : tabled (callees.filter (out ·.1)) f = some info) : out f = true := by
  obtain ⟨e, he, rfl, -⟩ := tabled_key h
  exact (List.mem_filter.1 he).2

/-! ## The calls of a run -/

section Calls
variable (S : List (Decl .impure)) (C : List (Lean.Name × CalleeInfo))

/-- `callsAux` with some fuel, in some class environment. -/
def CodeCalls (c : Code .impure) : Prop := ∃ m Γ, callsAux S C m Γ c = true

mutual
/-- `CodeCalls` for a join point and the join points it captured. -/
def JoinCalls : LJPEntry → Prop
  | .mk _ _ _ caps body => CodeCalls S C body ∧ JoinsCalls caps

def JoinsCalls : List LJPEntry → Prop
  | [] => True
  | e :: r => JoinCalls e ∧ JoinsCalls r
end

variable {S C}

theorem joinsCalls_filter (f : LJPEntry → Bool) :
    ∀ {l : List LJPEntry}, JoinsCalls S C l → JoinsCalls S C (l.filter f)
  | [], _ => by simp [JoinsCalls]
  | e :: r, h => by
    simp only [JoinsCalls] at h
    simp only [List.filter_cons]
    split
    · exact ⟨h.1, joinsCalls_filter f h.2⟩
    · exact joinsCalls_filter f h.2

theorem joinsCalls_find {f : LJPEntry → Bool} :
    ∀ {l : List LJPEntry} {e : LJPEntry}, JoinsCalls S C l → l.find? f = some e → JoinCalls S C e
  | [], _, _, hf => by simp at hf
  | e' :: r, e, h, hf => by
    simp only [JoinsCalls] at h
    simp only [List.find?_cons] at hf
    split at hf
    · cases hf; exact h.1
    · exact joinsCalls_find h.2 hf

theorem CodeCalls.letInv {d : LetDecl .impure} {k} (h : CodeCalls S C (.let d k)) :
    CodeCalls S C k ∧ ∃ Γ dc, letCallsOK S C Γ dc d.value = true := by
  obtain ⟨m, Γ, h⟩ := h
  cases m with
  | zero => simp [callsAux] at h
  | succ m =>
    simp only [callsAux] at h
    split at h
    · rw [Bool.and_eq_true] at h; exact ⟨⟨_, _, h.2⟩, _, _, h.1⟩
    · cases h

theorem CodeCalls.casesInv {tn rt x} {alts : Array (Alt .impure)} (h : CodeCalls S C (.cases (.mk tn rt x alts)))
    {t body} (hs : selectAlt t alts.toList = some body) : CodeCalls S C body := by
  obtain ⟨m, Γ, h⟩ := h
  cases m with
  | zero => simp [callsAux] at h
  | succ m =>
    simp only [callsAux, List.all_eq_true] at h
    obtain ⟨alt, ha, rfl⟩ := selectAlt_mem hs
    exact ⟨m, Γ, h alt ha⟩

theorem CodeCalls.jpInv {f bn ps ty body k} (h : CodeCalls S C (.jp (.mk f bn ps ty body) k)) :
    CodeCalls S C body ∧ CodeCalls S C k := by
  obtain ⟨m, Γ, h⟩ := h
  cases m with
  | zero => simp [callsAux] at h
  | succ m =>
    simp only [callsAux] at h
    split at h
    · rw [Bool.and_eq_true] at h; exact ⟨⟨_, _, h.1⟩, _, _, h.2⟩
    · cases h

/-- A statement that binds nothing. -/
theorem CodeCalls.step {c k : Code .impure} (hc : ∀ m Γ, callsAux S C (m + 1) Γ c = callsAux S C m Γ k)
    (h : CodeCalls S C c) : CodeCalls S C k := by
  obtain ⟨m, Γ, h⟩ := h
  cases m with
  | zero => simp [callsAux] at h
  | succ m => exact ⟨m, Γ, hc m Γ ▸ h⟩

theorem declCallsOK_code {d : Decl .impure} {c} (hc : d.value = .code c) (h : declCallsOK S C d = true) :
    CodeCalls S C c := by
  simp only [declCallsOK, hc] at h
  split at h
  · exact ⟨_, _, h⟩
  · cases h

/-- A call of a function that is no scalar primitive goes to `S` or to a tabled callee. -/
theorem letCallsOK_call {Γ dc v fn args} (h : letCallsOK S C Γ dc v = true) (hv : v = .fap fn args)
    (hnp : ∀ ws, lcnfScalarFap fn ws = none) (hS : findLocalIn S fn = none) : ∃ info, tabled C fn = some info := by
  subst hv
  simp only [letCallsOK, callOK, matchScalarPrimOp?_none_of_nonprim hnp, hS] at h
  cases ht : tabled C fn with
  | none => simp [ht] at h
  | some info => exact ⟨info, rfl⟩
end Calls

/-! ## A run of the program is a run of the part -/

/-- The part as a program. Its outside world is everything else. -/
def partProg (ok : HeapObj → Prop) (keep : List Lean.Name) (out : Lean.Name → Bool) (lp : LProg) : LProg :=
  { decls := part keep lp.decls, extCall := srcOutOn ok out lp, applyCall := lp.applyCall }

theorem lcnf_to_part {ok : HeapObj → Prop} {lp : LProg} {keep : List Lean.Name} {out : Lean.Name → Bool}
    {callees : List (Lean.Name × CalleeInfo)}
    (hS : ∀ d ∈ part keep lp.decls,
      declCallsOK (part keep lp.decls) (callees.filter (callable out (part keep lp.decls) ·.1)) d = true)
    {ρ : LEnv} {jps : List LJPEntry} {h : Heap} {c : Code .impure} {Q : Val → Heap → Prop}
    (hev : LCNFEvalOn ok lp ρ jps h c Q)
    (hc : CodeCalls (part keep lp.decls) (callees.filter (callable out (part keep lp.decls) ·.1)) c)
    (hj : JoinsCalls (part keep lp.decls) (callees.filter (callable out (part keep lp.decls) ·.1)) jps) :
    LCNFEvalOn ok (partProg ok keep out lp) ρ jps h c Q := by
  induction hev with
  | ret hx hwf hQ => exact .ret hx hwf hQ
  | lit h1 h2 _ ih => exact .lit h1 h2 (ih hc.letInv.1 hj)
  | erased h1 _ ih => exact .erased h1 (ih hc.letInv.1 hj)
  | oproj h1 h2 h3 h4 _ ih => exact .oproj h1 h2 h3 h4 (ih hc.letInv.1 hj)
  | uproj h1 h2 h3 h4 _ ih => exact .uproj h1 h2 h3 h4 (ih hc.letInv.1 hj)
  | sproj h1 h2 h3 h4 h5 _ ih => exact .sproj h1 h2 h3 h4 h5 (ih hc.letInv.1 hj)
  | ctorBool h1 h2 _ ih => exact .ctorBool h1 h2 (ih hc.letInv.1 hj)
  | ctorNullary h1 h2 h3 h4 h5 _ ih => exact .ctorNullary h1 h2 h3 h4 h5 (ih hc.letInv.1 hj)
  | ctorAlloc h1 h2 h3 h4 h5 h6 _ ih => exact .ctorAlloc h1 h2 h3 h4 h5 h6 (ih hc.letInv.1 hj)
  | resetExcl h1 h2 h3 h4 h5 _ ih => exact .resetExcl h1 h2 h3 h4 h5 (ih hc.letInv.1 hj)
  | resetShared h1 h2 h3 h4 h5 _ ih => exact .resetShared h1 h2 h3 h4 h5 (ih hc.letInv.1 hj)
  | reuseAlloc h1 h2 h3 h4 h5 _ ih => exact .reuseAlloc h1 h2 h3 h4 h5 (ih hc.letInv.1 hj)
  | reuseInPlace h1 h2 h3 h4 _ ih => exact .reuseInPlace h1 h2 h3 h4 (ih hc.letInv.1 hj)
  | boxSmall h1 h2 h3 h4 _ ih => exact .boxSmall h1 h2 h3 h4 (ih hc.letInv.1 hj)
  | boxWide h1 h2 h3 h4 h5 _ ih => exact .boxWide h1 h2 h3 h4 h5 (ih hc.letInv.1 hj)
  | unboxSmall h1 h2 h3 h4 _ ih => exact .unboxSmall h1 h2 h3 h4 (ih hc.letInv.1 hj)
  | unboxWide h1 h2 h3 h4 h5 h6 _ ih => exact .unboxWide h1 h2 h3 h4 h5 h6 (ih hc.letInv.1 hj)
  | isShared h1 h2 h3 _ ih => exact .isShared h1 h2 h3 (ih hc.letInv.1 hj)
  | fvarCopy h1 h2 h3 _ ih => exact .fvarCopy h1 h2 h3 (ih hc.letInv.1 hj)
  | fvarApp h1 h2 h3 h4 h5 _ ihK =>
    exact .fvarApp h1 h2 h3 h4 h5 fun v hm q => ihK v hm q hc.letInv.1 hj
  | fapPrim h1 h2 h3 _ ih => exact .fapPrim h1 h2 h3 (ih hc.letInv.1 hj)
  | @fapLocal ρ jps h d fn args vs dd body ρ' k Q Qmid h1 h2 h3 h4 h5 h6 hB _ ihB ihK =>
    obtain ⟨hk, Γ, dc, hl⟩ := hc.letInv
    have hf := findLocalIn_part keep lp.decls fn
    by_cases hin : keep.contains fn = true
    · rw [ite_eq_left hin] at hf
      have hf' : findLocalIn (part keep lp.decls) fn = some dd := hf.trans h4
      exact .fapLocal h1 h2 h3 hf' h5 h6
        (ihB (declCallsOK_code h5 (hS dd (findLocalIn_mem hf').1)) trivial) fun v hm q => ihK v hm q hk hj
    · rw [ite_eq_right hin] at hf
      obtain ⟨info, ht⟩ := letCallsOK_call hl h1 h3 hf
      exact .fapExt h1 h2 h3 hf ⟨callable_out (tabled_filter ht) hf, .inl ⟨dd, body, ρ', h4, h5, h6, hB⟩⟩
        fun v hm q => ihK v hm q hk hj
  | @fapExt ρ jps h d fn args vs k Q Qmid h1 h2 h3 h4 h5 _ ihK =>
    obtain ⟨hk, Γ, dc, hl⟩ := hc.letInv
    have hf : findLocalIn (part keep lp.decls) fn = none := by
      rw [findLocalIn_part]; split
      · exact h4
      · rfl
    obtain ⟨info, ht⟩ := letCallsOK_call hl h1 h3 hf
    exact .fapExt h1 h2 h3 hf ⟨callable_out (tabled_filter ht) hf, .inr ⟨h4, h5⟩⟩ fun v hm q => ihK v hm q hk hj
  | inc h1 h2 h3 _ ih => exact .inc h1 h2 h3 (ih (hc.step fun _ _ => by simp only [callsAux]) hj)
  | dec h1 h2 h3 _ ih => exact .dec h1 h2 h3 (ih (hc.step fun _ _ => by simp only [callsAux]) hj)
  | incPersistent h1 h2 _ ih => exact .incPersistent h1 h2 (ih (hc.step fun _ _ => by simp only [callsAux]) hj)
  | decPersistent h1 h2 _ ih => exact .decPersistent h1 h2 (ih (hc.step fun _ _ => by simp only [callsAux]) hj)
  | decKnown h1 h2 h3 h4 _ ih =>
    exact .decKnown h1 h2 h3 h4 (ih (hc.step fun _ _ => by simp only [callsAux]) hj)
  | delPtr h1 h2 h3 _ ih => exact .delPtr h1 h2 h3 (ih (hc.step fun _ _ => by simp only [callsAux]) hj)
  | delScalar h1 _ ih => exact .delScalar h1 (ih (hc.step fun _ _ => by simp only [callsAux]) hj)
  | oset h1 h2 h3 h4 _ ih => exact .oset h1 h2 h3 h4 (ih (hc.step fun _ _ => by simp only [callsAux]) hj)
  | uset h1 h2 h3 h4 h5 h6 _ ih => exact .uset h1 h2 h3 h4 h5 h6 (ih (hc.step fun _ _ => by simp only [callsAux]) hj)
  | sset h1 h2 h3 h4 h5 h6 _ ih => exact .sset h1 h2 h3 h4 h5 h6 (ih (hc.step fun _ _ => by simp only [callsAux]) hj)
  | setTag h1 h2 h3 _ ih => exact .setTag h1 h2 h3 (ih (hc.step fun _ _ => by simp only [callsAux]) hj)
  | cases h1 h2 h3 _ ih => exact .cases h1 h2 h3 (ih (hc.casesInv h3) hj)
  | jp _ ih => exact .jp (ih hc.jpInv.2 ⟨⟨hc.jpInv.1, hj⟩, joinsCalls_filter _ hj⟩)
  | jmp h1 h2 h3 _ ih =>
    have hb := joinsCalls_find hj h2
    simp only [JoinCalls] at hb
    exact .jmp h1 h2 h3 (ih hb.1 ⟨⟨hb.1, hb.2⟩, joinsCalls_filter _ hb.2⟩)

/-! ## A run of the lowered part is a run of the module -/

theorem omni_of_part {p : ProgEnv} {ds : List LNIR0.Decl}
    (hD : ∀ d ∈ ds, p.decls.find? (·.name == d.name) = some d)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : LNIR0.Code} {Q : Val → Heap → Prop}
    (hev : OmniEval { decls := ds, extCall := tgtRuns p } env jps h c Q) : OmniEval p env jps h c Q := by
  induction hev with
  | ret a b q => exact .ret a b q
  | letLit _ ih => exact .letLit ih
  | letOp a b _ ih => exact .letOp a b ih
  | alloc a b d _ ih => exact .alloc a b d ih
  | reuse a b d e _ ih => exact .reuse a b d e ih
  | rcInc a b _ ih => exact .rcInc a b ih
  | rcDec a b _ ih => exact .rcDec a b ih
  | callInternal a hf b _ _ ihb ihk =>
    have hn := List.find?_some hf
    rw [beq_iff_eq] at hn
    exact .callInternal a (hn ▸ hD _ (List.mem_of_find?_eq_some hf)) b ihb ihk
  | callExtern a _ hx _ ihk =>
    rcases hx with ⟨d, env', hf, hb, hr⟩ | ⟨hf, hx⟩
    · exact .callInternal a hf hb hr ihk
    · exact .callExtern a hf hx ihk
  | cases a hm _ ih => exact .cases a hm ih
  | jp _ ih => exact .jp ih
  | jmp a hf b _ ih => exact .jmp a hf b ih
  | guardTrue a _ ih => exact .guardTrue a ih
  | guardFalse a _ ih => exact .guardFalse a ih

theorem shimAgree_part {ok : HeapObj → Prop} {p : ProgEnv} {ds : List LNIR0.Decl}
    (hD : ∀ d ∈ ds, p.decls.find? (·.name == d.name) = some d) (hS : ShimAgreeOn ok p) :
    ShimAgreeOn ok { decls := ds, extCall := tgtRuns p } where
  ext := by
    intro s hs
    rw [List.find?_eq_none]
    intro d hd hb
    have h1 := hS.ext s hs
    rw [← beq_iff_eq.1 hb, hD d hd] at h1
    cases h1
  oset := fun h h' a i v Q h1 h2 h3 h4 h5 => .inr ⟨hS.ext _ (.inl rfl), hS.oset h h' a i v Q h1 h2 h3 h4 h5⟩
  uset := fun h h' a o i j b Q h1 h2 h3 h4 h5 h6 =>
    .inr ⟨hS.ext _ (.inr (.inl rfl)), hS.uset h h' a o i j b Q h1 h2 h3 h4 h5 h6⟩
  sset := fun ty shim sw s h h' a o i off b Q h1 h2 h3 h4 h5 h6 h7 h8 =>
    .inr ⟨hS.ext _ (.inr (.inr (.inr (.inr ⟨ty, sw, h1⟩)))), hS.sset ty shim sw s h h' a o i off b Q h1 h2 h3 h4 h5 h6 h7 h8⟩
  setTag := fun h h' a c Q h1 h2 h3 h4 => .inr ⟨hS.ext _ (.inr (.inr (.inl rfl))), hS.setTag h h' a c Q h1 h2 h3 h4⟩
  del := fun h h' v Q h1 h2 => .inr ⟨hS.ext _ (.inr (.inr (.inr (.inl rfl)))), hS.del h h' v Q h1 h2⟩

/-! ## The checks -/

/-- **Checked**: the module `made` contains the lowering of every declaration in `S`. -/
def loweredIn (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo)) (S : List (Decl .impure))
    (made : List LNIR0.Decl) : Bool :=
  S.all fun d =>
    match lowerImpureDecl d pkgPfx 16384 callees, made.find? (·.name == mangleDeclName pkgPfx d.name) with
    | .ok a, some b =>
      IngestValidate.validateDecl d a pkgPfx 16384 callees && IngestValidate.validateDecl d b pkgPfx 16384 callees
    | _, _ => false

/-- **Checked**: the conditions of `ingest_sound_final` for the part `keep`, which calls itself and `out` only. -/
def partOK (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo)) (ds : List (Decl .impure))
    (keep : List Lean.Name) (out : Lean.Name → Bool) (made : List LNIR0.Decl) : Bool :=
  let S := part keep ds
  ProgInFragment { decls := S } callees && progSimFrag { decls := S } callees &&
    MangleInjective pkgPfx (S.map (·.name)) callees && S.all (declCallsOK S (callees.filter (callable out S ·.1))) &&
    loweredIn pkgPfx callees S made

/-- **Checked**: the conditions of `ingest_sound_final_world` for the part `keep`, which calls itself and `out` only. -/
def partOKW (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo)) (ds : List (Decl .impure))
    (keep : List Lean.Name) (out : Lean.Name → Bool) (made : List LNIR0.Decl) : Bool :=
  let S := part keep ds
  ProgInFragment { decls := S } callees && progSimFragW { decls := S } callees &&
    MangleInjective pkgPfx (S.map (·.name)) callees && S.all (declCallsOK S (callees.filter (callable out S ·.1))) &&
    loweredIn pkgPfx callees S made

theorem partOKW_of_partOK {pkgPfx callees ds keep out made} (h : partOK pkgPfx callees ds keep out made = true) :
    partOKW pkgPfx callees ds keep out made = true := by
  simp only [partOK, Bool.and_eq_true] at h
  simp only [partOKW, Bool.and_eq_true]
  exact ⟨⟨⟨⟨h.1.1.1.1, progSimFragW_of_progSimFrag h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- Without a world parameter the lowered function gets all arguments. -/
theorem partOK_args {pkgPfx callees ds keep out made} (h : partOK pkgPfx callees ds keep out made = true)
    {d : Decl .impure} (hd : d ∈ part keep ds) {code} (hcode : d.value = .code code) {args : List Val} {ρ : LEnv}
    (hbind : bindL? d.params.toList args [] = some ρ) : eraseWorld d.params.toList args = args := by
  simp only [partOK, Bool.and_eq_true] at h
  exact eraseWorld_noWorld _ _ (fun p hp => notVoidTy_ne ((progSimFrag_decl h.1.1.1.2 hd hcode).1 p hp))
    (bindL_length _ _ _ _ hbind)

theorem loweredIn_find {pkgPfx callees S made} (h : loweredIn pkgPfx callees S made = true) {d : Decl .impure}
    (hd : d ∈ S) : ∃ dN, lowerImpureDecl d pkgPfx 16384 callees = .ok dN ∧
      made.find? (·.name == mangleDeclName pkgPfx d.name) = some dN := by
  have h1 := List.all_eq_true.1 h d hd
  split at h1
  · rename_i a b ha hb
    rw [Bool.and_eq_true] at h1
    exact ⟨a, ha, core_validateDecl_unique h1.1 h1.2 ▸ hb⟩
  · cases h1

theorem mapM_ok_of_all {α β ε : Type} (f : α → Except ε β) :
    ∀ l : List α, (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ l', l.mapM f = .ok l'
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, hbs⟩ := mapM_ok_of_all f as fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs, bind, Except.bind, pure, Except.pure]⟩

theorem rel2_mem_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Rel2 R l l' →
    ∀ b ∈ l', ∃ a ∈ l, R a b
  | [], [], _, _, hb => by cases hb
  | a :: as, b' :: bs, ⟨h1, h2⟩, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self .., h1⟩
    · obtain ⟨a', ha, hr⟩ := rel2_mem_right h2 b hb
      exact ⟨a', List.mem_cons_of_mem _ ha, hr⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- The lowered part, and where the module has it. -/
theorem loweredIn_ingest {pkgPfx callees S made} (h : loweredIn pkgPfx callees S made = true) :
    ∃ ds, ingestDecls pkgPfx callees S = .ok ds ∧ ∀ d ∈ ds, made.find? (·.name == d.name) = some d := by
  obtain ⟨ds, hds⟩ := mapM_ok_of_all (fun d => lowerImpureDecl d pkgPfx 16384 callees)
    (S.filter fun d => !d.params.isEmpty) fun d hd =>
      let ⟨dN, h1, _⟩ := loweredIn_find h (List.mem_filter.1 hd).1; ⟨dN, h1⟩
  refine ⟨ds, hds, fun dN hd => ?_⟩
  obtain ⟨d, hdS, hl⟩ := rel2_mem_right (mapM_ok_rel2 _ _ _ hds) dN hd
  obtain ⟨dN', hl', hf⟩ := loweredIn_find h (List.mem_filter.1 hdS).1
  have hl2 : lowerImpureDecl d pkgPfx 16384 callees = .ok dN := hl
  have he : dN' = dN := Except.ok.inj (hl'.symm.trans hl2)
  have hn : dN.name = mangleDeclName pkgPfx d.name := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := lowerImpureDecl_inv hl2; rfl
  rw [← he, show dN'.name = mangleDeclName pkgPfx d.name by rw [he, hn]]
  exact hf

/-! ## The theorems -/

/-- **Ingestion of a part, with world tokens.** As `ingest_sound_part`; the lowered function gets the arguments that are
no world tokens. -/
theorem ingest_sound_part_world_on {ok : HeapObj → Prop} {lp : LProg} {p : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)}
    {keep : List Lean.Name} {out : Lean.Name → Bool}
    (hC : partOKW pkgPfx callees lp.decls keep out p.decls = true)
    (hX : ExtResultsConform callees (srcOutOn ok out lp)) (hXA : ApplyResultsConform lp.applyCall)
    (hO : OracleAgree callees (srcOutOn ok out lp) (tgtRuns p)) (hOA : ApplyAgree lp.applyCall (tgtRuns p))
    (hShim : ShimAgreeOn ok p) {d : Decl .impure} (hd : d ∈ part keep lp.decls)
    {code : Code .impure} (hcode : d.value = .code code)
    {args : List Val} {h : Heap} (hI : InputsConform d args h)
    {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {Q : Val → Heap → Prop} (hev : LCNFEvalOn ok lp ρ [] h code Q) :
    ∃ dN envN, p.decls.find? (·.name == mangleDeclName pkgPfx d.name) = some dN ∧
      bindParamList dN.params (eraseWorld d.params.toList args) [] = some envN ∧ OmniEval p envN [] h dN.body Q ∧
      ∃ r, tclsOf? (retTypeExpr (d.params.size + 4) d.type) = some r ∧
        OmniEval p envN [] h dN.body (fun v h' => Q v h' ∧ ValConf r v ∧ HeapConf h') := by
  simp only [partOKW, Bool.and_eq_true] at hC
  obtain ⟨⟨⟨⟨hP, hF⟩, hM⟩, hCalls⟩, hL⟩ := hC
  have hCalls := List.all_eq_true.1 hCalls
  obtain ⟨ds, hds, hfind⟩ := loweredIn_ingest hL
  obtain ⟨dN, hlow, hdN⟩ := loweredIn_find hL hd
  have hrun := lcnf_to_part (out := out) hCalls hev (declCallsOK_code hcode (hCalls d hd)) trivial
  obtain ⟨envN, h1, h2, r, h3, h4⟩ := ingest_sound_world (lp := partProg ok keep out lp)
    (progN := { decls := ds, extCall := tgtRuns p }) hP hF hX hXA hO hOA (shimAgree_part hfind hShim) hds hM
    fapLocalSim_holds fapExtSim_holds hd hlow hcode
    hI hbind hrun
  exact ⟨dN, envN, hdN, h1, omni_of_part hfind h2, r, h3, omni_of_part hfind h4⟩

/-- `ingest_sound_part_world_on` for runs that store into constructors only. -/
theorem ingest_sound_part_world : type_of% (@ingest_sound_part_world_on CtorObj) := @ingest_sound_part_world_on CtorObj

/-- `ingest_sound_part_world_on` without a condition on stores. -/
theorem ingest_sound_part_world_any : type_of% (@ingest_sound_part_world_on AnyObj) :=
  @ingest_sound_part_world_on AnyObj

/-- **Ingestion of a part.** `keep` passes the checks. Then the module runs each of its functions as the source does,
if the callees outside `keep` do. The other declarations need not be in the fragment, nor in the module. -/
theorem ingest_sound_part_on {ok : HeapObj → Prop} {lp : LProg} {p : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)}
    {keep : List Lean.Name} {out : Lean.Name → Bool}
    (hC : partOK pkgPfx callees lp.decls keep out p.decls = true)
    (hX : ExtResultsConform callees (srcOutOn ok out lp)) (hXA : ApplyResultsConform lp.applyCall)
    (hO : OracleAgree callees (srcOutOn ok out lp) (tgtRuns p)) (hOA : ApplyAgree lp.applyCall (tgtRuns p))
    (hShim : ShimAgreeOn ok p) {d : Decl .impure} (hd : d ∈ part keep lp.decls)
    {code : Code .impure} (hcode : d.value = .code code)
    {args : List Val} {h : Heap} (hI : InputsConform d args h)
    {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {Q : Val → Heap → Prop} (hev : LCNFEvalOn ok lp ρ [] h code Q) :
    ∃ dN envN, p.decls.find? (·.name == mangleDeclName pkgPfx d.name) = some dN ∧
      bindParamList dN.params args [] = some envN ∧ OmniEval p envN [] h dN.body Q ∧
      ∃ r, tclsOf? (retTypeExpr (d.params.size + 4) d.type) = some r ∧
        OmniEval p envN [] h dN.body (fun v h' => Q v h' ∧ ValConf r v ∧ HeapConf h') := by
  have h := ingest_sound_part_world_on (partOKW_of_partOK hC) hX hXA hO hOA hShim hd hcode hI hbind hev
  rwa [partOK_args hC hd hcode hbind] at h

/-- `ingest_sound_part_on` for runs that store into constructors only. -/
theorem ingest_sound_part : type_of% (@ingest_sound_part_on CtorObj) := @ingest_sound_part_on CtorObj

/-- `ingest_sound_part_on` without a condition on stores. -/
theorem ingest_sound_part_any : type_of% (@ingest_sound_part_on AnyObj) := @ingest_sound_part_on AnyObj

/-- The symbol that ingest calls for a tabled callee. -/
def tabledSym (info : CalleeInfo) : String :=
  if info.arity == 0 && !info.isExtern then constReadSym info.sym else calleeCallSym info

/-- `f` is no function of the program, and its symbol is not declared in the module. -/
def closedOut (callees : List (Lean.Name × CalleeInfo)) (ds : List (Decl .impure)) (made : List LNIR0.Decl)
    (f : Lean.Name) : Bool :=
  (findLocalIn ds f).isNone && (tabled callees f).all fun info => (made.find? (·.name == tabledSym info)).isNone

/-- The module declares none of the runtime functions that call a closure. -/
def noApplyDecl (made : List LNIR0.Decl) : Bool :=
  made.all fun d => (List.range (maxApplyArity + 1)).all fun n => d.name != s!"lean_native_rt_apply_{n}"

theorem noApplyDecl_find {made : List LNIR0.Decl} (h : noApplyDecl made = true) {n : Nat} (hn : n ≤ maxApplyArity) :
    made.find? (·.name == s!"lean_native_rt_apply_{n}") = none := by
  rw [List.find?_eq_none]
  intro d hd
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h d hd) n (List.mem_range.2 (Nat.lt_succ_of_le hn))
  simpa using h1

/-- **Checked**: `keep` passes the checks and has no direct call to a function of the program outside `keep`. The module does not
declare the runtime functions that call a closure; this is asked also if `keep` calls none. -/
def closedPartOK (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo)) (ds : List (Decl .impure))
    (keep : List Lean.Name) (made : List LNIR0.Decl) : Bool :=
  partOK pkgPfx callees ds keep (closedOut callees ds made) made && noApplyDecl made

/-- **Checked**: `closedPartOK` with world tokens. -/
def closedPartOKW (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo)) (ds : List (Decl .impure))
    (keep : List Lean.Name) (made : List LNIR0.Decl) : Bool :=
  partOKW pkgPfx callees ds keep (closedOut callees ds made) made && noApplyDecl made

theorem closedPartOKW_of_closedPartOK {pkgPfx callees ds keep made}
    (h : closedPartOK pkgPfx callees ds keep made = true) : closedPartOKW pkgPfx callees ds keep made = true := by
  simp only [closedPartOK, Bool.and_eq_true] at h
  simp only [closedPartOKW, Bool.and_eq_true]
  exact ⟨partOKW_of_partOK h.1, h.2⟩

theorem srcOut_closed {ok : HeapObj → Prop} {callees made} {lp : LProg} {f args h Q}
    (hx : srcOutOn ok (closedOut callees lp.decls made) lp f args h Q) : findLocal lp f = none ∧ lp.extCall f args h Q := by
  have hf : findLocal lp f = none := by
    have := hx.1
    simp only [closedOut, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    exact this.1
  rcases hx.2 with ⟨dd, _, _, h1, _⟩ | h1
  · rw [hf] at h1; cases h1
  · exact h1

/-- **Ingestion of a closed part, with world tokens.** As `ingest_sound_closed`; the lowered function gets the arguments
that are no world tokens. -/
theorem ingest_sound_closed_world_on {ok : HeapObj → Prop} {lp : LProg} {p : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)}
    {keep : List Lean.Name} (hC : closedPartOKW pkgPfx callees lp.decls keep p.decls = true)
    (hX : ExtResultsConform callees lp.extCall) (hXA : ApplyResultsConform lp.applyCall)
    (hO : OracleAgree callees lp.extCall p.extCall) (hOA : ApplyAgree lp.applyCall p.extCall)
    (hShim : ShimAgreeOn ok p) {d : Decl .impure} (hd : d ∈ part keep lp.decls)
    {code : Code .impure} (hcode : d.value = .code code)
    {args : List Val} {h : Heap} (hI : InputsConform d args h)
    {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {Q : Val → Heap → Prop} (hev : LCNFEvalOn ok lp ρ [] h code Q) :
    ∃ dN envN, p.decls.find? (·.name == mangleDeclName pkgPfx d.name) = some dN ∧
      bindParamList dN.params (eraseWorld d.params.toList args) [] = some envN ∧ OmniEval p envN [] h dN.body Q ∧
      ∃ r, tclsOf? (retTypeExpr (d.params.size + 4) d.type) = some r ∧
        OmniEval p envN [] h dN.body (fun v h' => Q v h' ∧ ValConf r v ∧ HeapConf h') := by
  simp only [closedPartOKW, Bool.and_eq_true] at hC
  refine ingest_sound_part_world_on hC.1 ?_ hXA ?_
    (fun f vs h Q h1 h2 hx => .inr ⟨noApplyDecl_find hC.2 h2, hOA f vs h Q h1 h2 hx⟩)
    hShim hd hcode hI hbind hev
  · intro f info ht args h Q hA hh hx
    exact ⟨hx.1, .inr ⟨(srcOut_closed hx).1, hX f info ht args h Q hA hh (srcOut_closed hx).2⟩⟩
  · intro f info ht args h Q hx
    have hn : p.decls.find? (·.name == tabledSym info) = none := by
      have := hx.1
      simp only [closedOut, Bool.and_eq_true, show tabled callees f = some info from ht, Option.all_some,
        Option.isNone_iff_eq_none] at this
      exact this.2
    have hr := hO f info ht args h Q (srcOut_closed hx).2
    unfold tabledSym at hn
    split
    · rename_i h0; rw [ite_eq_left h0] at hn hr; exact .inr ⟨hn, hr⟩
    · rename_i h0; rw [ite_eq_right h0] at hn hr; exact .inr ⟨hn, hr⟩

/-- `ingest_sound_closed_world_on` for runs that store into constructors only. -/
theorem ingest_sound_closed_world : type_of% (@ingest_sound_closed_world_on CtorObj) :=
  @ingest_sound_closed_world_on CtorObj

/-- `ingest_sound_closed_world_on` without a condition on stores. -/
theorem ingest_sound_closed_world_any : type_of% (@ingest_sound_closed_world_on AnyObj) :=
  @ingest_sound_closed_world_on AnyObj

/-- **Ingestion of a closed part.** The premises are the checks for `keep` and the laws of `ingest_sound_final` about the
runtime. Nothing is asked of the other declarations of the program. -/
theorem ingest_sound_closed_on {ok : HeapObj → Prop} {lp : LProg} {p : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)}
    {keep : List Lean.Name} (hC : closedPartOK pkgPfx callees lp.decls keep p.decls = true)
    (hX : ExtResultsConform callees lp.extCall) (hXA : ApplyResultsConform lp.applyCall)
    (hO : OracleAgree callees lp.extCall p.extCall) (hOA : ApplyAgree lp.applyCall p.extCall)
    (hShim : ShimAgreeOn ok p) {d : Decl .impure} (hd : d ∈ part keep lp.decls)
    {code : Code .impure} (hcode : d.value = .code code)
    {args : List Val} {h : Heap} (hI : InputsConform d args h)
    {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {Q : Val → Heap → Prop} (hev : LCNFEvalOn ok lp ρ [] h code Q) :
    ∃ dN envN, p.decls.find? (·.name == mangleDeclName pkgPfx d.name) = some dN ∧
      bindParamList dN.params args [] = some envN ∧ OmniEval p envN [] h dN.body Q ∧
      ∃ r, tclsOf? (retTypeExpr (d.params.size + 4) d.type) = some r ∧
        OmniEval p envN [] h dN.body (fun v h' => Q v h' ∧ ValConf r v ∧ HeapConf h') := by
  have h := ingest_sound_closed_world_on (closedPartOKW_of_closedPartOK hC) hX hXA hO hOA hShim hd hcode hI hbind hev
  simp only [closedPartOK, Bool.and_eq_true] at hC
  rwa [partOK_args hC.1 hd hcode hbind] at h

/-- `ingest_sound_closed_on` for runs that store into constructors only. -/
theorem ingest_sound_closed : type_of% (@ingest_sound_closed_on CtorObj) := @ingest_sound_closed_on CtorObj

/-- `ingest_sound_closed_on` without a condition on stores. -/
theorem ingest_sound_closed_any : type_of% (@ingest_sound_closed_on AnyObj) := @ingest_sound_closed_on AnyObj

end LeanNative.Proofs.Ingest
