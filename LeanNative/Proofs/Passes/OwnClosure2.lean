import LeanNative.Proofs.Passes.OwnClosure1

/-!
# Per-declaration refinement (`LeanNative.Proofs.Passes.OwnClosure2`)

The pass is run on the whole module, as before. The refinement claim is made for every declaration
named in a set `S` that is **closed**: each name in `S` is checked (`okDecl`, `decOK`), and calls only
names in `S` or external names (`ownClosed`). Declarations outside `S` may be arbitrary.

**Why not `ModRefines` for the whole module.** `mixModule` (`ownDecl` next to the heap-alias
counterexample #110 renamed `g`) has `ownClosed _ mixModule ["f"]`, so `f` (which the pass fuses) is
covered (`perceus_modRefinesOn_mix`), but whole-module refinement is false because of `g`
(`perceus_not_modRefines_mix`).

**Why not run the pass only on `S`.** A declaration outside `S` may call one in `S` with arguments
that break the callee's ownership precondition, for example the aliased owned arguments of #100. So
the claim is restricted to callers in `S`, and `S` is closed under calls.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Transform.PerceusReuse (runDecl fuseModule)
open LeanNative.Proofs.Passes.PerceusHeapAliasReject (heapAliasCode retNone retNone_obsClosed)

/-- Names in `S`, or not declared in `m`. -/
def inOrExt (m : Module) (S : List String) (g : String) : Bool :=
  S.contains g || (m.decls.find? (·.name == g)).isNone

/-- **`S` is a checked, call-closed set of declarations.** -/
def ownClosed (extSig : Sig) (m : Module) (S : List String) : Bool :=
  S.all fun fn => match m.decls.find? (·.name == fn) with
    | some d => okDecl (sigOf extSig m) d && decOK d.body && callsIn (inOrExt m S) d.body
    | none => true

/-- `ModRefines` restricted to the names satisfying `P`. -/
def ModRefinesOn (P : String → Prop) (ext : ExtOracle) (Adm : DeclAdmitted) (mRef mOpt : Module) : Prop :=
  ∀ fn d, mRef.decls.find? (·.name == fn) = some d → P fn →
    ∃ d', mOpt.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
      RefinesOn (progOf ext mRef) (progOf ext mOpt) (Adm fn d.params) d.body d'.body

theorem ownClosed_ok {extSig : Sig} {m : Module} {S : List String} (hS : ownClosed extSig m S = true)
    {fn : String} {d : Decl} (hf : m.decls.find? (·.name == fn) = some d) (hP : inOrExt m S fn = true) :
    okDecl (sigOf extSig m) d = true ∧ decOK d.body = true ∧ callsIn (inOrExt m S) d.body = true := by
  have hmem : fn ∈ S := by
    simp only [inOrExt, hf, Option.isNone_some, Bool.or_false, List.contains_iff_mem] at hP
    exact hP
  have := List.all_eq_true.mp hS fn hmem
  rw [hf] at this
  simpa only [Bool.and_eq_true, and_assoc] using this

/-- **The per-declaration pass theorem.** -/
theorem perceus_modRefinesOn_of_ownClosed {ext : ExtOracle} {extSig : Sig} (m : Module) (S : List String)
    (hX : ExtRename 0 (progOf ext (fuseModule m))) (hExt : ExtOwn (sigOf extSig m) (progOf ext m))
    (hS : ownClosed extSig m S = true) : ModRefinesOn (· ∈ S) ext callAdm m (fuseModule m) := by
  intro fn d hd hfS
  refine ⟨runDecl d, find_run hd, rfl, ?_⟩
  rintro roots env h Q hA hQ hE
  have hP : inOrExt m S fn = true := by simp [inOrExt, hfS]
  obtain ⟨hok, hdec, hcl⟩ := ownClosed_ok hS hd hP
  unfold okDecl at hok
  split at hok
  · rename_i Sc hbpc
    obtain ⟨R, hF, hrR⟩ := finv_adm hA hbpc
    obtain ⟨⟨hW, henv, hroots, -⟩, -⟩ := hA
    have hJc : Sc.2.2 = [] := (bindParams_spec (S := ([], [], [])) ⟨List.nodup_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ _ h => by simp [lk] at h,
      fun _ h => absurd h List.not_mem_nil⟩ hbpc).2.2.1
    have hsig : ∀ fn n d, (progOf ext m).decls.find? (·.name == fn) = some d →
        sigOf extSig m fn n = (d.params, d.retTy != .obj) := fun fn n d hf => by
      unfold sigOf; rw [show m.decls = (progOf ext m).decls from rfl, hf]
    have hS' := (perceus_osimP (progR := progOf ext m) (progO := progOf ext (fuseModule m)) rfl rfl hX hsig
      (P := inOrExt m S) (fun _ _ hf hp => ownClosed_ok hS hf hp) hExt hE (d.retTy != .obj) hdec hcl
      trivial).1
      (S := Sc) (h₀ := h) (ρ₀ := restrictTo (idBelow h.nextAddr) (Reach R h)) (ρr := idBelow h.nextAddr)
      (jpsO := []) (ov := [])
      hF (pres_refl (rcInv_sub hF.2.2.2.2.1 (fun a => by simp only [pc_append]; omega)))
      (fun _ _ e => (restrictTo_some e).2) (rangeSub_refl _) (fun _ _ e => (restrictTo_some e).1)
      (heapRel_zero (heapRel_init hW)) (envRel_mono (aext_refl _) (fun _ hx => absurd hx List.not_mem_nil)
        (envRel_init henv)) (fun x b hx => ⟨b, idBelow_of_lt (henv x b hx)⟩) trivial
      (by rw [hJc]; trivial) hok
    refine OmniEval.mono hS' (fun w hO hL => ?_)
    obtain ⟨ρ', hA', -, v, hR, ⟨hq, -⟩, hv, H'⟩ := hL
    exact hQ v hR w hO (obsEquiv_of_fixed H' hv (fun r hr =>
      hA' r r (by rw [restrictTo_of (hrR r hr)]; exact idBelow_of_lt (hroots r hr)))) hq
  · cases hok

/-! ## Witness and rejection -/

/-- The heap-alias counterexample, named `g`. -/
def gDecl : Decl := { PerceusHeapAliasReject.heapAliasDecl with name := "g" }

/-- A fusing checked declaration next to an unsound one. -/
def mixModule : Module := { moduleName := "mix", decls := [ownDecl, gDecl] }

theorem mix_ownClosed (extSig : Sig) : ownClosed extSig mixModule ["f"] = true := rfl

theorem mix_fuses : (fuseModule mixModule).decls.find? (·.name == "f") =
    some { ownDecl with body := (runDecl ownDecl).body } := rfl

/-- **Non-vacuity**: `f`, which the pass fuses into `reuse` (`ownModule_fuses`), is covered. -/
theorem perceus_modRefinesOn_mix (extSig : Sig) :
    ModRefinesOn (· ∈ ["f"]) extConst callAdm mixModule (fuseModule mixModule) :=
  perceus_modRefinesOn_of_ownClosed mixModule ["f"] (extRename_const _)
    (extOwn_of_sig (extOwnSig_const extSig) _) (mix_ownClosed extSig)

theorem callAdm_empty : callAdm "g" [] [] [] {} := by
  refine ⟨⟨⟨fun c hc => by simp at hc, by simp [KeysNodup], fun a ha => by simp [Heap.isLive, Heap.lookup?] at ha,
    fun a o ho => by simp [Heap.lookup?] at ho⟩, fun x a hx => by simp [VarEnv.lookup?] at hx, by simp, [],
    ⟨fun c hc => by simp at hc, by simp [KeysNodup], fun a => by simp [ownedVals, pc, refs, refsL, rcOf, Heap.lookup?]⟩,
    by simp, by simp, by simp, by simp⟩, fun c o ho => by simp [Heap.lookup?] at ho,
    fun x _ => by simp [VarEnv.lookup?], by simp⟩

/-- **Rejection**: whole-module refinement fails on `mixModule`, for every oracle. -/
theorem perceus_not_modRefines_mix (ext : ExtOracle) :
    ¬ ModRefines ext callAdm mixModule (fuseModule mixModule) := by
  intro hM
  obtain ⟨d', hd', -, hRef⟩ := hM "g" gDecl rfl
  have hd'eq : d' = runDecl gDecl := by
    have : (fuseModule mixModule).decls.find? (·.name == "g") = some (runDecl gDecl) := rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf ext mixModule) [] [] {} heapAliasCode retNone := by
    refine .letLit (.alloc rfl rfl rfl ?_)
    refine .alloc rfl rfl rfl ?_
    refine .rcDec rfl (by
      simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell]
      rfl) ?_
    refine .alloc rfl rfl rfl ?_
    exact .ret rfl rfl (by simp [retNone, denote, denoteAux, denoteListAux, Heap.lookup?,
      Heap.writeCell])
  have hOpt := hRef [] _ {} retNone callAdm_empty retNone_obsClosed hE
  rw [show (runDecl gDecl).body = _ from PerceusHeapAliasReject.perceus_heapAlias_reuse] at hOpt
  cases hOpt with
  | letLit hOpt =>
  cases hOpt with
  | alloc hO0 hS0 hA0 hk0 =>
    cases hO0; cases hS0
    simp [heapAlloc, Heap.writeCell] at hA0
    obtain ⟨rfl, rfl⟩ := hA0
    cases hk0 with
    | alloc hO hS hA hk =>
    cases hO; cases hS
    simp [heapAlloc, valWellFormed, Heap.isLive, Heap.lookup?, Heap.writeCell] at hA
    obtain ⟨rfl, rfl⟩ := hA
    cases hk with
    | reuse hsl hO2 hS2 hA2 hk2 =>
      cases hsl; cases hO2; cases hS2
      simp [heapReuse, Heap.lookup?, heapRcDecList, Heap.eraseCell, Heap.writeCell] at hA2
      obtain ⟨rfl, rfl⟩ := hA2
      cases hk2 with
      | ret hl _ hQ =>
        cases hl
        simp [retNone, denote, denoteAux, denoteListAux, Heap.lookup?] at hQ

end LeanNative.Proofs.Passes.Own
