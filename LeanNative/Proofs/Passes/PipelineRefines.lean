import LeanNative.Proofs.Par.ParCheck
import LeanNative.Proofs.Passes.PassContract
import LeanNative.Proofs.Passes.ScalarJoinArgsProofs
import LeanNative.Proofs.Passes.UnboxPass
import LeanNative.Proofs.Passes.UnboxScalarArrayProofs
import LeanNative.Proofs.Passes.BitpackArrayProofs
import LeanNative.Proofs.Passes.CopyForwardProofs
import LeanNative.Proofs.Passes.KWayLoopReassocProofs
import LeanNative.Proofs.Passes.SimdLoopSpecializeProofs
import LeanNative.Proofs.Passes.SelectConvertProofs
import LeanNative.Proofs.Passes.WordPeepholePass
import LeanNative.Proofs.Passes.PerceusUniqPass
import LeanNative.Proofs.Passes.NatCountdownSpecProofs
import LeanNative.Proofs.Passes.RangeSpecProofs
import LeanNative.Proofs.Passes.RangeSpecWitness
import LeanNative.Proofs.Passes.ExtOn
import LeanNative.Proofs.Passes.SignedDivBranchProofs

/-!
# End-to-end refinement of the sixteen-stage default pipeline (`LeanNative.Proofs.Passes.PipelineRefines`)

`optimizeModule` runs `InlineCases` (`InlineGuard`), two copy/unbox rounds with fresh initialization
folding and scalar join factoring in the first and scalar-array unboxing (`UnboxScalarArray`) plus
finite-domain bit-packing (`BitpackArray`) between the two rounds, `PerceusReuse`, `KWayLoopReassoc`,
`SimdLoopSpecialize`, `SelectConvert`, `WordPeephole`, range specialization (`RangeSpec`) and the
branches around signed divisions (`SignedDivBranch`).

All sixteen stages are composed declaratively through `PassContract` (`seq`, `seqSame`,
`seqGuardedSame`, `weaken`, `weakenAdm`, `onExtOn`) with zero manual admission-weakening plumbing,
and compose directly with `DagLand.landDagModule` (`optimizeThenLandDag_refines`).
-/

namespace LeanNative.Proofs.Passes.PipelineRefines

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes (PassContract)
open LeanNative.Proofs.Passes.PassContract
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusUniq
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec admitted natCountdownSpec_passSound)
open LeanNative.Proofs.Passes.ObjTypes (ObjExt)
open LeanNative.Proofs.Passes.ArrayShim (ArrayShimSpec)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec entryAdm runModule_passSound idle runModule_idle)
open LeanNative.Analysis (RangePlan.plan)

/-- `ModRefines` is antitone in the admission: re-exported from `PassContract.modRefines_mono_adm`. -/
theorem ModRefines.mono_adm {ext : ExtOracle} {A A' : DeclAdmitted} {m m' : Module}
    (hA : ∀ fn ps roots env h, A' fn ps roots env h → A fn ps roots env h)
    (hR : ModRefines ext A m m') : ModRefines ext A' m m' :=
  PassContract.modRefines_mono_adm hA hR

/-- The pipeline admission: the InlineCases admission plus `unboxAdm`. -/
def pipelineAdm (AdmI : DeclAdmitted) : DeclAdmitted := fun fn ps roots env h =>
  AdmI fn ps roots env h ∧ UnboxSim.unboxAdm fn ps roots env h

theorem unboxAdm_perceusAdm {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv}
    {h : Heap} (hA : UnboxSim.unboxAdm fn ps roots env h) : PerceusSim.perceusAdm fn ps roots env h :=
  ⟨hA.1, hA.2.1, hA.2.2.1⟩

theorem unboxAdm_wpAdm {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv}
    {h : Heap} (hA : UnboxSim.unboxAdm fn ps roots env h) : WordPeepholePass.wpAdm fn ps roots env h :=
  ⟨hA.2.2.2.1, hA.2.2.2.2⟩

def copyUnbox (m : Module) := UnboxScalarTuple.runModule (CopyForward.runModule m)
def initializers (m : Module) := ScalarJoinArgs.factorModule (FoldScalarInit.runModule m)
def firstRound (m : Module) := UnboxScalarTuple.runModule (initializers (CopyForward.runModule m))
def arrayRep (m : Module) := BitpackArray.runModule (UnboxScalarArray.runModule m)
def twoRounds (m : Module) := copyUnbox (arrayRep (firstRound m))

def arrayRepDecl (c1 c2 : Bool) (d : Decl) : Decl :=
  BitpackArray.runDecl c2 (UnboxScalarArray.runDecl c1 d)

def eqAltWith (eq : Code → Code → Bool) : Alt Code → Alt Code → Bool
  | .ctorAlt t1 ob1 sb1 b1, .ctorAlt t2 ob2 sb2 b2 =>
    t1 == t2 && ob1 == ob2 && sb1 == sb2 && eq b1 b2
  | .litAlt l1 b1, .litAlt l2 b2 =>
    l1 == l2 && eq b1 b2
  | .ctorAlt .., .litAlt .. | .litAlt .., .ctorAlt .. => false

def eqAltListWith (eq : Code → Code → Bool) : List (Alt Code) → List (Alt Code) → Bool
  | [], [] => true
  | a1 :: r1, a2 :: r2 => eqAltWith eq a1 a2 && eqAltListWith eq r1 r2
  | [], _ :: _ | _ :: _, [] => false

def eqOptWith (eq : Code → Code → Bool) : Option Code → Option Code → Bool
  | none, none => true
  | some c1, some c2 => eq c1 c2
  | none, some _ | some _, none => false

/-- Fuel-bounded structural `Code` equality (`Nat.rec`, avoiding `WellFounded.fix` so `rfl`
    reduces `pipeOwnOK` on witness modules). -/
def codeEqN : Nat → Code → Code → Bool
  | 0, _, _ => false
  | n + 1, .letLit d1 t1 l1 k1, .letLit d2 t2 l2 k2 =>
    d1 == d2 && t1 == t2 && l1 == l2 && codeEqN n k1 k2
  | n + 1, .letOp d1 t1 o1 a1 k1, .letOp d2 t2 o2 a2 k2 =>
    d1 == d2 && t1 == t2 && o1 == o2 && a1 == a2 && codeEqN n k1 k2
  | n + 1, .alloc d1 tg1 ob1 sc1 k1, .alloc d2 tg2 ob2 sc2 k2 =>
    d1 == d2 && tg1 == tg2 && ob1 == ob2 && sc1 == sc2 && codeEqN n k1 k2
  | n + 1, .reuse d1 s1 tg1 ob1 sc1 k1, .reuse d2 s2 tg1' ob2 sc2 k2 =>
    d1 == d2 && s1 == s2 && tg1 == tg1' && ob1 == ob2 && sc1 == sc2 && codeEqN n k1 k2
  | n + 1, .rcInc s1 k1 c1, .rcInc s2 k2 c2 =>
    s1 == s2 && k1 == k2 && codeEqN n c1 c2
  | n + 1, .rcDec s1 k1 c1, .rcDec s2 k2 c2 =>
    s1 == s2 && k1 == k2 && codeEqN n c1 c2
  | n + 1, .call d1 t1 fn1 a1 k1, .call d2 t2 fn2 a2 k2 =>
    d1 == d2 && t1 == t2 && fn1 == fn2 && a1 == a2 && codeEqN n k1 k2
  | n + 1, .cases sc1 al1 df1, .cases sc2 al2 df2 =>
    sc1 == sc2 && eqAltListWith (codeEqN n) al1 al2 && eqOptWith (codeEqN n) df1 df2
  | n + 1, .jp j1 p1 b1 k1, .jp j2 p2 b2 k2 =>
    j1 == j2 && p1 == p2 && codeEqN n b1 b2 && codeEqN n k1 k2
  | _ + 1, .jmp j1 a1, .jmp j2 a2 =>
    j1 == j2 && a1 == a2
  | n + 1, .guard c1 f1 r1, .guard c2 f2 r2 =>
    c1 == c2 && codeEqN n f1 f2 && codeEqN n r1 r2
  | _ + 1, .ret v1, .ret v2 => v1 == v2
  | _ + 1, .unreachable, .unreachable => true
  | _ + 1, .letLit .., _ | _ + 1, .letOp .., _ | _ + 1, .alloc .., _ | _ + 1, .reuse .., _
  | _ + 1, .rcInc .., _ | _ + 1, .rcDec .., _ | _ + 1, .call .., _ | _ + 1, .cases .., _
  | _ + 1, .jp .., _ | _ + 1, .jmp .., _ | _ + 1, .guard .., _ | _ + 1, .ret .., _
  | _ + 1, .unreachable, _ => false

theorem eqAltWith_sound {eq : Code → Code → Bool} (heq : ∀ x y, eq x y = true → x = y) :
    ∀ a1 a2, eqAltWith eq a1 a2 = true → a1 = a2 := by
  intro a1 a2 h
  cases a1 <;> cases a2 <;> simp only [eqAltWith, Bool.and_eq_true, beq_iff_eq] at h
  · obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩ := h; rw [heq _ _ hb]
  · cases h
  · cases h
  · obtain ⟨rfl, hb⟩ := h; rw [heq _ _ hb]

theorem eqAltListWith_sound {eq : Code → Code → Bool} (heq : ∀ x y, eq x y = true → x = y) :
    ∀ l1 l2, eqAltListWith eq l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | a1 :: r1, a2 :: r2, h => by
    simp only [eqAltListWith, Bool.and_eq_true] at h
    rw [eqAltWith_sound heq _ _ h.1, eqAltListWith_sound heq _ _ h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

theorem eqOptWith_sound {eq : Code → Code → Bool} (heq : ∀ x y, eq x y = true → x = y) :
    ∀ o1 o2, eqOptWith eq o1 o2 = true → o1 = o2 := by
  intro o1 o2 h
  cases o1 <;> cases o2 <;> simp only [eqOptWith] at h
  · rfl
  · cases h
  · cases h
  · rw [heq _ _ h]

theorem codeEqN_sound : ∀ fuel c1 c2, codeEqN fuel c1 c2 = true → c1 = c2
  | 0, _, _, h => by cases h
  | n + 1, c1, c2, h => by
    cases c1 <;> cases c2 <;> try (cases h; done)
    all_goals simp only [codeEqN, Bool.and_eq_true, beq_iff_eq] at h
    · obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hk⟩ := h; rw [codeEqN_sound n _ _ hk]
    · obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hk⟩ := h; rw [codeEqN_sound n _ _ hk]
    · obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hk⟩ := h; rw [codeEqN_sound n _ _ hk]
    · obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hk⟩ := h; rw [codeEqN_sound n _ _ hk]
    · obtain ⟨⟨rfl, rfl⟩, hk⟩ := h; rw [codeEqN_sound n _ _ hk]
    · obtain ⟨⟨rfl, rfl⟩, hk⟩ := h; rw [codeEqN_sound n _ _ hk]
    · obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hk⟩ := h; rw [codeEqN_sound n _ _ hk]
    · obtain ⟨⟨rfl, hal⟩, hdf⟩ := h
      rw [eqAltListWith_sound (codeEqN_sound n) _ _ hal, eqOptWith_sound (codeEqN_sound n) _ _ hdf]
    · obtain ⟨⟨⟨rfl, rfl⟩, hb⟩, hk⟩ := h; rw [codeEqN_sound n _ _ hb, codeEqN_sound n _ _ hk]
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · obtain ⟨⟨rfl, hf⟩, hr⟩ := h; rw [codeEqN_sound n _ _ hf, codeEqN_sound n _ _ hr]
    · subst h; rfl
    · rfl

def arrayRepIdle (m : Module) : Bool :=
  let c1 := UnboxScalarArray.shimsClear m.decls
  let c2 := BitpackArray.shimsClear (UnboxScalarArray.runModule m).decls
  m.decls.all fun d => codeEqN 4096 (arrayRepDecl c1 c2 d).body d.body

theorem arrayRep_eq_of_idle {m : Module} (h : arrayRepIdle m = true) : arrayRep m = m := by
  unfold arrayRepIdle at h
  let c1 := UnboxScalarArray.shimsClear m.decls
  let c2 := BitpackArray.shimsClear (UnboxScalarArray.runModule m).decls
  have hMap : arrayRep m = { m with decls := m.decls.map (arrayRepDecl c1 c2) } := by
    cases m
    simp [arrayRep, BitpackArray.runModule, UnboxScalarArray.runModule,
      List.map_map, Function.comp_def, arrayRepDecl, c1, c2]
  rw [hMap]
  have hDecls : m.decls.map (arrayRepDecl c1 c2) = m.decls := by
    conv => rhs; rw [← List.map_id m.decls]
    refine List.map_congr_left fun d hd => ?_
    dsimp only [id]
    have hBody : (arrayRepDecl c1 c2 d).body = d.body :=
      codeEqN_sound 4096 _ _ (List.all_eq_true.mp h d hd)
    cases d
    cases hc1 : c1 <;> cases hc2 : c2 <;>
      simp [hc1, hc2, arrayRepDecl, BitpackArray.runDecl, UnboxScalarArray.runDecl] at hBody ⊢ <;>
      exact hBody
  cases m
  simp [hDecls]

/-- Oracles without a setter contract can still use the pipeline when the
    exact input to the two initializer stages is unchanged by their composition. -/
def InitOK (ext : ExtOracle) (m : Module) : Prop :=
  ScalarSetter.SetterSpec ext ∨
    initializers (CopyForward.runModule m) = CopyForward.runModule m

theorem initOK_extOn {ext : ExtOracle} (A : String → Bool) {m : Module} (hSet : InitOK ext m) :
    InitOK (extOn A ext) m :=
  hSet.imp (fun law s fn h tag os pre post old off v Q hf hb ha hx =>
    law s fn h tag os pre post old off v Q hf hb ha hx.2) id

/-- Oracles without an array-shim contract can still use the pipeline when `arrayRep` is idle on `firstRound m`. -/
def ArrayOK (ext : ExtOracle) (m : Module) : Prop :=
  ArrayShimSpec ext ∨ arrayRep (firstRound m) = firstRound m

theorem arrayOK_extOn {ext : ExtOracle} (A : String → Bool) {m : Module} (hArr : ArrayOK ext m) :
    ArrayOK (extOn A ext) m :=
  hArr.imp (ArrayShim.arrayShimSpec_extOn A) id

/-- `PassContract` for a `CopyForward ∘ UnboxScalarTuple` round from address floor `N`. -/
theorem copyUnbox_contractFrom {ext : ExtOracle} {N : Nat}
    (hX : ∀ n₀, N ≤ n₀ → ∀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m)) :
    PassContract ext (startsFrom N UnboxSim.unboxAdm) (fun _ => True) (fun _ => True) copyUnbox := by
  unfold copyUnbox
  exact seqSame
    (ofPassSound (CopyForwardProofs.copyForward_passSound ext (startsFrom N UnboxSim.unboxAdm)))
    (ofPassSound (UnboxSim.unbox_passSoundFrom hX hN))

/-- `PassContract` for `CopyForward ∘ UnboxScalarTuple` (`N = 0`). -/
theorem copyUnbox_contract {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m)) :
    PassContract ext UnboxSim.unboxAdm (fun _ => True) (fun _ => True) copyUnbox :=
  weakenAdm (fun _ _ _ _ _ hA => ⟨hA, Nat.zero_le _⟩)
    (copyUnbox_contractFrom (N := 0) (fun n₀ _ => hX n₀) hN)

/-- `PassContract` for `FoldScalarInit ∘ ScalarJoinArgs` on modules where `SetterSpec` holds or
    `initializers` is idle. -/
theorem initializers_contractFrom {ext : ExtOracle} (N : Nat) :
    PassContract ext (startsFrom N UnboxSim.unboxAdm)
      (fun m => ScalarSetter.SetterSpec ext ∨ initializers m = m)
      (fun _ => True) initializers := by
  intro m hInit
  rcases hInit with law | off
  · unfold initializers
    exact seqSame
      (ofPassSound (FoldScalarInitProofs.foldScalarInit_passSound law (startsFrom N UnboxSim.unboxAdm)))
      (ofPassSound (ScalarJoinArgsProofs.factor_passSound law (startsFrom N UnboxSim.unboxAdm))) m trivial
  · refine ⟨trivial, ?_⟩
    rw [off]
    exact ModRefines.refl _ _ _

/-- `PassContract` for `initializers` (`N = 0`). -/
theorem initializers_contract (ext : ExtOracle) :
    PassContract ext UnboxSim.unboxAdm
      (fun m => ScalarSetter.SetterSpec ext ∨ initializers m = m)
      (fun _ => True) initializers :=
  weakenAdm (fun _ _ _ _ _ hA => ⟨hA, Nat.zero_le _⟩) (initializers_contractFrom 0)

/-- `PassContract` for `UnboxScalarArray ∘ BitpackArray` on modules where `ArrayShimSpec` holds or
    `arrayRep` is idle. -/
theorem arrayRep_contractFrom {ext : ExtOracle} {N : Nat}
    (hX : ∀ n₀, N ≤ n₀ → ∀ m, ExtRename n₀ (progOf ext m)) :
    PassContract ext (startsFrom N UnboxSim.unboxAdm)
      (fun m => ArrayShimSpec ext ∨ arrayRep m = m)
      (fun _ => True) arrayRep := by
  intro m hArr
  rcases hArr with law | off
  · unfold arrayRep
    exact seqSame
      (UnboxScalarArrayProofs.unboxScalarArray_contractFrom hX law)
      (BitpackArrayProofs.bitpackArray_contractFrom hX law) m trivial
  · refine ⟨trivial, ?_⟩
    rw [off]
    exact ModRefines.refl _ _ _

/-- `PassContract` for `twoRounds` without its leading `CopyForward` (`CopyForward m ↦ twoRounds m`). -/
theorem forwarded_contractFrom {ext : ExtOracle} {N : Nat}
    (hX : ∀ n₀, N ≤ n₀ → ∀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m)) :
    PassContract ext (startsFrom N UnboxSim.unboxAdm)
      (fun m => (ScalarSetter.SetterSpec ext ∨ initializers m = m) ∧
        (ArrayShimSpec ext ∨ arrayRep (UnboxScalarTuple.runModule (initializers m)) =
          UnboxScalarTuple.runModule (initializers m)))
      (fun _ => True)
      (fun m => copyUnbox (arrayRep (UnboxScalarTuple.runModule (initializers m)))) := by
  have hFirst := seqSame (initializers_contractFrom N) (ofPassSound (UnboxSim.unbox_passSoundFrom hX hN))
  have hMid := seqGuardedSame hFirst (arrayRep_contractFrom hX)
  exact weaken (fun _ _ _ _ _ h => h)
    (fun _ ⟨hs, ha⟩ => ⟨hs, ha⟩) (fun _ h => h)
    (seqSame hMid (copyUnbox_contractFrom hX hN))

/-- `twoRounds` without its first stage, `CopyForward`, from address floor `N`. -/
theorem forwarded_refinesFrom {ext : ExtOracle} {N : Nat}
    (hX : ∀ n₀, N ≤ n₀ → ∀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (m : Module) (hSet : InitOK ext m) (hArr : ArrayOK ext m) :
    ModRefines ext (startsFrom N UnboxSim.unboxAdm) (CopyForward.runModule m) (twoRounds m) :=
  (forwarded_contractFrom hX hN (CopyForward.runModule m) ⟨hSet, hArr⟩).2

/-- `twoRounds` without its first stage, `CopyForward`. -/
theorem forwarded_refines {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (m : Module) (hSet : InitOK ext m) (hArr : ArrayOK ext m) :
    ModRefines ext UnboxSim.unboxAdm (CopyForward.runModule m) (twoRounds m) :=
  (weakenAdm (fun _ _ _ _ _ hA => ⟨hA, Nat.zero_le _⟩)
    (forwarded_contractFrom (N := 0) (fun n₀ _ => hX n₀) hN) (CopyForward.runModule m) ⟨hSet, hArr⟩).2

/-- `PassContract` for the full two-round scalar/tuple/array unboxing block (`InitOK ∧ ArrayOK → True`). -/
theorem twoRounds_contract {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m)) :
    PassContract ext UnboxSim.unboxAdm (fun m => InitOK ext m ∧ ArrayOK ext m) (fun _ => True) twoRounds := by
  have h1 : PassContract ext (startsFrom 0 UnboxSim.unboxAdm) (fun _ => True) (fun _ => True)
      CopyForward.runModule :=
    ofPassSound (CopyForwardProofs.copyForward_passSound ext (startsFrom 0 UnboxSim.unboxAdm))
  have h2 := seqGuardedSame h1 (forwarded_contractFrom (N := 0) (fun n₀ _ => hX n₀) hN)
  unfold twoRounds firstRound
  exact weaken (fun _ _ _ _ _ hA => ⟨hA, Nat.zero_le _⟩)
    (fun _ h => ⟨trivial, h⟩) (fun _ _ => trivial) h2

theorem twoRounds_refines {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (m : Module) (hSet : InitOK ext m) (hArr : ArrayOK ext m) :
    ModRefines ext UnboxSim.unboxAdm m (twoRounds m) :=
  (twoRounds_contract hX hN m ⟨hSet, hArr⟩).2

/-- Post-`RangeSpec` algebraic, loop, SIMD, `select`, and word-peephole block (stages 12–15). -/
def postPerceus (m : Module) : Module :=
  WordPeephole.runModule
    (SelectConvert.runModule
      (SimdLoopSpecialize.runModule
        (KWayLoopReassoc.runModule m)))

def beforeCountdown (m : Module) :=
  PerceusReuse.runModule (twoRounds (InlineGuard.runModule m))

/-- Identify the actual input of each stage, ignoring receipts. -/
theorem optimizeModule_fst (m : Module) :
    (optimizeModule m).1 =
      SignedDivBranch.runModule
        (postPerceus
          (RangeSpec.runModule RangePlan.plan (beforeCountdown m))) := by
  rw [← optimizeModuleCore_eq]
  simp only [optimizeModuleCore, defaultPasses, List.foldl,
    beforeCountdown, postPerceus, twoRounds, arrayRep, firstRound, initializers, copyUnbox]

/-- No stage changes the signatures of the functions outside the module. -/
theorem beforeCountdown_externSigs (m : Module) : (beforeCountdown m).externSigs = m.externSigs := by
  cases m
  rfl

/-- The two rounds, for an oracle restricted to the functions named by `A`. -/
theorem twoRounds_refinesOn {ext : ExtOracle} {A : String → Bool} (hX : ∀ n₀, ExtRenameOn A ext n₀)
    (hN : ∀ m, ExtNorm (progOf ext m)) (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext) (m : Module) :
    ModRefines (extOn A ext) UnboxSim.unboxAdm m (twoRounds m) :=
  twoRounds_refines (fun n₀ => extRename_extOn (hX n₀)) (extNorm_extOn A hN) m
    (initOK_extOn A (.inl hSet)) (arrayOK_extOn A (.inl hArr))

/-- `PassContract` for `postPerceus` (`KWayLoopReassoc ∘ SimdLoopSpecialize ∘ SelectConvert ∘ WordPeephole`). -/
theorem postPerceus_contract {ext : ExtOracle} (hN : ∀ m, ExtNorm (progOf ext m))
    (WF : Module → Prop := fun _ => True) :
    PassContract ext UnboxSim.unboxAdm WF (fun _ => True) postPerceus := by
  have hk : PassContract ext UnboxSim.unboxAdm WF (fun _ => True) KWayLoopReassoc.runModule :=
    weaken (fun _ _ _ _ _ h => h) (fun _ _ => trivial) (fun _ h => h)
      (ofPassSound (KWayLoopReassocProofs.kwayLoopReassoc_passSound ext UnboxSim.unboxAdm))
  have hs : PassContract ext UnboxSim.unboxAdm (fun _ => True) (fun _ => True) SimdLoopSpecialize.runModule :=
    ofPassSound (SimdLoopSpecializeProofs.simdLoopSpecialize_passSound ext UnboxSim.unboxAdm)
  have hsc : PassContract ext UnboxSim.unboxAdm (fun _ => True) (fun _ => True) SelectConvert.runModule :=
    weakenAdm (fun _ _ _ _ _ => unboxAdm_wpAdm)
      (ofPassSound (SelectConvertProofs.selectConvert_passSound hN))
  have hwp : PassContract ext UnboxSim.unboxAdm (fun _ => True) (fun _ => True) WordPeephole.runModule :=
    weakenAdm (fun _ _ _ _ _ => unboxAdm_wpAdm)
      (ofPassSound (WordPeepholePass.wordPeephole_passSound hN))
  unfold postPerceus
  exact seqSame (seqSame (seqSame hk hs) hsc) hwp

theorem wordPeephole_refinesOn {ext : ExtOracle} (A : String → Bool)
    (hN : ∀ m, ExtNorm (progOf ext m)) (m : Module) :
    ModRefines (extOn A ext) UnboxSim.unboxAdm m (WordPeephole.runModule m) :=
  (weakenAdm (fun _ _ _ _ _ => unboxAdm_wpAdm)
    (ofPassSound (WordPeepholePass.wordPeephole_passSound (extNorm_extOn A hN))) m trivial).2

/-- `PassContract` for stages 2–10 (`InlineGuard m ↦ beforeCountdown m`), lifting the restricted
    oracle `extOn A ext` back to `ext` via `PassContract.onExtOn`. -/
theorem postInline_contract {ext : ExtOracle} {A : String → Bool}
    (hX : ∀ n₀, ExtRenameOn A ext n₀)
    (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext) :
    PassContract ext UnboxSim.unboxAdm
      (fun m => extCallsIn A m = true ∧ LocalUnique (SinkBoxDrop.runModule (twoRounds m)))
      (fun _ => True)
      (fun m => PerceusReuse.runModule (twoRounds m)) := by
  have hc := onExtOn
    (seqGuardedSame
      (twoRounds_contract (fun n₀ => extRename_extOn (hX n₀)) (extNorm_extOn A hN))
      (weakenAdm (fun _ _ _ _ _ => unboxAdm_perceusAdm)
        (perceus_localUnique_contract (fun n₀ => extRename_extOn (hX n₀)))))
  exact weaken (fun _ _ _ _ _ h => h)
    (fun _ ⟨hcall, hlu⟩ => ⟨hcall, ⟨initOK_extOn A (.inl hSet), arrayOK_extOn A (.inl hArr)⟩, hlu⟩)
    (fun _ h => h) hc

private theorem before_refines {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    {A : String → Bool} (hX : ∀ n₀, ExtRenameOn A ext n₀)
    (hCalls : extCallsIn A (InlineGuard.runModule m) = true) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext)
    (hInline : ModRefines ext AdmI m (InlineGuard.runModule m))
    (hLU : LocalUnique (SinkBoxDrop.runModule (twoRounds (InlineGuard.runModule m)))) :
    ModRefines ext (pipelineAdm AdmI) m (beforeCountdown m) := by
  unfold beforeCountdown pipelineAdm
  exact (seqGuarded (ofPointwise (pass := InlineGuard.runModule) hInline)
    (postInline_contract hX hN hSet hArr) m ⟨rfl, hCalls, hLU⟩).2

/-- `PassContract` for the final six stages (`RangeSpec ∘ postPerceus ∘ SignedDivBranch`),
    threading `ObjExt m.externSigs ext` into `RangeSpec` via `seq`. -/
theorem afterCountdown_contract {ext : ExtOracle}
    (hN : ∀ m, ExtNorm (progOf ext m)) (range : RangeShimSpec ext) :
    PassContract ext (conjAdm entryAdm UnboxSim.unboxAdm)
      (fun m => ObjExt m.externSigs ext)
      (fun _ => True)
      (fun m => SignedDivBranch.runModule (postPerceus (RangeSpec.runModule RangePlan.plan m))) := by
  have h2 : PassContract ext entryAdm (fun m => ObjExt m.externSigs ext) (fun _ => True)
      (RangeSpec.runModule RangePlan.plan) :=
    fun m hObj => ⟨trivial, (runModule_passSound range _ m hObj).2⟩
  have h3 : PassContract ext UnboxSim.unboxAdm (fun _ => True) (fun _ => True) postPerceus :=
    postPerceus_contract hN
  have h4 : PassContract ext (fun _ _ _ _ _ => True) (fun _ => True) (fun _ => True)
      SignedDivBranch.runModule :=
    ofPassSound (SignedDivBranchProofs.signedDivBranch_passSound ext (fun _ _ _ _ _ => True))
  exact weaken (fun _ _ _ _ _ h => ⟨h, trivial⟩) (fun _ h => h) (fun _ _ => trivial)
    (seq (seq h2 h3) h4)

/-- The last six stages refine what the first ten return. -/
theorem afterCountdown_refines {ext : ExtOracle}
    (hN : ∀ m, ExtNorm (progOf ext m)) (range : RangeShimSpec ext)
    {m : Module} (objects : ObjExt m.externSigs ext) :
    ModRefines ext (conjAdm entryAdm UnboxSim.unboxAdm)
      (beforeCountdown m) (optimizeModule m).1 := by
  rw [optimizeModule_fst]
  have hObj : ObjExt (beforeCountdown m).externSigs ext := by
    rw [beforeCountdown_externSigs]; exact objects
  exact (afterCountdown_contract hN range (beforeCountdown m) hObj).2

/-- All sixteen stages refine the input under the shim laws, `ObjExt` and the entry admissions. -/
theorem optimizeModule_refines {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    {A : String → Bool} (hX : ∀ n₀, ExtRenameOn A ext n₀)
    (hCalls : extCallsIn A (InlineGuard.runModule m) = true) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext)
    (hInline : ModRefines ext AdmI m (InlineGuard.runModule m))
    (hLU : LocalUnique (SinkBoxDrop.runModule (twoRounds (InlineGuard.runModule m))))
    (range : RangeShimSpec ext) (objects : ObjExt m.externSigs ext) :
    ModRefines ext (fun f ps r e h => pipelineAdm AdmI f ps r e h ∧ entryAdm f ps r e h)
      m (optimizeModule m).1 := by
  rw [optimizeModule_fst]
  have hObj : ObjExt (beforeCountdown m).externSigs ext := by
    rw [beforeCountdown_externSigs]; exact objects
  have h1 := ofPointwise (pass := beforeCountdown) (before_refines hX hCalls hN hSet hArr hInline hLU)
  exact (weakenAdm (fun _ _ _ _ _ ⟨hp, he⟩ => ⟨hp, he, hp.2⟩)
    (seqGuarded h1 (afterCountdown_contract hN range)) m ⟨rfl, hObj⟩).2

/-- **Cross-subsystem composition (`PassContract` Application 3)**:
    composes the sixteen-stage `LNIR0` pipeline with `DagLand.landDagModule` certified e-graph landing. -/
theorem optimizeThenLandDag_refines (producer : DagEmbed.Embedded → DagLand.Candidate)
    (skip : List String) (allowed : Bool)
    {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    {A : String → Bool} (hX : ∀ n₀, ExtRenameOn A ext n₀)
    (hCalls : extCallsIn A (InlineGuard.runModule m) = true) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext)
    (hInline : ModRefines ext AdmI m (InlineGuard.runModule m))
    (hLU : LocalUnique (SinkBoxDrop.runModule (twoRounds (InlineGuard.runModule m))))
    (range : RangeShimSpec ext) (objects : ObjExt m.externSigs ext) :
    ModRefines ext
      (fun f ps r e h => pipelineAdm AdmI f ps r e h ∧ entryAdm f ps r e h)
      m (DagLand.landDagModule producer skip allowed (optimizeModule m).1) :=
  (seqSame
    (ofPointwise (pass := fun x => (optimizeModule x).1)
      (optimizeModule_refines hX hCalls hN hSet hArr hInline hLU range objects))
    (landDagModule_contract producer skip allowed ext _ _)
    m rfl).2

theorem optimizeModule_refines_noCountdown {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    {A : String → Bool} (hX : ∀ n₀, ExtRenameOn A ext n₀)
    (hCalls : extCallsIn A (InlineGuard.runModule m) = true) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext)
    (hInline : ModRefines ext AdmI m (InlineGuard.runModule m))
    (hLU : LocalUnique (SinkBoxDrop.runModule (twoRounds (InlineGuard.runModule m))))
    (keep : idle RangePlan.plan (beforeCountdown m) = true) :
    ModRefines ext (pipelineAdm AdmI) m (optimizeModule m).1 := by
  rw [optimizeModule_fst, runModule_idle keep]
  have hPost : ModRefines ext (pipelineAdm AdmI)
      (beforeCountdown m) (postPerceus (beforeCountdown m)) :=
    ModRefines.mono_adm (fun _ _ _ _ _ h => h.2)
      ((postPerceus_contract hN (fun _ => True) (beforeCountdown m) trivial).2)
  exact ((before_refines hX hCalls hN hSet hArr hInline hLU).trans hPost).trans
    (SignedDivBranchProofs.signedDivBranch_passSound ext _ _ trivial).2

/-- When InlineCases leaves `m` unchanged, no InlineCases admission is needed. -/
theorem optimizeModule_refines_of_inlineId {ext : ExtOracle} {m : Module}
    {A : String → Bool} (hX : ∀ n₀, ExtRenameOn A ext n₀)
    (hCalls : extCallsIn A (InlineGuard.runModule m) = true) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext)
    (hId : InlineGuard.runModule m = m) (hLU : LocalUnique (SinkBoxDrop.runModule (twoRounds m)))
    (keep : idle RangePlan.plan (beforeCountdown m) = true) :
    ModRefines ext UnboxSim.unboxAdm m (optimizeModule m).1 :=
  (weakenAdm (fun _ _ _ _ _ hA => ⟨trivial, hA⟩)
    (ofPointwise (pass := fun x => (optimizeModule x).1)
      (optimizeModule_refines_noCountdown (AdmI := fun _ _ _ _ _ => True) hX hCalls hN hSet hArr
        (by rw [hId]; exact ModRefines.refl _ _ _) (by rw [hId]; exact hLU) keep))
    m rfl).2

/-- Witness module `f () := let x1 := 7; x0 := ctor0 [] [x1]; x3 := x0.scalar[8]; dec x0;
    x2 := ctor0 [] [x3]; ret x2`. The slot is read before the `dec`, so `UnboxScalarTuple` keeps it. -/
def pipeCode : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 7) (.alloc 0 0 [] [(1, .i64)]
    (.letOp 3 (.scalar .i64) (.projScalar 8 .i64) [0] (.rcDec 0 1 (.alloc 2 0 [] [(3, .i64)] (.ret 2)))))

def pipeModule : Module :=
  { moduleName := "pipe", decls := [{ name := "f", params := [], retTy := .obj, body := pipeCode }] }

theorem pipeModule_inlineId : InlineGuard.runModule pipeModule = pipeModule := rfl

theorem pipeModule_unbox_localUnique : LocalUnique (SinkBoxDrop.runModule (twoRounds pipeModule)) := by
  decide

/-- The pipeline output on `pipeModule` really contains the fused `reuse`. -/
theorem optimizeModule_pipe_fuses : (optimizeModule pipeModule).1.decls.map (·.body) =
    [.letLit 1 (.scalar .i64) (.word .i64 7) (.alloc 0 0 [] [(1, .i64)]
      (.letOp 3 (.scalar .i64) (.projScalar 8 .i64) [0] (.reuse 2 0 0 [] [(3, .i64)] (.ret 2))))] := by
  rw [← optimizeModuleCore_eq]; rfl

/-- **Non-vacuity**: the whole pipeline refines `pipeModule`, on which Perceus fuses. -/
theorem optimizeModule_refines_witness :
    ModRefines (fun _ _ _ _ => False) UnboxSim.unboxAdm pipeModule (optimizeModule pipeModule).1 :=
  optimizeModule_refines_of_inlineId (extRenameOn_all PerceusSim.perceus_extRename_false) (extCallsIn_all _)
    (fun _ _ _ _ _ hF _ _ => hF)
    ScalarSetter.spec_none ArrayShim.spec_none pipeModule_inlineId pipeModule_unbox_localUnique rfl

open LeanNative.Transform.NatCountdownSpec LeanNative.Proofs.Passes.NatCountdownSpecProofs
open LeanNative.Transform.RangeSpec (ofNat sizes)

/-- What unboxing yields; any word would do for a value that is not immediate. -/
def tag : Val → Nat
  | .imm n => n
  | _ => 0

/-- Omit the mutant countermodel's address-sensitive pointer clause for heap renaming. -/
def model' : ExtOracle
  | "lean_native_rt_is_scalar", [v], h, q => q (.word .i8 (if small v then 1 else 0)) h
  | "lean_native_rt_unbox", [v], h, q => q (word (tag v)) h
  | "lean_native_rt_box", [.word .i64 w], h, q => q (.imm w.toNat) h
  | "lean_native_rt_nat_dec_eq", [.imm n,.imm b], h, q => q (.word .i8 (if n = b then 1 else 0)) h
  | "lean_native_rt_nat_sub", [.imm n,.imm b], h, q => q (.imm (n-b)) h
  | "lean_native_rt_nat_add", [.imm n,.imm b], h, q => q (.imm (n+b)) h
  | "lean_native_rt_nat_dec_lt", [.imm n,.imm b], h, q => q (.word .i8 (if n < b then 1 else 0)) h
  | "lean_native_rt_uint64_of_nat", [.imm n], h, q => q (word n) h
  | _, _, _, _ => False

theorem model'_spec : NatShimSpec model' := by constructor <;> intros <;> rfl

theorem model'_range : RangeShimSpec model' where
  test _ _ _ _ hq := hq
  unbox v _ := ⟨_, fun _ hv _ => by rw [hv]; rfl, fun _ hq => hq⟩
  box n hn h Q hq := by
    show Q (.imm (BitVec.ofNat 64 n).toNat) h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hq
  arith op n m _ _ _ h Q hc := by cases op <;> first | exact hc | exact False.elim hc
  cmp op n m _ _ h Q hc := by
    cases op
    · simpa [LeanNative.Analysis.RangeFacts.Cmp.eval] using (show Q (.word .i8 (if n < m then 1 else 0)) h from hc)
    · exact False.elim hc
    · simpa [LeanNative.Analysis.RangeFacts.Cmp.eval] using (show Q (.word .i8 (if n = m then 1 else 0)) h from hc)
  ofNat f s hf n _ h Q hc := by
    simp only [ofNat, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | (rw [AiPccJoinProofs.i64_clamp]; exact hc) | exact False.elim hc
  toNat f s hf v h Q hc := by
    simp only [RangeSpec.toNat, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact False.elim hc
  size f hi hf v h Q hc := by
    simp only [sizes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact False.elim hc

/-- The model keeps to the C signatures, so `ObjExt` can be met together with the shim laws. -/
theorem model'_objExt (sigs) : ObjExt sigs model' := by
  intro f s hs vs h Q _ hh he
  unfold model' at he
  split at he <;> first
    | exact he.elim
    | (cases hs; exact ⟨he, fun hb => (by first | rfl | exact absurd hb (by decide)), hh⟩)

private theorem small_rel {ρ : AMap} {v w : Val} (hr : ValRel ρ v w) : small w = small v := by
  cases v <;> simp only [ValRel] at hr
  · subst hr; rfl
  · subst hr; rfl
  · obtain ⟨b, _, rfl⟩ := hr; rfl
  · subst hr; rfl

private theorem tag_rel {ρ : AMap} {v w : Val} (hr : ValRel ρ v w) : tag w = tag v := by
  cases v <;> simp only [ValRel] at hr
  · subst hr; rfl
  · subst hr; rfl
  · obtain ⟨b, _, rfl⟩ := hr; rfl
  · subst hr; rfl

/-- The model's result depends on the arguments only up to `ValRel`, and it does not look at the heap. -/
theorem model'_rel {ρ : AMap} {fn : String} {args args' : List Val} {h : Heap} {Q : Val → Heap → Prop}
    (hc : model' fn args h Q) (hV : ValsRel ρ args args') :
    ∃ r, Q r h ∧ (∀ ρ', ValRel ρ' r r) ∧ ∀ h' Q', Q' r h' → model' fn args' h' Q' := by
  unfold model' at hc
  split at hc
  · match args', hV with
    | [w], hV =>
      simp only [ValsRel, and_true] at hV
      refine ⟨_, hc, fun _ => rfl, fun h' Q' hq => ?_⟩
      show Q' (.word .i8 (if small w then 1 else 0)) h'
      rw [small_rel hV]; exact hq
  · match args', hV with
    | [w], hV =>
      simp only [ValsRel, and_true] at hV
      refine ⟨_, hc, fun _ => rfl, fun h' Q' hq => ?_⟩
      show Q' (word (tag w)) h'
      rw [tag_rel hV]; exact hq
  · match args', hV with
    | [w], hV =>
      simp only [ValsRel, ValRel, and_true] at hV; subst hV
      exact ⟨_, hc, fun _ => rfl, fun _ _ hq => hq⟩
  iterate 4
    · match args', hV with
      | [w1, w2], hV =>
        simp only [ValsRel, ValRel, and_true] at hV; obtain ⟨rfl, rfl⟩ := hV
        exact ⟨_, hc, fun _ => rfl, fun _ _ hq => hq⟩
  · match args', hV with
    | [w], hV =>
      simp only [ValsRel, ValRel, and_true] at hV; subst hV
      exact ⟨_, hc, fun _ => rfl, fun _ _ hq => hq⟩
  · exact absurd hc id

theorem model'_rename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf model' m) := by
  intro fn args args' hR hO ρ Q hc hH hV
  obtain ⟨r, hq, hr, hk⟩ := model'_rel hc hV
  exact hk hO _ ⟨ρ, aext_refl ρ, r, hR, hq, hr ρ, hH⟩

private theorem i8bit (c : Prop) [Decidable c] : ValNorm (.word .i8 (if c then 1 else 0)) := by
  show ScalarTy.i8.clamp (if c then 1 else 0) = (if c then 1 else 0)
  split <;> decide

theorem model'_norm (m : Module) : ExtNorm (progOf model' m) := by
  intro fn args h Q hc _ hh
  simp only [progOf] at hc ⊢
  unfold model' at hc
  split at hc
  · exact ⟨hc, i8bit _, hh⟩
  · exact ⟨hc, AiPccJoinProofs.i64_clamp _, hh⟩
  · exact ⟨hc, trivial, hh⟩
  · exact ⟨hc, i8bit _, hh⟩
  · exact ⟨hc, trivial, hh⟩
  · exact ⟨hc, trivial, hh⟩
  · exact ⟨hc, i8bit _, hh⟩
  · exact ⟨hc, AiPccJoinProofs.i64_clamp _, hh⟩
  · exact absurd hc id

theorem model'_setter : ScalarSetter.SetterSpec model' := by
  intro s fn h tag os pre post old off v Q hf _ _ hc
  cases s <;> cases hf <;> exact False.elim hc

theorem model'_array : ArrayShimSpec model' :=
  ArrayShim.spec_of_disjoint fun fn args h Q hMem hc => by
    unfold model' at hc
    split at hc <;> first | exact hc.elim | exact absurd hMem (by decide)

theorem setter_array : ArrayShimSpec ScalarSetter.model :=
  ArrayShim.spec_of_disjoint fun fn args h Q hMem hc => by
    obtain ⟨_, _, s, _, _, _, _, _, _, _, hs, _⟩ := hc
    cases s <;> cases hs <;> exact absurd hMem (by decide)

/-- The pipeline premises hold together on the countdown input, which `RangeSpec` itself now specializes. -/
theorem joint_firing :
    ModRefines model'
      (fun f ps r e h => pipelineAdm (fun _ _ _ _ _ => True) f ps r e h ∧ entryAdm f ps r e h)
      ref (optimizeModule ref).1 ∧
    ((RangeSpec.runModule RangePlan.plan (beforeCountdown ref)).decls.map (·.body) ==
      (beforeCountdown ref).decls.map (·.body)) = false ∧
    ((optimizeModule ref).1.decls.map (·.body) == ref.decls.map (·.body)) = false := by
  refine ⟨optimizeModule_refines (extRenameOn_all model'_rename) (extCallsIn_all _)
    model'_norm model'_setter model'_array ?_ ?_ model'_range
    (model'_objExt _), ?_, ?_⟩
  · have : InlineGuard.runModule ref = ref := rfl
    rw [this]; exact ModRefines.refl _ _ _
  · decide
  · decide +kernel
  · rw [← optimizeModuleCore_eq]; decide +kernel

/-- `f i n acc := if i < n then f (i + 1) n (acc + 1) else acc`. -/
def counting : Module := RangeSpecWitness.alone RangeSpecWitness.count

/-- The same premises hold together on a loop that the range stage rewrites. -/
theorem range_firing :
    ModRefines model'
      (fun f ps r e h => pipelineAdm (fun _ _ _ _ _ => True) f ps r e h ∧ entryAdm f ps r e h)
      counting (optimizeModule counting).1 ∧
    ((optimizeModule counting).1.decls.map (·.body) ==
      (beforeCountdown counting).decls.map (·.body)) = false := by
  refine ⟨optimizeModule_refines (extRenameOn_all model'_rename) (extCallsIn_all _)
    model'_norm model'_setter model'_array ?_ ?_ model'_range
    (model'_objExt _), ?_⟩
  · have : InlineGuard.runModule counting = counting := by rfl
    rw [this]; exact ModRefines.refl _ _ _
  · decide
  · rw [optimizeModule_fst]; decide +kernel

/-- A real setter, projection and drop, with no countdown or inlining. -/
def initModule : Module :=
  { moduleName := "init", decls := [{
    name := "read", params := [{ id := 0, ty := .scalar .i32 }],
    retTy := .scalar .i32, body :=
      .letLit 1 (.scalar .i32) (.word .i32 0) <|
      .alloc 2 3 [] [(1,.i32)] <|
      .letLit 3 (.scalar .i32) (.word .i32 0) <|
      .call 4 .unit "lean_native_rt_ctor_set_uint32" [2,3,0] <|
      .letOp 5 (.scalar .i32) (.projScalar 0 .i32) [2] <| .rcDec 2 1 (.ret 5) }] }

theorem init_firing :
    ModRefines ScalarSetter.model UnboxSim.unboxAdm initModule (optimizeModule initModule).1 ∧
    (optimizeModule initModule).1.decls.map (·.body) =
      [.letLit 1 (.scalar .i32) (.word .i32 0) <|
       .letLit 3 (.scalar .i32) (.word .i32 0) <| .letLit 4 .unit .unit (.ret 0)] := by
  refine ⟨optimizeModule_refines_of_inlineId (extRenameOn_all ScalarSetter.model_extRename) (extCallsIn_all _)
    ScalarSetter.model_extNorm
    ScalarSetter.model_spec setter_array rfl ?_ rfl, ?_⟩
  · decide
  · rw [← optimizeModuleCore_eq]; rfl

/-- A literal dispatch with one direct tuple and one reverse-order initializer. -/
def joinModule : Module :=
  { moduleName := "join", decls := [{
    name := "choose", params := [{ id := 0, ty := .scalar .i8 },
      { id := 1, ty := .scalar .i64 }, { id := 2, ty := .scalar .i32 }],
    retTy := .scalar .i32, body :=
      .jp 1 [{ id := 3, ty := .obj }]
        (.letOp 4 (.scalar .i32) (.projScalar 8 .i32) [3] <| .rcDec 3 1 (.ret 4)) <|
      .cases 0 [
        .litAlt (.word .i8 0) (.alloc 5 0 [] [(1,.i64),(2,.i32)] (.jmp 1 [5])),
        .litAlt (.word .i8 1) <|
          .letLit 6 (.scalar .i64) (.word .i64 0) <|
          .letLit 7 (.scalar .i32) (.word .i32 0) <|
          .alloc 8 0 [] [(6,.i64),(7,.i32)] <|
          .letLit 9 (.scalar .i32) (.word .i32 8) <|
          .call 10 .unit "lean_native_rt_ctor_set_uint32" [8,9,2] <|
          .letLit 11 (.scalar .i32) (.word .i32 0) <|
          .call 12 .unit "lean_native_rt_ctor_set_uint64" [8,11,1] (.jmp 1 [8])] none }] }

theorem oneBody {bs : List Code} {c : Code}
    (h : (match bs with | [b] => b.exactEq c | _ => false) = true) : bs = [c] := by
  split at h
  · rw [Code.exactEq_sound _ _ h]
  · contradiction

theorem join_firing :
    ModRefines ScalarSetter.model UnboxSim.unboxAdm joinModule (optimizeModule joinModule).1 ∧
    (optimizeModule joinModule).1.decls.map (·.body) =
      [.jp 1 [{ id := 4, ty := .scalar .i32 }] (.ret 4) <|
        .cases 0 [.litAlt (.word .i8 0) (.jmp 1 [2]),
          .litAlt (.word .i8 1) <| .letLit 6 (.scalar .i64) (.word .i64 0) <|
            .letLit 7 (.scalar .i32) (.word .i32 0) <| .letLit 9 (.scalar .i32) (.word .i32 8) <|
            .letLit 10 .unit .unit <| .letLit 11 (.scalar .i32) (.word .i32 0) <|
            .letLit 12 .unit .unit (.jmp 1 [2])] none] := by
  refine ⟨optimizeModule_refines_of_inlineId (extRenameOn_all ScalarSetter.model_extRename) (extCallsIn_all _)
    ScalarSetter.model_extNorm
    ScalarSetter.model_spec setter_array rfl ?_ (by decide +kernel), ?_⟩
  · decide +kernel
  · rw [← optimizeModuleCore_eq]; exact oneBody (by decide +kernel)

end LeanNative.Proofs.Passes.PipelineRefines
