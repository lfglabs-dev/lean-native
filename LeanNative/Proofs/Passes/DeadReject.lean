import LeanNative.Proofs.Passes.DeadPass
import LeanNative.Proofs.Passes.PerceusAliasReject
import LeanNative.Proofs.Passes.PerceusHeapAliasReject

/-!
# Why Perceus needs `ExtDead` and `ObsUp` (`LeanNative.Proofs.Passes.DeadReject`)

`perceusReuse_modRefinesUp` has no premise on the program. These tests show that neither of the two
things it asks for instead can be dropped, and that the known bad shapes are inside the theorem.

| Shape | Without the restriction | With it |
| --- | --- | --- |
| slot read after the drop (#99) | `reuse_not_refinesUp`: fails for `liveExt` | `liveExt_not_dead` |
| slot aliased by a parameter (#100) | `alias_not_refinesUp`: fails for `liveExt` | `liveExt_not_dead` |
| slot stored in the heap (#110) | fails for each oracle | `heapAlias_refinesUp`, `retNone_not_obsUp` |
| slot borrowed from the caller | `borrow_not_modRefines`: each oracle | `borrow_refinesUp`, `rootDead_not_obsUp` |
| slot also passed on another path | | `path_refinesUp` |
-/

namespace LeanNative.Proofs.Passes.DeadReject

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.PerceusReuseReject
open LeanNative.Proofs.Passes.PerceusAliasReject
open LeanNative.Proofs.Passes.PerceusHeapAliasReject

theorem strongAdm_perceusAdm {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv}
    {h : Heap} (hA : strongAdm fn ps roots env h) : perceusAdm fn ps roots env h :=
  ⟨hA.1, hA.2.1, hA.2.2.1⟩

/-- A refinement applied to one function `f` of the output `m'`. -/
theorem run_up {ext : ExtOracle} {Adm : DeclAdmitted} {m m' : Module} {d d' : Decl}
    {roots : List Addr} {env : VarEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hR : ModRefinesUp ext Adm m m') (hd : m.decls.find? (·.name == "f") = some d)
    (hd' : m'.decls.find? (·.name == "f") = some d') (hA : Adm "f" d.params roots env h)
    (hQ : ObsUp roots Q) (hE : OmniEval (progOf ext m) env [] h d.body Q) :
    OmniEval (progOf ext m') env [] h d'.body Q := by
  obtain ⟨d2, hd2, -, hr⟩ := hR "f" d hd
  obtain rfl := Option.some.inj (hd2.symm.trans hd')
  exact hr roots env h Q hA hQ hE

/-- "The result is `imm 0`" speaks about a defined result. -/
theorem retZero_obsUp : ObsUp [] retZero := fun _ _ _ _ he hq => he.1 _ hq

/-- #99: `liveExt` separates the runs with a postcondition about a defined result. -/
theorem reuse_not_refinesUp : ¬ ModRefinesUp liveExt strongAdm reuseModule (runModule reuseModule) :=
  fun hR => reuse_opt (run_up hR rfl rfl strongAdm_heap0 retZero_obsUp reuse_ref)

/-- #100: the same through an alias. -/
theorem alias_not_refinesUp : ¬ ModRefinesUp liveExt strongAdm aliasModule (runModule aliasModule) :=
  fun hR => alias_opt (run_up hR rfl rfl strongAdm_alias retZero_obsUp alias_ref)

/-- So `liveExt` breaks the oracle law, although it satisfies `ExtRename` (`liveExt_extRename`). -/
theorem liveExt_not_dead : ¬ ∀ m, ExtDead (progOf liveExt m) := fun hD =>
  alias_not_refinesUp (ModRefinesUp.mono_adm (fun _ _ _ _ _ => strongAdm_perceusAdm)
    (perceusReuse_modRefinesUp (liveExt_extRename 0) hD aliasModule))

/-- #110: the module is refined for every lawful oracle. -/
theorem heapAlias_refinesUp {ext : ExtOracle} (hX : ∀ m, ExtRename 0 (progOf ext m))
    (hXD : ∀ m, ExtDead (progOf ext m)) :
    ModRefinesUp ext strongAdm heapAliasModule (runModule heapAliasModule) :=
  ModRefinesUp.mono_adm (fun _ _ _ _ _ => strongAdm_perceusAdm) (perceusReuse_modRefinesUp hX hXD _)

/-- The postcondition of #110 says that the result is undefined. `ObsUp` excludes it. -/
theorem retNone_not_obsUp : ¬ ObsUp [] retNone := fun hQ =>
  heapAlias_opt (fun _ _ _ _ => False) (run_up (heapAlias_refinesUp (perceus_extRename_false 0) extDead_false)
    rfl rfl strongAdm_empty hQ (heapAlias_ref _))

/-! ## A borrowed parameter -/

/-- `f x := let w := x.scalar[0]; dec x; ctor0 [] [w]`, where the caller still uses `x`. -/
def borrowCode : Code :=
  .letOp 9 (.scalar .i64) (.projScalar 0 .i64) [0] (.rcDec 0 1 (.alloc 1 0 [] [(9, .i64)] (.ret 1)))

def borrowDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj, body := borrowCode }

def borrowModule : Module := { moduleName := "borrow", decls := [borrowDecl] }

/-- The caller's root is dead after the call. -/
def rootDead : Val → Heap → Prop := fun _ h => h.isLive 0 = false

theorem rootDead_obsClosed : ObsClosed [0] rootDead := fun _ _ _ _ he hq =>
  ((obsEquiv_iff.mp he).2 0 (by simp)).1.symm.trans hq

theorem strongAdm_borrow : strongAdm "f" borrowDecl.params [0] [(0, .ptr 0)] heap0 := by
  obtain ⟨hW, hE, -, hN, hH⟩ := strongAdm_heap0
  exact ⟨hW, hE, by simp [heap0], hN, hH⟩

theorem borrow_ref (ext : ExtOracle) :
    OmniEval (progOf ext borrowModule) [(0, .ptr 0)] [] heap0 borrowCode rootDead := by
  refine .letOp rfl rfl ?_
  refine .rcDec (h' := { cells := [], nextAddr := 1 }) rfl
    (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, heap0]) ?_
  exact .alloc rfl rfl rfl (.ret rfl rfl rfl)

theorem borrow_opt (ext : ExtOracle) :
    ¬ OmniEval (progOf ext (runModule borrowModule)) [(0, .ptr 0)] [] heap0 (runDecl borrowDecl).body
      rootDead := by
  intro hOpt
  rw [show (runDecl borrowDecl).body = .letOp 9 (.scalar .i64) (.projScalar 0 .i64) [0]
    (.reuse 1 0 0 [] [(9, .i64)] (.ret 1)) from rfl] at hOpt
  cases hOpt with
  | letOp hm he hOpt =>
  cases hm; cases he
  cases hOpt with
  | reuse hsl hO hS hA hk =>
    cases hsl; cases hO; cases hS
    simp [heapReuse, heap0, Heap.lookup?, heapRcDecList, Heap.eraseCell, Heap.writeCell] at hA
    obtain ⟨rfl, rfl⟩ := hA
    cases hk with
    | ret _ _ hQ => simp [rootDead, Heap.isLive, Heap.lookup?] at hQ

/-- A callee that drops a borrowed cell: its caller can see that the cell is live again. -/
theorem borrow_not_modRefines (ext : ExtOracle) :
    ¬ ModRefines ext strongAdm borrowModule (runModule borrowModule) := fun hR => by
  obtain ⟨d', hd', -, hr⟩ := hR "f" _ rfl
  obtain rfl := Option.some.inj ((show _ = some (runDecl borrowDecl) from rfl).symm.trans hd')
  exact borrow_opt ext (hr [0] _ _ _ strongAdm_borrow rootDead_obsClosed (borrow_ref ext))

theorem borrow_refinesUp {ext : ExtOracle} (hX : ∀ m, ExtRename 0 (progOf ext m))
    (hXD : ∀ m, ExtDead (progOf ext m)) :
    ModRefinesUp ext strongAdm borrowModule (runModule borrowModule) :=
  ModRefinesUp.mono_adm (fun _ _ _ _ _ => strongAdm_perceusAdm) (perceusReuse_modRefinesUp hX hXD _)

/-- "The root is dead" is not a statement about defined results. -/
theorem rootDead_not_obsUp : ¬ ObsUp [0] rootDead := fun hQ =>
  borrow_opt (fun _ _ _ _ => False) (run_up (borrow_refinesUp (perceus_extRename_false 0) extDead_false)
    rfl rfl strongAdm_borrow hQ (borrow_ref _))

/-! ## A cell passed on two paths -/

/-- One arm drops `x` and allocates; the other arm passes `x` itself to the join point. -/
def pathCode : Code :=
  .letOp 9 (.scalar .i64) (.projScalar 0 .i64) [0] <|
    .jp 1 [{ id := 3, ty := .obj }] (.ret 3) <|
    .cases 1 [.litAlt (.word .i8 0) (.rcDec 0 1 (.alloc 2 0 [] [(9, .i64)] (.jmp 1 [2]))),
      .litAlt (.word .i8 1) (.jmp 1 [0])] none

def pathModule : Module :=
  { moduleName := "path", decls := [{
    name := "f", params := [{ id := 0, ty := .obj }, { id := 1, ty := .scalar .i8 }], retTy := .obj,
    body := pathCode }] }

/-- The first arm reuses `x`, `LocalUnique` refuses the module, and the theorem covers it. -/
theorem path_refinesUp {ext : ExtOracle} (hX : ∀ m, ExtRename 0 (progOf ext m))
    (hXD : ∀ m, ExtDead (progOf ext m)) :
    ModRefinesUp ext perceusAdm pathModule (runModule pathModule) ∧
    ¬ PerceusUniq.LocalUnique (LeanNative.Transform.SinkBoxDrop.runModule pathModule) ∧
    (runModule pathModule).decls.map (·.body) =
      [.letOp 9 (.scalar .i64) (.projScalar 0 .i64) [0] <|
        .jp 1 [{ id := 3, ty := .obj }] (.ret 3) <|
        .cases 1 [.litAlt (.word .i8 0) (.reuse 2 0 0 [] [(9, .i64)] (.jmp 1 [2])),
          .litAlt (.word .i8 1) (.jmp 1 [0])] none] :=
  ⟨perceusReuse_modRefinesUp hX hXD _, by decide +kernel, rfl⟩

end LeanNative.Proofs.Passes.DeadReject
