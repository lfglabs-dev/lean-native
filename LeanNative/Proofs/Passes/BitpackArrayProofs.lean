import LeanNative.Semantics.RepIso
import LeanNative.Transform.BitpackArray
import LeanNative.Proofs.Passes.ArrayShim
import LeanNative.Proofs.Passes.UnboxPass
import LeanNative.Proofs.Passes.PassContract

/-!
# Soundness of `BitpackArray` (`LeanNative.Proofs.Passes.BitpackArrayProofs`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0 bv_decide`) certification of
`LeanNative.Transform.BitpackArray` — live Consumer 2 of `LeanNative.Semantics.RepIso`
(`RepIso.bitpackIso`, `RepIso.bitpack_get_sim`, `RepIso.bitpack_set_sim`):
1. `usesVar_false_of_maxCode_lt` & `rewrite_max_fresh`: fresh temporaries allocated above
   `freshStart d` monotonically advance `fresh` and never collide with existing or continuation
   variables.
2. `emitDynamicRead_eval`, `emitConstRead_eval`, `emitDynamicWriteImm_eval`,
   `emitDynamicWriteBool_eval`, `emitConstWriteImmSSA_eval`, `emitConstWriteBool_eval`: exact
   `LNIR0` `OmniEval` bit-extraction and masked bit-update semantics matching `RepIso.bitpackGet`
   and `RepIso.bitpackSet` across `b ∈ {1, 2, 4}` with `n * b ≤ 64`.
3. `packRegion_sound`: refines non-escaping `lean_native_rt_mk_array` regions — including dynamic
   `ScalarTy.usize` runtime indices (`uget_borrowed`/`uget`/`uset`), constant indices
   (`fget_borrowed`/`fget`/`fset`), `array_size` (`ScalarTy.usize`) / `array_get_size`, `.cases`
   branches, and cyclic `.jp`/`.jmp` loop headers (`LNIRType.obj → LNIRType.scalar .i64`) — into a
   single unboxed `ScalarTy.i64` word encoding `RepIso.bitpackEncode b elems`.
4. `bitpackArray_passSoundFrom`, `bitpackArray_passSound`, `bitpackArray_contract`,
   `bitpackArray_up_contract`, plus concrete cyclic-`.jp` positive witness and two-sided unmasked
   bit-update mutant refutation.
-/

namespace LeanNative.Proofs.Passes.BitpackArrayProofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Semantics.RepIso
open LeanNative.Transform.BitpackArray
open LeanNative.Proofs.Passes
open LeanNative.Proofs.Passes.ArrayShim
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.UnboxElim

/-! ## 1. Variable Ceiling (`maxCode`), `usesVar` Disjointness & Fresh Monotonicity -/

local syntax "vomega" : tactic
local macro_rules
  | `(tactic| vomega) => `(tactic| ((try dsimp only [VarId, JoinPointId, Addr] at *); omega))

private theorem lookup_bind (env : VarEnv) (d : VarId) (v : Val) (x : VarId) :
    (env.bind d v).lookup? x = if x == d then some v else env.lookup? x := by
  unfold VarEnv.bind VarEnv.lookup?
  rw [List.find?_cons]
  by_cases h : (d == x) = true
  · have hEq : x = d := (beq_iff_eq.mp h).symm
    subst hEq
    simp
  · have hNe : d ≠ x := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h)
    have h1 : (d == x) = false := beq_eq_false_iff_ne.mpr hNe
    have h2 : (x == d) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    congr 1
    induction env with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.filter_cons]
      by_cases hpd : (p.1 != d) = true
      · simp only [hpd, ↓reduceIte, List.find?_cons]
        split
        · rfl
        · exact ih
      · have hpEq : p.1 = d := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hpd)
        have hpx : (p.1 == x) = false := beq_eq_false_iff_ne.mpr (hpEq ▸ hNe)
        simp only [hpd, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hpx]
        exact ih

private theorem lookup_bind_ne (env : VarEnv) (d : VarId) (v : Val) {x : VarId} (h : x ≠ d) :
    (env.bind d v).lookup? x = env.lookup? x := by
  rw [lookup_bind]
  have hb : (x == d) = false := beq_eq_false_iff_ne.mpr h
  simp [hb]

@[local simp] private theorem lookup_bind_self (env : VarEnv) (d : VarId) (v : Val) :
    (env.bind d v).lookup? d = some v := by
  simp [lookup_bind]

@[local simp] theorem scalarTy_beq_refl (s : ScalarTy) : (s == s) = true := by
  cases s <;> rfl

private theorem foldl_max_ge_init (xs : List VarId) (init : Nat) :
    init ≤ xs.foldl Nat.max init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init y) (ih (Nat.max init y))

private theorem mem_le_foldl_max {xs : List VarId} {x : VarId} (hx : x ∈ xs) (init : Nat) :
    x ≤ xs.foldl Nat.max init := by
  induction xs generalizing init with
  | nil => exact absurd hx List.not_mem_nil
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge_init ys (Nat.max init x))
    · exact ih hrest (Nat.max init y)

theorem mem_le_maxList {xs : List VarId} {x : VarId} (hx : x ∈ xs) : x ≤ maxList xs :=
  mem_le_foldl_max hx 0

theorem contains_false_of_maxList_lt {xs : List VarId} {x : VarId} (h : maxList xs < x) :
    xs.contains x = false := by
  cases hc : xs.contains x with
  | false => rfl
  | true =>
    have hle := mem_le_maxList (List.contains_iff_mem.mp hc)
    vomega

theorem any_fst_false_of_maxList_lt {α : Type} {xs : List (VarId × α)} {x : VarId}
    (h : maxList (xs.map Prod.fst) < x) : xs.any (·.1 == x) = false := by
  rw [List.any_eq_false]
  intro p hp heq
  have hxEq : p.1 = x := beq_iff_eq.mp heq
  have hmem : x ∈ xs.map Prod.fst := hxEq ▸ List.mem_map_of_mem hp
  have hle := mem_le_maxList hmem
  vomega

mutual
theorem usesVarAlt_false_of_maxCodeAlt_lt {a : Alt Code} {x : VarId}
    (h : maxCodeAlt a < x) : Code.usesVarAlt x a = false := by
  cases a with
  | ctorAlt tag ob sb body =>
    simp only [maxCodeAlt, Nat.max_lt] at h
    simp only [Code.usesVarAlt]
    split
    · rfl
    · exact usesVar_false_of_maxCode_lt h.2
  | litAlt lit body =>
    dsimp only [maxCodeAlt] at h
    exact usesVar_false_of_maxCode_lt h

theorem usesVarAltList_false_of_maxCodeAlts_lt {alts : List (Alt Code)} {x : VarId}
    (h : maxCodeAlts alts < x) : Code.usesVarAltList x alts = false := by
  cases alts with
  | nil => rfl
  | cons a rest =>
    simp only [maxCodeAlts, Nat.max_lt] at h
    simp only [Code.usesVarAltList, Bool.or_eq_false_iff]
    exact ⟨usesVarAlt_false_of_maxCodeAlt_lt h.1, usesVarAltList_false_of_maxCodeAlts_lt h.2⟩

theorem usesVar_false_of_maxCode_lt {c : Code} {x : VarId}
    (h : maxCode c < x) : c.usesVar x = false := by
  cases c with
  | letLit d _ _ k =>
    simp only [maxCode, Nat.max_lt] at h
    simp only [Code.usesVar]
    split
    · rfl
    · exact usesVar_false_of_maxCode_lt h.2
  | letOp d _ _ args k | call d _ _ args k =>
    simp only [maxCode, Nat.max_lt] at h
    simp only [Code.usesVar, contains_false_of_maxList_lt h.2.1, Bool.false_or]
    split
    · rfl
    · exact usesVar_false_of_maxCode_lt h.2.2
  | alloc d _ os ss k =>
    simp only [maxCode, Nat.max_lt] at h
    simp only [Code.usesVar, contains_false_of_maxList_lt h.2.1,
      any_fst_false_of_maxList_lt h.2.2.1, Bool.false_or]
    split
    · rfl
    · exact usesVar_false_of_maxCode_lt h.2.2.2
  | reuse d s _ os ss k =>
    simp only [maxCode, Nat.max_lt] at h
    have hs : (s == x) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h.2.1)
    simp only [Code.usesVar, hs, contains_false_of_maxList_lt h.2.2.1,
      any_fst_false_of_maxList_lt h.2.2.2.1, Bool.false_or]
    split
    · rfl
    · exact usesVar_false_of_maxCode_lt h.2.2.2.2
  | rcInc s _ k | rcDec s _ k =>
    simp only [maxCode, Nat.max_lt] at h
    have hs : (s == x) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h.1)
    simp only [Code.usesVar, hs, Bool.false_or]
    exact usesVar_false_of_maxCode_lt h.2
  | cases s alts def? =>
    simp only [maxCode, Nat.max_lt] at h
    have hs : (s == x) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h.1)
    unfold Code.usesVar
    simp only [hs, Bool.false_or, Bool.or_eq_false_iff]
    refine ⟨usesVarAltList_false_of_maxCodeAlts_lt h.2.1, ?_⟩
    cases def? with
    | none => rfl
    | some c => exact usesVar_false_of_maxCode_lt h.2.2
  | jp _ ps body k =>
    simp only [maxCode, Nat.max_lt] at h
    simp only [Code.usesVar, Bool.or_eq_false_iff]
    refine ⟨?_, usesVar_false_of_maxCode_lt h.2.2⟩
    split
    · rfl
    · exact usesVar_false_of_maxCode_lt h.2.1
  | jmp _ args =>
    dsimp only [maxCode] at h
    exact contains_false_of_maxList_lt h
  | guard cond a b =>
    simp only [maxCode, Nat.max_lt] at h
    simp only [Code.usesVar, contains_false_of_maxList_lt h.1, Bool.false_or, Bool.or_eq_false_iff]
    exact ⟨usesVar_false_of_maxCode_lt h.2.1, usesVar_false_of_maxCode_lt h.2.2⟩
  | ret s =>
    dsimp only [maxCode] at h
    simp only [Code.usesVar]
    exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h)
  | unreachable => rfl
end

/-- All variables tracked in `u : PackOuterEnv` are bounded by `M`. -/
def OuterVarsLe (M : VarId) (u : PackOuterEnv) : Prop :=
  (∀ x n, (x, n) ∈ u.imms → x ≤ M) ∧
  (∀ x ∈ u.boolI8, x ≤ M) ∧
  (∀ b src, (b, src) ∈ u.boxedBool → b ≤ M ∧ src ≤ M) ∧
  (∀ x s n, (x, s, n) ∈ u.constWords → x ≤ M)

theorem outerVarsLe_empty (M : VarId) : OuterVarsLe M {} :=
  ⟨fun _ _ h => absurd h List.not_mem_nil,
   fun _ h => absurd h List.not_mem_nil,
   fun _ _ h => absurd h List.not_mem_nil,
   fun _ _ _ h => absurd h List.not_mem_nil⟩

theorem outerVarsLe_mono {M M' : VarId} {u : PackOuterEnv} (hle : M ≤ M')
    (h : OuterVarsLe M u) : OuterVarsLe M' u :=
  ⟨fun x n hm => Nat.le_trans (h.1 x n hm) hle,
   fun x hm => Nat.le_trans (h.2.1 x hm) hle,
   fun b s hm => ⟨Nat.le_trans (h.2.2.1 b s hm).1 hle, Nat.le_trans (h.2.2.1 b s hm).2 hle⟩,
   fun x s n hm => Nat.le_trans (h.2.2.2 x s n hm) hle⟩

theorem outerVarsLe_erase {M : VarId} {u : PackOuterEnv} (y : VarId)
    (h : OuterVarsLe M u) : OuterVarsLe M (u.erase y) :=
  ⟨fun x n hm => h.1 x n (List.mem_filter.mp hm).1,
   fun x hm => h.2.1 x (List.mem_filter.mp hm).1,
   fun b s hm => h.2.2.1 b s (List.mem_filter.mp hm).1,
   fun x s n hm => h.2.2.2 x s n (List.mem_filter.mp hm).1⟩

theorem outerVarsLe_foldl_erase {M : VarId} {u : PackOuterEnv} (ys : List VarId)
    (h : OuterVarsLe M u) : OuterVarsLe M (ys.foldl PackOuterEnv.erase u) := by
  induction ys generalizing u with
  | nil => exact h
  | cons y rest ih => exact ih (outerVarsLe_erase y h)

theorem outerVarsLe_stepLit {M : VarId} {u : PackOuterEnv} {d : VarId}
    (hd : d ≤ M) (ty : LNIRType) (lit : Lit) (h : OuterVarsLe M u) :
    OuterVarsLe M (u.stepLit d ty lit) := by
  have he := outerVarsLe_erase d h
  unfold PackOuterEnv.stepLit
  dsimp only
  split
  · refine ⟨fun x n hm => ?_, he.2.1, he.2.2.1, he.2.2.2⟩
    rcases List.mem_cons.mp hm with hinj | hrest
    · cases hinj; exact hd
    · exact he.1 x n hrest
  · rename_i s s' bv
    split
    · have hu2 : OuterVarsLe M { u.erase d with
          constWords := (d, s, (s.clamp bv).toNat) :: (u.erase d).constWords } := by
        refine ⟨he.1, he.2.1, he.2.2.1, fun x st n hm => ?_⟩
        rcases List.mem_cons.mp hm with hinj | hrest
        · cases hinj; exact hd
        · exact he.2.2.2 x st n hrest
      split
      · refine ⟨hu2.1, fun x hm => ?_, hu2.2.2.1, hu2.2.2.2⟩
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact hd
        · exact hu2.2.1 x hrest
      · exact hu2
    · exact he
  · exact he

theorem outerVarsLe_stepOp {M : VarId} {u : PackOuterEnv} {d : VarId}
    (hd : d ≤ M) (ty : LNIRType) (op : PrimOp) (args : List VarId)
    (hargs : maxList args ≤ M) (h : OuterVarsLe M u) :
    OuterVarsLe M (u.stepOp d ty op args) := by
  have he := outerVarsLe_erase d h
  unfold PackOuterEnv.stepOp
  dsimp only
  split
  · refine ⟨he.1, fun x hm => ?_, he.2.2.1, he.2.2.2⟩
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact hd
    · exact he.2.1 x hrest
  · rename_i s src
    have hu2 : OuterVarsLe M
        (match u.lookupConstWord? src s with
         | some n => if s.bits ≤ 32 then { u.erase d with imms := (d, n) :: (u.erase d).imms } else u.erase d
         | none => u.erase d) := by
      cases u.lookupConstWord? src s with
      | none => exact he
      | some n =>
        dsimp only
        split
        · refine ⟨fun x m hm => ?_, he.2.1, he.2.2.1, he.2.2.2⟩
          rcases List.mem_cons.mp hm with hinj | hrest
          · cases hinj; exact hd
          · exact he.1 x m hrest
        · exact he
    split
    · refine ⟨hu2.1, hu2.2.1, fun b sc hm => ?_, hu2.2.2.2⟩
      rcases List.mem_cons.mp hm with hinj | hrest
      · cases hinj
        exact ⟨hd, Nat.le_trans (mem_le_maxList List.mem_cons_self) hargs⟩
      · exact hu2.2.2.1 b sc hrest
    · exact hu2
  · exact he

theorem lookupBoxedBool?_le {M : VarId} {u : PackOuterEnv} {x raw : VarId}
    (hU : OuterVarsLe M u) (hl : u.lookupBoxedBool? x = some raw) : raw ≤ M := by
  unfold PackOuterEnv.lookupBoxedBool? at hl
  obtain ⟨⟨b, src⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (hU.2.2.1 b src (List.mem_of_find?_eq_some hf)).2

private theorem emitDynamicRead_maxCode {b : Nat} {packed idxWord dst fresh f1 : VarId} {k' : Code}
    (hp : packed < fresh) (hi : idxWord < fresh) (hd : dst < fresh)
    (hf1 : fresh + 7 ≤ f1) (hk : maxCode k' < f1) :
    maxCode (emitDynamicRead b packed idxWord dst fresh k').1 < f1 := by
  unfold emitDynamicRead
  simp only [maxCode, maxList, List.foldl_cons, List.foldl_nil, Nat.zero_max, Nat.max_lt]
  repeat (first | exact hk | vomega | refine ⟨?_, ?_⟩)

private theorem emitConstRead_maxCode {b idx : Nat} {packed dst fresh f1 : VarId} {k' : Code}
    (hp : packed < fresh) (hd : dst < fresh)
    (hf1 : fresh + 5 ≤ f1) (hk : maxCode k' < f1) :
    maxCode (emitConstRead b idx packed dst fresh k').1 < f1 := by
  unfold emitConstRead
  simp only [maxCode, maxList, List.foldl_cons, List.foldl_nil, Nat.zero_max, Nat.max_lt]
  repeat (first | exact hk | vomega | refine ⟨?_, ?_⟩)

private theorem emitDynamicWriteImm_maxCode {b : Nat} {packed idxWord : VarId} {v : Nat}
    {dst fresh f1 : VarId} {k' : Code}
    (hp : packed < fresh) (hi : idxWord < fresh) (hd : dst < fresh)
    (hf1 : fresh + 9 ≤ f1) (hk : maxCode k' < f1) :
    maxCode (emitDynamicWriteImm b packed idxWord v dst fresh k').1 < f1 := by
  unfold emitDynamicWriteImm
  simp only [maxCode, maxList, List.foldl_cons, List.foldl_nil, Nat.zero_max, Nat.max_lt]
  repeat (first | exact hk | vomega | refine ⟨?_, ?_⟩)

private theorem emitDynamicWriteBool_maxCode {b : Nat} {packed idxWord rawBool dst fresh f1 : VarId}
    {k' : Code}
    (hp : packed < fresh) (hi : idxWord < fresh) (hr : rawBool < fresh) (hd : dst < fresh)
    (hf1 : fresh + 11 ≤ f1) (hk : maxCode k' < f1) :
    maxCode (emitDynamicWriteBool b packed idxWord rawBool dst fresh k').1 < f1 := by
  unfold emitDynamicWriteBool
  simp only [maxCode, maxList, List.foldl_cons, List.foldl_nil, Nat.zero_max, Nat.max_lt]
  repeat (first | exact hk | vomega | refine ⟨?_, ?_⟩)

private theorem emitConstWriteImmSSA_maxCode {b idx : Nat} {packed : VarId} {v : Nat}
    {dst fresh f1 : VarId} {k' : Code}
    (hp : packed < fresh) (hd : dst < fresh)
    (hf1 : fresh + 3 ≤ f1) (hk : maxCode k' < f1) :
    maxCode (emitConstWriteImmSSA b idx packed v dst fresh k').1 < f1 := by
  unfold emitConstWriteImmSSA
  simp only [maxCode, maxList, List.foldl_cons, List.foldl_nil, Nat.zero_max, Nat.max_lt]
  refine ⟨by vomega, ⟨by vomega, ⟨by vomega, by vomega⟩, ⟨by vomega, ⟨by vomega, ⟨by vomega, by vomega⟩, hk⟩⟩⟩⟩

private theorem emitConstWriteBool_maxCode {b idx : Nat} {packed rawBool dst fresh f1 : VarId}
    {k' : Code}
    (hp : packed < fresh) (hr : rawBool < fresh) (hd : dst < fresh)
    (hf1 : fresh + 7 ≤ f1) (hk : maxCode k' < f1) :
    maxCode (emitConstWriteBool b idx packed rawBool dst fresh k').1 < f1 := by
  unfold emitConstWriteBool
  simp only [maxCode, maxList, List.foldl_cons, List.foldl_nil, Nat.zero_max, Nat.max_lt]
  refine ⟨by vomega, ⟨by vomega, ⟨by vomega, by vomega⟩, ⟨by vomega, by vomega, ⟨by vomega,
    ⟨by vomega, ⟨by vomega, by vomega⟩, ⟨by vomega, ⟨by vomega, ⟨by vomega, by vomega⟩,
      ⟨by vomega, ⟨by vomega, by vomega⟩, hk⟩⟩⟩⟩⟩⟩⟩⟩

private theorem params_set_ids_eq (params : List Param) (slotIdx : Nat) (p : Param)
    (hp : params[slotIdx]? = some p) (ty' : LNIRType) :
    (params.set slotIdx { p with ty := ty' }).map (·.id) = params.map (·.id) := by
  induction params generalizing slotIdx with
  | nil => simp at hp
  | cons q qs ih =>
    cases slotIdx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp; rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at hp
      simp only [List.set_cons_succ, List.map_cons, ih i hp]

set_option maxHeartbeats 800000 in
mutual
theorem packAlt_max_fresh {n b : Nat} {cur : VarId} {u : PackOuterEnv} {jps : PackedJPs}
    {fwdImms : List VarId} {fresh f1 : VarId} {a a' : Alt Code}
    (hP : packAlt n b cur u jps fwdImms fresh a = some (a', f1))
    (hCur : cur < fresh) (hU : OuterVarsLe (fresh - 1) u) (hC : maxCodeAlt a < fresh) :
    fresh ≤ f1 ∧ maxCodeAlt a' < f1 := by
  cases a with
  | ctorAlt tag ob sb body =>
    simp only [packAlt] at hP
    split at hP
    · cases hP
    · cases hB : packRegion n b cur ((ob ++ sb.map Prod.fst).foldl PackOuterEnv.erase u)
          jps (fwdImms.filter (!(ob ++ sb.map Prod.fst).contains ·)) fresh body with
      | none => rw [hB] at hP; cases hP
      | some res =>
        rw [hB] at hP
        obtain ⟨body', fresh'⟩ := res
        simp only [Option.some.injEq, Prod.mk.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        simp only [maxCodeAlt, Nat.max_lt] at hC ⊢
        obtain ⟨hle, hbm⟩ := packRegion_max_fresh hB hCur
          (outerVarsLe_foldl_erase _ hU) hC.2
        exact ⟨hle, ⟨⟨Nat.lt_of_lt_of_le hC.1.1 hle, Nat.lt_of_lt_of_le hC.1.2 hle⟩, hbm⟩⟩
  | litAlt lit body =>
    simp only [packAlt] at hP
    cases hB : packRegion n b cur u jps fwdImms fresh body with
    | none => rw [hB] at hP; cases hP
    | some res =>
      rw [hB] at hP
      obtain ⟨body', fresh'⟩ := res
      simp only [Option.some.injEq, Prod.mk.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      exact packRegion_max_fresh hB hCur hU hC

theorem packAlts_max_fresh {n b : Nat} {cur : VarId} {u : PackOuterEnv} {jps : PackedJPs}
    {fwdImms : List VarId} {fresh f2 : VarId} {alts alts' : List (Alt Code)}
    (hP : packAlts n b cur u jps fwdImms fresh alts = some (alts', f2))
    (hCur : cur < fresh) (hU : OuterVarsLe (fresh - 1) u) (hC : maxCodeAlts alts < fresh) :
    fresh ≤ f2 ∧ maxCodeAlts alts' < f2 := by
  cases alts with
  | nil =>
    simp only [packAlts, Option.some.injEq, Prod.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    exact ⟨Nat.le_refl _, hC⟩
  | cons a rest =>
    simp only [packAlts, bind, Option.bind] at hP
    cases h1 : packAlt n b cur u jps fwdImms fresh a with
    | none => rw [h1] at hP; cases hP
    | some r1 =>
      rw [h1] at hP
      obtain ⟨a', f1⟩ := r1
      dsimp only at hP
      cases h2 : packAlts n b cur u jps fwdImms f1 rest with
      | none => rw [h2] at hP; cases hP
      | some r2 =>
        rw [h2] at hP
        obtain ⟨rest', f2'⟩ := r2
        simp only [Option.some.injEq, Prod.mk.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        simp only [maxCodeAlts, Nat.max_lt] at hC ⊢
        obtain ⟨hle1, hm1⟩ := packAlt_max_fresh h1 hCur hU hC.1
        have hf1Pos : 0 < f1 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hCur) hle1
        obtain ⟨hle2, hm2⟩ := packAlts_max_fresh h2 (Nat.lt_of_lt_of_le hCur hle1)
          (outerVarsLe_mono (by vomega) hU) (Nat.lt_of_lt_of_le hC.2 hle1)
        exact ⟨Nat.le_trans hle1 hle2, ⟨Nat.lt_of_lt_of_le hm1 hle2, hm2⟩⟩

theorem packOpt_max_fresh {n b : Nat} {cur : VarId} {u : PackOuterEnv} {jps : PackedJPs}
    {fwdImms : List VarId} {fresh f1 : VarId} {opt opt' : Option Code}
    (hP : packOpt n b cur u jps fwdImms fresh opt = some (opt', f1))
    (hCur : cur < fresh) (hU : OuterVarsLe (fresh - 1) u) (hC : maxCodeOpt opt < fresh) :
    fresh ≤ f1 ∧ maxCodeOpt opt' < f1 := by
  cases opt with
  | none =>
    simp only [packOpt, Option.some.injEq, Prod.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    exact ⟨Nat.le_refl _, hC⟩
  | some c =>
    simp only [packOpt, bind, Option.bind] at hP
    cases h1 : packRegion n b cur u jps fwdImms fresh c with
    | none => rw [h1] at hP; cases hP
    | some r1 =>
      rw [h1] at hP
      obtain ⟨c', f1'⟩ := r1
      simp only [Option.some.injEq, Prod.mk.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      exact packRegion_max_fresh h1 hCur hU hC

theorem packRegion_max_fresh {n b : Nat} {cur : VarId} {u : PackOuterEnv} {jps : PackedJPs}
    {fwdImms : List VarId} {fresh f1 : VarId} {c c' : Code}
    (hP : packRegion n b cur u jps fwdImms fresh c = some (c', f1))
    (hCur : cur < fresh) (hU : OuterVarsLe (fresh - 1) u) (hC : maxCode c < fresh) :
    fresh ≤ f1 ∧ maxCode c' < f1 := by
  have hFPos : 0 < fresh := Nat.lt_of_le_of_lt (Nat.zero_le _) hCur
  cases c with
  | letLit d ty lit k =>
    simp only [packRegion, bind, Option.bind] at hP
    split at hP
    · cases hP
    · cases hk : packRegion n b cur (u.stepLit d ty lit) jps (fwdImms.filter (· != d)) fresh k with
      | none => rw [hk] at hP; cases hP
      | some rk =>
        rw [hk] at hP; obtain ⟨k', f'⟩ := rk
        simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
        simp only [maxCode, Nat.max_lt] at hC ⊢
        obtain ⟨hle, hmk⟩ := packRegion_max_fresh hk hCur
          (outerVarsLe_stepLit (by vomega) ty lit hU) hC.2
        exact ⟨hle, ⟨Nat.lt_of_lt_of_le hC.1 hle, hmk⟩⟩
  | letOp d ty op args k =>
    simp only [packRegion, bind, Option.bind] at hP
    split at hP
    · cases hP
    · cases hk : packRegion n b cur (u.stepOp d ty op args) jps (fwdImms.filter (· != d)) fresh k with
      | none => rw [hk] at hP; cases hP
      | some rk =>
        rw [hk] at hP; obtain ⟨k', f'⟩ := rk
        simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
        simp only [maxCode, Nat.max_lt] at hC ⊢
        obtain ⟨hle, hmk⟩ := packRegion_max_fresh hk hCur
          (outerVarsLe_stepOp (by vomega) ty op args (by vomega) hU) hC.2.2
        exact ⟨hle, ⟨Nat.lt_of_lt_of_le hC.1 hle, Nat.lt_of_lt_of_le hC.2.1 hle, hmk⟩⟩
  | alloc _ _ _ _ _ | reuse _ _ _ _ _ _ | guard _ _ _ | ret _ | unreachable =>
    simp [packRegion] at hP
  | rcInc src _ k =>
    simp only [packRegion] at hP
    split at hP
    · simp only [maxCode, Nat.max_lt] at hC
      exact packRegion_max_fresh hP hCur hU hC.2
    · cases hP
  | rcDec src cnt k =>
    simp only [packRegion] at hP
    simp only [maxCode, Nat.max_lt] at hC
    split at hP
    · split at hP
      · simp only [Option.some.injEq, Prod.mk.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        exact ⟨Nat.le_refl _, hC.2⟩
      · cases hP
    · split at hP
      · exact packRegion_max_fresh hP hCur hU hC.2
      · cases hP
  | cases scrut alts def? =>
    simp only [packRegion, bind, Option.bind] at hP
    split at hP
    · cases hP
    · cases h1 : packAlts n b cur u jps fwdImms fresh alts with
      | none => rw [h1] at hP; cases hP
      | some r1 =>
        rw [h1] at hP; obtain ⟨alts', fm⟩ := r1
        dsimp only at hP
        cases h2 : packOpt n b cur u jps fwdImms fm def? with
        | none => rw [h2] at hP; cases hP
        | some r2 =>
          rw [h2] at hP; obtain ⟨def', f2⟩ := r2
          simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
          simp only [maxCode, Nat.max_lt] at hC ⊢
          obtain ⟨hle1, hm1⟩ := packAlts_max_fresh h1 hCur hU hC.2.1
          obtain ⟨hle2, hm2⟩ := packOpt_max_fresh h2 (Nat.lt_of_lt_of_le hCur hle1)
            (outerVarsLe_mono (by vomega) hU) (Nat.lt_of_lt_of_le hC.2.2 hle1)
          exact ⟨Nat.le_trans hle1 hle2,
            ⟨Nat.lt_of_lt_of_le hC.1 (Nat.le_trans hle1 hle2),
             Nat.lt_of_lt_of_le hm1 hle2, hm2⟩⟩
  | jmp j args =>
    simp only [packRegion] at hP
    cases hF : jps.find? (·.1 == j) with
    | none => rw [hF] at hP; simp at hP
    | some p =>
      rw [hF] at hP
      obtain ⟨jid, slotIdx⟩ := p
      dsimp only at hP
      split at hP
      · simp only [Option.some.injEq, Prod.mk.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        exact ⟨Nat.le_refl _, hC⟩
      · cases hP
  | jp j params body k =>
    simp only [packRegion, bind, Option.bind] at hP
    simp only [maxCode, Nat.max_lt] at hC
    cases hSlot : findJpSlot? j cur k with
    | some slotIdx =>
      rw [hSlot] at hP
      dsimp only at hP
      cases hParam : params[slotIdx]? with
      | none => rw [hParam] at hP; cases hP
      | some p =>
        rw [hParam] at hP
        dsimp only at hP
        split at hP
        · cases h1 : packRegion n b p.id ((params.map (·.id)).foldl PackOuterEnv.erase u)
              ((j, slotIdx) :: jps.filter (·.1 != j))
              (fwdImms.filter (!(params.map (·.id)).contains ·)) fresh body with
          | none => rw [h1] at hP; cases hP
          | some r1 =>
            rw [h1] at hP; obtain ⟨body', fm⟩ := r1
            dsimp only at hP
            cases h2 : packRegion n b cur u ((j, slotIdx) :: jps.filter (·.1 != j))
                fwdImms fm k with
            | none => rw [h2] at hP; cases hP
            | some r2 =>
              rw [h2] at hP; obtain ⟨k', f2⟩ := r2
              simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
              have hpMem : p ∈ params := List.mem_of_getElem? hParam
              have hpIdLt : p.id < fresh :=
                Nat.lt_of_le_of_lt (mem_le_maxList (List.mem_map_of_mem hpMem)) hC.1
              obtain ⟨hle1, hm1⟩ := packRegion_max_fresh h1 hpIdLt
                (outerVarsLe_foldl_erase _ hU) hC.2.1
              obtain ⟨hle2, hm2⟩ := packRegion_max_fresh h2 (Nat.lt_of_lt_of_le hCur hle1)
                (outerVarsLe_mono (by vomega) hU) (Nat.lt_of_lt_of_le hC.2.2 hle1)
              simp only [maxCode, params_set_ids_eq params slotIdx p hParam, Nat.max_lt]
              exact ⟨Nat.le_trans hle1 hle2,
                ⟨Nat.lt_of_lt_of_le hC.1 (Nat.le_trans hle1 hle2),
                 Nat.lt_of_lt_of_le hm1 hle2, hm2⟩⟩
        · cases hP
    | none =>
      rw [hSlot] at hP
      dsimp only at hP
      split at hP
      · cases hk : packRegion n b cur u (jps.filter (·.1 != j)) fwdImms fresh k with
        | none => rw [hk] at hP; cases hP
        | some rk =>
          rw [hk] at hP; obtain ⟨k', f2⟩ := rk
          simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨hle, hmk⟩ := packRegion_max_fresh hk hCur hU hC.2.2
          simp only [maxCode, Nat.max_lt]
          exact ⟨hle, ⟨Nat.lt_of_lt_of_le hC.1 hle, Nat.lt_of_lt_of_le hC.2.1 hle, hmk⟩⟩
      · cases hP
  | call d ty fn args k =>
    simp only [maxCode, Nat.max_lt] at hC
    unfold packRegion at hP
    by_cases hdc : (d == cur) = true
    · simp [hdc] at hP
    · simp only [hdc, Bool.false_eq_true, ↓reduceIte] at hP
      by_cases hUget : (fn == "lean_native_rt_array_uget_borrowed" ||
          fn == "lean_native_rt_array_uget") = true
      · simp only [hUget, ↓reduceIte] at hP
        cases ty with
        | scalar _ | unit => simp at hP
        | obj =>
          cases args with
          | nil => simp at hP
          | cons aArg r1 =>
            cases r1 with
            | nil => simp at hP
            | cons idxWord r2 =>
              cases r2 with
              | cons _ _ => simp at hP
              | nil =>
                dsimp only at hP
                split at hP
                · simp only [bind, Option.bind, Option.map] at hP
                  cases hk : packRegion n b cur (u.erase d) jps
                      (d :: fwdImms.filter (· != d)) (fresh + 7) k with
                  | none => rw [hk] at hP; cases hP
                  | some rk =>
                    rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                    simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                    have hiLt : idxWord < fresh :=
                      Nat.lt_of_le_of_lt (mem_le_maxList (List.mem_cons_of_mem _ List.mem_cons_self)) hC.2.1
                    obtain ⟨hle, hmk⟩ := packRegion_max_fresh hk (by vomega)
                      (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hU)) (by vomega)
                    exact ⟨by vomega, emitDynamicRead_maxCode hCur hiLt hC.1 hle hmk⟩
                · cases hP
      · simp only [hUget, Bool.false_eq_true, ↓reduceIte] at hP
        by_cases hFget : (fn == "lean_native_rt_array_fget_borrowed" ||
            fn == "lean_native_rt_array_fget") = true
        · simp only [hFget, ↓reduceIte] at hP
          cases ty with
          | scalar _ | unit => simp at hP
          | obj =>
            cases args with
            | nil => simp at hP
            | cons aArg r1 =>
              cases r1 with
              | nil => simp at hP
              | cons idxVar r2 =>
                cases r2 with
                | cons _ _ => simp at hP
                | nil =>
                  dsimp only at hP
                  split at hP
                  · cases hIdx : u.lookupImm? idxVar with
                    | none => rw [hIdx] at hP; simp at hP
                    | some idx =>
                      rw [hIdx] at hP
                      dsimp only at hP
                      split at hP
                      · dsimp only [bind, Option.bind] at hP
                        cases hk : packRegion n b cur (u.erase d) jps
                            (d :: fwdImms.filter (· != d)) (fresh + 5) k with
                        | none => rw [hk] at hP; cases hP
                        | some rk =>
                          rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                          simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                          obtain ⟨hle, hmk⟩ := packRegion_max_fresh hk (by vomega)
                            (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hU)) (by vomega)
                          exact ⟨by vomega, emitConstRead_maxCode hCur hC.1 hle hmk⟩
                      · cases hP
                  · cases hP
        · simp only [hFget, Bool.false_eq_true, ↓reduceIte] at hP
          by_cases hSize : (fn == "lean_native_rt_array_size") = true
          · simp only [hSize, ↓reduceIte] at hP
            cases ty with
            | obj | unit => simp at hP
            | scalar s =>
              cases s <;> try (simp at hP; done)
              cases args with
              | nil => simp at hP
              | cons aArg r1 =>
                cases r1 with
                | cons _ _ => simp at hP
                | nil =>
                  dsimp only at hP
                  split at hP
                  · dsimp only [bind, Option.bind] at hP
                    cases hk : packRegion n b cur (u.erase d) jps (fwdImms.filter (· != d)) fresh k with
                    | none => rw [hk] at hP; cases hP
                    | some rk =>
                      rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                      simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                      obtain ⟨hle, hmk⟩ := packRegion_max_fresh hk hCur (outerVarsLe_erase d hU) hC.2.2
                      simp only [maxCode, Nat.max_lt]
                      exact ⟨hle, ⟨Nat.lt_of_lt_of_le hC.1 hle, hmk⟩⟩
                  · cases hP
          · simp only [hSize, Bool.false_eq_true, ↓reduceIte] at hP
            by_cases hGetSize : (fn == "lean_native_rt_array_get_size") = true
            · simp only [hGetSize, ↓reduceIte] at hP
              cases ty with
              | scalar _ | unit => simp at hP
              | obj =>
                cases args with
                | nil => simp at hP
                | cons aArg r1 =>
                  cases r1 with
                  | cons _ _ => simp at hP
                  | nil =>
                    dsimp only at hP
                    split at hP
                    · dsimp only [bind, Option.bind] at hP
                      let u' : PackOuterEnv := { u.erase d with imms := (d, n) :: (u.erase d).imms }
                      have hU' : OuterVarsLe (fresh - 1) u' :=
                        (rfl : u' = u.stepLit d .obj (.imm n)) ▸
                          outerVarsLe_stepLit (by vomega) .obj (.imm n) hU
                      cases hk : packRegion n b cur u' jps (d :: fwdImms.filter (· != d)) fresh k with
                      | none => rw [hk] at hP; cases hP
                      | some rk =>
                        rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                        simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                        obtain ⟨hle, hmk⟩ := packRegion_max_fresh hk hCur hU' hC.2.2
                        simp only [maxCode, Nat.max_lt]
                        exact ⟨hle, ⟨Nat.lt_of_lt_of_le hC.1 hle, hmk⟩⟩
                    · cases hP
            · simp only [hGetSize, Bool.false_eq_true, ↓reduceIte] at hP
              by_cases hUset : (fn == "lean_native_rt_array_uset") = true
              · simp only [hUset, ↓reduceIte] at hP
                cases ty with
                | scalar _ | unit => simp at hP
                | obj =>
                  cases args with
                  | nil => simp at hP
                  | cons aArg r1 =>
                    cases r1 with
                    | nil => simp at hP
                    | cons idxWord r2 =>
                      cases r2 with
                      | nil => simp at hP
                      | cons valVar r3 =>
                        cases r3 with
                        | cons _ _ => simp at hP
                        | nil =>
                          dsimp only at hP
                          split at hP
                          · have hiLt : idxWord < fresh :=
                              Nat.lt_of_le_of_lt
                                (mem_le_maxList (List.mem_cons_of_mem _ List.mem_cons_self)) hC.2.1
                            cases hVal : u.lookupImm? valVar with
                            | some v =>
                              rw [hVal] at hP
                              dsimp only at hP
                              split at hP
                              · dsimp only [bind, Option.bind] at hP
                                cases hk : packRegion n b d (u.erase d) jps
                                    (fwdImms.filter (· != d)) (fresh + 9) k with
                                | none => rw [hk] at hP; cases hP
                                | some rk =>
                                  rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hP
                                  obtain ⟨rfl, rfl⟩ := hP
                                  obtain ⟨hle, hmk⟩ := packRegion_max_fresh hk (by vomega)
                                    (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hU)) (by vomega)
                                  exact ⟨by vomega, emitDynamicWriteImm_maxCode hCur hiLt hC.1 hle hmk⟩
                              · cases hP
                            | none =>
                              rw [hVal] at hP
                              dsimp only at hP
                              cases hRaw : u.lookupBoxedBool? valVar with
                              | none => rw [hRaw] at hP; cases hP
                              | some rawBool =>
                                rw [hRaw] at hP
                                dsimp only [bind, Option.bind] at hP
                                cases hk : packRegion n b d (u.erase d) jps
                                    (fwdImms.filter (· != d)) (fresh + 11) k with
                                | none => rw [hk] at hP; cases hP
                                | some rk =>
                                  rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hP
                                  obtain ⟨rfl, rfl⟩ := hP
                                  have hrLt : rawBool < fresh := by
                                    have := lookupBoxedBool?_le hU hRaw; vomega
                                  obtain ⟨hle, hmk⟩ := packRegion_max_fresh hk (by vomega)
                                    (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hU)) (by vomega)
                                  exact ⟨by vomega,
                                    emitDynamicWriteBool_maxCode hCur hiLt hrLt hC.1 hle hmk⟩
                          · cases hP
              · simp only [hUset, Bool.false_eq_true, ↓reduceIte] at hP
                by_cases hFset : (fn == "lean_native_rt_array_fset") = true
                · simp only [hFset, ↓reduceIte] at hP
                  cases ty with
                  | scalar _ | unit => simp at hP
                  | obj =>
                    cases args with
                    | nil => simp at hP
                    | cons aArg r1 =>
                      cases r1 with
                      | nil => simp at hP
                      | cons idxVar r2 =>
                        cases r2 with
                        | nil => simp at hP
                        | cons valVar r3 =>
                          cases r3 with
                          | cons _ _ => simp at hP
                          | nil =>
                            dsimp only at hP
                            split at hP
                            · cases hIdx : u.lookupImm? idxVar with
                              | none => rw [hIdx] at hP; simp at hP
                              | some idx =>
                                rw [hIdx] at hP
                                dsimp only at hP
                                split at hP
                                · cases hVal : u.lookupImm? valVar with
                                  | some v =>
                                    rw [hVal] at hP
                                    dsimp only at hP
                                    split at hP
                                    · dsimp only [bind, Option.bind] at hP
                                      cases hk : packRegion n b d (u.erase d) jps
                                          (fwdImms.filter (· != d)) (fresh + 3) k with
                                      | none => rw [hk] at hP; cases hP
                                      | some rk =>
                                        rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hP
                                        obtain ⟨rfl, rfl⟩ := hP
                                        obtain ⟨hle, hmk⟩ := packRegion_max_fresh hk (by vomega)
                                          (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hU))
                                          (by vomega)
                                        exact ⟨by vomega,
                                          emitConstWriteImmSSA_maxCode hCur hC.1 hle hmk⟩
                                    · cases hP
                                  | none =>
                                    rw [hVal] at hP
                                    dsimp only at hP
                                    cases hRaw : u.lookupBoxedBool? valVar with
                                    | none => rw [hRaw] at hP; cases hP
                                    | some rawBool =>
                                      rw [hRaw] at hP
                                      dsimp only [bind, Option.bind] at hP
                                      cases hk : packRegion n b d (u.erase d) jps
                                          (fwdImms.filter (· != d)) (fresh + 7) k with
                                      | none => rw [hk] at hP; cases hP
                                      | some rk =>
                                        rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hP
                                        obtain ⟨rfl, rfl⟩ := hP
                                        have hrLt : rawBool < fresh := by
                                          have := lookupBoxedBool?_le hU hRaw; vomega
                                        obtain ⟨hle, hmk⟩ := packRegion_max_fresh hk (by vomega)
                                          (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hU))
                                          (by vomega)
                                        exact ⟨by vomega,
                                          emitConstWriteBool_maxCode hCur hrLt hC.1 hle hmk⟩
                                · cases hP
                            · cases hP
                · simp [hFset] at hP
end

theorem tryWidths_max_fresh {n v0 : Nat} {dst : VarId} {u : PackOuterEnv}
    {fresh f2 : VarId} {k packedCode : Code}
    (hd : dst < fresh) (hU : OuterVarsLe (fresh - 1) u) (hK : maxCode k < fresh) :
    ∀ {bs : List Nat},
      tryWidths n v0 dst u fresh k bs = .ok (packedCode, f2) →
      fresh ≤ f2 ∧ maxCode packedCode < f2
  | [], h => by unfold tryWidths at h; split at h <;> cases h
  | b :: bs, h => by
    unfold tryWidths at h
    dsimp only at h
    split at h
    · cases hp : packRegion n b dst (u.erase dst) [] [] fresh k with
      | some res =>
        rw [hp] at h
        obtain ⟨kPacked, fresh'⟩ := res
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hle, hmk⟩ := packRegion_max_fresh hp hd (outerVarsLe_erase dst hU) hK
        simp only [maxCode, Nat.max_lt]
        exact ⟨hle, ⟨Nat.lt_of_lt_of_le hd hle, hmk⟩⟩
      | none =>
        rw [hp] at h
        dsimp only at h
        cases hRec : tryWidths n v0 dst u fresh k bs with
        | error _ => rw [hRec] at h; cases h
        | ok res =>
          rw [hRec] at h
          simp only [Except.ok.injEq] at h
          subst h
          exact tryWidths_max_fresh hd hU hK hRec
    · exact tryWidths_max_fresh hd hU hK h

theorem evalMkArraySite_max_fresh {u : PackOuterEnv} {dst : VarId} {ty : LNIRType}
    {args : List VarId} {fresh f2 : VarId} {k packedCode : Code}
    (hE : evalMkArraySite u dst ty args fresh k = .ok (packedCode, f2))
    (hd : dst < fresh) (hU : OuterVarsLe (fresh - 1) u) (hK : maxCode k < fresh) :
    fresh ≤ f2 ∧ maxCode packedCode < f2 := by
  unfold evalMkArraySite at hE
  cases ty <;> try (simp at hE)
  cases args with
  | nil => simp at hE
  | cons lenVar r1 =>
    cases r1 with
    | nil => simp at hE
    | cons initVar r2 =>
      cases r2 with
      | cons _ _ => simp at hE
      | nil =>
        dsimp only at hE
        cases h1 : u.lookupImm? lenVar with
        | none => rw [h1] at hE; simp at hE
        | some n =>
          rw [h1] at hE
          cases h2 : u.lookupImm? initVar with
          | none => rw [h2] at hE; simp at hE
          | some v0 =>
            rw [h2] at hE
            dsimp only at hE
            by_cases hPos : 1 ≤ n
            · simp only [hPos, ↓reduceIte] at hE
              split at hE
              · cases hE
              · exact tryWidths_max_fresh hd hU hK hE
            · simp [hPos] at hE

mutual
theorem rewriteAlt_max_fresh {u : PackOuterEnv} {fresh : VarId} (a : Alt Code)
    (hPos : 0 < fresh) (hU : OuterVarsLe (fresh - 1) u) (hC : maxCodeAlt a < fresh) :
    fresh ≤ (rewriteAlt u fresh a).2 ∧ maxCodeAlt (rewriteAlt u fresh a).1 < (rewriteAlt u fresh a).2 := by
  cases a with
  | ctorAlt tag ob sb body =>
    simp only [maxCodeAlt, Nat.max_lt] at hC
    simp only [rewriteAlt]
    obtain ⟨hle, hmb⟩ := rewrite_max_fresh body hPos (outerVarsLe_foldl_erase _ hU) hC.2
    simp only [maxCodeAlt, Nat.max_lt]
    exact ⟨hle, ⟨⟨Nat.lt_of_lt_of_le hC.1.1 hle, Nat.lt_of_lt_of_le hC.1.2 hle⟩, hmb⟩⟩
  | litAlt lit body =>
    simp only [maxCodeAlt] at hC
    simp only [rewriteAlt, maxCodeAlt]
    exact rewrite_max_fresh body hPos hU hC

theorem rewriteAlts_max_fresh {u : PackOuterEnv} {fresh : VarId} (alts : List (Alt Code))
    (hPos : 0 < fresh) (hU : OuterVarsLe (fresh - 1) u) (hC : maxCodeAlts alts < fresh) :
    fresh ≤ (rewriteAlts u fresh alts).2 ∧
      maxCodeAlts (rewriteAlts u fresh alts).1 < (rewriteAlts u fresh alts).2 := by
  cases alts with
  | nil => exact ⟨Nat.le_refl _, hC⟩
  | cons a rest =>
    simp only [maxCodeAlts, Nat.max_lt] at hC
    simp only [rewriteAlts]
    obtain ⟨hle1, hm1⟩ := rewriteAlt_max_fresh a hPos hU hC.1
    obtain ⟨hle2, hm2⟩ := rewriteAlts_max_fresh rest (Nat.lt_of_lt_of_le hPos hle1)
      (outerVarsLe_mono (by vomega) hU) (Nat.lt_of_lt_of_le hC.2 hle1)
    simp only [maxCodeAlts, Nat.max_lt]
    exact ⟨Nat.le_trans hle1 hle2, ⟨Nat.lt_of_lt_of_le hm1 hle2, hm2⟩⟩

theorem rewriteOpt_max_fresh {u : PackOuterEnv} {fresh : VarId} (opt : Option Code)
    (hPos : 0 < fresh) (hU : OuterVarsLe (fresh - 1) u) (hC : maxCodeOpt opt < fresh) :
    fresh ≤ (rewriteOpt u fresh opt).2 ∧
      maxCodeOpt (rewriteOpt u fresh opt).1 < (rewriteOpt u fresh opt).2 := by
  cases opt with
  | none => exact ⟨Nat.le_refl _, hC⟩
  | some c =>
    simp only [rewriteOpt, maxCodeOpt]
    exact rewrite_max_fresh c hPos hU hC

theorem rewrite_max_fresh {u : PackOuterEnv} {fresh : VarId} (c : Code)
    (hPos : 0 < fresh) (hU : OuterVarsLe (fresh - 1) u) (hC : maxCode c < fresh) :
    fresh ≤ (rewrite u fresh c).2 ∧ maxCode (rewrite u fresh c).1 < (rewrite u fresh c).2 := by
  cases c with
  | letLit d ty lit k =>
    simp only [maxCode, Nat.max_lt] at hC
    simp only [rewrite]
    obtain ⟨hle, hmk⟩ := rewrite_max_fresh k hPos
      (outerVarsLe_stepLit (d := d) (by vomega) ty lit hU) hC.2
    simp only [maxCode, Nat.max_lt]
    exact ⟨hle, ⟨Nat.lt_of_lt_of_le hC.1 hle, hmk⟩⟩
  | letOp d ty op args k =>
    simp only [maxCode, Nat.max_lt] at hC
    simp only [rewrite]
    obtain ⟨hle, hmk⟩ := rewrite_max_fresh k hPos
      (outerVarsLe_stepOp (d := d) (by vomega) ty op args (by vomega) hU) hC.2.2
    simp only [maxCode, Nat.max_lt]
    exact ⟨hle, ⟨Nat.lt_of_lt_of_le hC.1 hle, Nat.lt_of_lt_of_le hC.2.1 hle, hmk⟩⟩
  | alloc d tag objs scs k =>
    simp only [maxCode, Nat.max_lt] at hC
    simp only [rewrite]
    obtain ⟨hle, hmk⟩ := rewrite_max_fresh k hPos (outerVarsLe_erase d hU) hC.2.2.2
    simp only [maxCode, Nat.max_lt]
    exact ⟨hle, ⟨Nat.lt_of_lt_of_le hC.1 hle, Nat.lt_of_lt_of_le hC.2.1 hle,
      Nat.lt_of_lt_of_le hC.2.2.1 hle, hmk⟩⟩
  | reuse d slot tag objs scs k =>
    simp only [maxCode, Nat.max_lt] at hC
    simp only [rewrite]
    obtain ⟨hle, hmk⟩ := rewrite_max_fresh k hPos (outerVarsLe_erase d hU) hC.2.2.2.2
    simp only [maxCode, Nat.max_lt]
    exact ⟨hle, ⟨Nat.lt_of_lt_of_le hC.1 hle, Nat.lt_of_lt_of_le hC.2.1 hle,
      Nat.lt_of_lt_of_le hC.2.2.1 hle, Nat.lt_of_lt_of_le hC.2.2.2.1 hle, hmk⟩⟩
  | rcInc src cnt k | rcDec src cnt k =>
    simp only [maxCode, Nat.max_lt] at hC
    simp only [rewrite]
    obtain ⟨hle, hmk⟩ := rewrite_max_fresh k hPos hU hC.2
    simp only [maxCode, Nat.max_lt]
    exact ⟨hle, ⟨Nat.lt_of_lt_of_le hC.1 hle, hmk⟩⟩
  | call dst ty fn args k =>
    simp only [maxCode, Nat.max_lt] at hC
    simp only [rewrite]
    obtain ⟨hle1, hmk1⟩ := rewrite_max_fresh k hPos (outerVarsLe_erase dst hU) hC.2.2
    split
    · cases hEv : evalMkArraySite u dst ty args (rewrite (u.erase dst) fresh k).2
          (rewrite (u.erase dst) fresh k).1 with
      | ok res =>
        obtain ⟨packedCode, f2⟩ := res
        dsimp only
        obtain ⟨hle2, hmp⟩ := evalMkArraySite_max_fresh hEv
          (Nat.lt_of_lt_of_le hC.1 hle1)
          (outerVarsLe_mono (by vomega) hU) hmk1
        exact ⟨Nat.le_trans hle1 hle2, hmp⟩
      | error _ =>
        dsimp only
        simp only [maxCode, Nat.max_lt]
        exact ⟨hle1, ⟨Nat.lt_of_lt_of_le hC.1 hle1, Nat.lt_of_lt_of_le hC.2.1 hle1, hmk1⟩⟩
    · simp only [maxCode, Nat.max_lt]
      exact ⟨hle1, ⟨Nat.lt_of_lt_of_le hC.1 hle1, Nat.lt_of_lt_of_le hC.2.1 hle1, hmk1⟩⟩
  | cases scrut alts def? =>
    simp only [maxCode, Nat.max_lt] at hC
    simp only [rewrite]
    obtain ⟨hle1, hm1⟩ := rewriteAlts_max_fresh alts hPos hU hC.2.1
    obtain ⟨hle2, hm2⟩ := rewriteOpt_max_fresh def? (Nat.lt_of_lt_of_le hPos hle1)
      (outerVarsLe_mono (by vomega) hU) (Nat.lt_of_lt_of_le hC.2.2 hle1)
    simp only [maxCode, Nat.max_lt]
    exact ⟨Nat.le_trans hle1 hle2,
      ⟨Nat.lt_of_lt_of_le hC.1 (Nat.le_trans hle1 hle2), Nat.lt_of_lt_of_le hm1 hle2, hm2⟩⟩
  | jp j params body k =>
    simp only [maxCode, Nat.max_lt] at hC
    simp only [rewrite]
    obtain ⟨hle1, hm1⟩ := rewrite_max_fresh body hPos (outerVarsLe_foldl_erase _ hU) hC.2.1
    obtain ⟨hle2, hm2⟩ := rewrite_max_fresh k (Nat.lt_of_lt_of_le hPos hle1)
      (outerVarsLe_mono (by vomega) hU) (Nat.lt_of_lt_of_le hC.2.2 hle1)
    simp only [maxCode, Nat.max_lt]
    exact ⟨Nat.le_trans hle1 hle2,
      ⟨Nat.lt_of_lt_of_le hC.1 (Nat.le_trans hle1 hle2), Nat.lt_of_lt_of_le hm1 hle2, hm2⟩⟩
  | jmp _ _ | ret _ | unreachable =>
    simp only [rewrite]
    exact ⟨Nat.le_refl _, hC⟩
  | guard cond fast slow =>
    simp only [maxCode, Nat.max_lt] at hC
    simp only [rewrite]
    obtain ⟨hle1, hm1⟩ := rewrite_max_fresh fast hPos hU hC.2.1
    obtain ⟨hle2, hm2⟩ := rewrite_max_fresh slow (Nat.lt_of_lt_of_le hPos hle1)
      (outerVarsLe_mono (by vomega) hU) (Nat.lt_of_lt_of_le hC.2.2 hle1)
    simp only [maxCode, Nat.max_lt]
    exact ⟨Nat.le_trans hle1 hle2,
      ⟨Nat.lt_of_lt_of_le hC.1 (Nat.le_trans hle1 hle2), Nat.lt_of_lt_of_le hm1 hle2, hm2⟩⟩
end

/-! ## 2. `PackOuterEnv` & `fwdImms` Semantic Invariants -/

structure PackOuterOK (u : PackOuterEnv) (env : VarEnv) : Prop where
  imms : ∀ x n, (x, n) ∈ u.imms → env.lookup? x = some (.imm n)
  boolI8 : ∀ x ∈ u.boolI8, ∃ bv : BitVec 64,
    env.lookup? x = some (.word .i8 bv) ∧ ScalarTy.i8.clamp bv = bv ∧ bv.toNat < 2
  boxedBool : ∀ b src, (b, src) ∈ u.boxedBool → ∃ bv : BitVec 64,
    env.lookup? src = some (.word .i8 bv) ∧ ScalarTy.i8.clamp bv = bv ∧ bv.toNat < 2 ∧
    env.lookup? b = some (.imm bv.toNat)
  constWords : ∀ x s n, (x, s, n) ∈ u.constWords →
    s.bits ≤ 32 ∧ ∃ bv : BitVec 64,
      env.lookup? x = some (.word s bv) ∧ s.clamp bv = bv ∧ bv.toNat = n

def PackOuterNoVar (u : PackOuterEnv) (y : VarId) : Prop :=
  (∀ n, (y, n) ∉ u.imms) ∧
  y ∉ u.boolI8 ∧
  (∀ src, (y, src) ∉ u.boxedBool) ∧
  (∀ b, (b, y) ∉ u.boxedBool) ∧
  (∀ s n, (y, s, n) ∉ u.constWords)

def FwdOK (fwd : List VarId) (env : VarEnv) : Prop :=
  ∀ x ∈ fwd, ∃ n, env.lookup? x = some (.imm n)

theorem packOuterOK_empty (env : VarEnv) : PackOuterOK {} env where
  imms _ _ h := absurd h List.not_mem_nil
  boolI8 _ h := absurd h List.not_mem_nil
  boxedBool _ _ h := absurd h List.not_mem_nil
  constWords _ _ _ h := absurd h List.not_mem_nil

theorem packOuterNoVar_of_outerVarsLe {M y : VarId} {u : PackOuterEnv}
    (hU : OuterVarsLe M u) (hy : M < y) : PackOuterNoVar u y :=
  ⟨fun n hm => by have := hU.1 y n hm; vomega,
   fun hm => by have := hU.2.1 y hm; vomega,
   fun s hm => by have := (hU.2.2.1 y s hm).1; vomega,
   fun b hm => by have := (hU.2.2.1 b y hm).2; vomega,
   fun s n hm => by have := hU.2.2.2 y s n hm; vomega⟩

theorem packOuterNoVar_erase_self (u : PackOuterEnv) (y : VarId) :
    PackOuterNoVar (u.erase y) y := by
  refine ⟨fun n hm => ?_, fun hm => ?_, fun s hm => ?_, fun b hm => ?_, fun s n hm => ?_⟩
  · exact bne_iff_ne.mp (List.mem_filter.mp hm).2 rfl
  · exact bne_iff_ne.mp (List.mem_filter.mp hm).2 rfl
  · have hb := (List.mem_filter.mp hm).2
    simp only [Bool.and_eq_true, bne_iff_ne] at hb
    exact hb.1 rfl
  · have hb := (List.mem_filter.mp hm).2
    simp only [Bool.and_eq_true, bne_iff_ne] at hb
    exact hb.2 rfl
  · exact bne_iff_ne.mp (List.mem_filter.mp hm).2 rfl

theorem packOuterNoVar_erase_other {u : PackOuterEnv} {x : VarId}
    (h : PackOuterNoVar u x) (y' : VarId) : PackOuterNoVar (u.erase y') x :=
  ⟨fun n hm => h.1 n (List.mem_filter.mp hm).1,
   fun hm => h.2.1 (List.mem_filter.mp hm).1,
   fun s hm => h.2.2.1 s (List.mem_filter.mp hm).1,
   fun b hm => h.2.2.2.1 b (List.mem_filter.mp hm).1,
   fun s n hm => h.2.2.2.2 s n (List.mem_filter.mp hm).1⟩

theorem packOuterNoVar_foldl_erase_other {u : PackOuterEnv} {x : VarId}
    (ys : List VarId) (h : PackOuterNoVar u x) :
    PackOuterNoVar (ys.foldl PackOuterEnv.erase u) x := by
  induction ys generalizing u with
  | nil => exact h
  | cons y rest ih => exact ih (packOuterNoVar_erase_other h y)

theorem packOuterNoVar_foldl_erase_mem (u : PackOuterEnv) {x : VarId} {ys : List VarId}
    (hx : x ∈ ys) : PackOuterNoVar (ys.foldl PackOuterEnv.erase u) x := by
  induction ys generalizing u with
  | nil => exact absurd hx List.not_mem_nil
  | cons y rest ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact packOuterNoVar_foldl_erase_other rest (packOuterNoVar_erase_self u x)
    · exact ih _ hrest

theorem packOuterNoVar_stepLit {u : PackOuterEnv} {x d : VarId} (hxd : x ≠ d)
    (ty : LNIRType) (lit : Lit) (h : PackOuterNoVar u x) :
    PackOuterNoVar (u.stepLit d ty lit) x := by
  have he := packOuterNoVar_erase_other h d
  unfold PackOuterEnv.stepLit
  dsimp only
  split
  · refine ⟨fun n hm => ?_, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2⟩
    rcases List.mem_cons.mp hm with hinj | hrest
    · cases hinj; exact hxd rfl
    · exact he.1 n hrest
  · rename_i s s' bv
    split
    · have hu2 : PackOuterNoVar { u.erase d with
          constWords := (d, s, (s.clamp bv).toNat) :: (u.erase d).constWords } x := by
        refine ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, fun st n hm => ?_⟩
        rcases List.mem_cons.mp hm with hinj | hrest
        · cases hinj; exact hxd rfl
        · exact he.2.2.2.2 st n hrest
      split
      · refine ⟨hu2.1, fun hm => ?_, hu2.2.2.1, hu2.2.2.2.1, hu2.2.2.2.2⟩
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact hxd rfl
        · exact hu2.2.1 hrest
      · exact hu2
    · exact he
  · exact he

theorem packOuterNoVar_stepOp {u : PackOuterEnv} {x d : VarId} (hxd : x ≠ d)
    (ty : LNIRType) (op : PrimOp) (args : List VarId) (hxArgs : x ∉ args)
    (h : PackOuterNoVar u x) : PackOuterNoVar (u.stepOp d ty op args) x := by
  have he := packOuterNoVar_erase_other h d
  unfold PackOuterEnv.stepOp
  dsimp only
  split
  · refine ⟨he.1, fun hm => ?_, he.2.2.1, he.2.2.2.1, he.2.2.2.2⟩
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact hxd rfl
    · exact he.2.1 hrest
  · rename_i s src
    have hu2 : PackOuterNoVar
        (match u.lookupConstWord? src s with
         | some n => if s.bits ≤ 32 then { u.erase d with imms := (d, n) :: (u.erase d).imms } else u.erase d
         | none => u.erase d) x := by
      cases u.lookupConstWord? src s with
      | none => exact he
      | some n =>
        dsimp only
        split
        · refine ⟨fun m hm => ?_, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2⟩
          rcases List.mem_cons.mp hm with hinj | hrest
          · cases hinj; exact hxd rfl
          · exact he.1 m hrest
        · exact he
    split
    · refine ⟨hu2.1, hu2.2.1, fun sc hm => ?_, fun b hm => ?_, hu2.2.2.2.2⟩
      · rcases List.mem_cons.mp hm with hinj | hrest
        · cases hinj; exact hxd rfl
        · exact hu2.2.2.1 sc hrest
      · rcases List.mem_cons.mp hm with hinj | hrest
        · cases hinj; exact hxArgs List.mem_cons_self
        · exact hu2.2.2.2.1 b hrest
    · exact hu2
  · exact he

theorem packOuterOK_erase_bind {u : PackOuterEnv} {env : VarEnv}
    (h : PackOuterOK u env) (d : VarId) (v : Val) :
    PackOuterOK (u.erase d) (env.bind d v) where
  imms x n hm := by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
    rw [lookup_bind_ne _ _ _ (bne_iff_ne.mp h2)]
    exact h.imms x n h1
  boolI8 x hm := by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
    obtain ⟨bv, hl, hcl, hlt⟩ := h.boolI8 x h1
    rw [lookup_bind_ne _ _ _ (bne_iff_ne.mp h2)]
    exact ⟨bv, hl, hcl, hlt⟩
  boxedBool b src hm := by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true, bne_iff_ne] at h2
    obtain ⟨bv, hls, hcl, hlt, hlb⟩ := h.boxedBool b src h1
    rw [lookup_bind_ne _ _ _ h2.2, lookup_bind_ne _ _ _ h2.1]
    exact ⟨bv, hls, hcl, hlt, hlb⟩
  constWords x s n hm := by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
    obtain ⟨hb, bv, hl, hcl, hn⟩ := h.constWords x s n h1
    rw [lookup_bind_ne _ _ _ (bne_iff_ne.mp h2)]
    exact ⟨hb, bv, hl, hcl, hn⟩

theorem packOuterOK_erase_unchanged (ys : List VarId) {u : PackOuterEnv} {env env' : VarEnv}
    (h : PackOuterOK u env) (hSame : ∀ x, x ∉ ys → env'.lookup? x = env.lookup? x) :
    PackOuterOK (ys.foldl PackOuterEnv.erase u) env' := by
  have hSub : ∀ (zs : List VarId) (w : PackOuterEnv),
      (∀ x n, (x, n) ∈ (zs.foldl PackOuterEnv.erase w).imms → (x, n) ∈ w.imms ∧ x ∉ zs) ∧
      (∀ x, x ∈ (zs.foldl PackOuterEnv.erase w).boolI8 → x ∈ w.boolI8 ∧ x ∉ zs) ∧
      (∀ b s, (b, s) ∈ (zs.foldl PackOuterEnv.erase w).boxedBool →
        (b, s) ∈ w.boxedBool ∧ b ∉ zs ∧ s ∉ zs) ∧
      (∀ x s n, (x, s, n) ∈ (zs.foldl PackOuterEnv.erase w).constWords →
        (x, s, n) ∈ w.constWords ∧ x ∉ zs) := by
    intro zs
    induction zs with
    | nil =>
      intro w
      exact ⟨fun _ _ hm => ⟨hm, List.not_mem_nil⟩,
             fun _ hm => ⟨hm, List.not_mem_nil⟩,
             fun _ _ hm => ⟨hm, List.not_mem_nil, List.not_mem_nil⟩,
             fun _ _ _ hm => ⟨hm, List.not_mem_nil⟩⟩
    | cons z rest ih =>
      intro w
      obtain ⟨i1, i2, i3, i4⟩ := ih (w.erase z)
      refine ⟨fun x n hm => ?_, fun x hm => ?_, fun b s hm => ?_, fun x s n hm => ?_⟩
      · obtain ⟨hm1, hnz⟩ := i1 x n hm
        obtain ⟨hm0, hxz⟩ := List.mem_filter.mp hm1
        exact ⟨hm0, fun hc => by
          rcases List.mem_cons.mp hc with rfl | hr
          · exact bne_iff_ne.mp hxz rfl
          · exact hnz hr⟩
      · obtain ⟨hm1, hnz⟩ := i2 x hm
        obtain ⟨hm0, hxz⟩ := List.mem_filter.mp hm1
        exact ⟨hm0, fun hc => by
          rcases List.mem_cons.mp hc with rfl | hr
          · exact bne_iff_ne.mp hxz rfl
          · exact hnz hr⟩
      · obtain ⟨hm1, hbz, hsz⟩ := i3 b s hm
        obtain ⟨hm0, hbsz⟩ := List.mem_filter.mp hm1
        simp only [Bool.and_eq_true, bne_iff_ne] at hbsz
        exact ⟨hm0,
          fun hc => by rcases List.mem_cons.mp hc with rfl | hr; exact hbsz.1 rfl; exact hbz hr,
          fun hc => by rcases List.mem_cons.mp hc with rfl | hr; exact hbsz.2 rfl; exact hsz hr⟩
      · obtain ⟨hm1, hnz⟩ := i4 x s n hm
        obtain ⟨hm0, hxz⟩ := List.mem_filter.mp hm1
        exact ⟨hm0, fun hc => by
          rcases List.mem_cons.mp hc with rfl | hr
          · exact bne_iff_ne.mp hxz rfl
          · exact hnz hr⟩
  obtain ⟨s1, s2, s3, s4⟩ := hSub ys u
  refine ⟨fun x n hm => ?_, fun x hm => ?_, fun b s hm => ?_, fun x s n hm => ?_⟩
  · obtain ⟨hm0, hnot⟩ := s1 x n hm
    rw [hSame x hnot]; exact h.imms x n hm0
  · obtain ⟨hm0, hnot⟩ := s2 x hm
    rw [hSame x hnot]; exact h.boolI8 x hm0
  · obtain ⟨hm0, hnb, hns⟩ := s3 b s hm
    rw [hSame s hns, hSame b hnb]; exact h.boxedBool b s hm0
  · obtain ⟨hm0, hnot⟩ := s4 x s n hm
    rw [hSame x hnot]; exact h.constWords x s n hm0

private theorem clamp_idem (s : ScalarTy) (bv : BitVec 64) :
    s.clamp (s.clamp bv) = s.clamp bv := by
  cases s <;> simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.and_assoc]

private theorem scalarTy_beq_eq {s1 s2 : ScalarTy} (h : (s1 == s2) = true) : s1 = s2 := by
  cases s1 <;> cases s2 <;> first | rfl | cases h

theorem lookupConstWord?_ok {u : PackOuterEnv} {env : VarEnv} {x : VarId} {s : ScalarTy} {n : Nat}
    (hU : PackOuterOK u env) (hl : u.lookupConstWord? x s = some n) :
    s.bits ≤ 32 ∧ ∃ bv : BitVec 64,
      env.lookup? x = some (.word s bv) ∧ s.clamp bv = bv ∧ bv.toNat = n := by
  unfold PackOuterEnv.lookupConstWord? at hl
  obtain ⟨⟨y, s', m⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hmem := List.mem_of_find?_eq_some hf
  have hfb := List.find?_some hf
  simp only [Bool.and_eq_true] at hfb
  have hyEq : y = x := beq_iff_eq.mp hfb.1
  have hsEq : s' = s := scalarTy_beq_eq hfb.2
  subst hyEq; subst hsEq
  exact hU.constWords y s' m hmem

theorem packOuterOK_stepLit {u : PackOuterEnv} {env : VarEnv}
    (h : PackOuterOK u env) (d : VarId) (ty : LNIRType) (lit : Lit) :
    PackOuterOK (u.stepLit d ty lit) (env.bind d (evalLit lit)) := by
  have he := packOuterOK_erase_bind h d (evalLit lit)
  unfold PackOuterEnv.stepLit
  dsimp only
  split
  · refine ⟨fun x n hm => ?_, he.boolI8, he.boxedBool, he.constWords⟩
    rcases List.mem_cons.mp hm with hinj | hrest
    · cases hinj; simp [evalLit]
    · exact he.imms x n hrest
  · rename_i s s' bv
    by_cases hCond : ((s == s') && decide (s.bits ≤ 32)) = true
    · simp only [hCond, ↓reduceIte]
      have hCond' := hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond'
      have hss : s = s' := scalarTy_beq_eq hCond'.1
      have hBits : s.bits ≤ 32 := hCond'.2
      subst hss
      have hu2 : PackOuterOK
          { u.erase d with constWords := (d, s, (s.clamp bv).toNat) :: (u.erase d).constWords }
          (env.bind d (evalLit (.word s bv))) := by
        refine ⟨he.imms, he.boolI8, he.boxedBool, fun x st n hm => ?_⟩
        rcases List.mem_cons.mp hm with hinj | hrest
        · cases hinj
          exact ⟨hBits, s.clamp bv, by simp [evalLit], clamp_idem s bv, rfl⟩
        · exact he.constWords x st n hrest
      by_cases hB8 : ((s == .i8) && decide ((s.clamp bv).toNat < 2)) = true
      · simp only [hB8, ↓reduceIte]
        have hB8' := hB8
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hB8'
        have hs8 : s = .i8 := scalarTy_beq_eq hB8'.1
        have hlt : (s.clamp bv).toNat < 2 := hB8'.2
        subst hs8
        refine ⟨hu2.imms, fun x hm => ?_, hu2.boxedBool, hu2.constWords⟩
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact ⟨ScalarTy.i8.clamp bv, by simp [evalLit], clamp_idem .i8 bv, hlt⟩
        · exact hu2.boolI8 x hrest
      · simp only [hB8, Bool.false_eq_true, ↓reduceIte]
        exact hu2
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      exact he
  · exact he

private theorem mapM1_some {x : VarId} {env : VarEnv} {vs : List Val}
    (h : [x].mapM env.lookup? = some vs) :
    ∃ vx, env.lookup? x = some vx ∧ vs = [vx] := by
  obtain ⟨vx, tl, hx, htl, rfl⟩ := AiPccJoinProofs.mapM_cons_some h
  simp at htl; subst htl; exact ⟨vx, hx, rfl⟩

private theorem mapM2_some {x y : VarId} {env : VarEnv} {vs : List Val}
    (h : [x, y].mapM env.lookup? = some vs) :
    ∃ vx vy, env.lookup? x = some vx ∧ env.lookup? y = some vy ∧ vs = [vx, vy] := by
  obtain ⟨vx, tl1, hx, h1, rfl⟩ := AiPccJoinProofs.mapM_cons_some h
  obtain ⟨vy, hy, rfl⟩ := mapM1_some h1
  exact ⟨vx, vy, hx, hy, rfl⟩

private theorem mapM3_some {x y z : VarId} {env : VarEnv} {vs : List Val}
    (h : [x, y, z].mapM env.lookup? = some vs) :
    ∃ vx vy vz, env.lookup? x = some vx ∧ env.lookup? y = some vy ∧
      env.lookup? z = some vz ∧ vs = [vx, vy, vz] := by
  obtain ⟨vx, tl1, hx, h1, rfl⟩ := AiPccJoinProofs.mapM_cons_some h
  obtain ⟨vy, vz, hy, hz, rfl⟩ := mapM2_some h1
  exact ⟨vx, vy, vz, hx, hy, hz, rfl⟩

theorem packOuterOK_stepOp {u : PackOuterEnv} {env : VarEnv} {hHeap : Heap}
    {d : VarId} {ty : LNIRType} {op : PrimOp} {args : List VarId} {argVals : List Val} {v : Val}
    (h : PackOuterOK u env)
    (hm : args.mapM env.lookup? = some argVals)
    (he : evalPrimOp op argVals hHeap = some v) :
    PackOuterOK (u.stepOp d ty op args) (env.bind d v) := by
  have hEr := packOuterOK_erase_bind h d v
  unfold PackOuterEnv.stepOp
  dsimp only
  split
  · refine ⟨hEr.imms, fun x hmx => ?_, hEr.boxedBool, hEr.constWords⟩
    rcases List.mem_cons.mp hmx with rfl | hrest
    · obtain ⟨va, _, rfl⟩ := mapM1_some hm
      cases va with
      | ptr _ | imm _ | unit => simp [evalPrimOp] at he
      | word sa bva =>
        cases sa with
        | i8 | i16 | i32 | i64 | usize =>
          simp [evalPrimOp, ScalarTy.bits] at he; cases he.1
        | i1 =>
          simp [evalPrimOp, ScalarTy.bits] at he
          subst he
          have hlt2 : (ScalarTy.i8.clamp (ScalarTy.i1.clamp bva)).toNat < 2 := by
            have hEq : ScalarTy.i8.clamp (ScalarTy.i1.clamp bva) = bva &&& 1#64 := by
              simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.and_assoc]
            rw [hEq, BitVec.toNat_and]
            have h1 : (1#64).toNat = 1 := rfl
            rw [h1, Nat.and_one_is_mod]
            exact Nat.mod_lt _ (by decide)
          exact ⟨ScalarTy.i8.clamp (ScalarTy.i1.clamp bva),
            by simp, clamp_idem .i8 _, hlt2⟩
    · exact hEr.boolI8 x hrest
  · rename_i s src
    have hU2 : PackOuterOK
        (match u.lookupConstWord? src s with
         | some n => if s.bits ≤ 32 then { u.erase d with imms := (d, n) :: (u.erase d).imms } else u.erase d
         | none => u.erase d) (env.bind d v) := by
      cases hCW : u.lookupConstWord? src s with
      | none => exact hEr
      | some n =>
        obtain ⟨hBits, bvc, hlSrcC, hclC, rfl⟩ := lookupConstWord?_ok h hCW
        dsimp only
        simp only [hBits, ↓reduceIte]
        have hArgsC : argVals = [.word s bvc] := by
          simp only [List.mapM_cons, hlSrcC, List.mapM_nil, Option.pure_def,
            Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
          exact hm.symm
        have heC : evalPrimOp (.box s) [.word s bvc] hHeap = some v := hArgsC ▸ he
        have hsRefl : (s == s) = true := scalarTy_beq_refl s
        simp only [evalPrimOp, hsRefl, hBits, Bool.true_and, decide_true, ↓reduceIte,
          hclC, Option.some.injEq] at heC
        subst heC
        refine ⟨fun x m hmi => ?_, hEr.boolI8, hEr.boxedBool, hEr.constWords⟩
        rcases List.mem_cons.mp hmi with hinj | hrest
        · cases hinj; simp
        · exact hEr.imms x m hrest
    by_cases hCond : ((s == .i8) && (d != src) && (u.erase d).boolI8.contains src) = true
    · simp only [hCond, ↓reduceIte]
      have hCond' := hCond
      simp only [Bool.and_eq_true, bne_iff_ne] at hCond'
      obtain ⟨⟨hs8B, hdne⟩, hSrcMemB⟩ := hCond'
      have hs8 : s = .i8 := scalarTy_beq_eq hs8B
      subst hs8
      have hSrcMem0 : src ∈ u.boolI8 :=
        (List.mem_filter.mp (List.contains_iff_mem.mp hSrcMemB)).1
      obtain ⟨bv, hlSrc, hcl, hlt⟩ := h.boolI8 src hSrcMem0
      have hArgsEq : argVals = [.word .i8 bv] := by
        simp only [List.mapM_cons, hlSrc, List.mapM_nil, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
        exact hm.symm
      subst hArgsEq
      simp only [evalPrimOp, ScalarTy.bits, hcl] at he
      have hvEq : v = .imm bv.toNat := Option.some.inj he.symm
      subst hvEq
      refine ⟨hU2.imms, hU2.boolI8, fun b sc hmb => ?_, hU2.constWords⟩
      rcases List.mem_cons.mp hmb with hinj | hrest
      · cases hinj
        exact ⟨bv, by rw [lookup_bind_ne _ _ _ (Ne.symm hdne)]; exact hlSrc,
          hcl, hlt, by simp⟩
      · exact hU2.boxedBool b sc hrest
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      exact hU2
  · exact hEr

theorem packOuterOK_rel {ρ : AMap} {D : List VarId} {u : PackOuterEnv} {envR envO : VarEnv}
    (hE : EnvRel ρ D envR envO) (hDisj : ∀ x ∈ D, PackOuterNoVar u x)
    (hU : PackOuterOK u envR) : PackOuterOK u envO where
  imms x n hm := by
    have hx : x ∉ D := fun hD => (hDisj x hD).1 n hm
    obtain ⟨w, hlw, hvw⟩ := envRel_lookup hE hx (hU.imms x n hm)
    simp only [ValRel] at hvw; subst hvw; exact hlw
  boolI8 x hm := by
    have hx : x ∉ D := fun hD => (hDisj x hD).2.1 hm
    obtain ⟨bv, hl, hcl, hlt⟩ := hU.boolI8 x hm
    obtain ⟨w, hlw, hvw⟩ := envRel_lookup hE hx hl
    simp only [ValRel] at hvw; subst hvw; exact ⟨bv, hlw, hcl, hlt⟩
  boxedBool b src hm := by
    have hb : b ∉ D := fun hD => (hDisj b hD).2.2.1 src hm
    have hs : src ∉ D := fun hD => (hDisj src hD).2.2.2.1 b hm
    obtain ⟨bv, hls, hcl, hlt, hlb⟩ := hU.boxedBool b src hm
    obtain ⟨ws, hlws, hvws⟩ := envRel_lookup hE hs hls
    obtain ⟨wb, hlwb, hvwb⟩ := envRel_lookup hE hb hlb
    simp only [ValRel] at hvws hvwb; subst hvws; subst hvwb
    exact ⟨bv, hlws, hcl, hlt, hlwb⟩
  constWords x s n hm := by
    have hx : x ∉ D := fun hD => (hDisj x hD).2.2.2.2 s n hm
    obtain ⟨hb, bv, hl, hcl, hn⟩ := hU.constWords x s n hm
    obtain ⟨w, hlw, hvw⟩ := envRel_lookup hE hx hl
    simp only [ValRel] at hvw; subst hvw; exact ⟨hb, bv, hlw, hcl, hn⟩

theorem lookupImm?_ok {u : PackOuterEnv} {env : VarEnv} {x : VarId} {n : Nat}
    (hU : PackOuterOK u env) (hl : u.lookupImm? x = some n) :
    env.lookup? x = some (.imm n) := by
  unfold PackOuterEnv.lookupImm? at hl
  obtain ⟨⟨y, m⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hmem := List.mem_of_find?_eq_some hf
  have hfb := List.find?_some hf
  simp only [beq_iff_eq] at hfb
  rw [← hfb]
  exact hU.imms y m hmem

theorem lookupImm?_noVar {u : PackOuterEnv} {x y : VarId} {n : Nat}
    (hNo : PackOuterNoVar u y) (hl : u.lookupImm? x = some n) : x ≠ y := by
  intro rfl
  unfold PackOuterEnv.lookupImm? at hl
  obtain ⟨⟨z, m⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hmem := List.mem_of_find?_eq_some hf
  have hfb := List.find?_some hf
  simp only [beq_iff_eq] at hfb
  rw [hfb] at hmem
  exact hNo.1 m hmem

theorem lookupBoxedBool?_ok {u : PackOuterEnv} {env : VarEnv} {x raw : VarId}
    (hU : PackOuterOK u env) (hl : u.lookupBoxedBool? x = some raw) :
    ∃ bv : BitVec 64,
      env.lookup? raw = some (.word .i8 bv) ∧ ScalarTy.i8.clamp bv = bv ∧ bv.toNat < 2 ∧
      env.lookup? x = some (.imm bv.toNat) := by
  unfold PackOuterEnv.lookupBoxedBool? at hl
  obtain ⟨⟨b, src⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hmem := List.mem_of_find?_eq_some hf
  have hfb := List.find?_some hf
  simp only [beq_iff_eq] at hfb
  rw [← hfb]
  exact hU.boxedBool b src hmem

theorem lookupBoxedBool?_noVar {u : PackOuterEnv} {x raw y : VarId}
    (hNo : PackOuterNoVar u y) (hl : u.lookupBoxedBool? x = some raw) :
    x ≠ y ∧ raw ≠ y := by
  unfold PackOuterEnv.lookupBoxedBool? at hl
  obtain ⟨⟨b, src⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hmem := List.mem_of_find?_eq_some hf
  have hfb := List.find?_some hf
  simp only [beq_iff_eq] at hfb
  rw [hfb] at hmem
  exact ⟨fun hxy => hNo.2.2.1 src (hxy ▸ hmem), fun hry => hNo.2.2.2.1 x (hry ▸ hmem)⟩

theorem isKnownImm_or_fwd_ok {u : PackOuterEnv} {fwd : List VarId} {env : VarEnv} {src : VarId}
    (hU : PackOuterOK u env) (hFwd : FwdOK fwd env)
    (h : (u.isKnownImm src || fwd.contains src) = true) :
    ∃ m, env.lookup? src = some (.imm m) := by
  unfold PackOuterEnv.isKnownImm at h
  rcases Bool.or_eq_true_iff.mp h with hK | hF
  · rcases Bool.or_eq_true_iff.mp hK with hI | hB
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hI
      exact ⟨m, lookupImm?_ok hU hm⟩
    · obtain ⟨raw, hr⟩ := Option.isSome_iff_exists.mp hB
      obtain ⟨bv, _, _, _, hlb⟩ := lookupBoxedBool?_ok hU hr
      exact ⟨bv.toNat, hlb⟩
  · exact hFwd src (List.contains_iff_mem.mp hF)

theorem fwdOK_filter_bind {fwd : List VarId} {env : VarEnv}
    (hF : FwdOK fwd env) (d : VarId) (v : Val) :
    FwdOK (fwd.filter (· != d)) (env.bind d v) := by
  intro x hm
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
  rw [lookup_bind_ne _ _ _ (bne_iff_ne.mp h2)]
  exact hF x h1

theorem fwdOK_add_imm {fwd : List VarId} {env : VarEnv}
    (hF : FwdOK fwd env) (d : VarId) (m : Nat) :
    FwdOK (d :: fwd.filter (· != d)) (env.bind d (.imm m)) := by
  intro x hm
  rcases List.mem_cons.mp hm with rfl | hrest
  · exact ⟨m, by simp⟩
  · exact fwdOK_filter_bind hF d (.imm m) x hrest

/-! ## 3. Bit-Macro Arithmetic & `OmniEval` Evaluation Lemmas (`RepIso` Connection) -/

def ValidWidth (b : Nat) : Prop := b = 1 ∨ b = 2 ∨ b = 4

theorem validWidth_props {b : Nat} (hb : ValidWidth b) :
    b ≤ 64 ∧ 1 ≤ b ∧ 2 ^ b - 1 < 256 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem i64_clamp_eq (w : BitVec 64) : ScalarTy.i64.clamp w = w := by
  unfold ScalarTy.clamp ScalarTy.mask64
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hm : (18446744073709551615#64).toNat = 2 ^ 64 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt w.isLt]

private theorem usize_clamp_eq (w : BitVec 64) : ScalarTy.usize.clamp w = w := by
  unfold ScalarTy.clamp ScalarTy.mask64
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hm : (18446744073709551615#64).toNat = 2 ^ 64 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt w.isLt]

private theorem shiftMask64_ofNat_lt64 {k : Nat} (hk : k < 64) :
    BitVec.ofNat 64 k &&& ScalarTy.i64.shiftMask64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [ScalarTy.shiftMask64, BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by vomega)
  have h2 : 63 % 2 ^ 64 = 63 := by decide
  rw [h1, h2]
  have hand := Nat.and_two_pow_sub_one_eq_mod k 6
  simpa using (hand.trans (Nat.mod_eq_of_lt hk))

private theorem shl_log2Bits_eq {n b : Nat} (hb : ValidWidth b) (hFit : n * b ≤ 64)
    (idx : BitVec 64) (hIdx : idx.toNat < n) :
    idx <<< (log2Bits b &&& ScalarTy.i64.shiftMask64) = BitVec.ofNat 64 (idx.toNat * b) ∧
      idx.toNat * b < 64 := by
  have hOffLt : idx.toNat * b < 64 := by
    obtain ⟨_, hb1, _⟩ := validWidth_props hb
    have h1 : (idx.toNat + 1) * b ≤ n * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hIdx)
    rw [Nat.add_mul, Nat.one_mul] at h1
    vomega
  refine ⟨?_, hOffLt⟩
  rcases hb with rfl | rfl | rfl
  · have hm : log2Bits 1 &&& ScalarTy.i64.shiftMask64 = 0#64 := by decide
    rw [hm, Nat.mul_one]
    apply BitVec.eq_of_toNat_eq
    simp
  · have hm : log2Bits 2 &&& ScalarTy.i64.shiftMask64 = 1#64 := by decide
    rw [hm]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]
  · have hm : log2Bits 4 &&& ScalarTy.i64.shiftMask64 = 2#64 := by decide
    rw [hm]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]

private theorem i8_clamp_laneMask {b : Nat} (hb : ValidWidth b) (w : BitVec 64) :
    ScalarTy.i8.clamp (w &&& laneMask64 b) = w &&& laneMask64 b := by
  obtain ⟨_, _, hMaskLt⟩ := validWidth_props hb
  have h2b : 2 ^ b ≤ 16 := by rcases hb with rfl | rfl | rfl <;> decide
  apply BitVec.eq_of_toNat_eq
  rw [clamp_toNat_eq_mod .i8]
  have hlt : (w &&& laneMask64 b).toNat < 256 := by
    rw [laneMask64, BitVec.toNat_and, BitVec.toNat_ofNat]
    have hm : (2 ^ b - 1) % 2 ^ 64 = 2 ^ b - 1 :=
      Nat.mod_eq_of_lt (Nat.lt_trans hMaskLt (by decide))
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos b)) (Nat.le_trans h2b (by decide))
  exact Nat.mod_eq_of_lt hlt

private theorem bv_ushr_ofNat_eq (w : BitVec 64) (k : Nat) (hk : k < 64) :
    w >>> BitVec.ofNat 64 k = w >>> k := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by vomega : k < 2 ^ 64)]

private theorem bv_shl_ofNat_eq (w : BitVec 64) (k : Nat) (hk : k < 64) :
    w <<< BitVec.ofNat 64 k = w <<< k := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by vomega : k < 2 ^ 64)]

private theorem bitVec_ofNat_and_laneMask {b v : Nat} (hb : ValidWidth b) (hv : v < 2 ^ b) :
    BitVec.ofNat 64 v &&& laneMask64 b = BitVec.ofNat 64 v := by
  obtain ⟨hb64, _, _⟩ := validWidth_props hb
  have hpow : 2 ^ b ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hb64
  apply BitVec.eq_of_toNat_eq
  rw [laneMask64, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by vomega), Nat.mod_eq_of_lt (by vomega),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]

private theorem bv_and_laneMask_of_lt {b : Nat} {bv : BitVec 64}
    (hb : ValidWidth b) (hv : bv.toNat < 2 ^ b) :
    bv &&& laneMask64 b = bv := by
  have h := bitVec_ofNat_and_laneMask hb hv
  simpa using h

private theorem bv_band_one_eq_of_lt2 {bv : BitVec 64} (hlt : bv.toNat < 2) :
    bv &&& 1#64 = BitVec.ofNat 64 bv.toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 1 % 2 ^ 64 = 1 := by decide
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, h1, Nat.and_one_is_mod,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by vomega : bv.toNat < 2 ^ 64)]

private theorem mapM_pair {env : VarEnv} {x y : VarId} {vx vy : Val}
    (hx : env.lookup? x = some vx) (hy : env.lookup? y = some vy) :
    [x, y].mapM env.lookup? = some [vx, vy] := by
  simp [List.mapM_cons, hx, hy]

private theorem mapM_single {env : VarEnv} {x : VarId} {vx : Val}
    (hx : env.lookup? x = some vx) :
    [x].mapM env.lookup? = some [vx] := by
  simp [List.mapM_cons, hx]

private theorem lookup_bind2_fst (env : VarEnv) (k1 k2 : VarId) (v1 v2 : Val) (hne : k1 ≠ k2) :
    ((env.bind k1 v1).bind k2 v2).lookup? k1 = some v1 := by
  rw [lookup_bind_ne _ _ _ hne, lookup_bind_self]

theorem emitDynamicRead_eval {prog : ProgEnv} {envO : VarEnv} {jpsO : JPEnv} {hO : Heap}
    {n b : Nat} {packed idxWord dst fresh : VarId} {w idx : BitVec 64}
    {k' : Code} {P : Val → Heap → Prop}
    (hb : ValidWidth b) (hFit : n * b ≤ 64) (hIdx : idx.toNat < n)
    (hpLt : packed < fresh) (_hiLt : idxWord < fresh)
    (hlP : envO.lookup? packed = some (.word .i64 w))
    (hlI : envO.lookup? idxWord = some (.word .usize idx))
    (hCont : ∃ envO' : VarEnv,
      (∀ x, x ≠ dst → x ∉ [fresh, fresh + 1, fresh + 2, fresh + 3, fresh + 4, fresh + 5, fresh + 6] →
        envO'.lookup? x = envO.lookup? x) ∧
      envO'.lookup? dst = some (.imm (bitpackGet b w idx.toNat)) ∧
      (∀ e : VarEnv,
        (∀ x, x ≠ dst → x ∉ [fresh, fresh + 1, fresh + 2, fresh + 3, fresh + 4, fresh + 5, fresh + 6] →
          e.lookup? x = envO.lookup? x) →
        e.lookup? dst = some (.imm (bitpackGet b w idx.toNat)) →
        OmniEval prog e jpsO hO k' P)) :
    OmniEval prog envO jpsO hO (emitDynamicRead b packed idxWord dst fresh k').1 P := by
  obtain ⟨_, _, _, hK⟩ := hCont
  obtain ⟨hShl, hOffLt⟩ := shl_log2Bits_eq hb hFit idx hIdx
  unfold emitDynamicRead
  dsimp only
  have hm0 : [idxWord].mapM envO.lookup? = some [.word .usize idx] := mapM_single hlI
  have he0 : evalPrimOp (.zext .usize .i64) [.word .usize idx] hO = some (.word .i64 idx) := by
    simp [evalPrimOp, ScalarTy.bits, usize_clamp_eq, i64_clamp_eq]
  refine .letOp hm0 he0 ?_
  let eIdx := envO.bind fresh (.word .i64 idx)
  refine .letLit ?_
  let e0 := eIdx.bind (fresh + 1) (evalLit (.word .i64 (log2Bits b)))
  have hlI1 : e0.lookup? fresh = some (.word .i64 idx) :=
    lookup_bind2_fst _ _ _ _ _ (by vomega)
  have hm1 : [fresh, fresh + 1].mapM e0.lookup? =
      some [.word .i64 idx, .word .i64 (log2Bits b)] :=
    mapM_pair hlI1 (by dsimp only [e0]; simp [evalLit, i64_clamp_eq])
  have he1 : evalPrimOp (.shl .i64) [.word .i64 idx, .word .i64 (log2Bits b)] hO =
      some (.word .i64 (BitVec.ofNat 64 (idx.toNat * b))) := by
    simp [evalPrimOp, i64_clamp_eq, hShl]
  refine .letOp hm1 he1 ?_
  let e1 := e0.bind (fresh + 2) (.word .i64 (BitVec.ofNat 64 (idx.toNat * b)))
  have hlP2 : e1.lookup? packed = some (.word .i64 w) := by
    dsimp only [e1, e0, eIdx]
    rw [lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (Nat.ne_of_lt hpLt)]
    exact hlP
  have hm2 : [packed, fresh + 2].mapM e1.lookup? =
      some [.word .i64 w, .word .i64 (BitVec.ofNat 64 (idx.toNat * b))] :=
    mapM_pair hlP2 (by dsimp only [e1]; simp)
  have he2 : evalPrimOp (.lshr .i64)
      [.word .i64 w, .word .i64 (BitVec.ofNat 64 (idx.toNat * b))] hO =
      some (.word .i64 (w >>> (idx.toNat * b))) := by
    simp [evalPrimOp, i64_clamp_eq, shiftMask64_ofNat_lt64 hOffLt, bv_ushr_ofNat_eq w _ hOffLt]
  refine .letOp hm2 he2 ?_
  refine .letLit ?_
  let e3 := (e1.bind (fresh + 3) (.word .i64 (w >>> (idx.toNat * b)))).bind (fresh + 4)
    (evalLit (.word .i64 (BitVec.ofNat 64 (2 ^ b - 1))))
  have hm4 : [fresh + 3, fresh + 4].mapM e3.lookup? =
      some [.word .i64 (w >>> (idx.toNat * b)), .word .i64 (laneMask64 b)] :=
    mapM_pair (lookup_bind2_fst _ _ _ _ _ (by vomega))
      (by dsimp only [e3]; simp [evalLit, i64_clamp_eq, laneMask64])
  have he4 : evalPrimOp (.band .i64)
      [.word .i64 (w >>> (idx.toNat * b)), .word .i64 (laneMask64 b)] hO =
      some (.word .i64 ((w >>> (idx.toNat * b)) &&& laneMask64 b)) := by
    simp [evalPrimOp, i64_clamp_eq]
  refine .letOp hm4 he4 ?_
  let e4 := e3.bind (fresh + 5) (.word .i64 ((w >>> (idx.toNat * b)) &&& laneMask64 b))
  have hm5 : [fresh + 5].mapM e4.lookup? =
      some [.word .i64 ((w >>> (idx.toNat * b)) &&& laneMask64 b)] :=
    mapM_single (by dsimp only [e4]; simp)
  have he5 : evalPrimOp (.trunc .i64 .i8)
      [.word .i64 ((w >>> (idx.toNat * b)) &&& laneMask64 b)] hO =
      some (.word .i8 ((w >>> (idx.toNat * b)) &&& laneMask64 b)) := by
    simp [evalPrimOp, ScalarTy.bits, i8_clamp_laneMask hb]
  refine .letOp hm5 he5 ?_
  let e5 := e4.bind (fresh + 6) (.word .i8 ((w >>> (idx.toNat * b)) &&& laneMask64 b))
  have hm6 : [fresh + 6].mapM e5.lookup? =
      some [.word .i8 ((w >>> (idx.toNat * b)) &&& laneMask64 b)] :=
    mapM_single (by dsimp only [e5]; simp)
  have he6 : evalPrimOp (.box .i8)
      [.word .i8 ((w >>> (idx.toNat * b)) &&& laneMask64 b)] hO =
      some (.imm (bitpackGet b w idx.toNat)) := by
    simp [evalPrimOp, ScalarTy.bits, i8_clamp_laneMask hb, bitpackGet]
  refine .letOp hm6 he6 (hK _ (fun x hxd hxt => ?_) (by simp))
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hxt
  try dsimp only [e5, e4, e3, e1, e0, eIdx]
  rw [lookup_bind_ne _ _ _ hxd,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.2,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.1,
    lookup_bind_ne _ _ _ hxt.1]

theorem emitConstRead_eval {prog : ProgEnv} {envO : VarEnv} {jpsO : JPEnv} {hO : Heap}
    {n b idx : Nat} {packed dst fresh : VarId} {w : BitVec 64}
    {k' : Code} {P : Val → Heap → Prop}
    (hb : ValidWidth b) (hFit : n * b ≤ 64) (hIdx : idx < n)
    (hpLt : packed < fresh)
    (hlP : envO.lookup? packed = some (.word .i64 w))
    (hK : ∀ e : VarEnv,
      (∀ x, x ≠ dst → x ∉ [fresh, fresh + 1, fresh + 2, fresh + 3, fresh + 4] →
        e.lookup? x = envO.lookup? x) →
      e.lookup? dst = some (.imm (bitpackGet b w idx)) →
      OmniEval prog e jpsO hO k' P) :
    OmniEval prog envO jpsO hO (emitConstRead b idx packed dst fresh k').1 P := by
  have hOffLt : idx * b < 64 := by
    obtain ⟨_, hb1, _⟩ := validWidth_props hb
    have h1 : (idx + 1) * b ≤ n * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hIdx)
    rw [Nat.add_mul, Nat.one_mul] at h1; vomega
  unfold emitConstRead; dsimp only
  refine .letLit ?_
  let e0 := envO.bind fresh (evalLit (.word .i64 (BitVec.ofNat 64 (idx * b))))
  have hlP0 : e0.lookup? packed = some (.word .i64 w) := by
    dsimp only [e0]; rw [lookup_bind_ne _ _ _ (Nat.ne_of_lt hpLt)]; exact hlP
  have hm1 : [packed, fresh].mapM e0.lookup? =
      some [.word .i64 w, .word .i64 (BitVec.ofNat 64 (idx * b))] :=
    mapM_pair hlP0 (by dsimp only [e0]; simp [evalLit, i64_clamp_eq])
  have he1 : evalPrimOp (.lshr .i64) [.word .i64 w, .word .i64 (BitVec.ofNat 64 (idx * b))] hO =
      some (.word .i64 (w >>> (idx * b))) := by
    simp [evalPrimOp, i64_clamp_eq, shiftMask64_ofNat_lt64 hOffLt, bv_ushr_ofNat_eq w _ hOffLt]
  refine .letOp hm1 he1 ?_
  refine .letLit ?_
  let e2 := (e0.bind (fresh + 1) (.word .i64 (w >>> (idx * b)))).bind (fresh + 2)
    (evalLit (.word .i64 (BitVec.ofNat 64 (2 ^ b - 1))))
  have hm3 : [fresh + 1, fresh + 2].mapM e2.lookup? =
      some [.word .i64 (w >>> (idx * b)), .word .i64 (laneMask64 b)] :=
    mapM_pair (lookup_bind2_fst _ _ _ _ _ (by vomega))
      (by dsimp only [e2]; simp [evalLit, i64_clamp_eq, laneMask64])
  have he3 : evalPrimOp (.band .i64)
      [.word .i64 (w >>> (idx * b)), .word .i64 (laneMask64 b)] hO =
      some (.word .i64 ((w >>> (idx * b)) &&& laneMask64 b)) := by
    simp [evalPrimOp, i64_clamp_eq]
  refine .letOp hm3 he3 ?_
  let e3 := e2.bind (fresh + 3) (.word .i64 ((w >>> (idx * b)) &&& laneMask64 b))
  have hm4 : [fresh + 3].mapM e3.lookup? =
      some [.word .i64 ((w >>> (idx * b)) &&& laneMask64 b)] :=
    mapM_single (by dsimp only [e3]; simp)
  have he4 : evalPrimOp (.trunc .i64 .i8)
      [.word .i64 ((w >>> (idx * b)) &&& laneMask64 b)] hO =
      some (.word .i8 ((w >>> (idx * b)) &&& laneMask64 b)) := by
    simp [evalPrimOp, ScalarTy.bits, i8_clamp_laneMask hb]
  refine .letOp hm4 he4 ?_
  let e4 := e3.bind (fresh + 4) (.word .i8 ((w >>> (idx * b)) &&& laneMask64 b))
  have hm5 : [fresh + 4].mapM e4.lookup? =
      some [.word .i8 ((w >>> (idx * b)) &&& laneMask64 b)] :=
    mapM_single (by dsimp only [e4]; simp)
  have he5 : evalPrimOp (.box .i8)
      [.word .i8 ((w >>> (idx * b)) &&& laneMask64 b)] hO =
      some (.imm (bitpackGet b w idx)) := by
    simp [evalPrimOp, ScalarTy.bits, i8_clamp_laneMask hb, bitpackGet]
  refine .letOp hm5 he5 (hK _ (fun x hxd hxt => ?_) (by simp))
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hxt
  try dsimp only [e4, e3, e2, e0]
  rw [lookup_bind_ne _ _ _ hxd,
    lookup_bind_ne _ _ _ hxt.2.2.2.2,
    lookup_bind_ne _ _ _ hxt.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.1,
    lookup_bind_ne _ _ _ hxt.1]

theorem emitDynamicWriteImm_eval {prog : ProgEnv} {envO : VarEnv} {jpsO : JPEnv} {hO : Heap}
    {n b v : Nat} {packed idxWord dst fresh : VarId} {w idx : BitVec 64}
    {k' : Code} {P : Val → Heap → Prop}
    (hb : ValidWidth b) (hFit : n * b ≤ 64) (hIdx : idx.toNat < n) (hv : v < 2 ^ b)
    (hpLt : packed < fresh) (_hiLt : idxWord < fresh)
    (hlP : envO.lookup? packed = some (.word .i64 w))
    (hlI : envO.lookup? idxWord = some (.word .usize idx))
    (hK : ∀ e : VarEnv,
      (∀ x, x ≠ dst →
        x ∉ [fresh, fresh + 1, fresh + 2, fresh + 3, fresh + 4,
             fresh + 5, fresh + 6, fresh + 7, fresh + 8] →
        e.lookup? x = envO.lookup? x) →
      e.lookup? dst = some (.word .i64 (bitpackSet b w idx.toNat v)) →
      OmniEval prog e jpsO hO k' P) :
    OmniEval prog envO jpsO hO (emitDynamicWriteImm b packed idxWord v dst fresh k').1 P := by
  obtain ⟨hShl, hOffLt⟩ := shl_log2Bits_eq hb hFit idx hIdx
  unfold emitDynamicWriteImm; dsimp only
  have hm0 : [idxWord].mapM envO.lookup? = some [.word .usize idx] := mapM_single hlI
  have he0 : evalPrimOp (.zext .usize .i64) [.word .usize idx] hO = some (.word .i64 idx) := by
    simp [evalPrimOp, ScalarTy.bits, usize_clamp_eq, i64_clamp_eq]
  refine .letOp hm0 he0 ?_
  let eIdx := envO.bind fresh (.word .i64 idx)
  refine .letLit ?_
  let e0 := eIdx.bind (fresh + 1) (evalLit (.word .i64 (log2Bits b)))
  have hlI0 : e0.lookup? fresh = some (.word .i64 idx) :=
    lookup_bind2_fst _ _ _ _ _ (by vomega)
  have hm1 : [fresh, fresh + 1].mapM e0.lookup? =
      some [.word .i64 idx, .word .i64 (log2Bits b)] :=
    mapM_pair hlI0 (by dsimp only [e0]; simp [evalLit, i64_clamp_eq])
  have he1 : evalPrimOp (.shl .i64) [.word .i64 idx, .word .i64 (log2Bits b)] hO =
      some (.word .i64 (BitVec.ofNat 64 (idx.toNat * b))) := by
    simp [evalPrimOp, i64_clamp_eq, hShl]
  refine .letOp hm1 he1 ?_
  refine .letLit ?_
  let e2 := (e0.bind (fresh + 2) (.word .i64 (BitVec.ofNat 64 (idx.toNat * b)))).bind (fresh + 3)
    (evalLit (.word .i64 (BitVec.ofNat 64 (2 ^ b - 1))))
  have hm3 : [fresh + 3, fresh + 2].mapM e2.lookup? =
      some [.word .i64 (laneMask64 b), .word .i64 (BitVec.ofNat 64 (idx.toNat * b))] :=
    mapM_pair (by dsimp only [e2]; simp [evalLit, i64_clamp_eq, laneMask64])
      (lookup_bind2_fst _ _ _ _ _ (by vomega))
  have he3 : evalPrimOp (.shl .i64)
      [.word .i64 (laneMask64 b), .word .i64 (BitVec.ofNat 64 (idx.toNat * b))] hO =
      some (.word .i64 (laneMask64 b <<< (idx.toNat * b))) := by
    simp [evalPrimOp, i64_clamp_eq, shiftMask64_ofNat_lt64 hOffLt, bv_shl_ofNat_eq _ _ hOffLt]
  refine .letOp hm3 he3 ?_
  let e3 := e2.bind (fresh + 4) (.word .i64 (laneMask64 b <<< (idx.toNat * b)))
  have hm4 : [fresh + 4].mapM e3.lookup? =
      some [.word .i64 (laneMask64 b <<< (idx.toNat * b))] :=
    mapM_single (by dsimp only [e3]; simp)
  have he4 : evalPrimOp (.not .i64) [.word .i64 (laneMask64 b <<< (idx.toNat * b))] hO =
      some (.word .i64 (~~~(laneMask64 b <<< (idx.toNat * b)))) := by
    simp [evalPrimOp, i64_clamp_eq]
  refine .letOp hm4 he4 ?_
  let e4 := e3.bind (fresh + 5) (.word .i64 (~~~(laneMask64 b <<< (idx.toNat * b))))
  have hlP4 : e4.lookup? packed = some (.word .i64 w) := by
    dsimp only [e4, e3, e2, e0, eIdx]
    rw [lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (Nat.ne_of_lt hpLt)]
    exact hlP
  have hm5 : [packed, fresh + 5].mapM e4.lookup? =
      some [.word .i64 w, .word .i64 (~~~(laneMask64 b <<< (idx.toNat * b)))] :=
    mapM_pair hlP4 (by dsimp only [e4]; simp)
  have he5 : evalPrimOp (.band .i64)
      [.word .i64 w, .word .i64 (~~~(laneMask64 b <<< (idx.toNat * b)))] hO =
      some (.word .i64 (w &&& ~~~(laneMask64 b <<< (idx.toNat * b)))) := by
    simp [evalPrimOp, i64_clamp_eq]
  refine .letOp hm5 he5 ?_
  refine .letLit ?_
  let e6 := (e4.bind (fresh + 6) (.word .i64 (w &&& ~~~(laneMask64 b <<< (idx.toNat * b))))).bind
    (fresh + 7) (evalLit (.word .i64 (BitVec.ofNat 64 v)))
  have hl1_6 : e6.lookup? (fresh + 2) =
      some (.word .i64 (BitVec.ofNat 64 (idx.toNat * b))) := by
    dsimp only [e6, e4, e3, e2]
    rw [lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega)]
    simp
  have hm7 : [fresh + 7, fresh + 2].mapM e6.lookup? =
      some [.word .i64 (BitVec.ofNat 64 v), .word .i64 (BitVec.ofNat 64 (idx.toNat * b))] :=
    mapM_pair (by dsimp only [e6]; simp [evalLit, i64_clamp_eq]) hl1_6
  have he7 : evalPrimOp (.shl .i64)
      [.word .i64 (BitVec.ofNat 64 v), .word .i64 (BitVec.ofNat 64 (idx.toNat * b))] hO =
      some (.word .i64 ((BitVec.ofNat 64 v &&& laneMask64 b) <<< (idx.toNat * b))) := by
    simp [evalPrimOp, i64_clamp_eq, shiftMask64_ofNat_lt64 hOffLt, bv_shl_ofNat_eq _ _ hOffLt,
      bitVec_ofNat_and_laneMask hb hv]
  refine .letOp hm7 he7 ?_
  let e7 := e6.bind (fresh + 8)
    (.word .i64 ((BitVec.ofNat 64 v &&& laneMask64 b) <<< (idx.toNat * b)))
  have hl5_7 : e7.lookup? (fresh + 6) =
      some (.word .i64 (w &&& ~~~(laneMask64 b <<< (idx.toNat * b)))) := by
    dsimp only [e7, e6]
    rw [lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega)]
    simp
  have hm8 : [fresh + 6, fresh + 8].mapM e7.lookup? =
      some [.word .i64 (w &&& ~~~(laneMask64 b <<< (idx.toNat * b))),
            .word .i64 ((BitVec.ofNat 64 v &&& laneMask64 b) <<< (idx.toNat * b))] :=
    mapM_pair hl5_7 (by dsimp only [e7]; simp)
  have he8 : evalPrimOp (.bor .i64)
      [.word .i64 (w &&& ~~~(laneMask64 b <<< (idx.toNat * b))),
       .word .i64 ((BitVec.ofNat 64 v &&& laneMask64 b) <<< (idx.toNat * b))] hO =
      some (.word .i64 (bitpackSet b w idx.toNat v)) := by
    simp [evalPrimOp, i64_clamp_eq, bitpackSet]
  refine .letOp hm8 he8 (hK _ (fun x hxd hxt => ?_) (by simp))
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hxt
  try dsimp only [e7, e6, e4, e3, e2, e0, eIdx]
  rw [lookup_bind_ne _ _ _ hxd,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.2.2.2,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.1,
    lookup_bind_ne _ _ _ hxt.1]

theorem emitDynamicWriteBool_eval {prog : ProgEnv} {envO : VarEnv} {jpsO : JPEnv} {hO : Heap}
    {n b : Nat} {packed idxWord rawBool dst fresh : VarId} {w idx bv : BitVec 64}
    {k' : Code} {P : Val → Heap → Prop}
    (hb : ValidWidth b) (hFit : n * b ≤ 64) (hIdx : idx.toNat < n)
    (hcl : ScalarTy.i8.clamp bv = bv) (hlt2 : bv.toNat < 2)
    (hpLt : packed < fresh) (_hiLt : idxWord < fresh) (hrLt : rawBool < fresh)
    (hlP : envO.lookup? packed = some (.word .i64 w))
    (hlI : envO.lookup? idxWord = some (.word .usize idx))
    (hlR : envO.lookup? rawBool = some (.word .i8 bv))
    (hK : ∀ e : VarEnv,
      (∀ x, x ≠ dst →
        x ∉ [fresh, fresh + 1, fresh + 2, fresh + 3, fresh + 4,
             fresh + 5, fresh + 6, fresh + 7, fresh + 8, fresh + 9, fresh + 10] →
        e.lookup? x = envO.lookup? x) →
      e.lookup? dst = some (.word .i64 (bitpackSet b w idx.toNat bv.toNat)) →
      OmniEval prog e jpsO hO k' P) :
    OmniEval prog envO jpsO hO (emitDynamicWriteBool b packed idxWord rawBool dst fresh k').1 P := by
  have hvLt : bv.toNat < 2 ^ b := by
    obtain ⟨_, hb1, _⟩ := validWidth_props hb
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
    vomega
  obtain ⟨hShl, hOffLt⟩ := shl_log2Bits_eq hb hFit idx hIdx
  unfold emitDynamicWriteBool; dsimp only
  have hm0 : [idxWord].mapM envO.lookup? = some [.word .usize idx] := mapM_single hlI
  have he0 : evalPrimOp (.zext .usize .i64) [.word .usize idx] hO = some (.word .i64 idx) := by
    simp [evalPrimOp, ScalarTy.bits, usize_clamp_eq, i64_clamp_eq]
  refine .letOp hm0 he0 ?_
  let eIdx := envO.bind fresh (.word .i64 idx)
  refine .letLit ?_
  let e0 := eIdx.bind (fresh + 1) (evalLit (.word .i64 (log2Bits b)))
  have hlI0 : e0.lookup? fresh = some (.word .i64 idx) :=
    lookup_bind2_fst _ _ _ _ _ (by vomega)
  have hm1 : [fresh, fresh + 1].mapM e0.lookup? =
      some [.word .i64 idx, .word .i64 (log2Bits b)] :=
    mapM_pair hlI0 (by dsimp only [e0]; simp [evalLit, i64_clamp_eq])
  have he1 : evalPrimOp (.shl .i64) [.word .i64 idx, .word .i64 (log2Bits b)] hO =
      some (.word .i64 (BitVec.ofNat 64 (idx.toNat * b))) := by
    simp [evalPrimOp, i64_clamp_eq, hShl]
  refine .letOp hm1 he1 ?_
  refine .letLit ?_
  let e2 := (e0.bind (fresh + 2) (.word .i64 (BitVec.ofNat 64 (idx.toNat * b)))).bind (fresh + 3)
    (evalLit (.word .i64 (BitVec.ofNat 64 (2 ^ b - 1))))
  have hm3 : [fresh + 3, fresh + 2].mapM e2.lookup? =
      some [.word .i64 (laneMask64 b), .word .i64 (BitVec.ofNat 64 (idx.toNat * b))] :=
    mapM_pair (by dsimp only [e2]; simp [evalLit, i64_clamp_eq, laneMask64])
      (lookup_bind2_fst _ _ _ _ _ (by vomega))
  have he3 : evalPrimOp (.shl .i64)
      [.word .i64 (laneMask64 b), .word .i64 (BitVec.ofNat 64 (idx.toNat * b))] hO =
      some (.word .i64 (laneMask64 b <<< (idx.toNat * b))) := by
    simp [evalPrimOp, i64_clamp_eq, shiftMask64_ofNat_lt64 hOffLt, bv_shl_ofNat_eq _ _ hOffLt]
  refine .letOp hm3 he3 ?_
  let e3 := e2.bind (fresh + 4) (.word .i64 (laneMask64 b <<< (idx.toNat * b)))
  have hm4 : [fresh + 4].mapM e3.lookup? =
      some [.word .i64 (laneMask64 b <<< (idx.toNat * b))] :=
    mapM_single (by dsimp only [e3]; simp)
  have he4 : evalPrimOp (.not .i64) [.word .i64 (laneMask64 b <<< (idx.toNat * b))] hO =
      some (.word .i64 (~~~(laneMask64 b <<< (idx.toNat * b)))) := by
    simp [evalPrimOp, i64_clamp_eq]
  refine .letOp hm4 he4 ?_
  let e4 := e3.bind (fresh + 5) (.word .i64 (~~~(laneMask64 b <<< (idx.toNat * b))))
  have hlP4 : e4.lookup? packed = some (.word .i64 w) := by
    dsimp only [e4, e3, e2, e0, eIdx]
    rw [lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (Nat.ne_of_lt hpLt)]
    exact hlP
  have hm5 : [packed, fresh + 5].mapM e4.lookup? =
      some [.word .i64 w, .word .i64 (~~~(laneMask64 b <<< (idx.toNat * b)))] :=
    mapM_pair hlP4 (by dsimp only [e4]; simp)
  have he5 : evalPrimOp (.band .i64)
      [.word .i64 w, .word .i64 (~~~(laneMask64 b <<< (idx.toNat * b)))] hO =
      some (.word .i64 (w &&& ~~~(laneMask64 b <<< (idx.toNat * b)))) := by
    simp [evalPrimOp, i64_clamp_eq]
  refine .letOp hm5 he5 ?_
  let e5 := e4.bind (fresh + 6) (.word .i64 (w &&& ~~~(laneMask64 b <<< (idx.toNat * b))))
  have hlR5 : e5.lookup? rawBool = some (.word .i8 bv) := by
    dsimp only [e5, e4, e3, e2, e0, eIdx]
    rw [lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (Nat.ne_of_lt hrLt)]
    exact hlR
  have hm6 : [rawBool].mapM e5.lookup? = some [.word .i8 bv] := mapM_single hlR5
  have he6 : evalPrimOp (.zext .i8 .i64) [.word .i8 bv] hO =
      some (.word .i64 (ScalarTy.i64.clamp (ScalarTy.i8.clamp bv))) := by
    simp [evalPrimOp, ScalarTy.bits]
  refine .letOp hm6 he6 ?_
  refine .letLit ?_
  let e7 := (e5.bind (fresh + 7) (.word .i64 (ScalarTy.i64.clamp (ScalarTy.i8.clamp bv)))).bind
    (fresh + 8) (evalLit (.word .i64 1#64))
  have hm8 : [fresh + 7, fresh + 8].mapM e7.lookup? =
      some [.word .i64 (ScalarTy.i64.clamp (ScalarTy.i8.clamp bv)), .word .i64 1#64] :=
    mapM_pair (lookup_bind2_fst _ _ _ _ _ (by vomega))
      (by dsimp only [e7]; simp [evalLit, i64_clamp_eq])
  have he8 : evalPrimOp (.band .i64)
      [.word .i64 (ScalarTy.i64.clamp (ScalarTy.i8.clamp bv)), .word .i64 1#64] hO =
      some (.word .i64 (BitVec.ofNat 64 bv.toNat)) := by
    simp [evalPrimOp, i64_clamp_eq, hcl, bv_band_one_eq_of_lt2 hlt2]
  refine .letOp hm8 he8 ?_
  let e8 := e7.bind (fresh + 9) (.word .i64 (BitVec.ofNat 64 bv.toNat))
  have hl1_8 : e8.lookup? (fresh + 2) =
      some (.word .i64 (BitVec.ofNat 64 (idx.toNat * b))) := by
    dsimp only [e8, e7, e5, e4, e3, e2]
    rw [lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega)]
    simp
  have hm9 : [fresh + 9, fresh + 2].mapM e8.lookup? =
      some [.word .i64 (BitVec.ofNat 64 bv.toNat),
            .word .i64 (BitVec.ofNat 64 (idx.toNat * b))] :=
    mapM_pair (by dsimp only [e8]; simp) hl1_8
  have he9 : evalPrimOp (.shl .i64)
      [.word .i64 (BitVec.ofNat 64 bv.toNat),
       .word .i64 (BitVec.ofNat 64 (idx.toNat * b))] hO =
      some (.word .i64 ((BitVec.ofNat 64 bv.toNat &&& laneMask64 b) <<< (idx.toNat * b))) := by
    simp [evalPrimOp, i64_clamp_eq, shiftMask64_ofNat_lt64 hOffLt, bv_shl_ofNat_eq _ _ hOffLt,
      bv_and_laneMask_of_lt hb hvLt]
  refine .letOp hm9 he9 ?_
  let e9 := e8.bind (fresh + 10)
    (.word .i64 ((BitVec.ofNat 64 bv.toNat &&& laneMask64 b) <<< (idx.toNat * b)))
  have hl5_9 : e9.lookup? (fresh + 6) =
      some (.word .i64 (w &&& ~~~(laneMask64 b <<< (idx.toNat * b)))) := by
    dsimp only [e9, e8, e7, e5]
    rw [lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega)]
    simp
  have hm10 : [fresh + 6, fresh + 10].mapM e9.lookup? =
      some [.word .i64 (w &&& ~~~(laneMask64 b <<< (idx.toNat * b))),
            .word .i64 ((BitVec.ofNat 64 bv.toNat &&& laneMask64 b) <<< (idx.toNat * b))] :=
    mapM_pair hl5_9 (by dsimp only [e9]; simp)
  have he10 : evalPrimOp (.bor .i64)
      [.word .i64 (w &&& ~~~(laneMask64 b <<< (idx.toNat * b))),
       .word .i64 ((BitVec.ofNat 64 bv.toNat &&& laneMask64 b) <<< (idx.toNat * b))] hO =
      some (.word .i64 (bitpackSet b w idx.toNat bv.toNat)) := by
    simp [evalPrimOp, i64_clamp_eq, bitpackSet]
  refine .letOp hm10 he10 (hK _ (fun x hxd hxt => ?_) (by simp))
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hxt
  try dsimp only [e9, e8, e7, e5, e4, e3, e2, e0, eIdx]
  rw [lookup_bind_ne _ _ _ hxd,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.2.2.2.2.2,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.1,
    lookup_bind_ne _ _ _ hxt.1]

theorem emitConstWriteImmSSA_eval {prog : ProgEnv} {envO : VarEnv} {jpsO : JPEnv} {hO : Heap}
    {b idx v : Nat} {packed dst fresh : VarId} {w : BitVec 64}
    {k' : Code} {P : Val → Heap → Prop}
    (hb : ValidWidth b) (hv : v < 2 ^ b) (hpLt : packed < fresh)
    (hlP : envO.lookup? packed = some (.word .i64 w))
    (hK : ∀ e : VarEnv,
      (∀ x, x ≠ dst → x ∉ [fresh, fresh + 1, fresh + 2] → e.lookup? x = envO.lookup? x) →
      e.lookup? dst = some (.word .i64 (bitpackSet b w idx v)) →
      OmniEval prog e jpsO hO k' P) :
    OmniEval prog envO jpsO hO (emitConstWriteImmSSA b idx packed v dst fresh k').1 P := by
  unfold emitConstWriteImmSSA; dsimp only
  refine .letLit ?_
  let e0 := envO.bind fresh (evalLit (.word .i64 (~~~(BitVec.ofNat 64 (2 ^ b - 1) <<< (idx * b)))))
  have hlP0 : e0.lookup? packed = some (.word .i64 w) := by
    dsimp only [e0]; rw [lookup_bind_ne _ _ _ (Nat.ne_of_lt hpLt)]; exact hlP
  have hm1 : [packed, fresh].mapM e0.lookup? =
      some [.word .i64 w, .word .i64 (~~~(laneMask64 b <<< (idx * b)))] :=
    mapM_pair hlP0 (by dsimp only [e0]; simp [evalLit, i64_clamp_eq, laneMask64])
  have he1 : evalPrimOp (.band .i64)
      [.word .i64 w, .word .i64 (~~~(laneMask64 b <<< (idx * b)))] hO =
      some (.word .i64 (w &&& ~~~(laneMask64 b <<< (idx * b)))) := by
    simp [evalPrimOp, i64_clamp_eq]
  refine .letOp hm1 he1 ?_
  refine .letLit ?_
  let e2 := (e0.bind (fresh + 1) (.word .i64 (w &&& ~~~(laneMask64 b <<< (idx * b))))).bind
    (fresh + 2) (evalLit (.word .i64 (BitVec.ofNat 64 v <<< (idx * b))))
  have hm3 : [fresh + 1, fresh + 2].mapM e2.lookup? =
      some [.word .i64 (w &&& ~~~(laneMask64 b <<< (idx * b))),
            .word .i64 ((BitVec.ofNat 64 v &&& laneMask64 b) <<< (idx * b))] :=
    mapM_pair (lookup_bind2_fst _ _ _ _ _ (by vomega))
      (by dsimp only [e2]; simp [evalLit, i64_clamp_eq, bitVec_ofNat_and_laneMask hb hv])
  have he3 : evalPrimOp (.bor .i64)
      [.word .i64 (w &&& ~~~(laneMask64 b <<< (idx * b))),
       .word .i64 ((BitVec.ofNat 64 v &&& laneMask64 b) <<< (idx * b))] hO =
      some (.word .i64 (bitpackSet b w idx v)) := by
    simp [evalPrimOp, i64_clamp_eq, bitpackSet]
  refine .letOp hm3 he3 (hK _ (fun x hxd hxt => ?_) (by simp))
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hxt
  try dsimp only [e2, e0]
  rw [lookup_bind_ne _ _ _ hxd,
    lookup_bind_ne _ _ _ hxt.2.2,
    lookup_bind_ne _ _ _ hxt.2.1,
    lookup_bind_ne _ _ _ hxt.1]

theorem emitConstWriteBool_eval {prog : ProgEnv} {envO : VarEnv} {jpsO : JPEnv} {hO : Heap}
    {n b idx : Nat} {packed rawBool dst fresh : VarId} {w bv : BitVec 64}
    {k' : Code} {P : Val → Heap → Prop}
    (hb : ValidWidth b) (hFit : n * b ≤ 64) (hIdx : idx < n)
    (hcl : ScalarTy.i8.clamp bv = bv) (hlt2 : bv.toNat < 2)
    (hpLt : packed < fresh) (hrLt : rawBool < fresh)
    (hlP : envO.lookup? packed = some (.word .i64 w))
    (hlR : envO.lookup? rawBool = some (.word .i8 bv))
    (hK : ∀ e : VarEnv,
      (∀ x, x ≠ dst →
        x ∉ [fresh, fresh + 1, fresh + 2, fresh + 3, fresh + 4, fresh + 5, fresh + 6] →
        e.lookup? x = envO.lookup? x) →
      e.lookup? dst = some (.word .i64 (bitpackSet b w idx bv.toNat)) →
      OmniEval prog e jpsO hO k' P) :
    OmniEval prog envO jpsO hO (emitConstWriteBool b idx packed rawBool dst fresh k').1 P := by
  have hvLt : bv.toNat < 2 ^ b := by
    obtain ⟨_, hb1, _⟩ := validWidth_props hb
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
    vomega
  have hOffLt : idx * b < 64 := by
    obtain ⟨_, hb1, _⟩ := validWidth_props hb
    have h1 : (idx + 1) * b ≤ n * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hIdx)
    rw [Nat.add_mul, Nat.one_mul] at h1; vomega
  unfold emitConstWriteBool; dsimp only
  refine .letLit ?_
  let e0 := envO.bind fresh (evalLit (.word .i64 (~~~(BitVec.ofNat 64 (2 ^ b - 1) <<< (idx * b)))))
  have hlP0 : e0.lookup? packed = some (.word .i64 w) := by
    dsimp only [e0]; rw [lookup_bind_ne _ _ _ (Nat.ne_of_lt hpLt)]; exact hlP
  have hm1 : [packed, fresh].mapM e0.lookup? =
      some [.word .i64 w, .word .i64 (~~~(laneMask64 b <<< (idx * b)))] :=
    mapM_pair hlP0 (by dsimp only [e0]; simp [evalLit, i64_clamp_eq, laneMask64])
  have he1 : evalPrimOp (.band .i64)
      [.word .i64 w, .word .i64 (~~~(laneMask64 b <<< (idx * b)))] hO =
      some (.word .i64 (w &&& ~~~(laneMask64 b <<< (idx * b)))) := by
    simp [evalPrimOp, i64_clamp_eq]
  refine .letOp hm1 he1 ?_
  let e1 := e0.bind (fresh + 1) (.word .i64 (w &&& ~~~(laneMask64 b <<< (idx * b))))
  have hlR1 : e1.lookup? rawBool = some (.word .i8 bv) := by
    dsimp only [e1, e0]
    rw [lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (Nat.ne_of_lt hrLt)]
    exact hlR
  have hm2 : [rawBool].mapM e1.lookup? = some [.word .i8 bv] := mapM_single hlR1
  have he2 : evalPrimOp (.zext .i8 .i64) [.word .i8 bv] hO =
      some (.word .i64 (ScalarTy.i64.clamp (ScalarTy.i8.clamp bv))) := by
    simp [evalPrimOp, ScalarTy.bits]
  refine .letOp hm2 he2 ?_
  refine .letLit ?_
  let e3 := (e1.bind (fresh + 2) (.word .i64 (ScalarTy.i64.clamp (ScalarTy.i8.clamp bv)))).bind
    (fresh + 3) (evalLit (.word .i64 1#64))
  have hm4 : [fresh + 2, fresh + 3].mapM e3.lookup? =
      some [.word .i64 (ScalarTy.i64.clamp (ScalarTy.i8.clamp bv)), .word .i64 1#64] :=
    mapM_pair (lookup_bind2_fst _ _ _ _ _ (by vomega))
      (by dsimp only [e3]; simp [evalLit, i64_clamp_eq])
  have he4 : evalPrimOp (.band .i64)
      [.word .i64 (ScalarTy.i64.clamp (ScalarTy.i8.clamp bv)), .word .i64 1#64] hO =
      some (.word .i64 (BitVec.ofNat 64 bv.toNat)) := by
    simp [evalPrimOp, i64_clamp_eq, hcl, bv_band_one_eq_of_lt2 hlt2]
  refine .letOp hm4 he4 ?_
  refine .letLit ?_
  let e5 := (e3.bind (fresh + 4) (.word .i64 (BitVec.ofNat 64 bv.toNat))).bind
    (fresh + 5) (evalLit (.word .i64 (BitVec.ofNat 64 (idx * b))))
  have hm6 : [fresh + 4, fresh + 5].mapM e5.lookup? =
      some [.word .i64 (BitVec.ofNat 64 bv.toNat), .word .i64 (BitVec.ofNat 64 (idx * b))] :=
    mapM_pair (lookup_bind2_fst _ _ _ _ _ (by vomega))
      (by dsimp only [e5]; simp [evalLit, i64_clamp_eq])
  have he6 : evalPrimOp (.shl .i64)
      [.word .i64 (BitVec.ofNat 64 bv.toNat), .word .i64 (BitVec.ofNat 64 (idx * b))] hO =
      some (.word .i64 ((BitVec.ofNat 64 bv.toNat &&& laneMask64 b) <<< (idx * b))) := by
    simp [evalPrimOp, i64_clamp_eq, shiftMask64_ofNat_lt64 hOffLt, bv_shl_ofNat_eq _ _ hOffLt,
      bv_and_laneMask_of_lt hb hvLt]
  refine .letOp hm6 he6 ?_
  let e6 := e5.bind (fresh + 6)
    (.word .i64 ((BitVec.ofNat 64 bv.toNat &&& laneMask64 b) <<< (idx * b)))
  have hl1_6 : e6.lookup? (fresh + 1) =
      some (.word .i64 (w &&& ~~~(laneMask64 b <<< (idx * b)))) := by
    dsimp only [e6, e5, e3, e1]
    rw [lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega), lookup_bind_ne _ _ _ (by vomega),
      lookup_bind_ne _ _ _ (by vomega)]
    simp
  have hm7 : [fresh + 1, fresh + 6].mapM e6.lookup? =
      some [.word .i64 (w &&& ~~~(laneMask64 b <<< (idx * b))),
            .word .i64 ((BitVec.ofNat 64 bv.toNat &&& laneMask64 b) <<< (idx * b))] :=
    mapM_pair hl1_6 (by dsimp only [e6]; simp)
  have he7 : evalPrimOp (.bor .i64)
      [.word .i64 (w &&& ~~~(laneMask64 b <<< (idx * b))),
       .word .i64 ((BitVec.ofNat 64 bv.toNat &&& laneMask64 b) <<< (idx * b))] hO =
      some (.word .i64 (bitpackSet b w idx bv.toNat)) := by
    simp [evalPrimOp, i64_clamp_eq, bitpackSet]
  refine .letOp hm7 he7 (hK _ (fun x hxd hxt => ?_) (by simp))
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hxt
  try dsimp only [e6, e5, e3, e1, e0]
  rw [lookup_bind_ne _ _ _ hxd,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.2,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.2.1,
    lookup_bind_ne _ _ _ hxt.2.1,
    lookup_bind_ne _ _ _ hxt.1]

/-! ## 4. Lexical Unpacked-Join-Point Renaming (`UnpackedJpsRel`, `omniEval_rename_unpacked`) -/

mutual
theorem jumpsToAnyAlt_nil : ∀ a : Alt Code, jumpsToAnyAlt [] a = false
  | .ctorAlt _ _ _ body | .litAlt _ body => jumpsToAny_nil body

theorem jumpsToAnyAlts_nil : ∀ alts : List (Alt Code), jumpsToAnyAlts [] alts = false
  | [] => rfl
  | a :: rest => by simp [jumpsToAnyAlts, jumpsToAnyAlt_nil a, jumpsToAnyAlts_nil rest]

theorem jumpsToAnyOpt_nil : ∀ opt : Option Code, jumpsToAnyOpt [] opt = false
  | none => rfl
  | some c => jumpsToAny_nil c

theorem jumpsToAny_nil : ∀ c : Code, jumpsToAny [] c = false
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => jumpsToAny_nil k
  | .cases _ alts def? => by simp [jumpsToAny, jumpsToAnyAlts_nil alts, jumpsToAnyOpt_nil def?]
  | .jp _ _ body k => by simp [jumpsToAny, jumpsToAny_nil body, jumpsToAny_nil k]
  | .jmp _ _ => rfl
  | .guard _ a b => by simp [jumpsToAny, jumpsToAny_nil a, jumpsToAny_nil b]
  | .ret _ | .unreachable => rfl
end

theorem jumpsToAnyAlts_mem {bad : List JoinPointId} :
    ∀ {alts : List (Alt Code)} {a : Alt Code},
      jumpsToAnyAlts bad alts = false → a ∈ alts → jumpsToAny bad (altBody a) = false
  | [], _, _, hm => absurd hm List.not_mem_nil
  | b :: rest, a, h, hm => by
    simp only [jumpsToAnyAlts, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hm with rfl | hr
    · cases a <;> exact h.1
    · exact jumpsToAnyAlts_mem h.2 hr

/-- Step-indexed join-point environment relation skipping unreachable IDs in `bad`. -/
def UnpackedJpsRelN : Nat → AMap → List JoinPointId → List JPEntry → List JPEntry → Prop
  | 0, _, _, _, _ => False
  | _ + 1, _, _, [], [] => True
  | _ + 1, _, _, [], _ :: _ => False
  | _ + 1, _, _, _ :: _, [] => False
  | fuel + 1, ρ, bad, a :: r, b :: s =>
    ((a.id = b.id ∧ a.id ∈ bad) ∨
     (match a, b with
      | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO =>
        i = i' ∧ ps = ps' ∧ bR = bO ∧
        ∃ (badI : List JoinPointId) (D : List VarId),
          EnvRel ρ D capR capO ∧
          (∀ x ∈ D, (!(ps.map (·.id)).contains x) = true → bR.usesVar x = false) ∧
          jumpsToAny (badI.filter (· != i)) bR = false ∧
          UnpackedJpsRelN fuel ρ (badI.filter (· != i))
            (cjR.filter (·.id != i)) (cjO.filter (·.id != i)))) ∧
    UnpackedJpsRelN fuel ρ bad r s

/-- Join-point environment relation skipping unreachable IDs in `bad`. -/
def UnpackedJpsRel (bad : List JoinPointId) (ρ : AMap)
    (l1 l2 : List JPEntry) : Prop :=
  ∃ fuel, UnpackedJpsRelN fuel ρ bad l1 l2

/-- Unpacked join-point closure relation carrying its own lexically unreachable join-point IDs `bad`. -/
def UnpackedJPRel (ρ : AMap) : JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO =>
    i = i' ∧ ps = ps' ∧ bR = bO ∧
    ∃ (badI : List JoinPointId) (D : List VarId),
      EnvRel ρ D capR capO ∧
      (∀ x ∈ D, (!(ps.map (·.id)).contains x) = true → bR.usesVar x = false) ∧
      jumpsToAny (badI.filter (· != i)) bR = false ∧
      UnpackedJpsRel (badI.filter (· != i)) ρ
        (cjR.filter (·.id != i)) (cjO.filter (·.id != i))

private theorem unpackedJpsRelN_le :
    ∀ {f1 f2 : Nat}, f1 ≤ f2 →
      ∀ {ρ : AMap} {bad : List JoinPointId} {l1 l2 : List JPEntry},
        UnpackedJpsRelN f1 ρ bad l1 l2 → UnpackedJpsRelN f2 ρ bad l1 l2
  | 0, _, _, _, _, _, _, h => h.elim
  | f1 + 1, 0, hle, _, _, _, _, _ => absurd hle (Nat.not_succ_le_zero f1)
  | _ + 1, _ + 1, _, _, _, [], [], _ => trivial
  | _ + 1, _ + 1, _, _, _, [], _ :: _, h => h
  | _ + 1, _ + 1, _, _, _, _ :: _, [], h => h
  | f1 + 1, f2 + 1, hle, _, _, a :: _, b :: _, ⟨hHead, hTail⟩ => by
    have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
    refine ⟨?_, unpackedJpsRelN_le hle' hTail⟩
    rcases hHead with hSkip | hKeep
    · exact .inl hSkip
    · cases a; cases b
      dsimp only at hKeep ⊢
      rcases hKeep with ⟨h1, h2, h3, badI, D, hE, hU, hJ, hCj⟩
      exact .inr ⟨h1, h2, h3, badI, D, hE, hU, hJ, unpackedJpsRelN_le hle' hCj⟩

theorem unpackedJPRel_mk {ρ : AMap} {i : JoinPointId} {ps : List Param}
    {capR capO : VarEnv} {cjR cjO : List JPEntry} {bR : Code}
    {bad : List JoinPointId} {D : List VarId}
    (hE : EnvRel ρ D capR capO)
    (hU : ∀ x ∈ D, (!(ps.map (·.id)).contains x) = true → bR.usesVar x = false)
    (hJ : jumpsToAny (bad.filter (· != i)) bR = false)
    (hCj : UnpackedJpsRel (bad.filter (· != i)) ρ
      (cjR.filter (·.id != i)) (cjO.filter (·.id != i))) :
    UnpackedJPRel ρ (.mk i ps capR cjR bR) (.mk i ps capO cjO bR) :=
  ⟨rfl, rfl, rfl, bad, D, hE, hU, hJ, hCj⟩

theorem unpackedJpsRel_nil {bad : List JoinPointId} {ρ : AMap} :
    UnpackedJpsRel bad ρ [] [] :=
  ⟨1, trivial⟩

theorem unpackedJpsRel_skip {bad : List JoinPointId} {ρ : AMap}
    {a b : JPEntry} {r s : List JPEntry}
    (hid : a.id = b.id) (hi : a.id ∈ bad)
    (hRest : UnpackedJpsRel bad ρ r s) :
    UnpackedJpsRel bad ρ (a :: r) (b :: s) := by
  rcases hRest with ⟨f, hf⟩
  exact ⟨f + 1, .inl ⟨hid, hi⟩, hf⟩

theorem unpackedJpsRel_keep {bad : List JoinPointId} {ρ : AMap}
    {a b : JPEntry} {r s : List JPEntry}
    (hA : UnpackedJPRel ρ a b)
    (hRest : UnpackedJpsRel bad ρ r s) :
    UnpackedJpsRel bad ρ (a :: r) (b :: s) := by
  rcases hRest with ⟨fR, hfR⟩
  cases a; cases b
  rcases hA with ⟨h1, h2, h3, badI, D, hE, hU, hJ, fA, hfA⟩
  exact ⟨Nat.max fA fR + 1,
    .inr ⟨h1, h2, h3, badI, D, hE, hU, hJ, unpackedJpsRelN_le (Nat.le_max_left fA fR) hfA⟩,
    unpackedJpsRelN_le (Nat.le_max_right fA fR) hfR⟩

private theorem unpackedJpsRel_cons_inv {bad : List JoinPointId} {ρ : AMap}
    {a b : JPEntry} {r s : List JPEntry}
    (h : UnpackedJpsRel bad ρ (a :: r) (b :: s)) :
    ((a.id = b.id ∧ a.id ∈ bad) ∨ UnpackedJPRel ρ a b) ∧ UnpackedJpsRel bad ρ r s := by
  rcases h with ⟨fuel, hN⟩
  cases fuel with
  | zero => exact hN.elim
  | succ f =>
    rcases hN with ⟨hHead, hTail⟩
    refine ⟨?_, f, hTail⟩
    rcases hHead with hSkip | hKeep
    · exact .inl hSkip
    · cases a; cases b
      dsimp only at hKeep
      rcases hKeep with ⟨h1, h2, h3, badI, D, hE, hU, hJ, hCj⟩
      exact .inr ⟨h1, h2, h3, badI, D, hE, hU, hJ, f, hCj⟩

theorem unpackedJPRel_id {ρ : AMap} {a b : JPEntry} (h : UnpackedJPRel ρ a b) : a.id = b.id := by
  cases a; cases b
  exact h.1

private theorem unpackedJpsRelN_mono {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {fuel : Nat} {bad : List JoinPointId} {l1 l2 : List JPEntry},
      UnpackedJpsRelN fuel ρ bad l1 l2 → UnpackedJpsRelN fuel ρ' bad l1 l2
  | 0, _, _, _, h => h.elim
  | _ + 1, _, [], [], _ => trivial
  | _ + 1, _, [], _ :: _, h => h
  | _ + 1, _, _ :: _, [], h => h
  | _ + 1, _, a :: _, b :: _, ⟨hHead, hTail⟩ => by
    refine ⟨?_, unpackedJpsRelN_mono he hTail⟩
    rcases hHead with hSkip | hKeep
    · exact .inl hSkip
    · cases a; cases b
      dsimp only at hKeep ⊢
      rcases hKeep with ⟨h1, h2, h3, badI, D, hE, hU, hJ, hCj⟩
      exact .inr ⟨h1, h2, h3, badI, D, envRel_mono he (fun _ hm => hm) hE, hU, hJ,
        unpackedJpsRelN_mono he hCj⟩

theorem unpackedJpsRel_mono {bad : List JoinPointId} {ρ ρ' : AMap} (he : AExt ρ ρ')
    {l1 l2 : List JPEntry} (h : UnpackedJpsRel bad ρ l1 l2) :
    UnpackedJpsRel bad ρ' l1 l2 := by
  rcases h with ⟨f, hf⟩
  exact ⟨f, unpackedJpsRelN_mono he hf⟩

theorem unpackedJpsRel_filter {bad : List JoinPointId} {ρ : AMap} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry},
      UnpackedJpsRel bad ρ l1 l2 →
      UnpackedJpsRel (bad.filter (· != id)) ρ (l1.filter (·.id != id)) (l2.filter (·.id != id))
  | [], [], _ => unpackedJpsRel_nil
  | [], _ :: _, ⟨0, h⟩ => h.elim
  | [], _ :: _, ⟨_ + 1, h⟩ => h.elim
  | _ :: _, [], ⟨0, h⟩ => h.elim
  | _ :: _, [], ⟨_ + 1, h⟩ => h.elim
  | a :: r, b :: s, h => by
    obtain ⟨hHead, hRest⟩ := unpackedJpsRel_cons_inv h
    rcases hHead with ⟨hid, hi⟩ | hA
    · simp only [List.filter_cons, hid]
      by_cases hne : (b.id != id) = true
      · simp only [hne, ↓reduceIte]
        exact unpackedJpsRel_skip hid (List.mem_filter.mpr ⟨hid ▸ hi, hid ▸ hne⟩)
          (unpackedJpsRel_filter id hRest)
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact unpackedJpsRel_filter id hRest
    · have hid := unpackedJPRel_id hA
      simp only [List.filter_cons, hid]
      split
      · exact unpackedJpsRel_keep hA (unpackedJpsRel_filter id hRest)
      · exact unpackedJpsRel_filter id hRest

theorem unpackedJpsRel_find {bad : List JoinPointId} {ρ : AMap} {id : JoinPointId}
    (hNotBad : id ∉ bad) :
    ∀ {l1 l2 : List JPEntry} {e1 : JPEntry},
      UnpackedJpsRel bad ρ l1 l2 →
      l1.find? (·.id == id) = some e1 →
      ∃ e2, l2.find? (·.id == id) = some e2 ∧ UnpackedJPRel ρ e1 e2
  | [], [], _, _, hf => by simp at hf
  | [], _ :: _, _, ⟨0, h⟩, _ => h.elim
  | [], _ :: _, _, ⟨_ + 1, h⟩, _ => h.elim
  | _ :: _, [], _, ⟨0, h⟩, _ => h.elim
  | _ :: _, [], _, ⟨_ + 1, h⟩, _ => h.elim
  | a :: r, b :: s, _, h, hf => by
    obtain ⟨hHead, hRest⟩ := unpackedJpsRel_cons_inv h
    rcases hHead with ⟨hid, hi⟩ | hA
    · have hne : (a.id == id) = false := beq_eq_false_iff_ne.mpr (fun e => hNotBad (e ▸ hi))
      rw [List.find?_cons, hne] at hf
      rw [List.find?_cons, ← hid, hne]
      exact unpackedJpsRel_find hNotBad hRest hf
    · have hid := unpackedJPRel_id hA
      rw [List.find?_cons] at hf
      rw [List.find?_cons, ← hid]
      split at hf
      · injection hf with hEq; subst hEq; exact ⟨b, rfl, hA⟩
      · exact unpackedJpsRel_find hNotBad hRest hf

mutual
theorem rjpRel_to_unpacked {ρ : AMap} :
    ∀ {a b : JPEntry}, RJPRel ρ a b → UnpackedJPRel ρ a b
  | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO, h => by
    simp only [RJPRel] at h
    obtain ⟨rfl, rfl, rfl, hCj, D, hE, hU⟩ := h
    have hFilt := unpackedJpsRel_filter (bad := []) i (rjpsRel_to_unpacked hCj)
    exact unpackedJPRel_mk (bad := []) hE hU (by simp [jumpsToAny_nil]) hFilt

theorem rjpsRel_to_unpacked {ρ : AMap} :
    ∀ {l1 l2 : List JPEntry}, RJpsRel ρ l1 l2 → UnpackedJpsRel [] ρ l1 l2
  | [], [], _ => unpackedJpsRel_nil
  | _ :: _, _ :: _, h => unpackedJpsRel_keep (rjpRel_to_unpacked h.1) (rjpsRel_to_unpacked h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

theorem omniEval_rename_unpacked {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog)
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval prog envR jpsR hR c Q) :
    ∀ {bad : List JoinPointId} {ρ : AMap} {hO : Heap} {envO : VarEnv}
      {jpsO : JPEnv} {D : List VarId},
      HeapRel n₀ ρ hR hO →
      EnvRel ρ D envR envO →
      (∀ x ∈ D, c.usesVar x = false) →
      jumpsToAny bad c = false →
      UnpackedJpsRel bad ρ jpsR jpsO →
      OmniEval prog envO jpsO hO c (Lift n₀ ρ Q) := by
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    intro bad ρ hO envO jpsO D H hE hU _ _
    have hx : x ∉ D := fun hm => by have := hU x hm; simp [Code.usesVar] at this
    obtain ⟨w, hlw, hv⟩ := envRel_lookup hE hx hl
    exact .ret hlw ((valWellFormed_rel H hv).trans hw) ⟨ρ, aext_refl ρ, v, h, hq, hv, H⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    refine .letLit (ih H (envRel_bind dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE) ?_ hJmp hJ)
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this (fun e => h2 e.symm)
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    obtain ⟨w, he', hv⟩ := evalPrimOp_rel H hvs he
    refine .letOp hm' he' (ih H (envRel_bind dst hv hE) ?_ hJmp hJ)
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hs ha _ ih =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    have hobjs : ∀ y ∈ objs, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    have hscs : ∀ p ∈ scalars, p.1 ∉ D := fun p hp hD => by
      have := hU p.1 hD
      simp only [Code.usesVar, Bool.or_eq_false_iff, List.any_eq_false] at this
      exact this.1.2 p hp (by simp)
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hobjs hm
    have hs' := scalars_rel hE hscs hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapAlloc_rel' H hvs ha
    refine .alloc hm' hs' ha' (OmniEval.mono (ih H' (envRel_bind dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) ?_ hJmp (unpackedJpsRel_mono hext hJ))
      (fun _ _ hq => lift_mono hext hq))
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hs ha _ ih =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    have hslot : slot ∉ D := fun hD => by have := hU slot hD; simp [Code.usesVar] at this
    have hobjs : ∀ y ∈ objs, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    have hscs : ∀ p ∈ scalars, p.1 ∉ D := fun p hp hD => by
      have := hU p.1 hD
      simp only [Code.usesVar, Bool.or_eq_false_iff, List.any_eq_false] at this
      exact this.1.2 p hp (by simp)
    obtain ⟨sw, hsl', hsv⟩ := envRel_lookup hE hslot hsl
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hobjs hm
    have hs' := scalars_rel hE hscs hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapReuse_rel H hsv hvs ha
    refine .reuse hsl' hm' hs' ha' (OmniEval.mono (ih H' (envRel_bind dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) ?_ hJmp (unpackedJpsRel_mono hext hJ))
      (fun _ _ hq => lift_mono hext hq))
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    have hsrc : src ∉ D := fun hD => by have := hU src hD; simp [Code.usesVar] at this
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE hsrc hl
    obtain ⟨hO', hi', H'⟩ := heapRcInc_rel H hv hi
    exact .rcInc hl' hi' (ih H' hE (fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJmp hJ)
  | @rcDec env jps h h' src v n k Q hl hi _ ih =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    have hsrc : src ∉ D := fun hD => by have := hU src hD; simp [Code.usesVar] at this
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE hsrc hl
    obtain ⟨hO', hi', H'⟩ := heapRcDec_rel H hv hi
    exact .rcDec hl' hi' (ih H' hE (fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJmp hJ)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    obtain ⟨cO, hb', hEc⟩ := bindParamList_rel hvs (envRel_nil ρ) hb
    refine .callInternal hm' hf hb'
      (ihb H hEc (fun _ hx => absurd hx List.not_mem_nil) (jumpsToAny_nil d.body)
        unpackedJpsRel_nil) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    refine OmniEval.mono
      (ihk v hR' hq H' (envRel_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
        ?_ hJmp (unpackedJpsRel_mono hext hJ))
      (fun _ _ hq => lift_mono hext hq)
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    refine .callExtern hm' hf (hX fn argVals ws h hO ρ Qmid hx H hvs) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    refine OmniEval.mono
      (ihk v hR' hq H' (envRel_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
        ?_ hJmp (unpackedJpsRel_mono hext hJ))
      (fun _ _ hq => lift_mono hext hq)
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    simp only [jumpsToAny, Bool.or_eq_false_iff] at hJmp
    have hsc : scrut ∉ D := fun hD => by
      have := hU scrut hD; unfold Code.usesVar at this; simp at this
    obtain ⟨sw, hl', hsv⟩ := envRel_lookup hE hsc hl
    obtain ⟨envO', br', hmc', hor⟩ := matchCases_look (dO := default?) H.look hE hsv
      (fun a a' => a' = a ∧ a ∈ alts)
      (fun c c' => c' = c ∧ default? = some c)
      (altsRel_of_mem alts (fun a ha => ⟨rfl, ha⟩))
      (fun c hc => ⟨c, hc, rfl, hc⟩)
      hmc
    rcases hor with ⟨a, _, _, ⟨rfl, haMem⟩, rfl, rfl, hE', _⟩ | ⟨⟨rfl, hDef⟩, hE', rfl⟩
    · refine .cases hl' hmc' (ih H hE' (fun x hx => ?_) (jumpsToAnyAlts_mem hJmp.1 haMem) hJ)
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
      have hu := hU x h1
      unfold Code.usesVar at hu
      simp only [Bool.or_eq_false_iff] at hu
      exact usesVarAlt_body (usesVarAltList_mem hu.1.2 haMem) h2
    · have hDefJmp : jumpsToAny bad br' = false := by
        have := hJmp.2; rw [hDef] at this; exact this
      refine .cases hl' hmc' (ih H hE' (fun x hx => ?_) hDefJmp hJ)
      have hu := hU x hx
      unfold Code.usesVar at hu
      simp only [Bool.or_eq_false_iff, hDef] at hu
      exact hu.2
  | @jp env jps h id params body k Q _ ih =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    simp only [jumpsToAny, Bool.or_eq_false_iff] at hJmp
    have hFilt := unpackedJpsRel_filter id hJ
    have hSelf : UnpackedJPRel ρ (.mk id params env jps body) (.mk id params envO jpsO body) :=
      unpackedJPRel_mk hE (fun x hx hnb => by
        have hu := hU x hx
        simp only [Code.usesVar, Bool.or_eq_false_iff] at hu
        have hsh : params.any (·.id == x) = false := by
          rw [List.any_eq_false]
          intro p hp heq
          have hm : x ∈ params.map (·.id) := (beq_iff_eq.mp heq) ▸ List.mem_map_of_mem hp
          rw [List.contains_iff_mem.mpr hm] at hnb; cases hnb
        simpa [hsh] using hu.1) hJmp.1 hFilt
    refine .jp (ih H hE (fun x hx => ?_) hJmp.2 (unpackedJpsRel_keep hSelf hFilt))
    have hu := hU x hx
    simp only [Code.usesVar, Bool.or_eq_false_iff] at hu
    exact hu.2
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    have hNotBad : id ∉ bad := fun hmB => by
      simp only [jumpsToAny] at hJmp
      rw [List.contains_iff_mem.mpr hmB] at hJmp; cases hJmp
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    obtain ⟨e2, hf', hRel⟩ := unpackedJpsRel_find hNotBad hJ hf
    cases e2 with
    | mk id' params' capO cjO body' =>
      dsimp only [UnpackedJPRel] at hRel
      rcases hRel with ⟨rfl, rfl, rfl, badInner, DCap, hECap, hUCap, hJmpB, hCjB⟩
      obtain ⟨envO', hb', hE'⟩ := bindParamList_rel hvs hECap hb
      have hSelf : UnpackedJPRel ρ (.mk id params capEnv capJps body)
          (.mk id params capO cjO body) := unpackedJPRel_mk hECap hUCap hJmpB hCjB
      exact .jmp hm' hf' hb' (ih H hE' (fun x hx => by
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
        exact hUCap x h1 h2) hJmpB (unpackedJpsRel_keep hSelf hCjB))
  | @guardTrue env jps h cond fast slow Q hg _ ih =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    simp only [jumpsToAny, Bool.or_eq_false_iff] at hJmp
    have hcv : ∀ y ∈ cond.readVars, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    exact .guardTrue ((evalGuard_rel H hE cond hcv).trans hg)
      (ih H hE (fun x hx => by
        have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this
        exact this.1.2) hJmp.1 hJ)
  | @guardFalse env jps h cond fast slow Q hg _ ih =>
    intro bad ρ hO envO jpsO D H hE hU hJmp hJ
    simp only [jumpsToAny, Bool.or_eq_false_iff] at hJmp
    have hcv : ∀ y ∈ cond.readVars, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    exact .guardFalse ((evalGuard_rel H hE cond hcv).trans hg)
      (ih H hE (fun x hx => by
        have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this
        exact this.2) hJmp.2 hJ)

/-! ## 5. Ghost-Array Drop, `findUniqueArgIdx?`, Packed Join Points & `packRegion_sound` -/

private theorem freshArr_writeCell_self (h : Heap) (e1 e2 : List Val) :
    (freshArr h e1).writeCell h.nextAddr ⟨1, arrTag, e2, [], false⟩ = freshArr h e2 := by
  unfold freshArr Heap.writeCell
  simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.filter_filter, Bool.and_self]

private theorem allImm_map_imm (xs : List Nat) : AllImm (xs.map Val.imm) := by
  intro e he
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
  exact ⟨k, rfl⟩

private theorem allImm_wellFormed (h : Heap) (xs : List Nat) :
    (xs.map Val.imm).all (valWellFormed h) = true := by
  rw [List.all_eq_true]
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  rfl

private theorem heapRcDecList_map_imm (fuel : Nat) (h : Heap) (xs : List Nat) :
    heapRcDecList fuel h (xs.map Val.imm) = some h := by
  induction xs with
  | nil => simp [heapRcDecList]
  | cons x rest ih =>
    simp [List.map_cons, heapRcDecList, heapRcDecAux, ih]

theorem heapRcDec_freshArr_map_imm (hO : Heap) (xs : List Nat) :
    heapRcDec (freshArr hO (xs.map Val.imm)) (.ptr hO.nextAddr) 1 =
      some ((freshArr hO (xs.map Val.imm)).eraseCell hO.nextAddr) := by
  unfold heapRcDec
  have hCells : (freshArr hO (xs.map Val.imm)).cells =
      (hO.nextAddr, ⟨1, arrTag, xs.map Val.imm, [], false⟩) ::
        hO.cells.filter (·.1 != hO.nextAddr) := rfl
  rw [hCells, List.length_cons]
  have hl : (freshArr hO (xs.map Val.imm)).lookup? hO.nextAddr =
      some ⟨1, arrTag, xs.map Val.imm, [], false⟩ :=
    lookup_writeCell_pos hO hO.nextAddr _ (by simp)
  simp only [heapRcDecAux, hl, Option.bind_eq_bind, Option.bind_some,
    Bool.false_eq_true, Nat.lt_irrefl, ↓reduceIte]
  exact heapRcDecList_map_imm _ _ xs

private theorem freshArr_ghostRel {n₀ : Nat} {hO : Heap}
    (S : HeapRel n₀ (idBelow hO.nextAddr) hO hO) (xs : List Nat) :
    GhostRel hO.nextAddr ⟨1, arrTag, xs.map Val.imm, [], false⟩ (freshArr hO (xs.map Val.imm)) hO := by
  have ha : heapAlloc hO arrTag (xs.map Val.imm) [] =
      some (.ptr hO.nextAddr, freshArr hO (xs.map Val.imm)) := by
    simp [heapAlloc, allImm_wellFormed hO xs, freshArr]
  refine ⟨fun a hne => ?_,
    lookup_writeCell_pos hO hO.nextAddr _ (by simp),
    Nat.le_succ _,
    cellsPos_writeCell S.posO hO.nextAddr (Nat.le_refl 1),
    keysNodup_writeCell S.nodupO hO.nextAddr _,
    Nat.lt_succ_self _⟩
  show (hO.writeCell hO.nextAddr _).lookup? a = hO.lookup? a
  exact lookup_writeCell_ne hO _ (Ne.symm hne)

private theorem zipIdx_filter_singleton {cur : VarId} :
    ∀ (args : List VarId) (k : Nat) {v : VarId} {slotIdx : Nat},
      (args.zipIdx k).filter (fun (a, _) => a == cur) = [(v, slotIdx)] →
      k ≤ slotIdx ∧ slotIdx - k < args.length ∧
      args[slotIdx - k]? = some cur ∧
      ∀ j < args.length, j ≠ slotIdx - k → args[j]? ≠ some cur
  | [], _, _, _, h => by simp at h
  | a :: rest, k, v, slotIdx, h => by
    rw [List.zipIdx_cons, List.filter_cons] at h
    by_cases hac : (a == cur) = true
    · simp only [hac, ↓reduceIte, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, hNil⟩ := h
      have hEq : a = cur := beq_iff_eq.mp hac
      subst hEq
      refine ⟨Nat.le_refl _, by simp, by simp [Nat.sub_self], fun j hj hne => ?_⟩
      cases j with
      | zero => exact (hne (Nat.sub_self k).symm).elim
      | succ j' =>
        simp only [List.getElem?_cons_succ]
        intro hSome
        have hjLt : j' < rest.length := (List.getElem?_eq_some_iff.mp hSome).1
        have hPairMem : (rest[j']'hjLt, k + 1 + j') ∈ rest.zipIdx (k + 1) := by
          rw [List.mem_iff_getElem]
          refine ⟨j', by simp [hjLt], ?_⟩
          simp [List.getElem_zipIdx]
        have hValEq : rest[j']'hjLt = a := by
          rw [List.getElem?_eq_getElem hjLt] at hSome
          exact Option.some.inj hSome
        have hInFilt : (a, k + 1 + j') ∈ (rest.zipIdx (k + 1)).filter (fun (x, _) => x == a) := by
          rw [List.mem_filter]
          exact ⟨hValEq ▸ hPairMem, beq_self_eq_true a⟩
        rw [hNil] at hInFilt
        exact List.not_mem_nil hInFilt
    · simp only [hac, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hk1, hlt, hget, hother⟩ := zipIdx_filter_singleton rest (k + 1) h
      have hPos : 0 < slotIdx - k := by vomega
      have hSub : slotIdx - k = (slotIdx - (k + 1)) + 1 := by vomega
      refine ⟨by vomega, by simp; vomega, ?_, fun j hj hne => ?_⟩
      · rw [hSub, List.getElem?_cons_succ]; exact hget
      · cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq]
          exact fun e => absurd (beq_iff_eq.mpr e) hac
        | succ j' =>
          simp only [List.getElem?_cons_succ]
          exact hother j' (by simp at hj; vomega) (by vomega)

theorem findUniqueArgIdx?_spec {cur : VarId} {args : List VarId} {slotIdx : Nat}
    (h : findUniqueArgIdx? cur args = some slotIdx) :
    slotIdx < args.length ∧
    args[slotIdx]? = some cur ∧
    ∀ j < args.length, j ≠ slotIdx → args[j]? ≠ some cur := by
  unfold findUniqueArgIdx? at h
  cases hf : (args.zipIdx 0).filter (fun (a, _) => a == cur) with
  | nil => rw [hf] at h; cases h
  | cons p tl =>
    cases tl with
    | cons _ _ => rw [hf] at h; cases h
    | nil =>
      rw [hf] at h
      obtain ⟨v, idx⟩ := p
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨_, hlt, hget, hother⟩ := zipIdx_filter_singleton args 0 hf
      simpa using ⟨hlt, hget, hother⟩

private theorem bindParamList_unchanged_not_mem {x : VarId} :
    ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv},
      x ∉ ps.map (·.id) →
      bindParamList ps vs env = some env' →
      env'.lookup? x = env.lookup? x
  | [], [], env, env', _, h => by simp [bindParamList] at h; subst h; rfl
  | p :: ps, v :: vs, env, env', hnot, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [bindParamList] at h
    rw [bindParamList_unchanged_not_mem hnot.2 h, lookup_bind_ne _ _ _ hnot.1]
  | [], _ :: _, _, _, _, h => by simp [bindParamList] at h
  | _ :: _, [], _, _, _, h => by simp [bindParamList] at h

private theorem filter_id_nil_of_length_zero {ps : List Param} {pid : VarId}
    (h : (ps.filter (·.id == pid)).length = 0) : pid ∉ ps.map (·.id) := by
  have hNil : ps.filter (·.id == pid) = [] := List.eq_nil_of_length_eq_zero h
  intro hm
  obtain ⟨q, hq, hEq⟩ := List.mem_map.mp hm
  have hIn : q ∈ ps.filter (·.id == pid) := List.mem_filter.mpr ⟨hq, beq_iff_eq.mpr hEq⟩
  rw [hNil] at hIn
  exact List.not_mem_nil hIn

private theorem bindParamList_packed_step
    {ρ : AMap} {D : List VarId} {pid : VarId} {vR vO : Val} :
    ∀ {ps : List Param} {slotIdx : Nat} {p : Param} {ty' : LNIRType}
      {vsR vsO : List Val} {capR capO envR' : VarEnv},
      ps[slotIdx]? = some p →
      p.id = pid →
      (ps.filter (·.id == pid)).length = 1 →
      vsR.length = vsO.length →
      vsR[slotIdx]? = some vR →
      vsO[slotIdx]? = some vO →
      (∀ j < vsR.length, j ≠ slotIdx →
        ∃ a b, vsR[j]? = some a ∧ vsO[j]? = some b ∧ ValRel ρ a b) →
      EnvRel ρ D capR capO →
      bindParamList ps vsR capR = some envR' →
      ∃ envO',
        bindParamList (ps.set slotIdx { p with ty := ty' }) vsO capO = some envO' ∧
        envR'.lookup? pid = some vR ∧
        envO'.lookup? pid = some vO ∧
        EnvRel ρ (pid :: D.filter (!(ps.map (·.id)).contains ·)) envR' envO'
  | [], _, _, _, _, _, _, _, _, hp, _, _, _, _, _, _, _, _ => by simp at hp
  | q :: qs, slotIdx, p, ty', vsR, vsO, capR, capO, envR',
      hp, hpid, hUniq, hLen, hvR, hvO, hOther, hECap, hbR => by
    cases vsR with
    | nil => simp [bindParamList] at hbR
    | cons aR asR =>
      cases vsO with
      | nil => simp at hLen
      | cons aO asO =>
        have hLen' : asR.length = asO.length := by simp at hLen; vomega
        cases slotIdx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hvR hvO
          subst hp; subst hvR
          subst hvO; subst hpid
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hUniq
          have hNotTail : q.id ∉ qs.map (·.id) :=
            filter_id_nil_of_length_zero (by vomega)
          simp only [List.set_cons_zero, bindParamList] at hbR ⊢
          have hValsTail : ValsRel ρ asR asO := by
            clear hbR hUniq hNotTail
            have hAll : ∀ j < asR.length,
                ∃ a b, asR[j]? = some a ∧ asO[j]? = some b ∧ ValRel ρ a b := by
              intro j hj
              simpa [List.getElem?_cons_succ] using
                hOther (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_ne_zero j)
            clear hOther hLen
            revert asO
            induction asR with
            | nil =>
              intro asO hL _
              cases asO with
              | nil => trivial
              | cons _ _ => simp at hL
            | cons x xs ih =>
              intro asO hL hA
              cases asO with
              | nil => simp at hL
              | cons y ys =>
                obtain ⟨a0, b0, hx0, hy0, hrel0⟩ := hA 0 (Nat.zero_lt_succ _)
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hx0 hy0
                subst hx0; subst hy0
                refine ⟨hrel0, ih ys (by simp at hL; vomega) (fun j hj => ?_)⟩
                simpa [List.getElem?_cons_succ] using hA (j + 1) (Nat.succ_lt_succ hj)
          have hECap1 : EnvRel ρ (q.id :: D.filter (· != q.id))
              (capR.bind q.id aR) (capO.bind q.id aO) := by
            intro x hx
            simp only [List.mem_cons, not_or] at hx
            rw [lookup_bind_ne _ _ _ hx.1, lookup_bind_ne _ _ _ hx.1]
            apply hECap x
            intro hmD
            exact hx.2 (List.mem_filter.mpr ⟨hmD, bne_iff_ne.mpr hx.1⟩)
          obtain ⟨envO', hbO, hE'⟩ := bindParamList_rel hValsTail hECap1 hbR
          refine ⟨envO', hbO, ?_, ?_, ?_⟩
          · rw [bindParamList_unchanged_not_mem hNotTail hbR]
            simp
          · rw [bindParamList_unchanged_not_mem hNotTail hbO]
            simp
          · refine envRel_mono (aext_refl ρ) (fun x hx => ?_) hE'
            obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
            rcases List.mem_cons.mp h1 with rfl | hD1
            · exact List.mem_cons_self
            · obtain ⟨hD0, hneq⟩ := List.mem_filter.mp hD1
              refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hD0, ?_⟩)
              simp only [List.map_cons, List.contains_cons, Bool.not_or, Bool.and_eq_true]
              refine ⟨by simpa [beq_eq_false_iff_ne, bne_iff_ne] using hneq, h2⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hp hvR hvO
          obtain ⟨_, _, haR, haO, hRel0⟩ := hOther 0 (Nat.zero_lt_succ _) (Ne.symm (Nat.succ_ne_zero i))
          simp only [List.getElem?_cons_zero, Option.some.injEq] at haR haO
          subst haR; subst haO
          have hqNe : (q.id == pid) = false := by
            cases hqb : (q.id == pid) with
            | false => rfl
            | true =>
              have hqEq := beq_iff_eq.mp hqb
              have hpMem : p ∈ qs := List.mem_of_getElem? hp
              have hpIn : p ∈ qs.filter (·.id == pid) :=
                List.mem_filter.mpr ⟨hpMem, beq_iff_eq.mpr hpid⟩
              have hPos : 0 < (qs.filter (·.id == pid)).length := List.length_pos_of_mem hpIn
              simp only [List.filter_cons, hqb, ↓reduceIte, List.length_cons] at hUniq
              vomega
          simp only [List.filter_cons, hqNe, Bool.false_eq_true, ↓reduceIte] at hUniq
          simp only [List.set_cons_succ, bindParamList] at hbR ⊢
          have hECap1 := envRel_bind q.id hRel0 hECap
          obtain ⟨envO', hbO, hlR', hlO', hE'⟩ := bindParamList_packed_step
            hp hpid hUniq hLen' hvR hvO
            (fun j hj hne => by
              simpa [List.getElem?_cons_succ] using
                hOther (j + 1) (Nat.succ_lt_succ hj) (fun e => hne (Nat.succ.inj e)))
            hECap1 hbR
          refine ⟨envO', hbO, hlR', hlO', envRel_mono (aext_refl ρ) (fun x hx => ?_) hE'⟩
          rcases List.mem_cons.mp hx with rfl | htail
          · exact List.mem_cons_self
          · obtain ⟨h1, h2⟩ := List.mem_filter.mp htail
            obtain ⟨hD0, hneq⟩ := List.mem_filter.mp h1
            refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hD0, ?_⟩)
            simp only [List.map_cons, List.contains_cons, Bool.not_or, Bool.and_eq_true]
            exact ⟨by simpa [beq_eq_false_iff_ne, bne_iff_ne] using hneq, h2⟩

/-- Step-indexed flat per-entry coupled invariant on `(jps1, jpsO)` indexed by active `jps : PackedJPs`. -/
def PackJpsEnvN (n b : Nat) (hO : Heap) :
    Nat → PackedJPs → List JPEntry → List JPEntry → Prop
  | 0, _, _, _ => False
  | _ + 1, _, [], [] => True
  | _ + 1, _, [], _ :: _ => False
  | _ + 1, _, _ :: _, [] => False
  | fuel + 1, jps, .mk j params cap1 cj1 body :: r1, .mk jO paramsO capO cjO bodyO :: rO =>
    ((j ∉ jps.map Prod.fst ∧
      UnpackedJPRel (idBelow hO.nextAddr)
        (.mk j params cap1 cj1 body) (.mk jO paramsO capO cjO bodyO)) ∨
     (j = jO ∧
      ∃ (slotIdx : Nat) (p : Param)
        (curCap : VarId) (uCap : PackOuterEnv) (jpsInner : PackedJPs)
        (fwdBody : List VarId) (fBody f1 : VarId) (DCap : List VarId),
        paramsO = params.set slotIdx { p with ty := .scalar .i64 } ∧
        jps.find? (·.1 == j) = some (j, slotIdx) ∧
        j ∉ jpsInner.map Prod.fst ∧
        params[slotIdx]? = some p ∧
        (params.filter (·.id == p.id)).length = 1 ∧
        packRegion n b p.id ((params.map (·.id)).foldl PackOuterEnv.erase uCap)
          ((j, slotIdx) :: jpsInner) fwdBody fBody body = some (bodyO, f1) ∧
        p.id < fBody ∧
        OuterVarsLe (fBody - 1) ((params.map (·.id)).foldl PackOuterEnv.erase uCap) ∧
        maxCode body < fBody ∧
        EnvRel (idBelow hO.nextAddr) (curCap :: DCap) cap1 capO ∧
        PackOuterOK uCap cap1 ∧
        (∀ x ∈ fwdBody, x ∉ params.map (·.id) ∧ x < fBody ∧ ∃ m, cap1.lookup? x = some (.imm m)) ∧
        p.id ∉ fwdBody ∧
        (∀ x ∈ (curCap :: DCap).filter (!(params.map (·.id)).contains ·),
          body.usesVar x = false ∧
          PackOuterNoVar ((params.map (·.id)).foldl PackOuterEnv.erase uCap) x ∧
          x ∉ fwdBody) ∧
        PackJpsEnvN n b hO fuel jpsInner (cj1.filter (·.id != j)) (cjO.filter (·.id != j)))) ∧
    PackJpsEnvN n b hO fuel jps r1 rO

/-- Flat per-entry coupled invariant on `(jps1, jpsO)` indexed by active `jps : PackedJPs`. -/
def PackJpsEnv (n b : Nat) (hO : Heap) (jps : PackedJPs)
    (l1 l2 : List JPEntry) : Prop :=
  ∃ fuel, PackJpsEnvN n b hO fuel jps l1 l2

private theorem packJpsEnvN_le {n b : Nat} {hO : Heap} :
    ∀ {f1 f2 : Nat}, f1 ≤ f2 →
      ∀ {jps : PackedJPs} {l1 l2 : List JPEntry},
        PackJpsEnvN n b hO f1 jps l1 l2 → PackJpsEnvN n b hO f2 jps l1 l2
  | 0, _, _, _, _, _, h => h.elim
  | f1 + 1, 0, hle, _, _, _, _ => absurd hle (Nat.not_succ_le_zero f1)
  | _ + 1, _ + 1, _, _, [], [], _ => trivial
  | _ + 1, _ + 1, _, _, [], _ :: _, h => h
  | _ + 1, _ + 1, _, _, _ :: _, [], h => h
  | f1 + 1, f2 + 1, hle, _, .mk _ _ _ _ _ :: _, .mk _ _ _ _ _ :: _, ⟨hHead, hTail⟩ => by
    have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
    refine ⟨?_, packJpsEnvN_le hle' hTail⟩
    rcases hHead with hUnp | ⟨hjEq, slotIdx, p, curCap, uCap, jpsInner, fwdBody, fBody, f1', DCap,
      hpEq, hFind, hNI, hp, hUniq, hPack, hpLt, hUB, hMB, hEC, hUC, hFB, hpNF, hDB, hCj⟩
    · exact .inl hUnp
    · exact .inr ⟨hjEq, slotIdx, p, curCap, uCap, jpsInner, fwdBody, fBody, f1', DCap,
        hpEq, hFind, hNI, hp, hUniq, hPack, hpLt, hUB, hMB, hEC, hUC, hFB, hpNF, hDB,
        packJpsEnvN_le hle' hCj⟩

theorem packJpsEnv_nil {n b : Nat} {hO : Heap} {jps : PackedJPs} :
    PackJpsEnv n b hO jps [] [] :=
  ⟨1, trivial⟩

theorem packJpsEnv_keepUnpacked {n b : Nat} {hO : Heap} {jps : PackedJPs}
    {a1 aO : JPEntry} {r1 rO : List JPEntry}
    (hNot : a1.id ∉ jps.map Prod.fst)
    (hA : UnpackedJPRel (idBelow hO.nextAddr) a1 aO)
    (hRest : PackJpsEnv n b hO jps r1 rO) :
    PackJpsEnv n b hO jps (a1 :: r1) (aO :: rO) := by
  rcases hRest with ⟨fR, hfR⟩
  cases a1; cases aO
  exact ⟨fR + 1, .inl ⟨hNot, hA⟩, hfR⟩

theorem packJpsEnv_keepPacked {n b : Nat} {hO : Heap} {jps : PackedJPs}
    {j : JoinPointId} {slotIdx : Nat}
    {params : List Param} {p : Param}
    {cap1 capO : VarEnv} {cj1 cjO : List JPEntry}
    {body body' : Code}
    {curCap : VarId} {uCap : PackOuterEnv} {jpsInner : PackedJPs}
    {fwdBody : List VarId} {fBody f1 : VarId} {DCap : List VarId}
    {r1 rO : List JPEntry}
    (hFind : jps.find? (·.1 == j) = some (j, slotIdx))
    (hNI : j ∉ jpsInner.map Prod.fst)
    (hp : params[slotIdx]? = some p)
    (hUniq : (params.filter (·.id == p.id)).length = 1)
    (hPack : packRegion n b p.id ((params.map (·.id)).foldl PackOuterEnv.erase uCap)
      ((j, slotIdx) :: jpsInner) fwdBody fBody body = some (body', f1))
    (hpLt : p.id < fBody)
    (hUB : OuterVarsLe (fBody - 1) ((params.map (·.id)).foldl PackOuterEnv.erase uCap))
    (hMB : maxCode body < fBody)
    (hEC : EnvRel (idBelow hO.nextAddr) (curCap :: DCap) cap1 capO)
    (hUC : PackOuterOK uCap cap1)
    (hFB : ∀ x ∈ fwdBody, x ∉ params.map (·.id) ∧ x < fBody ∧ ∃ m, cap1.lookup? x = some (.imm m))
    (hpNF : p.id ∉ fwdBody)
    (hDB : ∀ x ∈ (curCap :: DCap).filter (!(params.map (·.id)).contains ·),
      body.usesVar x = false ∧
      PackOuterNoVar ((params.map (·.id)).foldl PackOuterEnv.erase uCap) x ∧
      x ∉ fwdBody)
    (hCj : PackJpsEnv n b hO jpsInner (cj1.filter (·.id != j)) (cjO.filter (·.id != j)))
    (hRest : PackJpsEnv n b hO jps r1 rO) :
    PackJpsEnv n b hO jps
      (.mk j params cap1 cj1 body :: r1)
      (.mk j (params.set slotIdx { p with ty := .scalar .i64 }) capO cjO body' :: rO) := by
  rcases hCj with ⟨fCj, hfCj⟩
  rcases hRest with ⟨fR, hfR⟩
  exact ⟨Nat.max fCj fR + 1,
    .inr ⟨rfl, slotIdx, p, curCap, uCap, jpsInner, fwdBody, fBody, f1, DCap,
      rfl, hFind, hNI, hp, hUniq, hPack, hpLt, hUB, hMB, hEC, hUC, hFB, hpNF, hDB,
      packJpsEnvN_le (Nat.le_max_left fCj fR) hfCj⟩,
    packJpsEnvN_le (Nat.le_max_right fCj fR) hfR⟩

theorem packJpsEnv_from_unpacked {n b : Nat} {hO : Heap} :
    ∀ {l1 l2 : List JPEntry},
      UnpackedJpsRel [] (idBelow hO.nextAddr) l1 l2 →
      PackJpsEnv n b hO [] l1 l2
  | [], [], _ => packJpsEnv_nil
  | [], _ :: _, ⟨0, h⟩ => h.elim
  | [], _ :: _, ⟨_ + 1, h⟩ => h.elim
  | _ :: _, [], ⟨0, h⟩ => h.elim
  | _ :: _, [], ⟨_ + 1, h⟩ => h.elim
  | a1 :: r1, aO :: rO, h => by
    obtain ⟨hHead, hRest⟩ := unpackedJpsRel_cons_inv h
    rcases hHead with ⟨_, hi⟩ | hA
    · exact absurd hi List.not_mem_nil
    · exact packJpsEnv_keepUnpacked List.not_mem_nil hA (packJpsEnv_from_unpacked hRest)

theorem packJpsEnv_to_unpacked {n b : Nat} {hO : Heap} {jps : PackedJPs} :
    ∀ {l1 l2 : List JPEntry},
      PackJpsEnv n b hO jps l1 l2 →
      UnpackedJpsRel (jps.map Prod.fst) (idBelow hO.nextAddr) l1 l2
  | [], [], _ => unpackedJpsRel_nil
  | [], _ :: _, ⟨0, h⟩ => h.elim
  | [], _ :: _, ⟨_ + 1, h⟩ => h.elim
  | _ :: _, [], ⟨0, h⟩ => h.elim
  | _ :: _, [], ⟨_ + 1, h⟩ => h.elim
  | .mk j params cap1 cj1 body :: r1, .mk jO paramsO capO cjO bodyO :: rO, ⟨0, h⟩ => h.elim
  | .mk j params cap1 cj1 body :: r1, .mk jO paramsO capO cjO bodyO :: rO, ⟨f + 1, hHead, hTail⟩ => by
    rcases hHead with ⟨_, hA⟩ | ⟨rfl, slotIdx, _, _, _, _, _, _, _, _, _, hFind, _⟩
    · exact unpackedJpsRel_keep hA (packJpsEnv_to_unpacked ⟨f, hTail⟩)
    · have hMem : j ∈ jps.map Prod.fst :=
        List.mem_map.mpr ⟨(j, slotIdx), List.mem_of_find?_eq_some hFind, rfl⟩
      exact unpackedJpsRel_skip rfl hMem (packJpsEnv_to_unpacked ⟨f, hTail⟩)

private theorem find_filter_ne_id {j j' : JoinPointId} (hne : j' ≠ j) (jps : PackedJPs) :
    (jps.filter (·.1 != j)).find? (·.1 == j') = jps.find? (·.1 == j') := by
  induction jps with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, s⟩ := p
    simp only [List.filter_cons]
    by_cases hkj : (k != j) = true
    · simp only [hkj, ↓reduceIte, List.find?_cons]
      split
      · rfl
      · exact ih
    · have hkEq : k = j := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hkj)
      subst hkEq
      have hkj' : (k == j') = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
      simp only [hkj, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hkj']
      exact ih

theorem packJpsEnv_filter_id {n b : Nat} {hO : Heap} {jps : PackedJPs} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry},
      PackJpsEnv n b hO jps l1 l2 →
      PackJpsEnv n b hO (jps.filter (·.1 != id)) (l1.filter (·.id != id)) (l2.filter (·.id != id))
  | [], [], _ => packJpsEnv_nil
  | [], _ :: _, ⟨0, h⟩ => h.elim
  | [], _ :: _, ⟨_ + 1, h⟩ => h.elim
  | _ :: _, [], ⟨0, h⟩ => h.elim
  | _ :: _, [], ⟨_ + 1, h⟩ => h.elim
  | .mk j params cap1 cj1 body :: r1, .mk jO paramsO capO cjO bodyO :: rO, ⟨0, h⟩ => h.elim
  | .mk j params cap1 cj1 body :: r1, .mk jO paramsO capO cjO bodyO :: rO, ⟨f + 1, hHead, hTail⟩ => by
    rcases hHead with ⟨hNot, hA⟩ | ⟨rfl, slotIdx, p, curCap, uCap, jpsInner, fwdBody,
        fBody, f1, DCap, rfl, hFind, hNotIn, hp, hUniq, hPack, hpLt, hUB, hMB, hEC, hUC, hFB,
        hpNF, hDB, hCj⟩
    · have hid := unpackedJPRel_id hA
      simp only [JPEntry.id] at hid
      subst hid
      simp only [List.filter_cons, JPEntry.id]
      split
      · refine packJpsEnv_keepUnpacked (fun hm => hNot ?_) hA (packJpsEnv_filter_id id ⟨f, hTail⟩)
        obtain ⟨pair, hp, hEq⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨pair, (List.mem_filter.mp hp).1, hEq⟩
      · exact packJpsEnv_filter_id id ⟨f, hTail⟩
    · simp only [List.filter_cons, JPEntry.id]
      by_cases hne : (j != id) = true
      · simp only [hne, ↓reduceIte]
        have hjNe : j ≠ id := bne_iff_ne.mp hne
        refine packJpsEnv_keepPacked ?_ hNotIn hp hUniq hPack hpLt hUB hMB hEC hUC hFB hpNF hDB
          ⟨f, hCj⟩ (packJpsEnv_filter_id id ⟨f, hTail⟩)
        rwa [find_filter_ne_id hjNe]
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact packJpsEnv_filter_id id ⟨f, hTail⟩

theorem packJpsEnv_weaken_cons {n b : Nat} {hO : Heap} {jps : PackedJPs}
    (id : JoinPointId) (slotIdx : Nat) (hNotIn : id ∉ jps.map Prod.fst) :
    ∀ {l1 l2 : List JPEntry},
      (∀ e ∈ l1, e.id ≠ id) →
      PackJpsEnv n b hO jps l1 l2 →
      PackJpsEnv n b hO ((id, slotIdx) :: jps) l1 l2
  | [], [], _, _ => packJpsEnv_nil
  | [], _ :: _, _, ⟨0, h⟩ => h.elim
  | [], _ :: _, _, ⟨_ + 1, h⟩ => h.elim
  | _ :: _, [], _, ⟨0, h⟩ => h.elim
  | _ :: _, [], _, ⟨_ + 1, h⟩ => h.elim
  | .mk j params cap1 cj1 body :: r1, .mk jO paramsO capO cjO bodyO :: rO, _, ⟨0, h⟩ => h.elim
  | .mk j params cap1 cj1 body :: r1, .mk jO paramsO capO cjO bodyO :: rO, hNe, ⟨f + 1, hHead, hTail⟩ => by
    have hjNe : j ≠ id := hNe _ List.mem_cons_self
    have hNeTail : ∀ e ∈ r1, e.id ≠ id := fun e he => hNe e (List.mem_cons_of_mem _ he)
    rcases hHead with ⟨hNot, hA⟩ | ⟨rfl, s0, p, curCap, uCap, jpsInner, fwdBody,
        fBody, f1, DCap, rfl, hFind, hNI, hp, hUniq, hPack, hpLt, hUB, hMB, hEC, hUC, hFB,
        hpNF, hDB, hCj⟩
    · refine packJpsEnv_keepUnpacked (fun hm => ?_) hA
        (packJpsEnv_weaken_cons id slotIdx hNotIn hNeTail ⟨f, hTail⟩)
      simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with hEq | hTailM
      · exact hjNe hEq
      · exact hNot hTailM
    · have hidj : (id == j) = false := beq_eq_false_iff_ne.mpr (Ne.symm hjNe)
      exact packJpsEnv_keepPacked (by simp [hidj, hFind])
        hNI hp hUniq hPack hpLt hUB hMB hEC hUC hFB hpNF hDB ⟨f, hCj⟩
        (packJpsEnv_weaken_cons id slotIdx hNotIn hNeTail ⟨f, hTail⟩)

private theorem find_pair_fst_eq {j : JoinPointId} {jps : PackedJPs} {p : JoinPointId × Nat}
    (hf : jps.find? (·.1 == j) = some p) : p = (j, p.2) := by
  have hb := List.find?_some hf
  simp only [beq_iff_eq] at hb
  cases p
  simp at hb
  subst hb
  rfl

theorem packJpsEnv_find_packed {n b : Nat} {hO : Heap} {jps : PackedJPs}
    {id : JoinPointId} {slotIdx : Nat}
    (hFindMeta : jps.find? (·.1 == id) = some (id, slotIdx)) :
    ∀ {l1 l2 : List JPEntry} {params : List Param} {cap1 : VarEnv}
      {cj1 : List JPEntry} {body : Code},
      PackJpsEnv n b hO jps l1 l2 →
      l1.find? (·.id == id) = some (.mk id params cap1 cj1 body) →
      ∃ (p : Param) (capO : VarEnv) (cjO : List JPEntry) (body' : Code)
        (curCap : VarId) (uCap : PackOuterEnv) (jpsInner : PackedJPs)
        (fwdBody : List VarId) (fBody f1 : VarId) (DCap : List VarId),
        l2.find? (·.id == id) =
          some (.mk id (params.set slotIdx { p with ty := .scalar .i64 }) capO cjO body') ∧
        id ∉ jpsInner.map Prod.fst ∧
        params[slotIdx]? = some p ∧
        (params.filter (·.id == p.id)).length = 1 ∧
        packRegion n b p.id ((params.map (·.id)).foldl PackOuterEnv.erase uCap)
          ((id, slotIdx) :: jpsInner) fwdBody fBody body = some (body', f1) ∧
        p.id < fBody ∧
        OuterVarsLe (fBody - 1) ((params.map (·.id)).foldl PackOuterEnv.erase uCap) ∧
        maxCode body < fBody ∧
        EnvRel (idBelow hO.nextAddr) (curCap :: DCap) cap1 capO ∧
        PackOuterOK uCap cap1 ∧
        (∀ x ∈ fwdBody, x ∉ params.map (·.id) ∧ x < fBody ∧ ∃ m, cap1.lookup? x = some (.imm m)) ∧
        p.id ∉ fwdBody ∧
        (∀ x ∈ (curCap :: DCap).filter (!(params.map (·.id)).contains ·),
          body.usesVar x = false ∧
          PackOuterNoVar ((params.map (·.id)).foldl PackOuterEnv.erase uCap) x ∧
          x ∉ fwdBody) ∧
        PackJpsEnv n b hO jpsInner (cj1.filter (·.id != id)) (cjO.filter (·.id != id))
  | [], [], _, _, _, _, _, hf => by simp at hf
  | [], _ :: _, _, _, _, _, ⟨0, hP⟩, _ => hP.elim
  | [], _ :: _, _, _, _, _, ⟨_ + 1, hP⟩, _ => hP.elim
  | _ :: _, [], _, _, _, _, ⟨0, hP⟩, _ => hP.elim
  | _ :: _, [], _, _, _, _, ⟨_ + 1, hP⟩, _ => hP.elim
  | .mk _ _ _ _ _ :: _, .mk _ _ _ _ _ :: _, _, _, _, _, ⟨0, hP⟩, _ => hP.elim
  | .mk j ps1 c1 j1 b1 :: r1, .mk jO psO cO jO1 bO :: rO, _, _, _, _, ⟨f + 1, hHead, hTail⟩, hf => by
    rcases hHead with ⟨hNot, hA⟩ | ⟨rfl, s0, p, curCap, uCap, jpsInner, fwdBody,
        fBody, f1, DCap, rfl, hFindJ, hNI, hp, hUniq, hPack, hpLt, hUB, hMB, hEC, hUC, hFB,
        hpNF, hDB, hCj⟩
    · have hIdIn : id ∈ jps.map Prod.fst :=
        List.mem_map.mpr ⟨(id, slotIdx), List.mem_of_find?_eq_some hFindMeta, rfl⟩
      have hne1 : (j == id) = false := beq_eq_false_iff_ne.mpr (fun e => hNot (e ▸ hIdIn))
      have hidEq := unpackedJPRel_id hA
      simp only [JPEntry.id] at hidEq
      rw [List.find?_cons, JPEntry.id, hne1] at hf
      rw [List.find?_cons, JPEntry.id, ← hidEq, hne1]
      exact packJpsEnv_find_packed hFindMeta ⟨f, hTail⟩ hf
    · by_cases hji : (j == id) = true
      · have hjEq : j = id := beq_iff_eq.mp hji
        subst hjEq
        rw [hFindMeta] at hFindJ
        injection hFindJ with hPair
        injection hPair with _ hsEq
        subst hsEq
        simp only [List.find?_cons, JPEntry.id, beq_self_eq_true,
          Option.some.injEq, JPEntry.mk.injEq] at hf
        rcases hf with ⟨_, rfl, rfl, rfl, rfl⟩
        refine ⟨_, _, _, _, _, _, _, _, _, _, _, ?_, hNI, hp, hUniq, hPack, hpLt, hUB, hMB,
          hEC, hUC, hFB, hpNF, hDB, f, hCj⟩
        simp [JPEntry.id]
      · simp only [List.find?_cons, JPEntry.id, hji] at hf ⊢
        exact packJpsEnv_find_packed hFindMeta ⟨f, hTail⟩ hf

theorem samePat_packAlt {n b : Nat} {cur : VarId} {u : PackOuterEnv} {jps : PackedJPs}
    {fwd : List VarId} {fresh f1 : VarId} {a a' : Alt Code}
    (h : packAlt n b cur u jps fwd fresh a = some (a', f1)) :
    SamePat a a' ∧ cur ∉ altBinders a' := by
  cases a with
  | ctorAlt tag ob sb body =>
    simp only [packAlt] at h
    cases hg : (ob.contains cur || sb.any (·.1 == cur)) with
    | true => rw [hg] at h; simp at h
    | false =>
      rw [hg] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hb : packRegion n b cur _ _ _ _ body with
      | none => rw [hb] at h; cases h
      | some res =>
        rw [hb] at h
        obtain ⟨b', f'⟩ := res
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
        simp only [altBinders, List.mem_append, not_or]
        simp only [Bool.or_eq_false_iff] at hg
        refine ⟨fun hm => (by rw [List.contains_iff_mem.mpr hm] at hg; cases hg.1), fun hm => ?_⟩
        obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hm
        have hAny : sb.any (·.1 == cur) = true :=
          List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hEq⟩
        rw [hAny] at hg; cases hg.2
  | litAlt lit body =>
    simp only [packAlt] at h
    cases hb : packRegion n b cur u jps fwd fresh body with
    | none => rw [hb] at h; cases h
    | some res =>
      rw [hb] at h
      obtain ⟨b', f'⟩ := res
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, List.not_mem_nil⟩

theorem packAlts_no_cur_binder {n b : Nat} {cur : VarId} {u : PackOuterEnv} {jps : PackedJPs}
    {fwd : List VarId} :
    ∀ {alts alts' : List (Alt Code)} {fresh f2 : VarId},
      packAlts n b cur u jps fwd fresh alts = some (alts', f2) →
      ∀ a' ∈ alts', cur ∉ altBinders a'
  | [], _, _, _, h, a', ha' => by
    simp only [packAlts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact absurd ha' List.not_mem_nil
  | a :: rest, _, fresh, f2, h, a', ha' => by
    simp only [packAlts, bind, Option.bind] at h
    cases h1 : packAlt n b cur u jps fwd fresh a with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rw [h1] at h; obtain ⟨a0', f1⟩ := r1
      dsimp only at h
      cases h2 : packAlts n b cur u jps fwd f1 rest with
      | none => rw [h2] at h; cases h
      | some r2 =>
        rw [h2] at h; obtain ⟨rest', f2'⟩ := r2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases List.mem_cons.mp ha' with rfl | htl
        · exact (samePat_packAlt h1).2
        · exact packAlts_no_cur_binder h2 a' htl

theorem matchCases_lookup_not_bound {scrut : Val} {h : Heap} {env env' : VarEnv}
    {alts : List (Alt Code)} {def? : Option Code} {br : Code} {x : VarId}
    (hNo : ∀ a ∈ alts, x ∉ altBinders a)
    (hm : matchCases scrut h env alts def? = some (env', br)) :
    env'.lookup? x = env.lookup? x := by
  induction alts with
  | nil =>
    cases def? with
    | none => simp [matchCases] at hm
    | some d =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, _⟩ := hm; rfl
  | cons a rest ih =>
    cases a with
    | litAlt l body =>
      simp only [matchCases] at hm
      split at hm
      · simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, _⟩ := hm; rfl
      · exact ih (fun b hb => hNo b (List.mem_cons_of_mem _ hb)) hm
    | ctorAlt tag ob sb body =>
      have hNotHead := hNo (.ctorAlt tag ob sb body) List.mem_cons_self
      simp only [altBinders, List.mem_append, not_or] at hNotHead
      cases scrut with
      | word _ _ | unit => simp [matchCases] at hm
      | imm t =>
        simp only [matchCases] at hm
        split at hm
        · simp only [Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, _⟩ := hm; rfl
        · exact ih (fun b hb => hNo b (List.mem_cons_of_mem _ hb)) hm
      | ptr addr =>
        simp only [matchCases] at hm
        cases hl : h.lookup? addr with
        | none => rw [hl] at hm; simp at hm
        | some o =>
          rw [hl] at hm; dsimp only at hm
          by_cases ht : (o.tag == tag) = true
          · simp only [ht, ↓reduceIte] at hm
            split at hm
            · simp only [Option.some.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, _⟩ := hm; rfl
            · split at hm
              · cases hf : scalarFields? (sb.map Prod.snd) o.scalars with
                | none => rw [hf] at hm; simp at hm
                | some scVals =>
                  rw [hf] at hm
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm
                  obtain ⟨rfl, _⟩ := hm
                  rw [foldl_bind_lookup_ne hNotHead.2, foldl_bind_lookup_ne hNotHead.1]
              · simp at hm
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm
            exact ih (fun b hb => hNo b (List.mem_cons_of_mem _ hb)) hm

private theorem altsRel_mono {P Q : Alt Code → Alt Code → Prop}
    (hPQ : ∀ a a', P a a' → Q a a') :
    ∀ {xs ys : List (Alt Code)}, AltsRel P xs ys → AltsRel Q xs ys
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, ⟨hp, h1, hr⟩ => ⟨hp, hPQ _ _ h1, altsRel_mono hPQ hr⟩

theorem altsRel_packAlts_ge {n b : Nat} {cur : VarId} {u : PackOuterEnv} {jps : PackedJPs}
    {fwd : List VarId} :
    ∀ {alts alts' : List (Alt Code)} {fresh f2 : VarId},
      cur < fresh → OuterVarsLe (fresh - 1) u → maxCodeAlts alts < fresh →
      packAlts n b cur u jps fwd fresh alts = some (alts', f2) →
      AltsRel
        (fun a a' => a ∈ alts ∧ ∃ fA fA', fresh ≤ fA ∧ packAlt n b cur u jps fwd fA a = some (a', fA'))
        alts alts'
  | [], alts', fresh, f2, _, _, _, h => by
    simp only [packAlts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; trivial
  | a :: rest, alts', fresh, f2, hCur, hU, hC, h => by
    simp only [maxCodeAlts, Nat.max_lt] at hC
    simp only [packAlts, bind, Option.bind] at h
    cases h1 : packAlt n b cur u jps fwd fresh a with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rw [h1] at h; obtain ⟨a', f1⟩ := r1
      dsimp only at h
      obtain ⟨hle1, _⟩ := packAlt_max_fresh h1 hCur hU hC.1
      cases h2 : packAlts n b cur u jps fwd f1 rest with
      | none => rw [h2] at h; cases h
      | some r2 =>
        rw [h2] at h; obtain ⟨rest', f2'⟩ := r2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hf1Pos : 0 < f1 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hCur) hle1
        have hSub := altsRel_packAlts_ge
          (Nat.lt_of_lt_of_le hCur hle1)
          (outerVarsLe_mono (by vomega) hU)
          (Nat.lt_of_lt_of_le hC.2 hle1) h2
        exact ⟨(samePat_packAlt h1).1, ⟨List.mem_cons_self, fresh, f1, Nat.le_refl _, h1⟩,
          altsRel_mono (fun _ _ ⟨hbMem, fA, fA', hleA, hpB⟩ =>
            ⟨List.mem_cons_of_mem _ hbMem, fA, fA', Nat.le_trans hle1 hleA, hpB⟩) hSub⟩

private theorem maxCodeAlt_le_maxCodeAlts {a : Alt Code} {alts : List (Alt Code)}
    (ha : a ∈ alts) : maxCodeAlt a ≤ maxCodeAlts alts := by
  induction alts with
  | nil => exact absurd ha List.not_mem_nil
  | cons hd tl iht =>
    simp only [maxCodeAlts]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (iht htl) (Nat.le_max_right _ _)

private theorem filter_map_fst_ne (id : JoinPointId) :
    ∀ (xs : PackedJPs), (xs.map Prod.fst).filter (· != id) = (xs.filter (·.1 != id)).map Prod.fst
  | [] => rfl
  | pair :: rest => by
    by_cases hne : (pair.1 != id) = true
    · simp [hne, filter_map_fst_ne id rest]
    · simp [hne, filter_map_fst_ne id rest]

private theorem mapM_length_eq {f : VarId → Option Val} :
    ∀ {xs : List VarId} {ys : List Val}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | _ :: xs, _, h => by
    obtain ⟨_, tl, _, htl, rfl⟩ := AiPccJoinProofs.mapM_cons_some h
    simp [mapM_length_eq htl]

private theorem valsRel_getElem? {ρ : AMap} :
    ∀ {vs ws : List Val} {j : Nat},
      ValsRel ρ vs ws → j < vs.length →
      ∃ a b, vs[j]? = some a ∧ ws[j]? = some b ∧ ValRel ρ a b
  | [], _, _, _, hj => by simp at hj
  | _ :: _, [], _, hvs, _ => hvs.elim
  | x :: _, w :: _, 0, hvs, _ => ⟨x, w, rfl, rfl, hvs.1⟩
  | _ :: xs, _ :: ws, j + 1, hvs, hj => by
    simpa [List.getElem?_cons_succ] using valsRel_getElem? hvs.2 (by simp at hj; vomega)

private theorem mapM_packed_arg {ρ : AMap} {D : List VarId} {env envO : VarEnv}
    {cur : VarId} {vCurR vCurO : Val}
    (hE : EnvRel ρ (cur :: D) env envO)
    (hlCur1 : env.lookup? cur = some vCurR)
    (hlCurO : envO.lookup? cur = some vCurO) :
    ∀ {args : List VarId} {argVals : List Val} {slotIdx : Nat},
      slotIdx < args.length →
      args[slotIdx]? = some cur →
      (∀ j, j < args.length → j ≠ slotIdx → args[j]? ≠ some cur) →
      args.mapM env.lookup? = some argVals →
      (∀ y ∈ args, y ∉ D) →
      ∃ argValsO,
        args.mapM envO.lookup? = some argValsO ∧
        argVals.length = argValsO.length ∧
        argVals.length = args.length ∧
        argVals[slotIdx]? = some vCurR ∧
        argValsO[slotIdx]? = some vCurO ∧
        ∀ j < argVals.length, j ≠ slotIdx →
          ∃ a b, argVals[j]? = some a ∧ argValsO[j]? = some b ∧ ValRel ρ a b
  | [], _, _, hlt, _, _, _, _ => by simp at hlt
  | a0 :: as0, _, slotIdx, hlt, hget, hoth, hmR, hND => by
    obtain ⟨v0, vsR, hlv0, hmTailR, rfl⟩ := AiPccJoinProofs.mapM_cons_some hmR
    cases slotIdx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      rw [hlCur1] at hlv0; injection hlv0 with hv0Eq; subst hv0Eq
      have hTailNotCD : ∀ y ∈ as0, y ∉ a0 :: D := by
        intro y hy hyCD
        rcases List.mem_cons.mp hyCD with rfl | hyD
        · obtain ⟨idxY, hiy, hgy⟩ := List.mem_iff_getElem.mp hy
          exact hoth (idxY + 1) (Nat.succ_lt_succ hiy) (Nat.succ_ne_zero idxY)
            (by simp [List.getElem?_cons_succ, List.getElem?_eq_getElem hiy, hgy])
        · exact hND y (List.mem_cons_of_mem _ hy) hyD
      obtain ⟨wsTail, hmTailO, hvsTail⟩ := mapM_rel hE hTailNotCD hmTailR
      refine ⟨vCurO :: wsTail,
        by rw [List.mapM_cons]; simp [hlCurO, hmTailO],
        by simp [valsRel_length hvsTail],
        by simp [mapM_length_eq hmTailR],
        rfl, rfl, fun j hj hne => ?_⟩
      cases j with
      | zero => exact (hne rfl).elim
      | succ j' =>
        simpa [List.getElem?_cons_succ] using valsRel_getElem? hvsTail (by simp at hj; vomega)
    | succ s' =>
      simp only [List.getElem?_cons_succ] at hget
      have ha0Ne : a0 ≠ cur := fun e =>
        hoth 0 (Nat.zero_lt_succ _) (Ne.symm (Nat.succ_ne_zero s')) (by simp [e])
      have ha0NotCD : a0 ∉ cur :: D := by
        intro hmCD
        rcases List.mem_cons.mp hmCD with rfl | haD
        · exact ha0Ne rfl
        · exact hND a0 List.mem_cons_self haD
      obtain ⟨w0, hlw0, hvw0⟩ := envRel_lookup hE ha0NotCD hlv0
      obtain ⟨wsTail, hmTailO, hLen1, hLen2, hS1, hS2, hOthTail⟩ :=
        mapM_packed_arg hE hlCur1 hlCurO (by simp at hlt; vomega) hget
          (fun j hj hne => by
            simpa [List.getElem?_cons_succ] using
              hoth (j + 1) (Nat.succ_lt_succ hj) (fun e => hne (Nat.succ.inj e)))
          hmTailR (fun y hy => hND y (List.mem_cons_of_mem _ hy))
      refine ⟨w0 :: wsTail,
        by rw [List.mapM_cons]; simp [hlw0, hmTailO],
        by simp [hLen1], by simp [hLen2], hS1, hS2, fun j hj hne => ?_⟩
      cases j with
      | zero => exact ⟨v0, w0, rfl, rfl, hvw0⟩
      | succ j' =>
        simpa [List.getElem?_cons_succ] using
          hOthTail j' (by simp at hj; vomega) (fun e => hne (congrArg Nat.succ e))

private theorem shimsClear_bitpack_none {decls : List Decl} {fn : String}
    (hc : shimsClear decls = true) (hmem : fn ∈ bitpackSyms) :
    decls.find? (·.name == fn) = none := by
  unfold shimsClear at hc
  simp only [Bool.not_eq_true', List.any_eq_false] at hc
  cases hf : decls.find? (·.name == fn) with
  | none => rfl
  | some d =>
    have hd := List.mem_of_find?_eq_some hf
    have hfb := List.find?_some hf
    simp only [beq_iff_eq] at hfb
    have hnot := hc d hd
    rw [hfb, List.contains_iff_mem.mpr hmem] at hnot
    exact absurd rfl hnot

private theorem runDecl_name (clear : Bool) (d : Decl) : (runDecl clear d).name = d.name := by
  unfold runDecl; split <;> rfl

private theorem runDecl_params (clear : Bool) (d : Decl) : (runDecl clear d).params = d.params := by
  unfold runDecl; split <;> rfl

private theorem find_decls_map (clear : Bool) {decls : List Decl} {fn : String} {d : Decl}
    (hf : decls.find? (·.name == fn) = some d) :
    (decls.map (runDecl clear)).find? (·.name == fn) = some (runDecl clear d) := by
  induction decls with
  | nil => simp at hf
  | cons hd tl ih =>
    simp only [List.find?_cons, List.map_cons, runDecl_name] at hf ⊢
    split at hf
    · injection hf with hEq; subst hEq; rfl
    · exact ih hf

private theorem find_decls_map_none (clear : Bool) {decls : List Decl} {fn : String}
    (hf : decls.find? (·.name == fn) = none) :
    (decls.map (runDecl clear)).find? (·.name == fn) = none := by
  induction decls with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.find?_cons, List.map_cons, runDecl_name] at hf ⊢
    split at hf
    · cases hf
    · exact ih hf

/-- Core region refinement theorem (`packRegion_sound`): executes a packed `ScalarTy.i64` word
    region on `hO` simulating a heap-allocated `n`-element `b`-bit `freshArr hO (elems.map Val.imm)`
    region, including dynamic `ScalarTy.i64` runtime indices and cyclic `.jp`/`.jmp` loops. -/
theorem packRegion_sound {n₀ n b : Nat} {prog : ProgEnv}
    (hb : ValidWidth b)
    (hFit : n * b ≤ 64)
    (hPosN : 1 ≤ n)
    (hX : ExtRename n₀ prog)
    (hS : ArrayShimSpec prog.extCall)
    (hNoShims : ∀ fn ∈ bitpackSyms, prog.decls.find? (·.name == fn) = none)
    {hO : Heap}
    (S : HeapRel n₀ (idBelow hO.nextAddr) hO hO)
    {env1 : VarEnv} {jps1 : JPEnv} {h1 : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval prog env1 jps1 h1 c Q) :
    ∀ {elems : List Nat} {cur : VarId} {u : PackOuterEnv} {jps : PackedJPs}
      {fwdImms : List VarId} {fresh f1 : VarId} {c' : Code}
      {envO : VarEnv} {jpsO : JPEnv} {D : List VarId},
      h1 = freshArr hO (elems.map Val.imm) →
      elems.length = n →
      (∀ v ∈ elems, v < 2 ^ b) →
      packRegion n b cur u jps fwdImms fresh c = some (c', f1) →
      cur < fresh →
      OuterVarsLe (fresh - 1) u →
      maxCode c < fresh →
      env1.lookup? cur = some (.ptr hO.nextAddr) →
      envO.lookup? cur = some (.word .i64 (bitpackEncode b elems)) →
      EnvRel (idBelow hO.nextAddr) (cur :: D) env1 envO →
      PackOuterOK u env1 →
      PackOuterNoVar u cur →
      FwdOK fwdImms env1 →
      (∀ x ∈ fwdImms, x < fresh) →
      cur ∉ fwdImms →
      (∀ x ∈ D, c.usesVar x = false ∧ PackOuterNoVar u x ∧ x ∉ fwdImms) →
      PackJpsEnv n b hO jps jps1 jpsO →
      OmniEval prog envO jpsO hO c' (Lift n₀ (idBelow hO.nextAddr) Q) := by
  obtain ⟨hb64, hb1, _⟩ := validWidth_props hb
  induction hEv with
  | @ret =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ _ _ _ _ _ _ _ _ _ _ _
    simp [packRegion] at hP
  | @alloc =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ _ _ _ _ _ _ _ _ _ _ _
    simp [packRegion] at hP
  | @reuse =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ _ _ _ _ _ _ _ _ _ _ _
    simp [packRegion] at hP
  | @guardTrue =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ _ _ _ _ _ _ _ _ _ _ _
    simp [packRegion] at hP
  | @guardFalse =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ _ _ _ _ _ _ _ _ _ _ _
    simp [packRegion] at hP
  | @letLit env jpsR h d ty lit k Q _ ih =>
    intro elems cur u jps fwd fresh f1 c' envO jpsO D
      hh1 hLen hBnd hP hCurLt hUL hMC hlCur1 hlCurO hE hUOK hNoCur hFwd hFL hCurNF hD hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [packRegion, bind, Option.bind] at hP
    by_cases hdc : (d == cur) = true
    · simp [hdc] at hP
    · simp only [hdc, Bool.false_eq_true, ↓reduceIte] at hP
      have hdNe : d ≠ cur := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hdc)
      cases hk : packRegion n b cur (u.stepLit d ty lit) jps (fwd.filter (· != d)) fresh k with
      | none => rw [hk] at hP; cases hP
      | some rk =>
        rw [hk] at hP; obtain ⟨k', f'⟩ := rk
        simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
        have hFPos : 0 < fresh := Nat.lt_of_le_of_lt (Nat.zero_le _) hCurLt
        have hE' := envRel_bind d (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE
        have hFiltCons : (cur :: D).filter (· != d) = cur :: D.filter (· != d) := by
          simp [Ne.symm hdNe]
        rw [hFiltCons] at hE'
        refine .letLit (ih hh1 hLen hBnd hk hCurLt
          (outerVarsLe_stepLit (by vomega) ty lit hUL) hMC.2
          (by rw [lookup_bind_ne _ _ _ (Ne.symm hdNe)]; exact hlCur1)
          (by rw [lookup_bind_ne _ _ _ (Ne.symm hdNe)]; exact hlCurO)
          hE'
          (packOuterOK_stepLit hUOK d ty lit)
          (packOuterNoVar_stepLit (Ne.symm hdNe) ty lit hNoCur)
          (fwdOK_filter_bind hFwd d (evalLit lit))
          (fun x hm => hFL x (List.mem_filter.mp hm).1)
          (fun hm => hCurNF (List.mem_filter.mp hm).1)
          (fun x hx => ?_) hJ)
        obtain ⟨hxD, hxdB⟩ := List.mem_filter.mp hx
        have hxd : x ≠ d := bne_iff_ne.mp hxdB
        obtain ⟨hu, hno, hnf⟩ := hD x hxD
        have hdxF : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxd)
        simp only [Code.usesVar, hdxF, Bool.false_eq_true, ↓reduceIte] at hu
        exact ⟨hu, packOuterNoVar_stepLit hxd ty lit hno,
          fun hm => hnf (List.mem_filter.mp hm).1⟩
  | @letOp env jpsR h d ty op args argVals v k Q hm he _ ih =>
    intro elems cur u jps fwd fresh f1 c' envO jpsO D
      hh1 hLen hBnd hP hCurLt hUL hMC hlCur1 hlCurO hE hUOK hNoCur hFwd hFL hCurNF hD hJ
    subst hh1
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [packRegion, bind, Option.bind] at hP
    cases hg : (d == cur || args.contains cur || op == .isShared) with
    | true => rw [hg] at hP; simp at hP
    | false =>
      rw [hg] at hP; simp only [Bool.false_eq_true, ↓reduceIte] at hP
      simp only [Bool.or_eq_false_iff] at hg
      rcases hg with ⟨⟨hdCur, hArgsCur⟩, hNotShared⟩
      have hdNe : d ≠ cur := beq_eq_false_iff_ne.mp hdCur
      cases hk : packRegion n b cur (u.stepOp d ty op args) jps (fwd.filter (· != d)) fresh k with
      | none => rw [hk] at hP; cases hP
      | some rk =>
        rw [hk] at hP; obtain ⟨k', f'⟩ := rk
        simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
        have hFPos : 0 < fresh := Nat.lt_of_le_of_lt (Nat.zero_le _) hCurLt
        have hargs : ∀ y ∈ args, y ∉ cur :: D := by
          intro y hy hmCD
          rcases List.mem_cons.mp hmCD with rfl | hyD
          · rw [List.contains_iff_mem.mpr hy] at hArgsCur; cases hArgsCur
          · have hu := (hD y hyD).1
            simp [Code.usesVar, hy] at hu
        obtain ⟨ws, hmO, hvs⟩ := mapM_rel hE hargs hm
        have G := ghostHole_init (freshArr_ghostRel S elems) S
        obtain ⟨w, heO, hvw⟩ := evalPrimOp_look (ghostHole_look G) hvs he
        have hE' := envRel_bind d hvw hE
        have hFiltCons : (cur :: D).filter (· != d) = cur :: D.filter (· != d) := by
          simp [Ne.symm hdNe]
        rw [hFiltCons] at hE'
        refine .letOp hmO heO (ih rfl hLen hBnd hk hCurLt
          (outerVarsLe_stepOp (by vomega) ty op args (by vomega) hUL) hMC.2.2
          (by rw [lookup_bind_ne _ _ _ (Ne.symm hdNe)]; exact hlCur1)
          (by rw [lookup_bind_ne _ _ _ (Ne.symm hdNe)]; exact hlCurO)
          hE'
          (packOuterOK_stepOp hUOK hm he)
          (packOuterNoVar_stepOp (Ne.symm hdNe) ty op args
            (fun hmC => by rw [List.contains_iff_mem.mpr hmC] at hArgsCur; cases hArgsCur) hNoCur)
          (fwdOK_filter_bind hFwd d v)
          (fun x hmF => hFL x (List.mem_filter.mp hmF).1)
          (fun hmF => hCurNF (List.mem_filter.mp hmF).1)
          (fun x hx => ?_) hJ)
        obtain ⟨hxD, hxdB⟩ := List.mem_filter.mp hx
        have hxd : x ≠ d := bne_iff_ne.mp hxdB
        obtain ⟨hu, hno, hnf⟩ := hD x hxD
        have hdxF : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxd)
        simp only [Code.usesVar, Bool.or_eq_false_iff, hdxF, Bool.false_eq_true, ↓reduceIte] at hu
        have hxNotArgs : x ∉ args := fun hmA => by
          rw [List.contains_iff_mem.mpr hmA] at hu; cases hu.1
        exact ⟨hu.2, packOuterNoVar_stepOp hxd ty op args hxNotArgs hno,
          fun hmF => hnf (List.mem_filter.mp hmF).1⟩
  | @rcInc env jpsR h h' src v cnt k Q hl hi _ ih =>
    intro elems cur u jps fwd fresh f1 c' envO jpsO D
      hh1 hLen hBnd hP hCurLt hUL hMC hlCur1 hlCurO hE hUOK hNoCur hFwd hFL hCurNF hD hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [packRegion] at hP
    cases hg : (src != cur && (u.isKnownImm src || fwd.contains src)) with
    | false => rw [hg] at hP; simp at hP
    | true =>
      rw [hg] at hP; simp only [↓reduceIte] at hP
      simp only [Bool.and_eq_true] at hg
      obtain ⟨m, hlImm⟩ := isKnownImm_or_fwd_ok hUOK hFwd hg.2
      rw [hlImm] at hl; injection hl with hvEq; subst hvEq
      have hhEq : h' = h := by
        unfold heapRcInc at hi
        by_cases hn0 : (cnt == 0) = true <;> simp [hn0, valWellFormed] at hi <;> exact hi.symm
      subst hhEq
      exact ih hh1 hLen hBnd hP hCurLt hUL hMC.2 hlCur1 hlCurO hE hUOK hNoCur hFwd hFL hCurNF
        (fun x hx => by
          obtain ⟨hu, hno, hnf⟩ := hD x hx
          simp only [Code.usesVar, Bool.or_eq_false_iff] at hu
          exact ⟨hu.2, hno, hnf⟩) hJ
  | @rcDec env jpsR h h' src v cnt k Q hl hi hEvK ih =>
    intro elems cur u jps fwd fresh f1 c' envO jpsO D
      hh1 hLen hBnd hP hCurLt hUL hMC hlCur1 hlCurO hE hUOK hNoCur hFwd hFL hCurNF hD hJ
    subst hh1
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [packRegion] at hP
    by_cases hsc : (src == cur) = true
    · simp only [hsc, ↓reduceIte] at hP
      have hscEq : src = cur := beq_iff_eq.mp hsc
      subst hscEq
      cases hg : (cnt == 1 && !k.usesVar src && !jumpsToAny (jps.map Prod.fst) k) with
      | false => rw [hg] at hP; simp at hP
      | true =>
        rw [hg] at hP
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg
        obtain ⟨⟨rfl, hkNotCur⟩, hkNoJmp⟩ := hg
        rw [hlCur1] at hl; injection hl with hvEq; subst hvEq
        rw [heapRcDec_freshArr_map_imm hO elems] at hi
        injection hi with hhEq; subst hhEq
        have HErase : HeapRel n₀ (idBelow hO.nextAddr)
            ((freshArr hO (elems.map Val.imm)).eraseCell hO.nextAddr) hO :=
          ghost_erase_rel (freshArr_ghostRel S elems) S
        exact omniEval_rename_unpacked hX hEvK HErase hE
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxD
            · exact hkNotCur
            · have hu := (hD x hxD).1
              simp only [Code.usesVar, Bool.or_eq_false_iff] at hu
              exact hu.2)
          hkNoJmp
          (packJpsEnv_to_unpacked hJ)
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hP
      cases hfc : (u.isKnownImm src || fwd.contains src) with
      | false => rw [hfc] at hP; simp at hP
      | true =>
        rw [hfc] at hP; simp only [↓reduceIte] at hP
        obtain ⟨m, hlImm⟩ := isKnownImm_or_fwd_ok hUOK hFwd hfc
        rw [hlImm] at hl; injection hl with hvEq; subst hvEq
        have hhEq : h' = freshArr hO (elems.map Val.imm) := by
          cases cnt with
          | zero => simp [heapRcDec, heapRcDecAux, valWellFormed] at hi; exact hi.symm
          | succ c' => simp [heapRcDec, heapRcDecAux] at hi; exact hi.symm
        subst hhEq
        exact ih rfl hLen hBnd hP hCurLt hUL hMC.2 hlCur1 hlCurO hE hUOK hNoCur hFwd hFL hCurNF
          (fun x hx => by
            obtain ⟨hu, hno, hnf⟩ := hD x hx
            simp only [Code.usesVar, Bool.or_eq_false_iff] at hu
            exact ⟨hu.2, hno, hnf⟩) hJ
  | @cases env jpsR h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro elems cur u jps fwd fresh f1 c' envO jpsO D
      hh1 hLen hBnd hP hCurLt hUL hMC hlCur1 hlCurO hE hUOK hNoCur hFwd hFL hCurNF hD hJ
    subst hh1
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [packRegion, bind, Option.bind] at hP
    by_cases hsc : (scrut == cur) = true
    · simp [hsc] at hP
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hP
      have hscNe : scrut ≠ cur := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hsc)
      cases h1 : packAlts n b cur u jps fwd fresh alts with
      | none => rw [h1] at hP; cases hP
      | some r1 =>
        rw [h1] at hP; obtain ⟨alts', fm⟩ := r1
        dsimp only at hP
        obtain ⟨hle1, _⟩ := packAlts_max_fresh h1 hCurLt hUL hMC.2.1
        cases h2 : packOpt n b cur u jps fwd fm default? with
        | none => rw [h2] at hP; cases hP
        | some r2 =>
          rw [h2] at hP; obtain ⟨def', f2⟩ := r2
          simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
          have hscNotD : scrut ∉ cur :: D := by
            intro hmCD
            rcases List.mem_cons.mp hmCD with rfl | hsD
            · exact hscNe rfl
            · have hu := (hD scrut hsD).1
              unfold Code.usesVar at hu; simp at hu
          obtain ⟨sw, hlO, hsv⟩ := envRel_lookup hE hscNotD hl
          have G := ghostHole_init (freshArr_ghostRel S elems) S
          obtain ⟨envO', br', hmcO, hor⟩ := matchCases_look (dO := def') (ghostHole_look G) hE hsv
            (fun a a' => a ∈ alts ∧ ∃ fA fA', fresh ≤ fA ∧ packAlt n b cur u jps fwd fA a = some (a', fA'))
            (fun c0 c0' => default? = some c0 ∧ ∃ fD', packRegion n b cur u jps fwd fm c0 = some (c0', fD'))
            (altsRel_packAlts_ge hCurLt hUL hMC.2.1 h1)
            (fun c0 hc0 => by
              subst hc0
              simp only [packOpt, bind, Option.bind] at h2
              cases hd1 : packRegion n b cur u jps fwd fm c0 with
              | none => rw [hd1] at h2; cases h2
              | some rd1 =>
                rw [hd1] at h2; obtain ⟨c0', fD'⟩ := rd1
                simp only [Option.some.injEq, Prod.mk.injEq] at h2
                obtain ⟨rfl, rfl⟩ := h2
                exact ⟨c0', rfl, rfl, fD', rfl⟩)
            hmc
          have hFPos : 0 < fresh := Nat.lt_of_le_of_lt (Nat.zero_le _) hCurLt
          rcases hor with ⟨a, a', _, ⟨haMem, fA, fA', hleA, hpA⟩, rfl, rfl, hE', hSame⟩ |
            ⟨⟨hDefEq, fD', hpD⟩, hE', rfl⟩
          · have hMaxA : maxCodeAlt a < fA :=
              Nat.lt_of_le_of_lt (maxCodeAlt_le_maxCodeAlts haMem) (Nat.lt_of_lt_of_le hMC.2.1 hleA)
            cases a with
            | litAlt lit body =>
              simp only [packAlt] at hpA
              cases hpB : packRegion n b cur u jps fwd fA body with
              | none => rw [hpB] at hpA; cases hpA
              | some rb =>
                rw [hpB] at hpA; obtain ⟨body', fB'⟩ := rb
                simp only [Option.some.injEq, Prod.mk.injEq] at hpA; obtain ⟨rfl, rfl⟩ := hpA
                dsimp only [altBody, altBinders] at hSame hE' ⊢
                rw [filter_nil_contains (cur :: D)] at hE'
                have hSameAll : ∀ x, env'.lookup? x = env.lookup? x :=
                  fun x => hSame x List.not_mem_nil
                have hUOK' : PackOuterOK u env' :=
                  packOuterOK_erase_unchanged [] hUOK (fun x _ => hSameAll x)
                have hFwd' : FwdOK fwd env' := fun x hfx => by
                  rw [hSameAll x]; exact hFwd x hfx
                have hlCurO' : envO'.lookup? cur = some (.word .i64 (bitpackEncode b elems)) := by
                  rw [matchCases_lookup_not_bound (packAlts_no_cur_binder h1) hmcO]
                  exact hlCurO
                refine .cases hlO hmcO (ih rfl hLen hBnd hpB
                  (Nat.lt_of_lt_of_le hCurLt hleA)
                  (outerVarsLe_mono (by vomega) hUL) hMaxA
                  (by rw [hSameAll]; exact hlCur1)
                  hlCurO' hE' hUOK' hNoCur hFwd'
                  (fun x hm => Nat.lt_of_lt_of_le (hFL x hm) hleA)
                  hCurNF
                  (fun x hxD => ?_) hJ)
                obtain ⟨hu, hno, hnf⟩ := hD x hxD
                unfold Code.usesVar at hu
                simp only [Bool.or_eq_false_iff] at hu
                exact ⟨usesVarAltList_mem hu.1.2 haMem, hno, hnf⟩
            | ctorAlt tag ob sb body =>
              simp only [packAlt] at hpA
              cases hgB : (ob.contains cur || sb.any (·.1 == cur)) with
              | true => rw [hgB] at hpA; simp at hpA
              | false =>
                rw [hgB] at hpA; simp only [Bool.false_eq_true, ↓reduceIte] at hpA
                let binders := ob ++ sb.map Prod.fst
                cases hpB : packRegion n b cur (binders.foldl PackOuterEnv.erase u)
                    jps (fwd.filter (!binders.contains ·)) fA body with
                | none => rw [hpB] at hpA; cases hpA
                | some rb =>
                  rw [hpB] at hpA; obtain ⟨body', fB'⟩ := rb
                  simp only [Option.some.injEq, Prod.mk.injEq] at hpA; obtain ⟨rfl, rfl⟩ := hpA
                  dsimp only [altBody, altBinders] at hSame hE' ⊢
                  simp only [maxCodeAlt, Nat.max_lt] at hMaxA
                  have hCurNotBind : cur ∉ binders := by
                    simp only [binders, List.mem_append, not_or]
                    simp only [Bool.or_eq_false_iff] at hgB
                    refine ⟨fun hm => (by rw [List.contains_iff_mem.mpr hm] at hgB; cases hgB.1),
                      fun hm => ?_⟩
                    obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hm
                    have hAny : sb.any (·.1 == cur) = true :=
                      List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hEq⟩
                    rw [hAny] at hgB; cases hgB.2
                  have hFiltCons : (cur :: D).filter (fun x => !binders.contains x) =
                      cur :: D.filter (fun x => !binders.contains x) := by
                    simp [hCurNotBind]
                  rw [hFiltCons] at hE'
                  have hlCurO' : envO'.lookup? cur = some (.word .i64 (bitpackEncode b elems)) := by
                    rw [matchCases_lookup_not_bound (packAlts_no_cur_binder h1) hmcO]
                    exact hlCurO
                  have hlCur1' : env'.lookup? cur = some (.ptr hO.nextAddr) := by
                    rw [hSame cur hCurNotBind]; exact hlCur1
                  have hUOK' : PackOuterOK (binders.foldl PackOuterEnv.erase u) env' :=
                    packOuterOK_erase_unchanged binders hUOK hSame
                  have hFwd' : FwdOK (fwd.filter (!binders.contains ·)) env' := by
                    intro x hfx
                    obtain ⟨hf1, hnb⟩ := List.mem_filter.mp hfx
                    have hxNB : x ∉ binders := fun hm => by
                      rw [List.contains_iff_mem.mpr hm] at hnb; cases hnb
                    rw [hSame x hxNB]
                    exact hFwd x hf1
                  refine .cases hlO hmcO (ih rfl hLen hBnd hpB
                    (Nat.lt_of_lt_of_le hCurLt hleA)
                    (outerVarsLe_foldl_erase binders (outerVarsLe_mono (by vomega) hUL))
                    hMaxA.2 hlCur1' hlCurO' hE' hUOK'
                    (packOuterNoVar_foldl_erase_other binders hNoCur)
                    hFwd'
                    (fun x hm => Nat.lt_of_lt_of_le (hFL x (List.mem_filter.mp hm).1) hleA)
                    (fun hm => hCurNF (List.mem_filter.mp hm).1)
                    (fun x hx => ?_) hJ)
                  obtain ⟨hxD, hnb⟩ := List.mem_filter.mp hx
                  obtain ⟨hu, hno, hnf⟩ := hD x hxD
                  unfold Code.usesVar at hu
                  simp only [Bool.or_eq_false_iff] at hu
                  exact ⟨usesVarAlt_body (usesVarAltList_mem hu.1.2 haMem) hnb,
                    packOuterNoVar_foldl_erase_other binders hno,
                    fun hm => hnf (List.mem_filter.mp hm).1⟩
          · have hlCurO' : envO'.lookup? cur = some (.word .i64 (bitpackEncode b elems)) := by
              rw [matchCases_lookup_not_bound (packAlts_no_cur_binder h1) hmcO]
              exact hlCurO
            have hMaxD : maxCode branch < fm := by
              have hm2 := hMC.2.2
              rw [hDefEq] at hm2
              exact Nat.lt_of_lt_of_le hm2 hle1
            refine .cases hlO hmcO (ih rfl hLen hBnd hpD
              (Nat.lt_of_lt_of_le hCurLt hle1)
              (outerVarsLe_mono (by vomega) hUL) hMaxD hlCur1 hlCurO' hE' hUOK hNoCur hFwd
              (fun x hm => Nat.lt_of_lt_of_le (hFL x hm) hle1)
              hCurNF
              (fun x hxD => ?_) hJ)
            obtain ⟨hu, hno, hnf⟩ := hD x hxD
            unfold Code.usesVar at hu
            simp only [Bool.or_eq_false_iff, hDefEq] at hu
            exact ⟨hu.2, hno, hnf⟩
  | @callInternal env jpsR h d ty fn args argVals decl calleeEnv k Q Qmid hm hf _ _ _ _ _ =>
    intro elems cur u jps fwd fresh f1 c' envO jpsO D
      _ _ _ hP _ _ _ _ _ _ _ _ _ _ _ _ _
    -- Every accepted `fn` in `packRegion` is in `bitpackSyms`, where `hNoShims` proves `find? = none`!
    have hInSyms : fn ∈ bitpackSyms := by
      unfold packRegion at hP
      by_cases hdc : (d == cur) = true
      · simp [hdc] at hP
      · simp only [hdc, Bool.false_eq_true, ↓reduceIte] at hP
        by_cases h1 : (fn == "lean_native_rt_array_uget_borrowed" ||
            fn == "lean_native_rt_array_uget") = true
        · simp only [Bool.or_eq_true, beq_iff_eq] at h1
          rcases h1 with rfl | rfl <;> simp [bitpackSyms]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hP
          by_cases h2 : (fn == "lean_native_rt_array_fget_borrowed" ||
              fn == "lean_native_rt_array_fget") = true
          · simp only [Bool.or_eq_true, beq_iff_eq] at h2
            rcases h2 with rfl | rfl <;> simp [bitpackSyms]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hP
            by_cases h3 : (fn == "lean_native_rt_array_size") = true
            · rw [beq_iff_eq.mp h3]; simp [bitpackSyms]
            · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hP
              by_cases h4 : (fn == "lean_native_rt_array_get_size") = true
              · rw [beq_iff_eq.mp h4]; simp [bitpackSyms]
              · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hP
                by_cases h5 : (fn == "lean_native_rt_array_uset") = true
                · rw [beq_iff_eq.mp h5]; simp [bitpackSyms]
                · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hP
                  by_cases h6 : (fn == "lean_native_rt_array_fset") = true
                  · rw [beq_iff_eq.mp h6]; simp [bitpackSyms]
                  · simp [h6] at hP
    rw [hNoShims fn hInSyms] at hf
    cases hf
  | @callExtern env jpsR h d ty fn args argVals k Q Qmid hm _ hx _ ihk =>
    intro elems cur u jps fwd fresh f1 c' envO jpsO D
      hh1 hLen hBnd hP hCurLt hUL hMC hlCur1 hlCurO hE hUOK hNoCur hFwd hFL hCurNF hD hJ
    subst hh1
    simp only [maxCode, Nat.max_lt] at hMC
    have hFPos : 0 < fresh := Nat.lt_of_le_of_lt (Nat.zero_le _) hCurLt
    have hlH1 : (freshArr hO (elems.map Val.imm)).lookup? hO.nextAddr =
        some ⟨1, arrTag, elems.map Val.imm, [], false⟩ :=
      lookup_writeCell_pos hO hO.nextAddr _ (by simp)
    have hAllE : AllImm (elems.map Val.imm) := allImm_map_imm elems
    have hLenLt63 : (elems.map Val.imm).length < 2 ^ 63 := by
      rw [List.length_map, hLen]
      have : n ≤ 64 := by
        have := Nat.mul_le_mul_left n hb1; vomega
      vomega
    have hValidA : (bitpackIso n b hb64 hFit).validA elems := ⟨hLen, hBnd⟩
    unfold packRegion at hP
    by_cases hdc : (d == cur) = true
    · simp [hdc] at hP
    · simp only [hdc, Bool.false_eq_true, ↓reduceIte] at hP
      have hdNe : d ≠ cur := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hdc)
      by_cases hUget : (fn == "lean_native_rt_array_uget_borrowed" ||
          fn == "lean_native_rt_array_uget") = true
      · simp only [hUget, ↓reduceIte] at hP
        have hfnOr : fn = "lean_native_rt_array_uget_borrowed" ∨
            fn = "lean_native_rt_array_uget" := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hUget
        cases ty with
        | scalar _ | unit => simp at hP
        | obj =>
          cases args with
          | nil => simp at hP
          | cons aArg r1 =>
            cases r1 with
            | nil => simp at hP
            | cons idxWord r2 =>
              cases r2 with
              | cons _ _ => simp at hP
              | nil =>
                dsimp only at hP
                cases hg : (aArg == cur && idxWord != cur && d != idxWord) with
                | false => rw [hg] at hP; simp at hP
                | true =>
                  rw [hg] at hP
                  simp only [↓reduceIte, bind, Option.bind, Option.map] at hP
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hg
                  rcases hg with ⟨⟨rfl, hiNeCur⟩, _⟩
                  cases hk : packRegion n b aArg (u.erase d) jps
                      (d :: fwd.filter (· != d)) (fresh + 7) k with
                  | none => rw [hk] at hP; cases hP
                  | some rk =>
                    rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                    simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                    have hiNotCD : idxWord ∉ aArg :: D := by
                      intro hmCD
                      rcases List.mem_cons.mp hmCD with rfl | hiD
                      · exact hiNeCur rfl
                      · have hu := (hD idxWord hiD).1
                        simp [Code.usesVar] at hu
                    have hiLt : idxWord < fresh :=
                      Nat.lt_of_le_of_lt
                        (mem_le_maxList (List.mem_cons_of_mem _ List.mem_cons_self)) hMC.2.1
                    have hMap2 : ∃ idxVal, env.lookup? idxWord = some idxVal ∧
                        argVals = [.ptr hO.nextAddr, idxVal] := by
                      obtain ⟨vA, vI, hlA, hlI, rfl⟩ := mapM2_some hm
                      rw [hlCur1] at hlA; cases hlA
                      exact ⟨vI, hlI, rfl⟩
                    obtain ⟨idxVal, hlI1, hArgsEq⟩ := hMap2
                    subst hArgsEq
                    obtain ⟨idx, hltM, rfl, hQ1⟩ :=
                      hS.ugetImm fn hO.nextAddr 1 (elems.map Val.imm) idxVal _ Qmid
                        hfnOr hlH1 hAllE hx
                    obtain ⟨wI, hlIO, hRelI⟩ := envRel_lookup hE hiNotCD hlI1
                    simp only [ValRel] at hRelI; subst hRelI
                    have hIdxN : idx.toNat < n := by
                      simpa [List.length_map, hLen] using hltM
                    have hIdxE : idx.toNat < elems.length := hLen.symm ▸ hIdxN
                    have hElemEq : (elems.map Val.imm)[idx.toNat]'hltM =
                        .imm (elems.getD idx.toNat 0) := by
                      rw [List.getElem_map, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem hIdxE, Option.getD_some]
                    rw [hElemEq] at hQ1
                    have hGetSim := bitpack_get_sim n b hb64 hFit idx.toNat elems hValidA
                    simp only [bitpackIso, hIdxE, hIdxN, ↓reduceIte] at hGetSim
                    let temps := [fresh, fresh + 1, fresh + 2, fresh + 3, fresh + 4, fresh + 5, fresh + 6]
                    refine emitDynamicRead_eval hb hFit hIdxN hCurLt hiLt hlCurO hlIO
                      ⟨envO.bind d (.imm (bitpackGet b (bitpackEncode b elems) idx.toNat)),
                        fun x hxd _ => lookup_bind_ne _ _ _ hxd,
                        by simp,
                        fun e hPres hlDst => ?_⟩
                    rw [hGetSim] at hlDst
                    have hlCurE : e.lookup? aArg = some (.word .i64 (bitpackEncode b elems)) := by
                      rw [hPres aArg (Ne.symm hdNe) (by simp; vomega)]
                      exact hlCurO
                    have hEE : EnvRel (idBelow hO.nextAddr)
                        (aArg :: (temps ++ D.filter (· != d)))
                        (env.bind d (.imm (elems.getD idx.toNat 0))) e := by
                      intro x hx
                      simp only [List.mem_cons, List.mem_append, not_or] at hx
                      by_cases hxd : x = d
                      · subst hxd
                        simp [hlDst, OptValRel, ValRel]
                      · rw [lookup_bind_ne _ _ _ hxd, hPres x hxd hx.2.1]
                        apply hE x
                        simp only [List.mem_cons, not_or]
                        exact ⟨hx.1, fun hmD => hx.2.2 (List.mem_filter.mpr ⟨hmD, bne_iff_ne.mpr hxd⟩)⟩
                    exact ihk _ _ hQ1 rfl hLen hBnd hk
                      (by vomega)
                      (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hUL))
                      (by vomega)
                      (by rw [lookup_bind_ne _ _ _ (Ne.symm hdNe)]; exact hlCur1)
                      hlCurE hEE
                      (packOuterOK_erase_bind hUOK d _)
                      (packOuterNoVar_erase_other hNoCur d)
                      (fwdOK_add_imm hFwd d _)
                      (fun x hm => by
                        rcases List.mem_cons.mp hm with rfl | hrest
                        · have := hMC.1; vomega
                        · have := hFL x (List.mem_filter.mp hrest).1; vomega)
                      (fun hm => by
                        rcases List.mem_cons.mp hm with hEq | hrest
                        · exact hdNe hEq.symm
                        · exact hCurNF (List.mem_filter.mp hrest).1)
                      (fun x hx => by
                        rcases List.mem_append.mp hx with hT | hRestD
                        · have hGt : fresh ≤ x := by
                            simp only [temps, List.mem_cons, List.not_mem_nil, or_false] at hT
                            rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> vomega
                          refine ⟨usesVar_false_of_maxCode_lt (Nat.lt_of_lt_of_le hMC.2.2 hGt),
                            packOuterNoVar_of_outerVarsLe (outerVarsLe_erase d hUL) (by vomega),
                            fun hm => ?_⟩
                          rcases List.mem_cons.mp hm with rfl | hrf
                          · have := hMC.1; vomega
                          · have := hFL x (List.mem_filter.mp hrf).1; vomega
                        · obtain ⟨hxD, hxdB⟩ := List.mem_filter.mp hRestD
                          have hxd : x ≠ d := bne_iff_ne.mp hxdB
                          obtain ⟨hu, hno, hnf⟩ := hD x hxD
                          have hdxF : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxd)
                          simp only [Code.usesVar, Bool.or_eq_false_iff, hdxF,
                            Bool.false_eq_true, ↓reduceIte] at hu
                          exact ⟨hu.2, packOuterNoVar_erase_other hno d,
                            fun hm => by
                              rcases List.mem_cons.mp hm with rfl | hrf
                              · exact hxd rfl
                              · exact hnf (List.mem_filter.mp hrf).1⟩)
                      hJ
      · simp only [hUget, Bool.false_eq_true, ↓reduceIte] at hP
        by_cases hFget : (fn == "lean_native_rt_array_fget_borrowed" ||
            fn == "lean_native_rt_array_fget") = true
        · simp only [hFget, ↓reduceIte] at hP
          have hfnOr : fn = "lean_native_rt_array_fget_borrowed" ∨
              fn = "lean_native_rt_array_fget" := by
            simpa [Bool.or_eq_true, beq_iff_eq] using hFget
          cases ty with
          | scalar _ | unit => simp at hP
          | obj =>
            cases args with
            | nil => simp at hP
            | cons aArg r1 =>
              cases r1 with
              | nil => simp at hP
              | cons idxVar r2 =>
                cases r2 with
                | cons _ _ => simp at hP
                | nil =>
                  dsimp only at hP
                  cases hg : (aArg == cur && idxVar != cur) with
                  | false => rw [hg] at hP; simp at hP
                  | true =>
                    rw [hg] at hP; simp only [↓reduceIte] at hP
                    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hg
                    rcases hg with ⟨rfl, _⟩
                    cases hIdxL : u.lookupImm? idxVar with
                    | none => rw [hIdxL] at hP; simp at hP
                    | some idx =>
                      rw [hIdxL] at hP; dsimp only at hP
                      by_cases hIdxN : idx < n
                      · simp only [hIdxN, ↓reduceIte, bind, Option.bind] at hP
                        cases hk : packRegion n b aArg (u.erase d) jps
                            (d :: fwd.filter (· != d)) (fresh + 5) k with
                        | none => rw [hk] at hP; cases hP
                        | some rk =>
                          rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                          simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                          have hlIdx1 := lookupImm?_ok hUOK hIdxL
                          have hm1 : [aArg, idxVar].mapM env.lookup? =
                              some [.ptr hO.nextAddr, .imm idx] := by simp [hlCur1, hlIdx1]
                          have hArgsEq := Option.some.inj (hm.symm.trans hm1)
                          subst hArgsEq
                          have hIdxE : idx < elems.length := hLen.symm ▸ hIdxN
                          have hElemSome : (elems.map Val.imm)[idx]? = some (.imm (elems.getD idx 0)) := by
                            rw [List.getElem?_map, List.getD_eq_getElem?_getD,
                              List.getElem?_eq_getElem hIdxE]; rfl
                          have hQ1 := hS.fgetImm fn hO.nextAddr 1 (elems.map Val.imm) idx
                            (elems.getD idx 0) _ Qmid hfnOr hlH1 hElemSome hx
                          have hGetSim := bitpack_get_sim n b hb64 hFit idx elems hValidA
                          simp only [bitpackIso, hIdxE, hIdxN, ↓reduceIte] at hGetSim
                          let temps := [fresh, fresh + 1, fresh + 2, fresh + 3, fresh + 4]
                          refine emitConstRead_eval hb hFit hIdxN hCurLt hlCurO
                            (fun e hPres hlDst => ?_)
                          rw [hGetSim] at hlDst
                          have hlCurE : e.lookup? aArg = some (.word .i64 (bitpackEncode b elems)) := by
                            rw [hPres aArg (Ne.symm hdNe) (by simp; vomega)]; exact hlCurO
                          have hEE : EnvRel (idBelow hO.nextAddr)
                              (aArg :: (temps ++ D.filter (· != d)))
                              (env.bind d (.imm (elems.getD idx 0))) e := by
                            intro x hx
                            simp only [List.mem_cons, List.mem_append, not_or] at hx
                            by_cases hxd : x = d
                            · subst hxd; simp [hlDst, OptValRel, ValRel]
                            · rw [lookup_bind_ne _ _ _ hxd, hPres x hxd hx.2.1]
                              apply hE x
                              simp only [List.mem_cons, not_or]
                              exact ⟨hx.1, fun hmD => hx.2.2 (List.mem_filter.mpr ⟨hmD, bne_iff_ne.mpr hxd⟩)⟩
                          exact ihk _ _ hQ1 rfl hLen hBnd hk
                            (by vomega)
                            (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hUL))
                            (by vomega)
                            (by rw [lookup_bind_ne _ _ _ (Ne.symm hdNe)]; exact hlCur1)
                            hlCurE hEE
                            (packOuterOK_erase_bind hUOK d _)
                            (packOuterNoVar_erase_other hNoCur d)
                            (fwdOK_add_imm hFwd d _)
                            (fun x hm => by
                              rcases List.mem_cons.mp hm with rfl | hrest
                              · have := hMC.1; vomega
                              · have := hFL x (List.mem_filter.mp hrest).1; vomega)
                            (fun hm => by
                              rcases List.mem_cons.mp hm with hEq | hrest
                              · exact hdNe hEq.symm
                              · exact hCurNF (List.mem_filter.mp hrest).1)
                            (fun x hx => by
                              rcases List.mem_append.mp hx with hT | hRestD
                              · have hGt : fresh ≤ x := by
                                  simp only [temps, List.mem_cons, List.not_mem_nil, or_false] at hT
                                  rcases hT with rfl | rfl | rfl | rfl | rfl <;> vomega
                                refine ⟨usesVar_false_of_maxCode_lt (Nat.lt_of_lt_of_le hMC.2.2 hGt),
                                  packOuterNoVar_of_outerVarsLe (outerVarsLe_erase d hUL) (by vomega),
                                  fun hm => ?_⟩
                                rcases List.mem_cons.mp hm with rfl | hrf
                                · have := hMC.1; vomega
                                · have := hFL x (List.mem_filter.mp hrf).1; vomega
                              · obtain ⟨hxD, hxdB⟩ := List.mem_filter.mp hRestD
                                have hxd : x ≠ d := bne_iff_ne.mp hxdB
                                obtain ⟨hu, hno, hnf⟩ := hD x hxD
                                have hdxF : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxd)
                                simp only [Code.usesVar, Bool.or_eq_false_iff, hdxF,
                                  Bool.false_eq_true, ↓reduceIte] at hu
                                exact ⟨hu.2, packOuterNoVar_erase_other hno d,
                                  fun hm => by
                                    rcases List.mem_cons.mp hm with rfl | hrf
                                    · exact hxd rfl
                                    · exact hnf (List.mem_filter.mp hrf).1⟩)
                            hJ
                      · simp [hIdxN] at hP
        · simp only [hFget, Bool.false_eq_true, ↓reduceIte] at hP
          by_cases hSize : (fn == "lean_native_rt_array_size") = true
          · simp only [hSize, ↓reduceIte] at hP
            have hfnEq := beq_iff_eq.mp hSize
            cases ty with
            | obj | unit => simp at hP
            | scalar s =>
              cases s <;> try (simp at hP; done)
              cases args with
              | nil => simp at hP
              | cons aArg r1 =>
                cases r1 with
                | cons _ _ => simp at hP
                | nil =>
                  dsimp only at hP
                  cases hg : (aArg == cur) with
                  | false => rw [hg] at hP; simp at hP
                  | true =>
                    rw [hg] at hP; simp only [↓reduceIte, bind, Option.bind] at hP
                    have haEq := beq_iff_eq.mp hg; subst haEq; subst hfnEq
                    cases hk : packRegion n b aArg (u.erase d) jps (fwd.filter (· != d)) fresh k with
                    | none => rw [hk] at hP; cases hP
                    | some rk =>
                      rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                      simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                      have hm1 : [aArg].mapM env.lookup? = some [.ptr hO.nextAddr] := by simp [hlCur1]
                      have hArgsEq := Option.some.inj (hm.symm.trans hm1); subst hArgsEq
                      have hQ1 := hS.arraySize hO.nextAddr 1 (elems.map Val.imm) _ Qmid hlH1 hLenLt63 hx
                      rw [List.length_map, hLen] at hQ1
                      have hEvLitEq : evalLit (.word .usize (BitVec.ofNat 64 n)) =
                          .word .usize (BitVec.ofNat 64 n) := by simp [evalLit, usize_clamp_eq]
                      have hE' := envRel_bind d
                        (valRel_refl_nonptr (evalLit_ne_ptr (.word .usize (BitVec.ofNat 64 n)))) hE
                      have hFiltCons : (aArg :: D).filter (· != d) = aArg :: D.filter (· != d) := by
                        simp [Ne.symm hdNe]
                      rw [hFiltCons, hEvLitEq] at hE'
                      refine .letLit ?_
                      rw [hEvLitEq]
                      refine ihk _ _ hQ1 rfl hLen hBnd hk hCurLt
                        (outerVarsLe_erase d hUL) hMC.2.2
                        (by rw [lookup_bind_ne _ _ _ (Ne.symm hdNe)]; exact hlCur1)
                        (by rw [lookup_bind_ne _ _ _ (Ne.symm hdNe)]; exact hlCurO)
                        hE'
                        (packOuterOK_erase_bind hUOK d _)
                        (packOuterNoVar_erase_other hNoCur d)
                        (fwdOK_filter_bind hFwd d _)
                        (fun x hmF => hFL x (List.mem_filter.mp hmF).1)
                        (fun hmF => hCurNF (List.mem_filter.mp hmF).1)
                        (fun x hx => ?_) hJ
                      obtain ⟨hxD, hxdB⟩ := List.mem_filter.mp hx
                      have hxd : x ≠ d := bne_iff_ne.mp hxdB
                      obtain ⟨hu, hno, hnf⟩ := hD x hxD
                      have hdxF : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxd)
                      simp only [Code.usesVar, Bool.or_eq_false_iff, hdxF,
                        Bool.false_eq_true, ↓reduceIte] at hu
                      exact ⟨hu.2, packOuterNoVar_erase_other hno d,
                        fun hmF => hnf (List.mem_filter.mp hmF).1⟩
          · simp only [hSize, Bool.false_eq_true, ↓reduceIte] at hP
            by_cases hGetSize : (fn == "lean_native_rt_array_get_size") = true
            · simp only [hGetSize, ↓reduceIte] at hP
              have hfnEq := beq_iff_eq.mp hGetSize
              cases ty with
              | scalar _ | unit => simp at hP
              | obj =>
                cases args with
                | nil => simp at hP
                | cons aArg r1 =>
                  cases r1 with
                  | cons _ _ => simp at hP
                  | nil =>
                    dsimp only at hP
                    cases hg : (aArg == cur) with
                    | false => rw [hg] at hP; simp at hP
                    | true =>
                      rw [hg] at hP; simp only [↓reduceIte, bind, Option.bind] at hP
                      have haEq := beq_iff_eq.mp hg; subst haEq; subst hfnEq
                      let u' : PackOuterEnv := { u.erase d with imms := (d, n) :: (u.erase d).imms }
                      cases hk : packRegion n b aArg u' jps (d :: fwd.filter (· != d)) fresh k with
                      | none => rw [hk] at hP; cases hP
                      | some rk =>
                        rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                        simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                        have hm1 : [aArg].mapM env.lookup? = some [.ptr hO.nextAddr] := by simp [hlCur1]
                        have hArgsEq := Option.some.inj (hm.symm.trans hm1); subst hArgsEq
                        have hQ1 := hS.arrayGetSize hO.nextAddr 1 (elems.map Val.imm) _ Qmid
                          hlH1 hLenLt63 hx
                        rw [List.length_map, hLen] at hQ1
                        have hE' := envRel_bind d (valRel_refl_nonptr (evalLit_ne_ptr (.imm n))) hE
                        have hFiltCons : (aArg :: D).filter (· != d) = aArg :: D.filter (· != d) := by
                          simp [Ne.symm hdNe]
                        rw [hFiltCons] at hE'
                        have hU'Eq : u' = u.stepLit d .obj (.imm n) := rfl
                        refine .letLit (ihk _ _ hQ1 rfl hLen hBnd hk hCurLt
                          (hU'Eq ▸ outerVarsLe_stepLit (by vomega) .obj (.imm n) hUL)
                          hMC.2.2
                          (by rw [lookup_bind_ne _ _ _ (Ne.symm hdNe)]; exact hlCur1)
                          (by rw [lookup_bind_ne _ _ _ (Ne.symm hdNe)]; exact hlCurO)
                          hE'
                          (hU'Eq ▸ packOuterOK_stepLit hUOK d .obj (.imm n))
                          (hU'Eq ▸ packOuterNoVar_stepLit (Ne.symm hdNe) .obj (.imm n) hNoCur)
                          (fwdOK_add_imm hFwd d n)
                          (fun x hmF => by
                            rcases List.mem_cons.mp hmF with rfl | hrf
                            · exact hMC.1
                            · exact hFL x (List.mem_filter.mp hrf).1)
                          (fun hmF => by
                            rcases List.mem_cons.mp hmF with hEq | hrf
                            · exact hdNe hEq.symm
                            · exact hCurNF (List.mem_filter.mp hrf).1)
                          (fun x hx => ?_) hJ)
                        obtain ⟨hxD, hxdB⟩ := List.mem_filter.mp hx
                        have hxd : x ≠ d := bne_iff_ne.mp hxdB
                        obtain ⟨hu, hno, hnf⟩ := hD x hxD
                        have hdxF : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxd)
                        simp only [Code.usesVar, Bool.or_eq_false_iff, hdxF,
                          Bool.false_eq_true, ↓reduceIte] at hu
                        exact ⟨hu.2, hU'Eq ▸ packOuterNoVar_stepLit hxd .obj (.imm n) hno,
                          fun hmF => by
                            rcases List.mem_cons.mp hmF with rfl | hrf
                            · exact hxd rfl
                            · exact hnf (List.mem_filter.mp hrf).1⟩
            · simp only [hGetSize, Bool.false_eq_true, ↓reduceIte] at hP
              by_cases hUset : (fn == "lean_native_rt_array_uset") = true
              · simp only [hUset, ↓reduceIte] at hP
                have hfnEq := beq_iff_eq.mp hUset
                cases ty with
                | scalar _ | unit => simp at hP
                | obj =>
                  cases args with
                  | nil => simp at hP
                  | cons aArg r1 =>
                    cases r1 with
                    | nil => simp at hP
                    | cons idxWord r2 =>
                      cases r2 with
                      | nil => simp at hP
                      | cons valVar r3 =>
                        cases r3 with
                        | cons _ _ => simp at hP
                        | nil =>
                          dsimp only at hP
                          cases hg : (aArg == cur && idxWord != cur && valVar != cur && !k.usesVar cur) with
                          | false => rw [hg] at hP; simp at hP
                          | true =>
                            rw [hg] at hP; simp only [↓reduceIte] at hP
                            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hg
                            rcases hg with ⟨⟨⟨rfl, hiNeCur⟩, _⟩, hkNoCur⟩
                            subst hfnEq
                            have hiLt : idxWord < fresh :=
                              Nat.lt_of_le_of_lt
                                (mem_le_maxList (List.mem_cons_of_mem _ List.mem_cons_self)) hMC.2.1
                            have hiNotCD : idxWord ∉ aArg :: D := by
                              intro hmCD
                              rcases List.mem_cons.mp hmCD with rfl | hiD
                              · exact hiNeCur rfl
                              · have hu := (hD idxWord hiD).1
                                simp [Code.usesVar] at hu
                            cases hValImm : u.lookupImm? valVar with
                            | some v =>
                              rw [hValImm] at hP; dsimp only at hP
                              by_cases hvB : v < 2 ^ b
                              · simp only [hvB, ↓reduceIte, bind, Option.bind] at hP
                                cases hk : packRegion n b d (u.erase d) jps
                                    (fwd.filter (· != d)) (fresh + 9) k with
                                | none => rw [hk] at hP; cases hP
                                | some rk =>
                                  rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                                  have hlVal1 := lookupImm?_ok hUOK hValImm
                                  have hMap3 : ∃ idxVal, env.lookup? idxWord = some idxVal ∧
                                      argVals = [.ptr hO.nextAddr, idxVal, .imm v] := by
                                    obtain ⟨vA, vI, vV, hlA, hlI, hlV, rfl⟩ := mapM3_some hm
                                    rw [hlCur1] at hlA; rw [hlVal1] at hlV
                                    cases hlA; cases hlV
                                    exact ⟨vI, hlI, rfl⟩
                                  obtain ⟨idxVal, hlI1, hArgsEq⟩ := hMap3
                                  subst hArgsEq
                                  obtain ⟨idx, rfl, hltM, hQ1⟩ :=
                                    hS.usetExclImm hO.nextAddr (elems.map Val.imm) idxVal v _ Qmid
                                      hlH1 hAllE hx
                                  obtain ⟨wI, hlIO, hRelI⟩ := envRel_lookup hE hiNotCD hlI1
                                  simp only [ValRel] at hRelI; subst hRelI
                                  have hIdxN : idx.toNat < n := by
                                    simpa [List.length_map, hLen] using hltM
                                  rw [freshArr_writeCell_self, ← List.map_set] at hQ1
                                  have hSetSim := (bitpack_set_sim n b hb64 hFit (idx.toNat, v) elems hValidA).2
                                  simp only [bitpackIso, hIdxN, ↓reduceIte, Nat.mod_eq_of_lt hvB] at hSetSim
                                  let temps := [fresh, fresh + 1, fresh + 2, fresh + 3,
                                    fresh + 4, fresh + 5, fresh + 6, fresh + 7, fresh + 8]
                                  refine emitDynamicWriteImm_eval hb hFit hIdxN hvB hCurLt hiLt hlCurO hlIO
                                    (fun e hPres hlDst => ?_)
                                  rw [hSetSim] at hlDst
                                  have hEE : EnvRel (idBelow hO.nextAddr)
                                      (d :: (temps ++ (aArg :: D.filter (· != d))))
                                      (env.bind d (.ptr hO.nextAddr)) e := by
                                    intro x hx
                                    simp only [List.mem_cons, List.mem_append, not_or] at hx
                                    rw [lookup_bind_ne _ _ _ hx.1, hPres x hx.1 hx.2.1]
                                    apply hE x
                                    simp only [List.mem_cons, not_or]
                                    exact ⟨hx.2.2.1,
                                      fun hmD => hx.2.2.2 (List.mem_filter.mpr ⟨hmD, bne_iff_ne.mpr hx.1⟩)⟩
                                  exact ihk _ _ hQ1 rfl (by rw [List.length_set, hLen])
                                    (fun u0 hu0 => by
                                      rcases List.mem_or_eq_of_mem_set hu0 with hm0 | rfl
                                      · exact hBnd u0 hm0
                                      · exact hvB)
                                    hk (by vomega)
                                    (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hUL))
                                    (by vomega)
                                    (by simp) hlDst hEE
                                    (packOuterOK_erase_bind hUOK d _)
                                    (packOuterNoVar_erase_self u d)
                                    (fwdOK_filter_bind hFwd d _)
                                    (fun x hmF => by
                                      have := hFL x (List.mem_filter.mp hmF).1; vomega)
                                    (fun hmF => bne_iff_ne.mp (List.mem_filter.mp hmF).2 rfl)
                                    (fun x hx => by
                                      rcases List.mem_append.mp hx with hT | hRest
                                      · have hGt : fresh ≤ x := by
                                          simp only [temps, List.mem_cons, List.not_mem_nil,
                                            or_false] at hT
                                          rcases hT with rfl | rfl | rfl | rfl | rfl |
                                            rfl | rfl | rfl | rfl <;> vomega
                                        exact ⟨usesVar_false_of_maxCode_lt (Nat.lt_of_lt_of_le hMC.2.2 hGt),
                                          packOuterNoVar_of_outerVarsLe (outerVarsLe_erase d hUL) (by vomega),
                                          fun hmF => by have := hFL x (List.mem_filter.mp hmF).1; vomega⟩
                                      · rcases List.mem_cons.mp hRest with rfl | hRestD
                                        · exact ⟨hkNoCur, packOuterNoVar_erase_other hNoCur d,
                                            fun hmF => hCurNF (List.mem_filter.mp hmF).1⟩
                                        · obtain ⟨hxD, hxdB⟩ := List.mem_filter.mp hRestD
                                          have hxd : x ≠ d := bne_iff_ne.mp hxdB
                                          obtain ⟨hu, hno, hnf⟩ := hD x hxD
                                          have hdxF : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxd)
                                          simp only [Code.usesVar, Bool.or_eq_false_iff, hdxF,
                                            Bool.false_eq_true, ↓reduceIte] at hu
                                          exact ⟨hu.2, packOuterNoVar_erase_other hno d,
                                            fun hmF => hnf (List.mem_filter.mp hmF).1⟩)
                                    hJ
                              · simp [hvB] at hP
                            | none =>
                              rw [hValImm] at hP; dsimp only at hP
                              cases hRaw : u.lookupBoxedBool? valVar with
                              | none => rw [hRaw] at hP; cases hP
                              | some rawBool =>
                                rw [hRaw] at hP
                                simp only [bind, Option.bind] at hP
                                cases hk : packRegion n b d (u.erase d) jps
                                    (fwd.filter (· != d)) (fresh + 11) k with
                                | none => rw [hk] at hP; cases hP
                                | some rk =>
                                  rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                                  obtain ⟨bv, hlRaw1, hcl, hlt2, hlVal1⟩ := lookupBoxedBool?_ok hUOK hRaw
                                  have hvB : bv.toNat < 2 ^ b := by
                                    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
                                    vomega
                                  have hrLt : rawBool < fresh := by
                                    have := lookupBoxedBool?_le hUL hRaw; vomega
                                  have hrNotCD : rawBool ∉ aArg :: D := by
                                    intro hmCD
                                    rcases List.mem_cons.mp hmCD with rfl | hrD
                                    · exact (lookupBoxedBool?_noVar hNoCur hRaw).2 rfl
                                    · exact (lookupBoxedBool?_noVar (hD rawBool hrD).2.1 hRaw).2 rfl
                                  obtain ⟨wR, hlRawO, hRelR⟩ := envRel_lookup hE hrNotCD hlRaw1
                                  simp only [ValRel] at hRelR; subst hRelR
                                  have hMap3 : ∃ idxVal, env.lookup? idxWord = some idxVal ∧
                                      argVals = [.ptr hO.nextAddr, idxVal, .imm bv.toNat] := by
                                    obtain ⟨vA, vI, vV, hlA, hlI, hlV, rfl⟩ := mapM3_some hm
                                    rw [hlCur1] at hlA; rw [hlVal1] at hlV
                                    cases hlA; cases hlV
                                    exact ⟨vI, hlI, rfl⟩
                                  obtain ⟨idxVal, hlI1, hArgsEq⟩ := hMap3
                                  subst hArgsEq
                                  obtain ⟨idx, rfl, hltM, hQ1⟩ :=
                                    hS.usetExclImm hO.nextAddr (elems.map Val.imm) idxVal bv.toNat _ Qmid
                                      hlH1 hAllE hx
                                  obtain ⟨wI, hlIO, hRelI⟩ := envRel_lookup hE hiNotCD hlI1
                                  simp only [ValRel] at hRelI; subst hRelI
                                  have hIdxN : idx.toNat < n := by
                                    simpa [List.length_map, hLen] using hltM
                                  rw [freshArr_writeCell_self, ← List.map_set] at hQ1
                                  have hSetSim :=
                                    (bitpack_set_sim n b hb64 hFit (idx.toNat, bv.toNat) elems hValidA).2
                                  simp only [bitpackIso, hIdxN, ↓reduceIte, Nat.mod_eq_of_lt hvB] at hSetSim
                                  let temps := [fresh, fresh + 1, fresh + 2, fresh + 3, fresh + 4,
                                    fresh + 5, fresh + 6, fresh + 7, fresh + 8, fresh + 9, fresh + 10]
                                  refine emitDynamicWriteBool_eval hb hFit hIdxN hcl hlt2
                                    hCurLt hiLt hrLt hlCurO hlIO hlRawO
                                    (fun e hPres hlDst => ?_)
                                  rw [hSetSim] at hlDst
                                  have hEE : EnvRel (idBelow hO.nextAddr)
                                      (d :: (temps ++ (aArg :: D.filter (· != d))))
                                      (env.bind d (.ptr hO.nextAddr)) e := by
                                    intro x hx
                                    simp only [List.mem_cons, List.mem_append, not_or] at hx
                                    rw [lookup_bind_ne _ _ _ hx.1, hPres x hx.1 hx.2.1]
                                    apply hE x
                                    simp only [List.mem_cons, not_or]
                                    exact ⟨hx.2.2.1,
                                      fun hmD => hx.2.2.2 (List.mem_filter.mpr ⟨hmD, bne_iff_ne.mpr hx.1⟩)⟩
                                  exact ihk _ _ hQ1 rfl (by rw [List.length_set, hLen])
                                    (fun u0 hu0 => by
                                      rcases List.mem_or_eq_of_mem_set hu0 with hm0 | rfl
                                      · exact hBnd u0 hm0
                                      · exact hvB)
                                    hk (by vomega)
                                    (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hUL))
                                    (by vomega)
                                    (by simp) hlDst hEE
                                    (packOuterOK_erase_bind hUOK d _)
                                    (packOuterNoVar_erase_self u d)
                                    (fwdOK_filter_bind hFwd d _)
                                    (fun x hmF => by
                                      have := hFL x (List.mem_filter.mp hmF).1; vomega)
                                    (fun hmF => bne_iff_ne.mp (List.mem_filter.mp hmF).2 rfl)
                                    (fun x hx => by
                                      rcases List.mem_append.mp hx with hT | hRest
                                      · have hGt : fresh ≤ x := by
                                          simp only [temps, List.mem_cons, List.not_mem_nil,
                                            or_false] at hT
                                          rcases hT with rfl | rfl | rfl | rfl | rfl | rfl |
                                            rfl | rfl | rfl | rfl | rfl <;> vomega
                                        exact ⟨usesVar_false_of_maxCode_lt (Nat.lt_of_lt_of_le hMC.2.2 hGt),
                                          packOuterNoVar_of_outerVarsLe (outerVarsLe_erase d hUL) (by vomega),
                                          fun hmF => by have := hFL x (List.mem_filter.mp hmF).1; vomega⟩
                                      · rcases List.mem_cons.mp hRest with rfl | hRestD
                                        · exact ⟨hkNoCur, packOuterNoVar_erase_other hNoCur d,
                                            fun hmF => hCurNF (List.mem_filter.mp hmF).1⟩
                                        · obtain ⟨hxD, hxdB⟩ := List.mem_filter.mp hRestD
                                          have hxd : x ≠ d := bne_iff_ne.mp hxdB
                                          obtain ⟨hu, hno, hnf⟩ := hD x hxD
                                          have hdxF : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxd)
                                          simp only [Code.usesVar, Bool.or_eq_false_iff, hdxF,
                                            Bool.false_eq_true, ↓reduceIte] at hu
                                          exact ⟨hu.2, packOuterNoVar_erase_other hno d,
                                            fun hmF => hnf (List.mem_filter.mp hmF).1⟩)
                                    hJ
              · simp only [hUset, Bool.false_eq_true, ↓reduceIte] at hP
                by_cases hFset : (fn == "lean_native_rt_array_fset") = true
                · simp only [hFset, ↓reduceIte] at hP
                  have hfnEq := beq_iff_eq.mp hFset
                  cases ty with
                  | scalar _ | unit => simp at hP
                  | obj =>
                    cases args with
                    | nil => simp at hP
                    | cons aArg r1 =>
                      cases r1 with
                      | nil => simp at hP
                      | cons idxVar r2 =>
                        cases r2 with
                        | nil => simp at hP
                        | cons valVar r3 =>
                          cases r3 with
                          | cons _ _ => simp at hP
                          | nil =>
                            dsimp only at hP
                            cases hg : (aArg == cur && idxVar != cur && valVar != cur && !k.usesVar cur) with
                            | false => rw [hg] at hP; simp at hP
                            | true =>
                              rw [hg] at hP; simp only [↓reduceIte] at hP
                              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hg
                              rcases hg with ⟨⟨⟨rfl, _⟩, _⟩, hkNoCur⟩
                              subst hfnEq
                              cases hIdxL : u.lookupImm? idxVar with
                              | none => rw [hIdxL] at hP; simp at hP
                              | some idx =>
                                rw [hIdxL] at hP; dsimp only at hP
                                by_cases hIdxN : idx < n
                                · simp only [hIdxN, ↓reduceIte] at hP
                                  have hlIdx1 := lookupImm?_ok hUOK hIdxL
                                  cases hValImm : u.lookupImm? valVar with
                                  | some v =>
                                    rw [hValImm] at hP; dsimp only at hP
                                    by_cases hvB : v < 2 ^ b
                                    · simp only [hvB, ↓reduceIte, bind, Option.bind] at hP
                                      cases hk : packRegion n b d (u.erase d) jps
                                          (fwd.filter (· != d)) (fresh + 3) k with
                                      | none => rw [hk] at hP; cases hP
                                      | some rk =>
                                        rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                                        have hlVal1 := lookupImm?_ok hUOK hValImm
                                        have hm1 : [aArg, idxVar, valVar].mapM env.lookup? =
                                            some [.ptr hO.nextAddr, .imm idx, .imm v] := by
                                          simp [hlCur1, hlIdx1, hlVal1]
                                        have hArgsEq := Option.some.inj (hm.symm.trans hm1); subst hArgsEq
                                        have hOldElem : (elems.map Val.imm)[idx]? =
                                            some (.imm (elems.getD idx 0)) := by
                                          rw [List.getElem?_map, List.getD_eq_getElem?_getD,
                                            List.getElem?_eq_getElem (hLen.symm ▸ hIdxN)]; rfl
                                        obtain ⟨_, hQ1⟩ := hS.fsetExcl hO.nextAddr (elems.map Val.imm)
                                          idx (elems.getD idx 0) v _ Qmid hlH1 hOldElem hx
                                        rw [freshArr_writeCell_self, ← List.map_set] at hQ1
                                        have hSetSim := (bitpack_set_sim n b hb64 hFit (idx, v) elems hValidA).2
                                        simp only [bitpackIso, hIdxN, ↓reduceIte, Nat.mod_eq_of_lt hvB] at hSetSim
                                        let temps := [fresh, fresh + 1, fresh + 2]
                                        refine emitConstWriteImmSSA_eval hb hvB hCurLt hlCurO
                                          (fun e hPres hlDst => ?_)
                                        rw [hSetSim] at hlDst
                                        have hEE : EnvRel (idBelow hO.nextAddr)
                                            (d :: (temps ++ (aArg :: D.filter (· != d))))
                                            (env.bind d (.ptr hO.nextAddr)) e := by
                                          intro x hx
                                          simp only [List.mem_cons, List.mem_append, not_or] at hx
                                          rw [lookup_bind_ne _ _ _ hx.1, hPres x hx.1 hx.2.1]
                                          apply hE x
                                          simp only [List.mem_cons, not_or]
                                          exact ⟨hx.2.2.1,
                                            fun hmD => hx.2.2.2 (List.mem_filter.mpr ⟨hmD, bne_iff_ne.mpr hx.1⟩)⟩
                                        exact ihk _ _ hQ1 rfl (by rw [List.length_set, hLen])
                                          (fun u0 hu0 => by
                                            rcases List.mem_or_eq_of_mem_set hu0 with hm0 | rfl
                                            · exact hBnd u0 hm0
                                            · exact hvB)
                                          hk (by vomega)
                                          (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hUL))
                                          (by vomega)
                                          (by simp) hlDst hEE
                                          (packOuterOK_erase_bind hUOK d _)
                                          (packOuterNoVar_erase_self u d)
                                          (fwdOK_filter_bind hFwd d _)
                                          (fun x hmF => by
                                            have := hFL x (List.mem_filter.mp hmF).1; vomega)
                                          (fun hmF => bne_iff_ne.mp (List.mem_filter.mp hmF).2 rfl)
                                          (fun x hx => by
                                            rcases List.mem_append.mp hx with hT | hRest
                                            · have hGt : fresh ≤ x := by
                                                simp only [temps, List.mem_cons, List.not_mem_nil,
                                                  or_false] at hT
                                                rcases hT with rfl | rfl | rfl <;> vomega
                                              exact ⟨usesVar_false_of_maxCode_lt (Nat.lt_of_lt_of_le hMC.2.2 hGt),
                                                packOuterNoVar_of_outerVarsLe (outerVarsLe_erase d hUL) (by vomega),
                                                fun hmF => by have := hFL x (List.mem_filter.mp hmF).1; vomega⟩
                                            · rcases List.mem_cons.mp hRest with rfl | hRestD
                                              · exact ⟨hkNoCur, packOuterNoVar_erase_other hNoCur d,
                                                  fun hmF => hCurNF (List.mem_filter.mp hmF).1⟩
                                              · obtain ⟨hxD, hxdB⟩ := List.mem_filter.mp hRestD
                                                have hxd : x ≠ d := bne_iff_ne.mp hxdB
                                                obtain ⟨hu, hno, hnf⟩ := hD x hxD
                                                have hdxF : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxd)
                                                simp only [Code.usesVar, Bool.or_eq_false_iff, hdxF,
                                                  Bool.false_eq_true, ↓reduceIte] at hu
                                                exact ⟨hu.2, packOuterNoVar_erase_other hno d,
                                                  fun hmF => hnf (List.mem_filter.mp hmF).1⟩)
                                          hJ
                                    · simp [hvB] at hP
                                  | none =>
                                    rw [hValImm] at hP; dsimp only at hP
                                    cases hRaw : u.lookupBoxedBool? valVar with
                                    | none => rw [hRaw] at hP; cases hP
                                    | some rawBool =>
                                      rw [hRaw] at hP
                                      simp only [bind, Option.bind] at hP
                                      cases hk : packRegion n b d (u.erase d) jps
                                          (fwd.filter (· != d)) (fresh + 7) k with
                                      | none => rw [hk] at hP; cases hP
                                      | some rk =>
                                        rw [hk] at hP; obtain ⟨k', f'⟩ := rk
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
                                        obtain ⟨bv, hlRaw1, hcl, hlt2, hlVal1⟩ := lookupBoxedBool?_ok hUOK hRaw
                                        have hvB : bv.toNat < 2 ^ b := by
                                          have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
                                          vomega
                                        have hrLt : rawBool < fresh := by
                                          have := lookupBoxedBool?_le hUL hRaw; vomega
                                        have hrNotCD : rawBool ∉ aArg :: D := by
                                          intro hmCD
                                          rcases List.mem_cons.mp hmCD with rfl | hrD
                                          · exact (lookupBoxedBool?_noVar hNoCur hRaw).2 rfl
                                          · exact (lookupBoxedBool?_noVar (hD rawBool hrD).2.1 hRaw).2 rfl
                                        obtain ⟨wR, hlRawO, hRelR⟩ := envRel_lookup hE hrNotCD hlRaw1
                                        simp only [ValRel] at hRelR; subst hRelR
                                        have hm1 : [aArg, idxVar, valVar].mapM env.lookup? =
                                            some [.ptr hO.nextAddr, .imm idx, .imm bv.toNat] := by
                                          simp [hlCur1, hlIdx1, hlVal1]
                                        have hArgsEq := Option.some.inj (hm.symm.trans hm1); subst hArgsEq
                                        have hOldElem : (elems.map Val.imm)[idx]? =
                                            some (.imm (elems.getD idx 0)) := by
                                          rw [List.getElem?_map, List.getD_eq_getElem?_getD,
                                            List.getElem?_eq_getElem (hLen.symm ▸ hIdxN)]; rfl
                                        obtain ⟨_, hQ1⟩ := hS.fsetExcl hO.nextAddr (elems.map Val.imm)
                                          idx (elems.getD idx 0) bv.toNat _ Qmid hlH1 hOldElem hx
                                        rw [freshArr_writeCell_self, ← List.map_set] at hQ1
                                        have hSetSim :=
                                          (bitpack_set_sim n b hb64 hFit (idx, bv.toNat) elems hValidA).2
                                        simp only [bitpackIso, hIdxN, ↓reduceIte, Nat.mod_eq_of_lt hvB] at hSetSim
                                        let temps := [fresh, fresh + 1, fresh + 2, fresh + 3,
                                          fresh + 4, fresh + 5, fresh + 6]
                                        refine emitConstWriteBool_eval hb hFit hIdxN hcl hlt2
                                          hCurLt hrLt hlCurO hlRawO
                                          (fun e hPres hlDst => ?_)
                                        rw [hSetSim] at hlDst
                                        have hEE : EnvRel (idBelow hO.nextAddr)
                                            (d :: (temps ++ (aArg :: D.filter (· != d))))
                                            (env.bind d (.ptr hO.nextAddr)) e := by
                                          intro x hx
                                          simp only [List.mem_cons, List.mem_append, not_or] at hx
                                          rw [lookup_bind_ne _ _ _ hx.1, hPres x hx.1 hx.2.1]
                                          apply hE x
                                          simp only [List.mem_cons, not_or]
                                          exact ⟨hx.2.2.1,
                                            fun hmD => hx.2.2.2 (List.mem_filter.mpr ⟨hmD, bne_iff_ne.mpr hx.1⟩)⟩
                                        exact ihk _ _ hQ1 rfl (by rw [List.length_set, hLen])
                                          (fun u0 hu0 => by
                                            rcases List.mem_or_eq_of_mem_set hu0 with hm0 | rfl
                                            · exact hBnd u0 hm0
                                            · exact hvB)
                                          hk (by vomega)
                                          (outerVarsLe_mono (by vomega) (outerVarsLe_erase d hUL))
                                          (by vomega)
                                          (by simp) hlDst hEE
                                          (packOuterOK_erase_bind hUOK d _)
                                          (packOuterNoVar_erase_self u d)
                                          (fwdOK_filter_bind hFwd d _)
                                          (fun x hmF => by
                                            have := hFL x (List.mem_filter.mp hmF).1; vomega)
                                          (fun hmF => bne_iff_ne.mp (List.mem_filter.mp hmF).2 rfl)
                                          (fun x hx => by
                                            rcases List.mem_append.mp hx with hT | hRest
                                            · have hGt : fresh ≤ x := by
                                                simp only [temps, List.mem_cons, List.not_mem_nil,
                                                  or_false] at hT
                                                rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> vomega
                                              exact ⟨usesVar_false_of_maxCode_lt (Nat.lt_of_lt_of_le hMC.2.2 hGt),
                                                packOuterNoVar_of_outerVarsLe (outerVarsLe_erase d hUL) (by vomega),
                                                fun hmF => by have := hFL x (List.mem_filter.mp hmF).1; vomega⟩
                                            · rcases List.mem_cons.mp hRest with rfl | hRestD
                                              · exact ⟨hkNoCur, packOuterNoVar_erase_other hNoCur d,
                                                  fun hmF => hCurNF (List.mem_filter.mp hmF).1⟩
                                              · obtain ⟨hxD, hxdB⟩ := List.mem_filter.mp hRestD
                                                have hxd : x ≠ d := bne_iff_ne.mp hxdB
                                                obtain ⟨hu, hno, hnf⟩ := hD x hxD
                                                have hdxF : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxd)
                                                simp only [Code.usesVar, Bool.or_eq_false_iff, hdxF,
                                                  Bool.false_eq_true, ↓reduceIte] at hu
                                                exact ⟨hu.2, packOuterNoVar_erase_other hno d,
                                                  fun hmF => hnf (List.mem_filter.mp hmF).1⟩)
                                          hJ
                                · simp [hIdxN] at hP
                · simp [hFset] at hP
  | @jp env jpsR h id params body k Q _ ih =>
    intro elems cur u jps fwd fresh f1 c' envO jpsO D
      hh1 hLen hBnd hP hCurLt hUL hMC hlCur1 hlCurO hE hUOK hNoCur hFwd hFL hCurNF hD hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [packRegion, bind, Option.bind] at hP
    let jps1Meta := jps.filter (·.1 != id)
    have hIdNotJps1 : id ∉ jps1Meta.map Prod.fst := by
      intro hm
      obtain ⟨pair, hp, hEq⟩ := List.mem_map.mp hm
      exact bne_iff_ne.mp (List.mem_filter.mp hp).2 hEq
    have hJ1 := packJpsEnv_filter_id id hJ
    have hNeFilt : ∀ e ∈ jpsR.filter (·.id != id), e.id ≠ id :=
      fun _ he => bne_iff_ne.mp (List.mem_filter.mp he).2
    cases hSlot : findJpSlot? id cur k with
    | some slotIdx =>
      rw [hSlot] at hP
      dsimp only at hP
      cases hParam : params[slotIdx]? with
      | none => rw [hParam] at hP; cases hP
      | some p =>
        rw [hParam] at hP; dsimp only at hP
        cases hg : (p.ty == .obj && (params.filter (·.id == p.id)).length == 1 &&
            (params.any (·.id == cur) || !body.usesVar cur)) with
        | false => rw [hg] at hP; simp at hP
        | true =>
          rw [hg] at hP; simp only [↓reduceIte] at hP
          simp only [Bool.and_eq_true] at hg
          obtain ⟨⟨_, hUniqB⟩, hCurBody⟩ := hg
          have hUniq : (params.filter (·.id == p.id)).length = 1 := beq_iff_eq.mp hUniqB
          let pIds := params.map (·.id)
          let uBody := pIds.foldl PackOuterEnv.erase u
          let fwdBody := fwd.filter (!pIds.contains ·)
          let jps' := (id, slotIdx) :: jps1Meta
          cases h1 : packRegion n b p.id uBody jps' fwdBody fresh body with
          | none => rw [h1] at hP; cases hP
          | some r1 =>
            rw [h1] at hP; obtain ⟨body', fm⟩ := r1
            dsimp only at hP
            cases h2 : packRegion n b cur u jps' fwd fm k with
            | none => rw [h2] at hP; cases hP
            | some r2 =>
              rw [h2] at hP; obtain ⟨k', f2⟩ := r2
              simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
              have hpMem : p ∈ params := List.mem_of_getElem? hParam
              have hpIdMem : p.id ∈ pIds := List.mem_map_of_mem hpMem
              have hpIdLt : p.id < fresh :=
                Nat.lt_of_le_of_lt (mem_le_maxList hpIdMem) hMC.1
              obtain ⟨hle1, _⟩ := packRegion_max_fresh h1 hpIdLt
                (outerVarsLe_foldl_erase pIds hUL) hMC.2.1
              have hJWeak := packJpsEnv_weaken_cons id slotIdx hIdNotJps1 hNeFilt hJ1
              have hJNext : PackJpsEnv n b hO jps'
                  (.mk id params env jpsR body :: jpsR.filter (·.id != id))
                  (.mk id (params.set slotIdx { p with ty := .scalar .i64 }) envO jpsO body' ::
                    jpsO.filter (·.id != id)) :=
                packJpsEnv_keepPacked
                  (by simp [jps'])
                  hIdNotJps1 hParam hUniq h1 hpIdLt
                  (outerVarsLe_foldl_erase pIds hUL) hMC.2.1 hE hUOK
                  (fun x hfx => by
                    obtain ⟨hf1, hnb⟩ := List.mem_filter.mp hfx
                    exact ⟨fun hm => (by rw [List.contains_iff_mem.mpr hm] at hnb; cases hnb),
                      hFL x hf1, hFwd x hf1⟩)
                  (fun hfp => by
                    have hnb := (List.mem_filter.mp hfp).2
                    rw [List.contains_iff_mem.mpr hpIdMem] at hnb; cases hnb)
                  (fun x hx => by
                    obtain ⟨hxCD, hnb⟩ := List.mem_filter.mp hx
                    have hAnyF : params.any (·.id == x) = false := by
                      rw [List.any_eq_false]
                      intro q hq heq
                      have hm : x ∈ pIds := (beq_iff_eq.mp heq) ▸ List.mem_map_of_mem hq
                      rw [List.contains_iff_mem.mpr hm] at hnb; cases hnb
                    rcases List.mem_cons.mp hxCD with rfl | hxD
                    · simp only [hAnyF, Bool.false_or, Bool.not_eq_true'] at hCurBody
                      exact ⟨hCurBody, packOuterNoVar_foldl_erase_other pIds hNoCur,
                        fun hm => hCurNF (List.mem_filter.mp hm).1⟩
                    · obtain ⟨hu, hno, hnf⟩ := hD x hxD
                      simp only [Code.usesVar, hAnyF, Bool.false_eq_true, ↓reduceIte,
                        Bool.or_eq_false_iff] at hu
                      exact ⟨hu.1, packOuterNoVar_foldl_erase_other pIds hno,
                        fun hm => hnf (List.mem_filter.mp hm).1⟩)
                  hJ1
                  hJWeak
              have hFPos : 0 < fresh := Nat.lt_of_le_of_lt (Nat.zero_le _) hCurLt
              refine .jp (ih hh1 hLen hBnd h2
                (Nat.lt_of_lt_of_le hCurLt hle1)
                (outerVarsLe_mono (by vomega) hUL)
                (Nat.lt_of_lt_of_le hMC.2.2 hle1)
                hlCur1 hlCurO hE hUOK hNoCur hFwd
                (fun x hm => Nat.lt_of_lt_of_le (hFL x hm) hle1)
                hCurNF
                (fun x hxD => ?_) hJNext)
              obtain ⟨hu, hno, hnf⟩ := hD x hxD
              simp only [Code.usesVar, Bool.or_eq_false_iff] at hu
              exact ⟨hu.2, hno, hnf⟩
    | none =>
      rw [hSlot] at hP; dsimp only at hP
      cases hg : (!body.usesVar cur && !jumpsToAny (jps1Meta.map Prod.fst) body) with
      | false => rw [hg] at hP; simp at hP
      | true =>
        rw [hg] at hP; simp only [↓reduceIte] at hP
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
        cases hk : packRegion n b cur u jps1Meta fwd fresh k with
        | none => rw [hk] at hP; cases hP
        | some rk =>
          rw [hk] at hP; obtain ⟨k', f2⟩ := rk
          simp only [Option.some.injEq, Prod.mk.injEq] at hP; obtain ⟨rfl, rfl⟩ := hP
          have hMapFiltEq : (jps.map Prod.fst).filter (· != id) = jps1Meta.map Prod.fst :=
            filter_map_fst_ne id jps
          have hUnp1 := packJpsEnv_to_unpacked hJ1
          rw [← hMapFiltEq] at hUnp1
          have hSelf : UnpackedJPRel (idBelow hO.nextAddr)
              (.mk id params env jpsR body) (.mk id params envO jpsO body) :=
            unpackedJPRel_mk (bad := jps.map Prod.fst) hE
              (fun x hx hnb => by
                rcases List.mem_cons.mp hx with rfl | hxD
                · exact hg.1
                · have hu := (hD x hxD).1
                  have hAnyF : params.any (·.id == x) = false := by
                    rw [List.any_eq_false]
                    intro q hq heq
                    have hm : x ∈ params.map (·.id) := (beq_iff_eq.mp heq) ▸ List.mem_map_of_mem hq
                    rw [List.contains_iff_mem.mpr hm] at hnb; cases hnb
                  simp only [Code.usesVar, hAnyF, Bool.false_eq_true, ↓reduceIte,
                    Bool.or_eq_false_iff] at hu
                  exact hu.1)
              (by rw [hMapFiltEq]; exact hg.2)
              hUnp1
          have hJNext : PackJpsEnv n b hO jps1Meta
              (.mk id params env jpsR body :: jpsR.filter (·.id != id))
              (.mk id params envO jpsO body :: jpsO.filter (·.id != id)) :=
            packJpsEnv_keepUnpacked hIdNotJps1 hSelf hJ1
          refine .jp (ih hh1 hLen hBnd hk hCurLt hUL hMC.2.2 hlCur1 hlCurO hE hUOK hNoCur hFwd
            hFL hCurNF (fun x hxD => ?_) hJNext)
          obtain ⟨hu, hno, hnf⟩ := hD x hxD
          simp only [Code.usesVar, Bool.or_eq_false_iff] at hu
          exact ⟨hu.2, hno, hnf⟩
  | @jmp env jpsR h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro elems cur u jps fwd fresh f1 c' envO jpsO D
      hh1 hLen hBnd hP _ _ _ hlCur1 hlCurO hE _ _ _ _ _ hD hJ
    simp only [packRegion] at hP
    cases hFind : jps.find? (·.1 == id) with
    | none => rw [hFind] at hP; simp at hP
    | some pair =>
      rw [hFind] at hP
      have hPairEq := find_pair_fst_eq hFind
      obtain ⟨jid, slotIdx⟩ := pair
      injection hPairEq with hjidEq _
      subst jid
      dsimp only at hP
      cases hUniqArg : findUniqueArgIdx? cur args with
      | none => rw [hUniqArg] at hP; simp at hP
      | some sIdx =>
        rw [hUniqArg] at hP
        by_cases hsEq : (some sIdx == some slotIdx) = true
        · simp only [hsEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          have hsIdxEq : sIdx = slotIdx := Option.some.inj (beq_iff_eq.mp hsEq)
          subst sIdx
          obtain ⟨hSlotLtA, hArgSlot, hArgOther⟩ := findUniqueArgIdx?_spec hUniqArg
          obtain ⟨p, capO, cjO, body', curCap, uCap, jpsInner, fwdBody, fBody, f1B, DCap,
            hfO, hNI, hp, hUniqP, hPackB, hpLt, hUB, hMB, hEC, hUC, hFB, hpNF, hDB, hCj⟩ :=
            packJpsEnv_find_packed hFind hJ hf
          have hArgsNotD : ∀ y ∈ args, y ∉ D := fun y hy hyD => by
            have hu := (hD y hyD).1
            simp [Code.usesVar, hy] at hu
          obtain ⟨argValsO, hmO, hLenVO, _, hSlotR, hSlotO, hOtherVO⟩ :=
            mapM_packed_arg hE hlCur1 hlCurO hSlotLtA hArgSlot hArgOther hm hArgsNotD
          obtain ⟨envO', hbO, hlPidR, hlPidO, hEBody⟩ :=
            bindParamList_packed_step hp rfl hUniqP hLenVO hSlotR hSlotO hOtherVO hEC hb
          have hSameUnbound : ∀ x, x ∉ params.map (·.id) → env'.lookup? x = capEnv.lookup? x :=
            fun x hnx => bindParamList_unchanged_not_mem hnx hb
          have hUBodyOK : PackOuterOK ((params.map (·.id)).foldl PackOuterEnv.erase uCap) env' :=
            packOuterOK_erase_unchanged (params.map (·.id)) hUC hSameUnbound
          have hFwdBodyOK : FwdOK fwdBody env' := by
            intro x hfx
            obtain ⟨hnx, _, m, hlm⟩ := hFB x hfx
            exact ⟨m, by rw [hSameUnbound x hnx]; exact hlm⟩
          have hNeFiltCj : ∀ e ∈ capJps.filter (·.id != id), e.id ≠ id :=
            fun _ he => bne_iff_ne.mp (List.mem_filter.mp he).2
          have hCjWeak := packJpsEnv_weaken_cons id slotIdx hNI hNeFiltCj hCj
          have hJBody : PackJpsEnv n b hO ((id, slotIdx) :: jpsInner)
              (.mk id params capEnv capJps body :: capJps.filter (·.id != id))
              (.mk id (params.set slotIdx { p with ty := .scalar .i64 }) capO cjO body' ::
                cjO.filter (·.id != id)) :=
            packJpsEnv_keepPacked (by simp)
              hNI hp hUniqP hPackB hpLt hUB hMB hEC hUC hFB hpNF hDB hCj hCjWeak
          exact .jmp hmO hfO hbO
            (ih hh1 hLen hBnd hPackB hpLt hUB hMB hlPidR hlPidO hEBody hUBodyOK
              (packOuterNoVar_foldl_erase_mem uCap (List.mem_map_of_mem (List.mem_of_getElem? hp)))
              hFwdBodyOK
              (fun x hfx => (hFB x hfx).2.1)
              hpNF
              hDB
              hJBody)
        · simp [hsEq] at hP

/-! ## 6. `rewrite_sim`, `PassSound`, `PassContract`, Cyclic-`.jp` Witness & Mutant Rejection -/

theorem tryWidths_valid {n v0 : Nat} {dst : VarId} {u : PackOuterEnv}
    {fresh f2 : VarId} {k packedCode : Code} :
    ∀ {bs : List Nat},
      (∀ b ∈ bs, ValidWidth b) →
      tryWidths n v0 dst u fresh k bs = .ok (packedCode, f2) →
      ∃ b kPacked,
        ValidWidth b ∧ v0 < 2 ^ b ∧ n * b ≤ 64 ∧
        packRegion n b dst (u.erase dst) [] [] fresh k = some (kPacked, f2) ∧
        packedCode = .letLit dst (.scalar .i64)
          (.word .i64 (bitpackEncode b (List.replicate n v0))) kPacked
  | [], _, h => by unfold tryWidths at h; split at h <;> cases h
  | b :: bs, hW, h => by
    unfold tryWidths at h
    dsimp only at h
    by_cases hFitB : (decide (v0 < 2 ^ b) && decide (n * b ≤ 64)) = true
    · simp only [hFitB, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hFitB
      cases hp : packRegion n b dst (u.erase dst) [] [] fresh k with
      | some res =>
        rw [hp] at h
        obtain ⟨kPacked, fresh'⟩ := res
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨b, kPacked, hW b List.mem_cons_self, hFitB.1, hFitB.2, hp, rfl⟩
      | none =>
        rw [hp] at h; dsimp only at h
        cases hRec : tryWidths n v0 dst u fresh k bs with
        | error _ => rw [hRec] at h; cases h
        | ok res =>
          rw [hRec] at h; simp only [Except.ok.injEq] at h; subst h
          exact tryWidths_valid (fun x hx => hW x (List.mem_cons_of_mem _ hx)) hRec
    · simp only [hFitB, Bool.false_eq_true, ↓reduceIte] at h
      exact tryWidths_valid (fun x hx => hW x (List.mem_cons_of_mem _ hx)) h

private theorem candidateWidths_valid : ∀ b ∈ candidateWidths, ValidWidth b := by
  intro b hb
  simp only [candidateWidths, List.mem_cons, List.not_mem_nil, or_false] at hb
  exact hb

mutual
def BJPRel (ρ : AMap) : JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO =>
    i = i' ∧ ps = ps' ∧ EnvRel ρ [] capR capO ∧
    BJpsRel ρ cjR cjO ∧
    ∃ uJ fJ,
      0 < fJ ∧
      OuterVarsLe (fJ - 1) uJ ∧
      maxCode bR < fJ ∧
      PackOuterOK uJ capR ∧
      (∀ y ∈ ps.map (·.id), PackOuterNoVar uJ y) ∧
      bO = (rewrite uJ fJ bR).1

def BJpsRel (ρ : AMap) : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => BJPRel ρ a b ∧ BJpsRel ρ r s
  | _, _ => False
end

mutual
theorem bjpRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {a b : JPEntry}, BJPRel ρ a b → BJPRel ρ' a b
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [BJPRel] at h ⊢
    obtain ⟨h1, h2, hE, hJ, hU⟩ := h
    exact ⟨h1, h2, envRel_mono he (fun _ hm => hm) hE, bjpsRel_mono he hJ, hU⟩

theorem bjpsRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {l1 l2 : List JPEntry}, BJpsRel ρ l1 l2 → BJpsRel ρ' l1 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨bjpRel_mono he h.1, bjpsRel_mono he h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

mutual
theorem bjpRel_self_rjp {N : Nat} {ρ : AMap} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {a b : JPEntry}, BJPRel ρ a b → RJPRel (idBelow N) b b
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [BJPRel] at h
    obtain ⟨_, _, hE, hJ, _⟩ := h
    exact ⟨rfl, rfl, rfl, bjpsRel_self_rjp hb hJ, [], envRel_bound_self hb hE,
      fun _ hx => absurd hx List.not_mem_nil⟩

theorem bjpsRel_self_rjp {N : Nat} {ρ : AMap} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {l1 l2 : List JPEntry}, BJpsRel ρ l1 l2 → RJpsRel (idBelow N) l2 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨bjpRel_self_rjp hb h.1, bjpsRel_self_rjp hb h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

theorem bjpRel_id {ρ : AMap} : ∀ {a b : JPEntry}, BJPRel ρ a b → a.id = b.id
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by simp only [BJPRel] at h; simp [JPEntry.id, h.1]

theorem bjpsRel_filter {ρ : AMap} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry}, BJpsRel ρ l1 l2 →
      BJpsRel ρ (l1.filter (·.id != id)) (l2.filter (·.id != id))
  | [], [], _ => trivial
  | a :: r, b :: s, h => by
    have hid := bjpRel_id h.1
    simp only [List.filter_cons, hid]
    split
    · exact ⟨h.1, bjpsRel_filter id h.2⟩
    · exact bjpsRel_filter id h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem bjpsRel_find {ρ : AMap} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry} {e1 : JPEntry}, BJpsRel ρ l1 l2 →
      l1.find? (·.id == id) = some e1 →
      ∃ e2, l2.find? (·.id == id) = some e2 ∧ BJPRel ρ e1 e2
  | [], _, _, _, h => by simp at h
  | a :: r, b :: s, e1, hR, h => by
    have hid := bjpRel_id hR.1
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← hid]
    split at h
    · cases h; exact ⟨b, rfl, hR.1⟩
    · exact bjpsRel_find id hR.2 h
  | _ :: _, [], _, hR, _ => hR.elim

theorem samePat_rewriteAlt (u : PackOuterEnv) (fresh : VarId) :
    ∀ a : Alt Code, SamePat a (rewriteAlt u fresh a).1
  | .ctorAlt _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | .litAlt _ _ => rfl

theorem altsRel_rewriteAlts (u : PackOuterEnv) :
    ∀ (alts : List (Alt Code)) (fresh : VarId),
      0 < fresh → OuterVarsLe (fresh - 1) u → maxCodeAlts alts < fresh →
      AltsRel
        (fun a a' => a ∈ alts ∧ ∃ fA, fresh ≤ fA ∧ a' = (rewriteAlt u fA a).1)
        alts (rewriteAlts u fresh alts).1
  | [], _, _, _, _ => trivial
  | a :: rest, fresh, hPos, hU, hC => by
    simp only [maxCodeAlts, Nat.max_lt] at hC
    simp only [rewriteAlts]
    obtain ⟨hle1, _⟩ := rewriteAlt_max_fresh a hPos hU hC.1
    have hSub := altsRel_rewriteAlts u rest (rewriteAlt u fresh a).2
      (Nat.lt_of_lt_of_le hPos hle1)
      (outerVarsLe_mono (by vomega) hU) (Nat.lt_of_lt_of_le hC.2 hle1)
    exact ⟨samePat_rewriteAlt u fresh a, ⟨List.mem_cons_self, fresh, Nat.le_refl _, rfl⟩,
      altsRel_mono (fun _ _ ⟨hbMem, fA, hleA, hEqB⟩ =>
        ⟨List.mem_cons_of_mem _ hbMem, fA, Nat.le_trans hle1 hleA, hEqB⟩) hSub⟩

theorem rewrite_sim {n₀ : Nat} {progR progO : ProgEnv}
    (hClear : shimsClear progR.decls = true)
    (hDecls : progO.decls = progR.decls.map (runDecl true))
    (hExtEq : progO.extCall = progR.extCall)
    (hX : ExtRename n₀ progO)
    (hS : ArrayShimSpec progR.extCall)
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval progR envR jpsR hR c Q) :
    ∀ (u : PackOuterEnv) (fresh : VarId) (ρ : AMap) (envO : VarEnv) (jpsO : JPEnv) (hO : Heap),
      0 < fresh →
      OuterVarsLe (fresh - 1) u →
      maxCode c < fresh →
      HeapRel n₀ ρ hR hO →
      EnvRel ρ [] envR envO →
      PackOuterOK u envR →
      BJpsRel ρ jpsR jpsO →
      OmniEval progO envO jpsO hO (rewrite u fresh c).1 (Lift n₀ ρ Q) := by
  have hSO : ArrayShimSpec progO.extCall := hExtEq ▸ hS
  have hNoShimsO : ∀ fn ∈ bitpackSyms, progO.decls.find? (·.name == fn) = none := by
    intro fn hmem
    rw [hDecls]
    exact find_decls_map_none true (shimsClear_bitpack_none hClear hmem)
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    intro u fresh ρ envO jpsO hO _ _ _ H hE _ _
    simp only [rewrite]
    obtain ⟨w, hlw, hv⟩ := envRel_lookup hE List.not_mem_nil hl
    exact .ret hlw ((valWellFormed_rel H hv).trans hw) ⟨ρ, aext_refl ρ, v, h, hq, hv, H⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [rewrite]
    exact .letLit (ih (u.stepLit dst ty lit) fresh ρ _ jpsO hO hPos
      (outerVarsLe_stepLit (by vomega) ty lit hUL) hMC.2 H
      (envRel_bind dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE)
      (packOuterOK_stepLit hUOK dst ty lit) hJ)
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [rewrite]
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    obtain ⟨w, he', hv⟩ := evalPrimOp_rel H hvs he
    exact .letOp hm' he' (ih (u.stepOp dst ty op args) fresh ρ _ jpsO hO hPos
      (outerVarsLe_stepOp (by vomega) ty op args (by vomega) hUL) hMC.2.2 H
      (envRel_bind dst hv hE) (packOuterOK_stepOp hUOK hm he) hJ)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hs ha _ ih =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [rewrite]
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    have hs' := scalars_rel hE (fun _ _ => List.not_mem_nil) hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapAlloc_rel' H hvs ha
    exact .alloc hm' hs' ha' (OmniEval.mono
      (ih (u.erase dst) fresh ρ' _ jpsO hO' hPos (outerVarsLe_erase dst hUL) hMC.2.2.2 H'
        (envRel_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
        (packOuterOK_erase_bind hUOK dst v) (bjpsRel_mono hext hJ))
      (fun _ _ hq => lift_mono hext hq))
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hs ha _ ih =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [rewrite]
    obtain ⟨sw, hsl', hsv⟩ := envRel_lookup hE List.not_mem_nil hsl
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    have hs' := scalars_rel hE (fun _ _ => List.not_mem_nil) hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapReuse_rel H hsv hvs ha
    exact .reuse hsl' hm' hs' ha' (OmniEval.mono
      (ih (u.erase dst) fresh ρ' _ jpsO hO' hPos (outerVarsLe_erase dst hUL) hMC.2.2.2.2 H'
        (envRel_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
        (packOuterOK_erase_bind hUOK dst v) (bjpsRel_mono hext hJ))
      (fun _ _ hq => lift_mono hext hq))
  | @rcInc env jps h h' src v cnt k Q hl hi _ ih =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [rewrite]
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE List.not_mem_nil hl
    obtain ⟨hO', hi', H'⟩ := heapRcInc_rel H hv hi
    exact .rcInc hl' hi' (ih u fresh ρ envO jpsO hO' hPos hUL hMC.2 H' hE hUOK hJ)
  | @rcDec env jps h h' src v cnt k Q hl hi _ ih =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [rewrite]
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE List.not_mem_nil hl
    obtain ⟨hO', hi', H'⟩ := heapRcDec_rel H hv hi
    exact .rcDec hl' hi' (ih u fresh ρ envO jpsO hO' hPos hUL hMC.2 H' hE hUOK hJ)
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [rewrite]
    obtain ⟨hle1, _⟩ := rewriteAlts_max_fresh alts hPos hUL hMC.2.1
    obtain ⟨sw, hl', hsv⟩ := envRel_lookup hE List.not_mem_nil hl
    obtain ⟨envO', br', hmc', hor⟩ := matchCases_look
      (dO := (rewriteOpt u (rewriteAlts u fresh alts).2 default?).1) H.look hE hsv
      (fun a a' => a ∈ alts ∧ ∃ fA, fresh ≤ fA ∧ a' = (rewriteAlt u fA a).1)
      (fun c c' => default? = some c ∧ c' = (rewrite u (rewriteAlts u fresh alts).2 c).1)
      (altsRel_rewriteAlts u alts fresh hPos hUL hMC.2.1)
      (fun c hc => ⟨(rewrite u (rewriteAlts u fresh alts).2 c).1,
        by rw [hc]; rfl, hc, rfl⟩)
      hmc
    rcases hor with ⟨a, a', _, ⟨haMem, fA, hleA, rfl⟩, rfl, rfl, hE', hSame⟩ |
      ⟨⟨hDefEq, rfl⟩, hE', rfl⟩
    · have hMaxA : maxCodeAlt a < fA :=
        Nat.lt_of_le_of_lt (maxCodeAlt_le_maxCodeAlts haMem) (Nat.lt_of_lt_of_le hMC.2.1 hleA)
      have hEnil : EnvRel ρ [] env' envO' := hE'
      cases a with
      | litAlt lit body =>
        dsimp only [rewriteAlt, altBody, altBinders] at hSame ⊢
        exact .cases hl' hmc' (ih u fA ρ envO' jpsO hO
          (Nat.lt_of_lt_of_le hPos hleA)
          (outerVarsLe_mono (by vomega) hUL) hMaxA H hEnil
          (packOuterOK_erase_unchanged [] hUOK (fun x _ => hSame x List.not_mem_nil)) hJ)
      | ctorAlt tag ob sb body =>
        dsimp only [rewriteAlt, altBody, altBinders] at hSame ⊢
        simp only [maxCodeAlt, Nat.max_lt] at hMaxA
        exact .cases hl' hmc' (ih ((ob ++ sb.map Prod.fst).foldl PackOuterEnv.erase u)
          fA ρ envO' jpsO hO
          (Nat.lt_of_lt_of_le hPos hleA)
          (outerVarsLe_foldl_erase _ (outerVarsLe_mono (by vomega) hUL))
          hMaxA.2 H hEnil
          (packOuterOK_erase_unchanged (ob ++ sb.map Prod.fst) hUOK hSame) hJ)
    · have hMaxD : maxCode branch < (rewriteAlts u fresh alts).2 := by
        have hm2 := hMC.2.2; rw [hDefEq] at hm2
        exact Nat.lt_of_lt_of_le hm2 hle1
      exact .cases hl' hmc' (ih u (rewriteAlts u fresh alts).2 ρ envO' jpsO hO
        (Nat.lt_of_lt_of_le hPos hle1)
        (outerVarsLe_mono (by vomega) hUL) hMaxD H hE' hUOK hJ)
  | @jp env jps h id params body k Q _ ih =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [rewrite]
    let uBody := (params.map (·.id)).foldl PackOuterEnv.erase u
    obtain ⟨hle1, _⟩ := rewrite_max_fresh body hPos (outerVarsLe_foldl_erase _ hUL) hMC.2.1
    have hEntry : BJPRel ρ
        (.mk id params env jps body)
        (.mk id params envO jpsO (rewrite uBody fresh body).1) :=
      ⟨rfl, rfl, hE, hJ, uBody, fresh, hPos, outerVarsLe_foldl_erase _ hUL, hMC.2.1,
        packOuterOK_erase_unchanged (params.map (·.id)) hUOK (fun _ _ => rfl),
        fun y hy => packOuterNoVar_foldl_erase_mem u hy, rfl⟩
    exact .jp (ih u (rewrite uBody fresh body).2 ρ envO _ hO
      (Nat.lt_of_lt_of_le hPos hle1)
      (outerVarsLe_mono (by dsimp only [uBody] at *; vomega) hUL)
      (Nat.lt_of_lt_of_le hMC.2.2 hle1) H hE hUOK
      ⟨hEntry, bjpsRel_filter id hJ⟩)
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro u fresh ρ envO jpsO hO _ _ _ H hE _ hJ
    simp only [rewrite]
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    obtain ⟨e2, hf', hRel⟩ := bjpsRel_find id hJ hf
    cases e2 with
    | mk id' params' capO cjO body' =>
      simp only [BJPRel] at hRel
      rcases hRel with ⟨hIdEq, hPsEq, hECap, hJCap, uJ, fJ, hPosJ, hULJ, hMCJ, hUOKJ, hNoAll, hBodyEq⟩
      subst hIdEq; subst hPsEq; subst hBodyEq
      obtain ⟨envO', hb', hE'⟩ := bindParamList_rel hvs hECap hb
      have hUOK' : PackOuterOK uJ env' := by
        have hSame : ∀ x, x ∉ params.map (·.id) → env'.lookup? x = capEnv.lookup? x :=
          fun x hnx => bindParamList_unchanged_not_mem hnx hb
        have hIdU : (params.map (·.id)).foldl PackOuterEnv.erase uJ = uJ := by
          clear hb hb' hUOKJ hSame
          generalize params.map (·.id) = ys at hNoAll ⊢
          induction ys with
          | nil => rfl
          | cons y ys ihy =>
            have hy := hNoAll y List.mem_cons_self
            have hEraseY : uJ.erase y = uJ := by
              cases uJ with
              | mk im bl bx cw =>
                simp only [PackOuterEnv.erase, PackOuterEnv.mk.injEq]
                refine ⟨List.filter_eq_self.mpr (fun p hp => bne_iff_ne.mpr (fun e => hy.1 p.2 (e ▸ hp))),
                  List.filter_eq_self.mpr (fun z hz => bne_iff_ne.mpr (fun e => hy.2.1 (e ▸ hz))),
                  List.filter_eq_self.mpr (fun p hp => ?_),
                  List.filter_eq_self.mpr (fun p hp => bne_iff_ne.mpr (fun e => hy.2.2.2.2 p.2.1 p.2.2 (e ▸ hp)))⟩
                simp only [Bool.and_eq_true, bne_iff_ne]
                exact ⟨fun e => hy.2.2.1 p.2 (e ▸ hp), fun e => hy.2.2.2.1 p.1 (e ▸ hp)⟩
            simp only [List.foldl_cons, hEraseY]
            exact ihy (fun z hz => hNoAll z (List.mem_cons_of_mem _ hz))
        rw [← hIdU]
        exact packOuterOK_erase_unchanged (params.map (·.id)) hUOKJ hSame
      have hSelf : BJPRel ρ
          (.mk id params capEnv capJps body)
          (.mk id params capO cjO (rewrite uJ fJ body).1) :=
        ⟨rfl, rfl, hECap, hJCap, uJ, fJ, hPosJ, hULJ, hMCJ, hUOKJ, hNoAll, rfl⟩
      exact .jmp hm' hf' hb'
        (ih uJ fJ ρ envO' _ hO hPosJ hULJ hMCJ H hE' hUOK'
          ⟨hSelf, bjpsRel_filter id hJCap⟩)
  | @guardTrue env jps h cond fast slow Q hg _ ih =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [rewrite]
    exact .guardTrue ((evalGuard_rel H hE cond (fun _ _ => List.not_mem_nil)).trans hg)
      (ih u fresh ρ envO jpsO hO hPos hUL hMC.2.1 H hE hUOK hJ)
  | @guardFalse env jps h cond fast slow Q hg _ ih =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    simp only [rewrite]
    obtain ⟨hle1, _⟩ := rewrite_max_fresh fast hPos hUL hMC.2.1
    exact .guardFalse ((evalGuard_rel H hE cond (fun _ _ => List.not_mem_nil)).trans hg)
      (ih u (rewrite u fresh fast).2 ρ envO jpsO hO
        (Nat.lt_of_lt_of_le hPos hle1)
        (outerVarsLe_mono (by vomega) hUL)
        (Nat.lt_of_lt_of_le hMC.2.2 hle1) H hE hUOK hJ)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    have hNotMk : (fn == "lean_native_rt_mk_array") = false := by
      cases hEq : (fn == "lean_native_rt_mk_array") with
      | false => rfl
      | true =>
        have hfnEq := beq_iff_eq.mp hEq
        subst hfnEq
        rw [shimsClear_bitpack_none hClear (by simp [bitpackSyms])] at hf
        cases hf
    simp only [rewrite, hNotMk, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    have hfO : progO.decls.find? (·.name == fn) = some (runDecl true d) := by
      rw [hDecls]; exact find_decls_map true hf
    obtain ⟨cO, hb', hEc⟩ := bindParamList_rel hvs (envRel_nil ρ) hb
    have hdBody : (runDecl true d).body = (rewrite {} (freshStart d) d.body).1 := rfl
    have hdParams : (runDecl true d).params = d.params := runDecl_params true d
    have hFS : maxCode d.body < freshStart d :=
      Nat.lt_succ_of_le (Nat.le_max_right _ _)
    have hFSPos : 0 < freshStart d := Nat.succ_pos _
    refine .callInternal hm' hfO (hdParams ▸ hb')
      (hdBody ▸ ihb {} (freshStart d) ρ cO [] hO hFSPos (outerVarsLe_empty _) hFS
        H hEc (packOuterOK_empty _) trivial) ?_
    rintro w hMidO ⟨ρ', hext, v, hMidR, hq, hv, H'⟩
    exact OmniEval.mono
      (ihk v hMidR hq (u.erase dst) fresh ρ' (envO.bind dst w) jpsO hMidO hPos
        (outerVarsLe_erase dst hUL) hMC.2.2 H'
        (envRel_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
        (packOuterOK_erase_bind hUOK dst v)
        (bjpsRel_mono hext hJ))
      (fun _ _ hL => lift_mono hext hL)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    intro u fresh ρ envO jpsO hO hPos hUL hMC H hE hUOK hJ
    simp only [maxCode, Nat.max_lt] at hMC
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    have hfO : progO.decls.find? (·.name == fn) = none := by
      rw [hDecls]; exact find_decls_map_none true hf
    have hxO : progO.extCall fn argVals h Qmid := hExtEq ▸ hx
    obtain ⟨hle1, hmk1⟩ := rewrite_max_fresh k hPos (outerVarsLe_erase dst hUL) hMC.2.2
    simp only [rewrite]
    by_cases hMk : (fn == "lean_native_rt_mk_array") = true
    · simp only [hMk, ↓reduceIte]
      cases hEvSite : evalMkArraySite u dst ty args
          (rewrite (u.erase dst) fresh k).2 (rewrite (u.erase dst) fresh k).1 with
      | error _ =>
        dsimp only
        refine .callExtern hm' hfO (hX fn argVals ws h hO ρ Qmid hxO H hvs) ?_
        rintro w hMidO ⟨ρ', hext, v, hMidR, hq, hv, H'⟩
        exact OmniEval.mono
          (ihk v hMidR hq (u.erase dst) fresh ρ' (envO.bind dst w) jpsO hMidO hPos
            (outerVarsLe_erase dst hUL) hMC.2.2 H'
            (envRel_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
            (packOuterOK_erase_bind hUOK dst v)
            (bjpsRel_mono hext hJ))
          (fun _ _ hL => lift_mono hext hL)
      | ok res =>
        obtain ⟨packedCode, f2⟩ := res
        dsimp only
        have hfnEq := beq_iff_eq.mp hMk; subst hfnEq
        unfold evalMkArraySite at hEvSite
        cases ty with
        | scalar _ | unit => simp at hEvSite
        | obj =>
          cases args with
          | nil => simp at hEvSite
          | cons lenVar r1 =>
            cases r1 with
            | nil => simp at hEvSite
            | cons initVar r2 =>
              cases r2 with
              | cons _ _ => simp at hEvSite
              | nil =>
                dsimp only at hEvSite
                cases hLenL : u.lookupImm? lenVar with
                | none => rw [hLenL] at hEvSite; simp at hEvSite
                | some n =>
                  rw [hLenL] at hEvSite
                  cases hInitL : u.lookupImm? initVar with
                  | none => rw [hInitL] at hEvSite; simp at hEvSite
                  | some v0 =>
                    rw [hInitL] at hEvSite; dsimp only at hEvSite
                    by_cases hPosN : 1 ≤ n
                    · simp only [hPosN, ↓reduceIte] at hEvSite
                      split at hEvSite
                      · cases hEvSite
                      · obtain ⟨b, kPacked, hbW, hv0B, hFitB, hPackK, rfl⟩ :=
                          tryWidths_valid candidateWidths_valid hEvSite
                        have hlLen1 := lookupImm?_ok hUOK hLenL
                        have hlInit1 := lookupImm?_ok hUOK hInitL
                        have hm1 : [lenVar, initVar].mapM env.lookup? =
                            some [.imm n, .imm v0] := by simp [hlLen1, hlInit1]
                        have hArgsEq := Option.some.inj (hm.symm.trans hm1); subst hArgsEq
                        obtain ⟨hQ1, _⟩ := hS.mkArray n v0 h Qmid hx
                        let elems0 := List.replicate n v0
                        have hRepEq : List.replicate n (.imm v0) = elems0.map Val.imm := by
                          dsimp only [elems0]; simp [List.map_replicate]
                        rw [hRepEq] at hQ1
                        have ha1 : heapAlloc h arrTag (elems0.map Val.imm) [] =
                            some (.ptr h.nextAddr, freshArr h (elems0.map Val.imm)) := by
                          simp [heapAlloc, allImm_wellFormed h elems0, freshArr]
                        obtain ⟨ρ', w, hO1, haO, hext, hw, H1⟩ :=
                          heapAlloc_rel' H
                            (ArrayShim.valsRel_allImm_refl ρ (allImm_map_imm elems0))
                            ha1
                        have haO2 : heapAlloc hO arrTag (elems0.map Val.imm) [] =
                            some (.ptr hO.nextAddr, freshArr hO (elems0.map Val.imm)) := by
                          simp [heapAlloc, allImm_wellFormed hO elems0, freshArr]
                        rw [haO2] at haO
                        injection haO with hPair; cases hPair
                        have hEvK1 := ihk (.ptr h.nextAddr) (freshArr h (elems0.map Val.imm)) hQ1
                          (u.erase dst) fresh ρ'
                          (envO.bind dst (.ptr hO.nextAddr)) jpsO (freshArr hO (elems0.map Val.imm))
                          hPos (outerVarsLe_erase dst hUL) hMC.2.2 H1
                          (envRel_bind dst hw (envRel_mono hext (fun _ hm => hm) hE))
                          (packOuterOK_erase_bind hUOK dst (.ptr h.nextAddr))
                          (bjpsRel_mono hext hJ)
                        have hEvK2 := OmniEval.mono hEvK1 (fun _ _ hL => lift_mono hext hL)
                        have hbBound : ∀ a' b', ρ a' = some b' → b' < hO.nextAddr :=
                          fun a' b' h' => (H.bound a' b' h').2
                        have hfix : ∀ a' b', ρ a' = some b' → idBelow hO.nextAddr b' = some b' :=
                          fun a' b' h' => idBelow_of_lt (hbBound a' b' h')
                        have hSelf := heapRel_self H
                        have hEvLitW : evalLit (.word .i64 (bitpackEncode b elems0)) =
                            .word .i64 (bitpackEncode b elems0) := by
                          simp [evalLit, i64_clamp_eq]
                        have hEnvDst : EnvRel (idBelow hO.nextAddr) [dst]
                            (envO.bind dst (.ptr hO.nextAddr))
                            (envO.bind dst (evalLit (.word .i64 (bitpackEncode b elems0)))) := by
                          intro x hx
                          have hxd : x ≠ dst := fun e => hx (by simp [e])
                          rw [lookup_bind_ne _ _ _ hxd, lookup_bind_ne _ _ _ hxd]
                          exact (envRel_self H hE) x List.not_mem_nil
                        have hUOK_O : PackOuterOK (u.erase dst) (envO.bind dst (.ptr hO.nextAddr)) :=
                          packOuterOK_rel (D := [])
                            (envRel_bind dst hw (envRel_mono hext (fun _ hm => hm) hE))
                            (fun _ hx => absurd hx List.not_mem_nil)
                            (packOuterOK_erase_bind hUOK dst (.ptr h.nextAddr))
                        have hPacked := packRegion_sound hbW hFitB hPosN hX hSO hNoShimsO hSelf
                          hEvK2 rfl List.length_replicate
                          (fun v hv => by rw [List.eq_of_mem_replicate hv]; exact hv0B)
                          hPackK
                          (Nat.lt_of_lt_of_le hMC.1 hle1)
                          (outerVarsLe_mono (by vomega) (outerVarsLe_erase dst hUL))
                          hmk1
                          (by simp)
                          (by simp [hEvLitW])
                          hEnvDst
                          hUOK_O
                          (packOuterNoVar_erase_self u dst)
                          (fun _ hx => absurd hx List.not_mem_nil)
                          (fun _ hx => absurd hx List.not_mem_nil)
                          List.not_mem_nil
                          (fun _ hx => absurd hx List.not_mem_nil)
                          (packJpsEnv_from_unpacked
                            (rjpsRel_to_unpacked (bjpsRel_self_rjp hbBound hJ)))
                        exact .letLit (OmniEval.mono hPacked (fun _ _ hL => lift_comp hfix hL))
                    · simp [hPosN] at hEvSite
    · simp only [hMk, Bool.false_eq_true, ↓reduceIte]
      refine .callExtern hm' hfO (hX fn argVals ws h hO ρ Qmid hxO H hvs) ?_
      rintro w hMidO ⟨ρ', hext, v, hMidR, hq, hv, H'⟩
      exact OmniEval.mono
        (ihk v hMidR hq (u.erase dst) fresh ρ' (envO.bind dst w) jpsO hMidO hPos
          (outerVarsLe_erase dst hUL) hMC.2.2 H'
          (envRel_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
          (packOuterOK_erase_bind hUOK dst v)
          (bjpsRel_mono hext hJ))
        (fun _ _ hL => lift_mono hext hL)

/-- Entry call-configuration admission for `BitpackArray` (`PerceusSim.perceusAdm`: well-formed
    caller heap, environment pointers and roots below `h.nextAddr`). -/
def bitpackAdm : DeclAdmitted := PerceusSim.perceusAdm

/-- `BitpackArray.runModule` is `PassSound` from address floor `N` under `ArrayShimSpec` and `ExtRename`. -/
theorem bitpackArray_passSoundFrom {ext : ExtOracle} {N : Nat}
    (hX : ∀ n₀, N ≤ n₀ → ∀ m, ExtRename n₀ (progOf ext m))
    (hS : ArrayShimSpec ext) :
    PassSound ext (startsFrom N bitpackAdm) (fun _ => True)
      LeanNative.Transform.BitpackArray.runModule := by
  intro m _
  refine ⟨trivial, ?_⟩
  unfold LeanNative.Transform.BitpackArray.runModule
  by_cases hClear : shimsClear m.decls = true
  · simp only [hClear]
    intro fn d hd
    refine ⟨runDecl true d, find_decls_map true hd, runDecl_params true d, ?_⟩
    rintro roots env h Q ⟨⟨hW, henv, hroots⟩, hle⟩ hObs hEv
    have H0 := heapRel_init hW
    have hE0 := envRel_init henv
    have hFS : maxCode d.body < freshStart d := Nat.lt_succ_of_le (Nat.le_max_right _ _)
    have hFSPos : 0 < freshStart d := Nat.succ_pos _
    have hBody : (runDecl true d).body = (rewrite {} (freshStart d) d.body).1 := rfl
    rw [hBody]
    have hSim := rewrite_sim (progR := progOf ext m)
      (progO := progOf ext { m with decls := m.decls.map (runDecl true) })
      hClear rfl rfl (hX h.nextAddr hle _) hS hEv
      {} (freshStart d) (idBelow h.nextAddr) env [] h
      hFSPos (outerVarsLe_empty _) hFS H0 hE0 (packOuterOK_empty _) trivial
    exact OmniEval.mono hSim (fun _ _ hL => lift_obsClosed hObs hroots hL)
  · have hF : shimsClear m.decls = false := Bool.eq_false_iff.mpr hClear
    have hId : ({ m with decls := m.decls.map (runDecl false) } : Module) = m := by
      cases m with
      | mk nm ds es cr =>
        simp only [Module.mk.injEq, true_and]
        have hFun : runDecl false = _root_.id := by funext x; rfl
        simp [hFun]
    rw [hF, hId]
    exact ModRefines.refl ext (startsFrom N bitpackAdm) m

/-- `BitpackArray.runModule` is `PassSound` on `(fun _ => True)` under `ArrayShimSpec` and `ExtRename`. -/
theorem bitpackArray_passSound {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m))
    (hS : ArrayShimSpec ext) :
    PassSound ext bitpackAdm (fun _ => True) LeanNative.Transform.BitpackArray.runModule :=
  fun m hm =>
    ⟨trivial, fun fn d hd =>
      have ⟨d', hd', hp, hr⟩ :=
        (bitpackArray_passSoundFrom (N := 0) (fun n₀ _ => hX n₀) hS m hm).2 fn d hd
      ⟨d', hd', hp, fun roots env h Q hA => hr roots env h Q ⟨hA, Nat.zero_le _⟩⟩⟩

/-- `PassContract` (`ModRefines`) from address floor `N` on `startsFrom N UnboxSim.unboxAdm`. -/
theorem bitpackArray_contractFrom {ext : ExtOracle} {N : Nat}
    (hX : ∀ n₀, N ≤ n₀ → ∀ m, ExtRename n₀ (progOf ext m))
    (hS : ArrayShimSpec ext) :
    PassContract ext (startsFrom N UnboxSim.unboxAdm) (fun _ => True) (fun _ => True)
      LeanNative.Transform.BitpackArray.runModule :=
  PassContract.weakenAdm
    (fun _ _ _ _ _ hA => ⟨⟨hA.1.1, hA.1.2.1, hA.1.2.2.1⟩, hA.2⟩)
    (PassContract.ofPassSound (bitpackArray_passSoundFrom hX hS))

/-- `PassContract` (`ModRefines`) for `BitpackArray.runModule`. -/
theorem bitpackArray_contract {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m))
    (hS : ArrayShimSpec ext)
    (WF : Module → Prop := fun _ => True) :
    PassContract ext bitpackAdm WF (fun _ => True)
      LeanNative.Transform.BitpackArray.runModule :=
  PassContract.weaken (fun _ _ _ _ _ h => h) (fun _ _ => trivial) (fun _ h => h)
    (PassContract.ofPassSound (bitpackArray_passSound hX hS))

/-- `PassContractUp` (`ModRefinesUp`) for `BitpackArray.runModule`. -/
theorem bitpackArray_up_contract {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m))
    (hS : ArrayShimSpec ext)
    (WF : Module → Prop := fun _ => True) :
    PassContractUp ext bitpackAdm WF (fun _ => True)
      LeanNative.Transform.BitpackArray.runModule :=
  PassContract.up (bitpackArray_contract hX hS WF)

/-- Non-vacuous instantiation on `ArrayShim.arrayModel`. -/
theorem bitpackArray_passSound_arrayModel :
    PassSound arrayModel bitpackAdm (fun _ => True) LeanNative.Transform.BitpackArray.runModule :=
  bitpackArray_passSound (fun n₀ m => arrayModel_extRename n₀ m) arrayModel_spec

/-! ### Positive Cyclic-`.jp` Dynamic-Index Witness & Two-Sided Unmasked Mutant Rejection -/

/-- Cyclic `.jp`/`.jmp` loop allocating an 8-lane 2-bit finite-domain array (`mk_array [8, 0]`),
    updating dynamic index `idx : .usize` via `uset`, reading back via `uget_borrowed`, and dropping. -/
def cyclicBitpackModule : Module :=
  { moduleName := "CyclicBitpack"
    decls :=
      [ { name := "f"
          params := [{ id := 0, ty := .scalar .usize }]
          retTy := .obj
          body :=
            .letLit 1 .obj (.imm 8) <|
            .letLit 2 .obj (.imm 0) <|
            .letLit 3 .obj (.imm 3) <|
            .call 4 .obj "lean_native_rt_mk_array" [1, 2] <|
            .jp 0 [{ id := 5, ty := .obj }, { id := 6, ty := .scalar .i64 }]
              (.cases 6
                [ .litAlt (.word .i64 0)
                    (.call 7 .obj "lean_native_rt_array_uset" [5, 0, 3]
                      (.letLit 8 (.scalar .i64) (.word .i64 1) (.jmp 0 [7, 8]))) ]
                (some (.call 9 .obj "lean_native_rt_array_uget_borrowed" [5, 0]
                  (.rcDec 5 1 (.ret 9)))))
              (.letLit 10 (.scalar .i64) (.word .i64 0) (.jmp 0 [4, 10])) } ] }

/-- Positive witness: `BitpackArray.runModule` eliminates 100% of runtime `.call` nodes (`callees = []`)
    and lowers join-point parameter `5` from `.obj` to `.scalar .i64`, while refining `cyclicBitpackModule`
    on `arrayModel`. -/
theorem witness_cyclic_bitpack_eliminates_all_calls :
    ((LeanNative.Transform.BitpackArray.runModule cyclicBitpackModule).decls.head!.body.callees = []) ∧
    ModRefines arrayModel bitpackAdm cyclicBitpackModule
      (LeanNative.Transform.BitpackArray.runModule cyclicBitpackModule) :=
  ⟨by decide, (bitpackArray_passSound_arrayModel cyclicBitpackModule trivial).2⟩

/-- Source module writing `3` then overwriting `1` at lane `0` of a 4-element 2-bit array (`3 -> 1`). -/
def overwriteLane0Module : Module :=
  { moduleName := "OverwriteLane0"
    decls :=
      [ { name := "f"
          params := []
          retTy := .obj
          body :=
            .letLit 1 .obj (.imm 4) <|
            .letLit 2 .obj (.imm 3) <|
            .letLit 3 .obj (.imm 0) <|
            .letLit 4 .obj (.imm 1) <|
            .call 5 .obj "lean_native_rt_mk_array" [1, 2] <|
            .call 6 .obj "lean_native_rt_array_fset" [5, 3, 4] <|
            .call 7 .obj "lean_native_rt_array_fget_borrowed" [6, 3] <|
            .rcDec 6 1 (.ret 7) } ] }

/-- Unmasked bitpack write mutant omitting `w &&& ~~~(laneMask64 2 <<< 0)` (`0xff ||| 1 = 0xff`, reading `3 ≠ 1`). -/
def buggyUnmaskedSetModule : Module :=
  { moduleName := "OverwriteLane0"
    decls :=
      [ { name := "f"
          params := []
          retTy := .obj
          body :=
            .letLit 5 (.scalar .i64) (.word .i64 0xff#64) <|
            .letLit 10 (.scalar .i64) (.word .i64 1#64) <|
            .letOp 6 (.scalar .i64) (.bor .i64) [5, 10] <|
            .letLit 11 (.scalar .i64) (.word .i64 3#64) <|
            .letOp 12 (.scalar .i64) (.band .i64) [6, 11] <|
            .letOp 13 (.scalar .i8) (.trunc .i64 .i8) [12] <|
            .letOp 7 .obj (.box .i8) [13] (.ret 7) } ] }

/-- Two-sided mutant refutation: omitting the clear-mask in `BitpackArray`'s bit-update macro
    violates `ModRefines arrayModel bitpackAdm` on a reachable trace (`3 ≠ 1`). -/
theorem buggyUnmaskedSet_not_modRefines :
    ¬ ModRefines arrayModel bitpackAdm overwriteLane0Module buggyUnmaskedSetModule := by
  intro hRef
  obtain ⟨d', hd', _, hSim⟩ := hRef "f" (overwriteLane0Module.decls.head!) rfl
  simp only [buggyUnmaskedSetModule, List.find?_cons, beq_self_eq_true,
    Option.some.injEq] at hd'
  subst hd'
  have hAdm : bitpackAdm "f" [] [] [] {} :=
    ⟨⟨fun _ h => absurd h List.not_mem_nil,
      List.Pairwise.nil,
      fun _ h => by simp [Heap.isLive, Heap.lookup?] at h,
      fun _ _ h => by simp [Heap.lookup?] at h⟩,
     fun _ _ h => by simp [VarEnv.lookup?] at h,
     fun _ h => absurd h List.not_mem_nil⟩
  let Post : Val → Heap → Prop := fun v h => denote h v = some (.imm 1)
  have hObs : ObsClosed [] Post := by
    intro v1 h1 v2 h2 hEq hv1
    exact (congrArg Prod.fst hEq).symm.trans hv1
  have hSrc : OmniEval (progOf arrayModel overwriteLane0Module) [] [] {}
      (overwriteLane0Module.decls.head!.body) Post := by
    refine .letLit (.letLit (.letLit (.letLit ?_)))
    refine .callExtern rfl rfl
      (Qmid := fun v h => v = .ptr 0 ∧ h = freshArr {} (List.replicate 4 (.imm 3)))
      (Or.inr (Or.inl ⟨rfl, 4, 3, rfl, rfl, rfl⟩)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .callExtern rfl rfl
      (Qmid := fun v h => v = .ptr 0 ∧
        h = (freshArr {} (List.replicate 4 (.imm 3))).writeCell 0
          ⟨1, arrTag, [.imm 1, .imm 3, .imm 3, .imm 3], [], false⟩)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, 0, 1,
        [.imm 3, .imm 3, .imm 3, .imm 3], 3, rfl, rfl, rfl, rfl, rfl⟩)))))) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .callExtern rfl rfl
      (Qmid := fun v h => v = .imm 1 ∧
        h = (freshArr {} (List.replicate 4 (.imm 3))).writeCell 0
          ⟨1, arrTag, [.imm 1, .imm 3, .imm 3, .imm 3], [], false⟩)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, 0, 0, 1,
        [.imm 1, .imm 3, .imm 3, .imm 3], 1, false, rfl, rfl, rfl, rfl, rfl⟩)))) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .rcDec (v := .ptr 0) (h' := { cells := [], nextAddr := 1 }) rfl
      (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell,
        Heap.writeCell, freshArr])
      (.ret rfl rfl (by simp [Post, denote, denoteAux]))
  have hBug := hSim [] [] {} Post hAdm hObs hSrc
  cases hBug with
  | letLit hk1 =>
    cases hk1 with
    | letLit hk2 =>
      cases hk2 with
      | letOp hM3 hE3 hk3 =>
        have hM3' := Option.some.inj hM3.symm; subst hM3'
        have hE3' : _ = Val.word .i64 0xff#64 := Option.some.inj hE3.symm; subst hE3'
        cases hk3 with
        | letLit hk4 =>
          cases hk4 with
          | letOp hM5 hE5 hk5 =>
            have hM5' := Option.some.inj hM5.symm; subst hM5'
            have hE5' : _ = Val.word .i64 3#64 := Option.some.inj hE5.symm; subst hE5'
            cases hk5 with
            | letOp hM6 hE6 hk6 =>
              have hM6' := Option.some.inj hM6.symm; subst hM6'
              have hE6' : _ = Val.word .i8 3#64 := Option.some.inj hE6.symm; subst hE6'
              cases hk6 with
              | letOp hM7 hE7 hk7 =>
                have hM7' := Option.some.inj hM7.symm; subst hM7'
                have hE7' : _ = Val.imm 3 := Option.some.inj hE7.symm; subst hE7'
                cases hk7 with
                | ret hL _ hP =>
                  have hL' : _ = Val.imm 3 := Option.some.inj hL.symm; subst hL'
                  simp only [Post, denote, denoteAux, Option.some.injEq, ValTree.imm.injEq] at hP
                  exact absurd hP (by decide)

end LeanNative.Proofs.Passes.BitpackArrayProofs
