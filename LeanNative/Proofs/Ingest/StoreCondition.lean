import LeanNative.Proofs.Ingest.IngestSimHeap

/-!
# Runs with and without the condition on stores

`LCNFEvalOn ok` has the rules of `LCNFEval`, and `oset`, `uset`, `sset` and `setTag` ask that the object satisfies `ok`.

* `of_imp`: a run under a condition is a run under each weaker one. `toAny`: it is a run without a condition.
* `iff_stores`: a run whose stores all go to objects in `S`, a part of `ok`, is a run under `ok`. A run is a proposition and
  its stores cannot be listed; that they all go to objects in `S` is what `LCNFEvalOn S` says.
* `oset_iff`, `uset_iff`, `sset_iff`, `setTag_iff`: what each store needs. `StoreOk` is all that the condition adds.
* `iff_noStore`: for code without the four stores, which `noStore` decides, every condition gives the same runs.
-/

namespace LeanNative.Semantics.LCNFImpure

open Lean.Compiler.LCNF (Code)
open LeanNative.Semantics LeanNative.Semantics.Wave1Specs

variable {ok ok' : HeapObj → Prop} {prog : LProg} {ρ : LEnv} {jps : List LJPEntry} {h : Heap} {Q : Val → Heap → Prop}

/-- A run under a condition is a run under each weaker one. -/
theorem LCNFEvalOn.of_imp (hi : ∀ o, ok o → ok' o) {c : Code .impure} (hev : LCNFEvalOn ok prog ρ jps h c Q) :
    LCNFEvalOn ok' prog ρ jps h c Q := by
  induction hev with
  | ret hx hwf hQ => exact .ret hx hwf hQ
  | lit h1 h2 _ ih => exact .lit h1 h2 ih
  | erased h1 _ ih => exact .erased h1 ih
  | oproj h1 h2 h3 h4 _ ih => exact .oproj h1 h2 h3 h4 ih
  | uproj h1 h2 h3 h4 _ ih => exact .uproj h1 h2 h3 h4 ih
  | sproj h1 h2 h3 h4 h5 _ ih => exact .sproj h1 h2 h3 h4 h5 ih
  | ctorBool h1 h2 _ ih => exact .ctorBool h1 h2 ih
  | ctorNullary h1 h2 h3 h4 h5 _ ih => exact .ctorNullary h1 h2 h3 h4 h5 ih
  | ctorAlloc h1 h2 h3 h4 h5 h6 _ ih => exact .ctorAlloc h1 h2 h3 h4 h5 h6 ih
  | resetExcl h1 h2 h3 h4 h5 _ ih => exact .resetExcl h1 h2 h3 h4 h5 ih
  | resetShared h1 h2 h3 h4 h5 _ ih => exact .resetShared h1 h2 h3 h4 h5 ih
  | reuseAlloc h1 h2 h3 h4 h5 _ ih => exact .reuseAlloc h1 h2 h3 h4 h5 ih
  | reuseInPlace h1 h2 h3 h4 _ ih => exact .reuseInPlace h1 h2 h3 h4 ih
  | boxSmall h1 h2 h3 h4 _ ih => exact .boxSmall h1 h2 h3 h4 ih
  | boxWide h1 h2 h3 h4 h5 _ ih => exact .boxWide h1 h2 h3 h4 h5 ih
  | unboxSmall h1 h2 h3 h4 _ ih => exact .unboxSmall h1 h2 h3 h4 ih
  | unboxWide h1 h2 h3 h4 h5 h6 _ ih => exact .unboxWide h1 h2 h3 h4 h5 h6 ih
  | isShared h1 h2 h3 _ ih => exact .isShared h1 h2 h3 ih
  | fvarCopy h1 h2 h3 _ ih => exact .fvarCopy h1 h2 h3 ih
  | fapPrim h1 h2 h3 _ ih => exact .fapPrim h1 h2 h3 ih
  | fapLocal h1 h2 h3 h4 h5 h6 _ _ ihB ihK => exact .fapLocal h1 h2 h3 h4 h5 h6 ihB ihK
  | fapExt h1 h2 h3 h4 h5 _ ihK => exact .fapExt h1 h2 h3 h4 h5 ihK
  | fvarApp h1 h2 h3 h4 h5 _ ihK => exact .fvarApp h1 h2 h3 h4 h5 ihK
  | inc h1 h2 h3 _ ih => exact .inc h1 h2 h3 ih
  | dec h1 h2 h3 _ ih => exact .dec h1 h2 h3 ih
  | decKnown h1 h2 h3 h4 _ ih => exact .decKnown h1 h2 h3 h4 ih
  | incPersistent h1 h2 _ ih => exact .incPersistent h1 h2 ih
  | decPersistent h1 h2 _ ih => exact .decPersistent h1 h2 ih
  | delPtr h1 h2 h3 _ ih => exact .delPtr h1 h2 h3 ih
  | delScalar h1 _ ih => exact .delScalar h1 ih
  | oset h1 h2 h3 h4 _ ih => exact .oset h1 h2 (h3.imp hi) h4 ih
  | uset h1 h2 h3 h4 h5 h6 _ ih => exact .uset h1 h2 h3 h4 (h5.imp hi) h6 ih
  | sset h1 h2 h3 h4 h5 h6 _ ih => exact .sset h1 h2 h3 h4 (h5.imp hi) h6 ih
  | setTag h1 h2 h3 _ ih => exact .setTag h1 (h2.imp hi) h3 ih
  | cases h1 h2 h3 _ ih => exact .cases h1 h2 h3 ih
  | jp _ ih => exact .jp ih
  | jmp h1 h2 h3 _ ih => exact .jmp h1 h2 h3 ih

/-- A run under a condition is a run without one. -/
theorem LCNFEvalOn.toAny {c : Code .impure} (hev : LCNFEvalOn ok prog ρ jps h c Q) : LCNFEval prog ρ jps h c Q :=
  hev.of_imp fun _ _ => trivial

/-- A run under `ok` is a run whose stores all go to objects in some part `S` of `ok`. -/
theorem LCNFEvalOn.iff_stores {c : Code .impure} :
    LCNFEvalOn ok prog ρ jps h c Q ↔ ∃ S : HeapObj → Prop, (∀ o, S o → ok o) ∧ LCNFEvalOn S prog ρ jps h c Q :=
  ⟨fun hev => ⟨ok, fun _ ho => ho, hev⟩, fun ⟨_, hi, hev⟩ => hev.of_imp hi⟩

/-! ## The four stores -/

theorem LCNFEvalOn.oset_iff {y i arg} {k : Code .impure} :
    LCNFEvalOn ok prog ρ jps h (.oset y i arg k) Q ↔ ∃ a v h', ρ.lookup? y = some (.ptr a) ∧ argVal ρ arg = some v ∧
      StoreOk ok h a ∧ heapObjSet h a i v = some h' ∧ LCNFEvalOn ok prog ρ jps h' k Q := by
  constructor
  · intro hev; cases hev with
    | oset h1 h2 h3 h4 hk => exact ⟨_, _, _, h1, h2, h3, h4, hk⟩
  · rintro ⟨a, v, h', h1, h2, h3, h4, hk⟩; exact .oset h1 h2 h3 h4 hk

theorem LCNFEvalOn.uset_iff {y i z} {k : Code .impure} :
    LCNFEvalOn ok prog ρ jps h (.uset y i z k) Q ↔ ∃ a b o j h', ρ.lookup? y = some (.ptr a) ∧
      ρ.lookup? z = some (.word .usize b) ∧ h.lookup? a = some o ∧ fieldSlot? o (i * 8) .usize = some j ∧
      StoreOk ok h a ∧ heapScalarSet h a j .usize b = some h' ∧ LCNFEvalOn ok prog ρ jps h' k Q := by
  constructor
  · intro hev; cases hev with
    | uset h1 h2 h3 h4 h5 h6 hk => exact ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6, hk⟩
  · rintro ⟨a, b, o, j, h', h1, h2, h3, h4, h5, h6, hk⟩; exact .uset h1 h2 h3 h4 h5 h6 hk

theorem LCNFEvalOn.sset_iff {y i off z ty} {k : Code .impure} :
    LCNFEvalOn ok prog ρ jps h (.sset y i off z ty k) Q ↔ ∃ s a b o h', scalarOfType? ty = some s ∧
      ρ.lookup? y = some (.ptr a) ∧ ρ.lookup? z = some (.word s b) ∧ h.lookup? a = some o ∧
      StoreOk ok h a ∧ writeLcnfScalar? h a (i * 8 + off) s b = some h' ∧ LCNFEvalOn ok prog ρ jps h' k Q := by
  constructor
  · intro hev; cases hev with
    | sset h1 h2 h3 h4 h5 h6 hk => exact ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6, hk⟩
  · rintro ⟨s, a, b, o, h', h1, h2, h3, h4, h5, h6, hk⟩; exact .sset h1 h2 h3 h4 h5 h6 hk

theorem LCNFEvalOn.setTag_iff {y c} {k : Code .impure} :
    LCNFEvalOn ok prog ρ jps h (.setTag y c k) Q ↔ ∃ a h', ρ.lookup? y = some (.ptr a) ∧
      StoreOk ok h a ∧ heapTagSet h a c = some h' ∧ LCNFEvalOn ok prog ρ jps h' k Q := by
  constructor
  · intro hev; cases hev with
    | setTag h1 h2 h3 hk => exact ⟨_, _, h1, h2, h3, hk⟩
  · rintro ⟨a, h', h1, h2, h3, hk⟩; exact .setTag h1 h2 h3 hk

/-! ## Code without stores -/

/-- The code has none of the four stores. The number bounds the depth, as in `inFragAux`. -/
def noStore : Nat → Code .impure → Bool
  | 0, _ => false
  | n + 1, c =>
    match c with
    | .let _ k | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k => noStore n k
    | .jp (.mk _ _ _ _ body) k => noStore n body && noStore n k
    | .cases (.mk _ _ _ alts) => alts.toList.all fun alt => noStore n alt.getCode
    | .jmp .. | .return _ | .unreach _ => true
    | .oset .. | .uset .. | .sset .. | .setTag .. | .fun .. => false

/-- `noStore` for some depth. -/
def NoStore (c : Code .impure) : Prop := ∃ n, noStore n c = true

mutual
/-- The body of a join point, and of each one that it captured, has no store. -/
def jpNoStore : LJPEntry → Prop
  | .mk _ _ _ capJps body => NoStore body ∧ jpsNoStore capJps
def jpsNoStore : List LJPEntry → Prop
  | [] => True
  | e :: es => jpNoStore e ∧ jpsNoStore es
end

theorem jpsNoStore_mem {jps : List LJPEntry} : jpsNoStore jps ↔ ∀ e ∈ jps, jpNoStore e := by
  induction jps with
  | nil => simp [jpsNoStore]
  | cons e es ih => simp [jpsNoStore, ih]

theorem jpsNoStore_filter {jps : List LJPEntry} (hj : jpsNoStore jps) (p : LJPEntry → Bool) :
    jpsNoStore (jps.filter p) :=
  jpsNoStore_mem.2 fun e he => jpsNoStore_mem.1 hj e (List.mem_filter.1 he).1

theorem NoStore.sub {c k : Code .impure} (hc : NoStore c) (hs : ∀ n, noStore (n + 1) c = true → noStore n k = true) :
    NoStore k := by
  obtain ⟨_ | n, hn⟩ := hc
  · cases hn
  · exact ⟨n, hs n hn⟩

theorem findCtorAlt_mem {t : Nat} {alts : List (Lean.Compiler.LCNF.Alt .impure)} {k : Code .impure}
    (hf : findCtorAlt t alts = some k) : ∃ alt ∈ alts, alt.getCode = k := by
  induction alts with
  | nil => cases hf
  | cons a as ih =>
    unfold findCtorAlt at hf
    split at hf
    · cases hf
    · rename_i heq; cases heq
      split at hf
      · cases hf; exact ⟨_, .head _, rfl⟩
      · obtain ⟨alt, hm, he⟩ := ih hf; exact ⟨alt, .tail _ hm, he⟩
    · rename_i heq; cases heq
      obtain ⟨alt, hm, he⟩ := ih hf; exact ⟨alt, .tail _ hm, he⟩

theorem findDefault_mem {alts : List (Lean.Compiler.LCNF.Alt .impure)} {k : Code .impure}
    (hf : findDefault alts = some k) : ∃ alt ∈ alts, alt.getCode = k := by
  induction alts with
  | nil => cases hf
  | cons a as ih =>
    unfold findDefault at hf
    split at hf
    · cases hf
    · rename_i heq; cases heq; cases hf; exact ⟨_, .head _, rfl⟩
    · rename_i heq; cases heq
      obtain ⟨alt, hm, he⟩ := ih hf; exact ⟨alt, .tail _ hm, he⟩

theorem selectAlt_mem {t : Nat} {alts : List (Lean.Compiler.LCNF.Alt .impure)} {k : Code .impure}
    (hf : selectAlt t alts = some k) : ∃ alt ∈ alts, alt.getCode = k := by
  unfold selectAlt at hf
  split at hf
  · rename_i heq; cases hf; exact findCtorAlt_mem heq
  · exact findDefault_mem hf

/-- **A run of a program without stores** is a run under every condition. -/
theorem LCNFEvalOn.of_noStore (hp : ∀ d ∈ prog.decls, ∀ body, d.value = .code body → NoStore body) {c : Code .impure}
    (hc : NoStore c) (hj : jpsNoStore jps) (hev : LCNFEvalOn ok prog ρ jps h c Q) : LCNFEvalOn ok' prog ρ jps h c Q := by
  induction hev with
  | ret hx hwf hQ => exact .ret hx hwf hQ
  | lit h1 h2 _ ih => exact .lit h1 h2 (ih (hc.sub fun _ e => e) hj)
  | erased h1 _ ih => exact .erased h1 (ih (hc.sub fun _ e => e) hj)
  | oproj h1 h2 h3 h4 _ ih => exact .oproj h1 h2 h3 h4 (ih (hc.sub fun _ e => e) hj)
  | uproj h1 h2 h3 h4 _ ih => exact .uproj h1 h2 h3 h4 (ih (hc.sub fun _ e => e) hj)
  | sproj h1 h2 h3 h4 h5 _ ih => exact .sproj h1 h2 h3 h4 h5 (ih (hc.sub fun _ e => e) hj)
  | ctorBool h1 h2 _ ih => exact .ctorBool h1 h2 (ih (hc.sub fun _ e => e) hj)
  | ctorNullary h1 h2 h3 h4 h5 _ ih => exact .ctorNullary h1 h2 h3 h4 h5 (ih (hc.sub fun _ e => e) hj)
  | ctorAlloc h1 h2 h3 h4 h5 h6 _ ih => exact .ctorAlloc h1 h2 h3 h4 h5 h6 (ih (hc.sub fun _ e => e) hj)
  | resetExcl h1 h2 h3 h4 h5 _ ih => exact .resetExcl h1 h2 h3 h4 h5 (ih (hc.sub fun _ e => e) hj)
  | resetShared h1 h2 h3 h4 h5 _ ih => exact .resetShared h1 h2 h3 h4 h5 (ih (hc.sub fun _ e => e) hj)
  | reuseAlloc h1 h2 h3 h4 h5 _ ih => exact .reuseAlloc h1 h2 h3 h4 h5 (ih (hc.sub fun _ e => e) hj)
  | reuseInPlace h1 h2 h3 h4 _ ih => exact .reuseInPlace h1 h2 h3 h4 (ih (hc.sub fun _ e => e) hj)
  | boxSmall h1 h2 h3 h4 _ ih => exact .boxSmall h1 h2 h3 h4 (ih (hc.sub fun _ e => e) hj)
  | boxWide h1 h2 h3 h4 h5 _ ih => exact .boxWide h1 h2 h3 h4 h5 (ih (hc.sub fun _ e => e) hj)
  | unboxSmall h1 h2 h3 h4 _ ih => exact .unboxSmall h1 h2 h3 h4 (ih (hc.sub fun _ e => e) hj)
  | unboxWide h1 h2 h3 h4 h5 h6 _ ih => exact .unboxWide h1 h2 h3 h4 h5 h6 (ih (hc.sub fun _ e => e) hj)
  | isShared h1 h2 h3 _ ih => exact .isShared h1 h2 h3 (ih (hc.sub fun _ e => e) hj)
  | fvarCopy h1 h2 h3 _ ih => exact .fvarCopy h1 h2 h3 (ih (hc.sub fun _ e => e) hj)
  | fapPrim h1 h2 h3 _ ih => exact .fapPrim h1 h2 h3 (ih (hc.sub fun _ e => e) hj)
  | fapLocal h1 h2 h3 h4 h5 h6 _ _ ihB ihK =>
    exact .fapLocal h1 h2 h3 h4 h5 h6 (ihB (hp _ (List.mem_of_find?_eq_some h4) _ h5) trivial)
      fun v hm hq => ihK v hm hq (hc.sub fun _ e => e) hj
  | fapExt h1 h2 h3 h4 h5 _ ihK => exact .fapExt h1 h2 h3 h4 h5 fun v hm hq => ihK v hm hq (hc.sub fun _ e => e) hj
  | fvarApp h1 h2 h3 h4 h5 _ ihK => exact .fvarApp h1 h2 h3 h4 h5 fun v hm hq => ihK v hm hq (hc.sub fun _ e => e) hj
  | inc h1 h2 h3 _ ih => exact .inc h1 h2 h3 (ih (hc.sub fun _ e => e) hj)
  | dec h1 h2 h3 _ ih => exact .dec h1 h2 h3 (ih (hc.sub fun _ e => e) hj)
  | decKnown h1 h2 h3 h4 _ ih => exact .decKnown h1 h2 h3 h4 (ih (hc.sub fun _ e => e) hj)
  | incPersistent h1 h2 _ ih => exact .incPersistent h1 h2 (ih (hc.sub fun _ e => e) hj)
  | decPersistent h1 h2 _ ih => exact .decPersistent h1 h2 (ih (hc.sub fun _ e => e) hj)
  | delPtr h1 h2 h3 _ ih => exact .delPtr h1 h2 h3 (ih (hc.sub fun _ e => e) hj)
  | delScalar h1 _ ih => exact .delScalar h1 (ih (hc.sub fun _ e => e) hj)
  | oset => obtain ⟨_ | n, hn⟩ := hc <;> cases hn
  | uset => obtain ⟨_ | n, hn⟩ := hc <;> cases hn
  | sset => obtain ⟨_ | n, hn⟩ := hc <;> cases hn
  | setTag => obtain ⟨_ | n, hn⟩ := hc <;> cases hn
  | cases h1 h2 h3 _ ih =>
    obtain ⟨alt, hm, rfl⟩ := selectAlt_mem h3
    exact .cases h1 h2 h3 (ih (hc.sub fun _ e => List.all_eq_true.1 e alt hm) hj)
  | jp _ ih =>
    exact .jp (ih (hc.sub fun _ e => (Bool.and_eq_true_iff.1 e).2)
      ⟨⟨hc.sub fun _ e => (Bool.and_eq_true_iff.1 e).1, hj⟩, jpsNoStore_filter hj _⟩)
  | jmp h1 h2 h3 _ ih =>
    have he := jpsNoStore_mem.1 hj _ (List.mem_of_find?_eq_some h2)
    exact .jmp h1 h2 h3 (ih he.1 ⟨he, jpsNoStore_filter he.2 _⟩)

/-- Without stores in the program every condition gives the same runs. -/
theorem LCNFEvalOn.iff_noStore (hp : ∀ d ∈ prog.decls, ∀ body, d.value = .code body → NoStore body) {c : Code .impure}
    (hc : NoStore c) (hj : jpsNoStore jps) : LCNFEvalOn ok prog ρ jps h c Q ↔ LCNFEvalOn ok' prog ρ jps h c Q :=
  ⟨.of_noStore hp hc hj, .of_noStore hp hc hj⟩

end LeanNative.Semantics.LCNFImpure
