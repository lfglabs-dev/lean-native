import LeanNative.Proofs.Continuity.JointStore
import LeanNative.Proofs.Passes.RangeSpecBack

/-!
# One model of the runtime that meets the laws together (`LeanNative.Proofs.Continuity.JointModel`)

`joint` is one meaning of the external functions. Arrays can be made, filled, read, written and measured
(`ArrayShim.arrayModel`), constructors can be written (`store`), numbers can be tested, boxed and computed with (`nat`),
and `unbox` may give any word for a pointer. C gives one word, which comes from the machine address. The heap of the
model numbers its cells and does not say where they are in memory, so the model leaves the word open.

The theorems show that the laws of the stages and of the ingested code hold for `joint` at the same time, so these
premises do not contradict one another. They do not show that the C code obeys the laws.
-/

namespace LeanNative.Proofs.Continuity.Joint

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Semantics.LCNFImpure LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.UnpackExt LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.ScalarSetter (SetterSpec)
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (small)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec)
open LeanNative.Proofs.Passes.ArrayShim LeanNative.Proofs.Passes.ObjTypes
open LeanNative.Analysis.ObjTypes (outside)
open LeanNative.Transform.RangeSpec (ofNat toNat arith? cmp? cmpSym sizes)
open LeanNative.Transform.UnpackLoops (setter deleter)
open LeanNative.Proofs.Ingest

/-! ## Arrays -/

/-- An array has fewer than `2 ^ 61` elements: each takes eight bytes. -/
def Bound (f : String) (v : Val) : Prop := f = "lean_native_rt_array_get_size" → ∃ n, n ≤ 2 ^ 61 - 1 ∧ v = .imm n

def arr : ExtOracle := fun f vs h Q => arrayModel f vs h fun v h' => Q v h' ∧ Bound f v

def arrNames : List String :=
  ["lean_native_rt_mk_empty_array_with_capacity", "lean_native_rt_mk_array", "lean_native_rt_array_push",
    "lean_native_rt_array_fget_borrowed", "lean_native_rt_array_fget", "lean_native_rt_array_uget_borrowed",
    "lean_native_rt_array_uget", "lean_native_rt_array_fset", "lean_native_rt_array_uset", "lean_native_rt_array_size",
    "lean_native_rt_array_get_size"]

theorem arrayModel_name {f : String} {vs : List Val} {h : Heap} {Q : Val → Heap → Prop} (hc : arrayModel f vs h Q) :
    f ∈ arrNames := by
  rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    decide

theorem arrayModel_mono {f : String} {vs : List Val} {h : Heap} {Q Q' : Val → Heap → Prop} (hi : ∀ v h', Q v h' → Q' v h')
    (hc : arrayModel f vs h Q) : arrayModel f vs h Q' := by
  rcases hc with ⟨n, a, b, q⟩ | ⟨n, a, b, c, q⟩ | ⟨n, a, b, c, d, e, g, q⟩ | ⟨n, a, b, c, d, e, g, i, j, k, q⟩ |
    ⟨n, a, b, c, d, e, g, i, j, k, q⟩ | ⟨n, a, b, c, d, e, g, i, j, q⟩ | ⟨n, a, b, c, d, e, g, i, j, k, q⟩ |
    ⟨n, a, b, c, d, e, g, i, q⟩ | ⟨n, a, b, c, d, e, g, i, q⟩
  · exact .inl ⟨n, a, b, hi _ _ q⟩
  · exact .inr (.inl ⟨n, a, b, c, hi _ _ q⟩)
  · exact .inr (.inr (.inl ⟨n, a, b, c, d, e, g, fun v h' ho => hi _ _ (q v h' ho)⟩))
  · exact .inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, k, hi _ _ q⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, k, hi _ _ q⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, hi _ _ q⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, k, hi _ _ q⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, hi _ _ q⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨n, a, b, c, d, e, g, i, hi _ _ q⟩)))))))

theorem arr_mono {f : String} {vs : List Val} {h : Heap} {Q Q' : Val → Heap → Prop} (hi : ∀ v h', Q v h' → Q' v h')
    (hc : arr f vs h Q) : arr f vs h Q' := arrayModel_mono (fun _ _ q => ⟨hi _ _ q.1, q.2⟩) hc

theorem unbound {f : String} (hf : f ≠ "lean_native_rt_array_get_size") (v : Val) : Bound f v := fun e => absurd e hf

theorem arr_spec : ArrayShimSpec arr where
  mkEmpty cap h Q hc :=
    have ⟨h1, h2⟩ := arrayModel_spec.mkEmpty cap h _ hc
    ⟨h1.1, arrayModel_mono (fun _ _ q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) h2⟩
  mkArray len n h Q hc :=
    have ⟨h1, h2⟩ := arrayModel_spec.mkArray len n h _ hc
    ⟨h1.1, arrayModel_mono (fun _ _ q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) h2⟩
  pushImm a elems n h Q hl ha hc :=
    have ⟨⟨v, h', h1, h2⟩, h3⟩ := arrayModel_spec.pushImm a elems n h _ hl ha hc
    ⟨⟨v, h', h1, h2.1⟩, arrayModel_mono (fun _ _ q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) h3⟩
  fgetImm fn a rc elems {_} idx v h Q hfn hl he hc := (arrayModel_spec.fgetImm fn a rc elems idx v h _ hfn hl he hc).1
  ugetImm fn a rc elems {_} idx h Q hfn hl ha hc :=
    have ⟨i, hi, e, hq⟩ := arrayModel_spec.ugetImm fn a rc elems idx h _ hfn hl ha hc
    ⟨i, hi, e, hq.1⟩
  fsetPost v idx n h Q hc :=
    arrayModel_mono (fun _ _ q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) (arrayModel_spec.fsetPost v idx n h _ hc)
  fsetReplaceImm a e1 e2 j o1 o2 n2 h1 h2 Q hl1 hl2 hlen he1 he2 hc :=
    have ⟨hlt, hq, hr⟩ := arrayModel_spec.fsetReplaceImm a e1 e2 j o1 o2 n2 h1 h2 _ hl1 hl2 hlen he1 he2 hc
    ⟨hlt, hq.1, fun _ hp => hr _ ⟨hp, unbound (by decide) _⟩⟩
  usetExclImm a elems idx n h Q hl ha hc :=
    have ⟨i, e, hi, hq⟩ := arrayModel_spec.usetExclImm a elems idx n h _ hl ha hc
    ⟨i, e, hi, hq.1⟩
  arraySize a rc elems {_} h Q hl hlt hc := (arrayModel_spec.arraySize a rc elems h _ hl hlt hc).1
  arrayGetSize a rc elems {_} h Q hl hlt hc := (arrayModel_spec.arrayGetSize a rc elems h _ hl hlt hc).1
  pureQuery fn args h Q hfn hc :=
    arrayModel_mono (fun _ _ q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) (arrayModel_spec.pureQuery fn args h _ hfn hc)

/-- Renaming addresses keeps an answer that is a number. -/
theorem bound_rel {ρ : AMap} {f : String} {v w : Val} (hv : ValRel ρ v w) (hb : Bound f v) : Bound f w := fun e => by
  obtain ⟨n, hn, rfl⟩ := hb e; exact ⟨n, hn, hv⟩

theorem arr_rename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf arr m) := by
  intro f vs ws hR hO ρ Q hc H hV
  have h1 := arrayModel_extRename n₀ m f vs ws hR hO ρ _ hc H hV
  simp only [progOf] at h1
  refine arrayModel_mono (Q' := fun v h' => Lift n₀ ρ Q v h' ∧ Bound f v) ?_ h1
  rintro w hO' ⟨ρ', e, v, hR', ⟨hq, hb⟩, hv, hh⟩
  exact ⟨⟨ρ', e, v, hR', hq, hv, hh⟩, bound_rel hv hb⟩

theorem arr_dead (m : Module) : ExtDead (progOf arr m) := by
  intro f vs ws hR hO ρ Q hc H hV
  have h1 := arrayModel_dead m f vs ws hR hO ρ _ hc H hV
  simp only [progOf] at h1
  refine arrayModel_mono (Q' := fun v h' => LiftD ρ Q v h' ∧ Bound f v) ?_ h1
  rintro w hO' ⟨ρ', e, v, hR', ⟨hq, hb⟩, hv, hh⟩
  exact ⟨⟨ρ', e, v, hR', hq, hv, hh⟩, bound_rel hv hb⟩

theorem arr_norm (m : Module) : ExtNorm (progOf arr m) := by
  intro f vs h Q hc ha hh
  have := arrayModel_extNorm m f vs h _ hc ha hh
  simp only [progOf] at this
  exact arrayModel_mono (Q' := fun v h' => (Q v h' ∧ ValNorm v ∧ HeapNorm h') ∧ Bound f v)
    (fun _ _ q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) this

/-- Array functions give objects, except `array_size`, and put only objects into a heap of objects. -/
theorem arr_conf {f : String} {vs : List Val} {h : Heap} {Q : Val → Heap → Prop} (hh : HeapConf h) (hc : arr f vs h Q) :
    arr f vs h fun v h' => Q v h' ∧ (f ≠ "lean_native_rt_array_size" → isObjVal v = true) ∧ HeapConf h' := by
  have imms : ∀ {xs : List Val}, AllImm xs → ∀ x ∈ xs, isObjVal x = true := fun ha x hx => by
    obtain ⟨n, rfl⟩ := ha x hx; rfl
  have fresh : ∀ {h : Heap} {xs : List Val}, HeapConf h → AllImm xs → HeapConf (freshArr h xs) := fun hh ha => by
    intro c hc x hx
    rcases List.mem_cons.mp hc with rfl | hm
    · exact imms ha x hx
    · exact hh c (List.mem_filter.mp hm).1 x hx
  have put : ∀ {a : Addr} {o o' : HeapObj} {i n : Nat}, h.lookup? a = some o → o'.objs = o.objs.set i (.imm n) →
      HeapConf (h.writeCell a o') := fun hl e => hh.writeCell _ fun x hx => by
    rw [e] at hx
    rcases List.mem_or_eq_of_mem_set hx with h1 | rfl
    · exact hh.lookup hl x h1
    · rfl
  rcases hc with ⟨n, a, b, q⟩ | ⟨n, a, b, c, q⟩ | ⟨n, a, b, c, d, e, g, q⟩ | ⟨n, a, b, c, d, e, g, i, j, k, q⟩ |
    ⟨n, a, b, c, d, e, g, i, j, k, q⟩ | ⟨n, a, b, c, d, e, g, i, j, q⟩ | ⟨n, a, b, c, d, e, g, i, j, k, q⟩ |
    ⟨n, a, b, c, d, e, g, i, q⟩ | ⟨n, a, b, c, d, e, g, i, q⟩
  · exact .inl ⟨n, a, b, ⟨q.1, fun _ => rfl, fresh hh (fun _ h => nomatch h)⟩, q.2⟩
  · exact .inr (.inl ⟨n, a, b, c, ⟨q.1, fun _ => rfl, fresh hh fun x hx => ⟨_, List.eq_of_mem_replicate hx⟩⟩, q.2⟩)
  · refine .inr (.inr (.inl ⟨n, a, b, c, d, e, g, fun v h' ho => ⟨⟨(q v h' ho).1, ?_⟩, (q v h' ho).2⟩⟩))
    have all : AllImm (c ++ [.imm b]) := fun x hx => by
      rcases List.mem_append.1 hx with h1 | h1
      · exact e x h1
      · exact ⟨b, List.mem_singleton.1 h1⟩
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => rfl, hh.writeCell _ (imms all)⟩
    · exact ⟨fun _ => rfl, fresh (hh.eraseCell _) all⟩
  · exact .inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, k, ⟨q.1, fun _ => rfl, hh⟩, q.2⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, k, ⟨q.1, fun _ => rfl, hh⟩, q.2⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, ⟨q.1, fun _ => rfl, put i rfl⟩, q.2⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, j, k, ⟨q.1, fun _ => rfl, put j rfl⟩, q.2⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, a, b, c, d, e, g, i, ⟨q.1, fun hn => absurd n hn, hh⟩, q.2⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨n, a, b, c, d, e, g, i, ⟨q.1, fun _ => rfl, hh⟩, q.2⟩)))))))

/-! ## The model -/

/-- What `unbox` may give for `v`: the number of an immediate one, and any word for another value. -/
def Unboxed (v : Val) (w : BitVec 64) : Prop := ∀ n, v = .imm n → n < 2 ^ 63 → w = BitVec.ofNat 64 n

/-- **The model.** At most one of the four parts answers for a name (`arr_only`, `store_only`, `nat_only`). -/
def joint : ExtOracle := fun f vs h Q =>
  (f = "lean_native_rt_unbox" ∧ ∃ v, vs = [v] ∧ ∀ w, Unboxed v w → Q (.word .i64 w) h) ∨
  arr f vs h Q ∨
  (∃ h', store f vs h = some h' ∧ Q .unit h') ∨
  ∃ r, nat f vs = some r ∧ Q r h

def storeNames : List String :=
  ["lean_native_rt_del_object", setter, "lean_native_rt_ctor_set_usize", "lean_native_rt_ctor_set_tag",
    "lean_native_rt_ctor_set_uint8", "lean_native_rt_ctor_set_uint16", "lean_native_rt_ctor_set_uint32",
    "lean_native_rt_ctor_set_uint64"]

def natNames : List String :=
  ["lean_native_rt_is_scalar", "lean_native_rt_box", "lean_native_rt_nat_add", "lean_native_rt_nat_sub",
    "lean_native_rt_nat_mul", "lean_native_rt_nat_div", "lean_native_rt_nat_mod", "lean_native_rt_nat_dec_lt",
    "lean_native_rt_nat_dec_le", "lean_native_rt_nat_dec_eq"] ++ ofNat.map (·.1) ++ toNat.map (·.1)

theorem store_mem {f : String} {vs : List Val} {h h' : Heap} (hs : store f vs h = some h') : f ∈ storeNames := by
  rcases store_name hs with rfl | rfl | rfl | rfl | ⟨s, e⟩ <;> first | decide | (cases s <;> cases e <;> decide)

theorem nat_mem {f : String} {vs : List Val} {r : Val} (hn : nat f vs = some r) : f ∈ natNames := by
  unfold nat at hn
  split at hn
  · split at hn
    · rename_i e; subst e; decide
    split at hn
    · split at hn
      · rename_i e; obtain ⟨rfl, -⟩ := e; decide
      split at hn
      · rename_i e
        obtain ⟨p, hp, e⟩ := List.any_eq_true.1 e.1
        have : p.1 = f := by simp only [Bool.and_eq_true, beq_iff_eq] at e; exact e.1
        exact List.mem_append_right _ (List.mem_map.2 ⟨p, hp, this⟩)
      · cases hn
    · split at hn
      · obtain ⟨s, e, -⟩ := Option.map_eq_some_iff.1 hn
        obtain ⟨l, r, hr, -⟩ := List.lookup_eq_some_iff.mp e
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨(f, s), by rw [hr]; simp, rfl⟩))
      · cases hn
    · cases hn
  · split at hn
    · rename_i op h
      have e : op.sym = f := eq_of_beq (List.find?_some (p := (RangeSpec.Arith.sym · == f)) h)
      subst e; cases op <;> decide
    · rename_i op _ h
      have e : cmpSym op = f := eq_of_beq (List.find?_some (p := (cmpSym · == f)) h)
      subst e; cases op <;> decide
    · cases hn
  · cases hn

theorem names_apart : (∀ f ∈ arrNames, f ∉ storeNames ∧ f ∉ natNames ∧ f ≠ "lean_native_rt_unbox") ∧
    (∀ f ∈ storeNames, f ∉ natNames ∧ f ≠ "lean_native_rt_unbox") ∧ "lean_native_rt_unbox" ∉ natNames := by decide

theorem arr_only {f : String} (hf : f ∈ arrNames) : joint f = arr f := by
  funext vs h Q
  have ⟨h1, h2, h3⟩ := names_apart.1 f hf
  refine propext ⟨?_, fun hc => .inr (.inl hc)⟩
  rintro (⟨e, -⟩ | hc | ⟨h', hs, -⟩ | ⟨r, hn, -⟩)
  · exact absurd e h3
  · exact hc
  · exact absurd (store_mem hs) h1
  · exact absurd (nat_mem hn) h2

theorem store_only {f : String} (hf : f ∈ storeNames) :
    joint f = fun vs h Q => ∃ h', store f vs h = some h' ∧ Q .unit h' := by
  funext vs h Q
  have ⟨h2, h3⟩ := names_apart.2.1 f hf
  refine propext ⟨?_, fun hc => .inr (.inr (.inl hc))⟩
  rintro (⟨e, -⟩ | hc | hc | ⟨r, hn, -⟩)
  · exact absurd e h3
  · exact absurd hf (names_apart.1 f (arrayModel_name hc)).1
  · exact hc
  · exact absurd (nat_mem hn) h2

theorem nat_only {f : String} (hf : f ∈ natNames) : joint f = fun vs h Q => ∃ r, nat f vs = some r ∧ Q r h := by
  funext vs h Q
  refine propext ⟨?_, fun hc => .inr (.inr (.inr hc))⟩
  rintro (⟨rfl, -⟩ | hc | ⟨h', hs, -⟩ | hc)
  · exact absurd hf names_apart.2.2
  · exact absurd hf (names_apart.1 f (arrayModel_name hc)).2.1
  · exact absurd hf (names_apart.2.1 f (store_mem hs)).1
  · exact hc

/-! ## The laws of the stages -/

theorem joint_array : ArrayShimSpec joint where
  mkEmpty := by rw [arr_only (by decide)]; exact arr_spec.mkEmpty
  mkArray := by rw [arr_only (by decide)]; exact arr_spec.mkArray
  pushImm := by rw [arr_only (by decide)]; exact arr_spec.pushImm
  fgetImm fn a rc elems {_} idx v h Q hfn := by
    rw [arr_only (by rcases hfn with rfl | rfl <;> decide)]; exact arr_spec.fgetImm fn a rc elems idx v h Q hfn
  ugetImm fn a rc elems {_} idx h Q hfn := by
    rw [arr_only (by rcases hfn with rfl | rfl <;> decide)]; exact arr_spec.ugetImm fn a rc elems idx h Q hfn
  fsetPost := by rw [arr_only (by decide)]; exact arr_spec.fsetPost
  fsetReplaceImm := by rw [arr_only (by decide)]; exact arr_spec.fsetReplaceImm
  usetExclImm := by rw [arr_only (by decide)]; exact arr_spec.usetExclImm
  arraySize := by rw [arr_only (by decide)]; exact arr_spec.arraySize
  arrayGetSize := by rw [arr_only (by decide)]; exact arr_spec.arrayGetSize
  pureQuery fn args h Q hfn := by
    rw [arr_only (by rcases hfn with rfl | rfl | rfl <;> decide)]; exact arr_spec.pureQuery fn args h Q hfn

theorem joint_setter : SetterSpec joint := by
  intro s f h tag os pre post old off v Q hs hb hm hc
  rw [store_only (by cases s <;> cases hs <;> decide)] at hc
  exact store_setter s f h tag os pre post old off v Q hs hb hm hc

theorem joint_obj : ObjSetterSpec joint := by
  intro a w v h o Q hl hr hi _ _ _
  rw [store_only (by decide)]
  simp only [store_obj hl hr hi, Option.some.injEq, exists_eq_left']

theorem joint_range : RangeShimSpec joint where
  test v hv h Q hq := .inr (.inr (.inr ⟨_, by simp only [nat, ↓reduceIte, hv], hq⟩))
  unbox v h Q hq := .inl ⟨rfl, v, rfl, fun w hw => hq w hw⟩
  box n hn h Q hq := by
    have e : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hb : "lean_native_rt_box" ≠ "lean_native_rt_is_scalar" := by decide
    exact .inr (.inr (.inr ⟨.imm n, by
      simp only [nat, hb, ↓reduceIte, LeanNative.Proofs.Passes.RangeFactsProofs.word64, e, hn, and_self], hq⟩))
  arith op n m hn hm ho h Q hc := by
    rw [nat_only (by cases op <;> decide)] at hc
    obtain ⟨r, e, hq⟩ := hc
    have ha : arith? op.sym = some op := by cases op <;> decide
    simp only [nat, ha] at e
    rw [ite_eq_left ho] at e; cases e
    exact hq
  cmp op n m hn hm h Q hc := by
    rw [nat_only (by cases op <;> decide)] at hc
    obtain ⟨r, e, hq⟩ := hc
    have ha : arith? (cmpSym op) = none := by cases op <;> decide
    have hc : cmp? (cmpSym op) = some op := by cases op <;> decide
    simp only [nat, ha, hc, Option.some.injEq] at e
    subst e; exact hq
  ofNat f s hf n hn h Q hc := by
    simp only [ofNat, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [nat_only (by decide)] at hc
      obtain ⟨r, e, hq⟩ := hc
      simp only [nat, hn, ↓reduceIte] at e
      cases e; exact hq
  toNat f s hf v h Q hc := by
    simp only [toNat, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [nat_only (by decide)] at hc
      obtain ⟨r, e, hq⟩ := hc
      cases v with
      | word s w =>
        cases s <;> first
          | (refine ⟨w, rfl, fun hw => ?_⟩
             unfold nat at e; dsimp only at e
             rw [ite_eq_right (by decide), ite_eq_right (by rintro ⟨h, -⟩; exact absurd h (by decide)),
               ite_eq_left ⟨by decide, hw⟩] at e
             cases e; exact hq)
          | (exfalso; unfold nat at e; dsimp only at e
             rw [ite_eq_right (by decide), ite_eq_right (by rintro ⟨h, -⟩; exact absurd h (by decide)),
               ite_eq_right (by rintro ⟨h, -⟩; exact absurd h (by decide))] at e
             cases e)
      | imm n =>
        exfalso; unfold nat at e; dsimp only at e
        rw [ite_eq_right (by decide)] at e
        split at e <;> cases e
      | _ => exact absurd e (by simp [nat])
  size f hi hf v h Q hc := by
    simp only [sizes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [arr_only (by decide)] at hc ⊢
      exact arrayModel_mono (fun _ _ q => ⟨⟨q.1, q.2 rfl⟩, q.2⟩) hc
    all_goals
      exfalso
      rcases hc with ⟨e, -⟩ | hc | ⟨h', hs, -⟩ | ⟨r, hn, -⟩
      · exact absurd e (by decide)
      · exact absurd (arrayModel_name hc) (by decide)
      · exact absurd (store_mem hs) (by decide)
      · exact absurd (nat_mem hn) (by decide)

theorem joint_unpack : UnpackShims joint where
  store := joint_obj
  delete a h o Q hl hp hc := by
    rw [store_only (by decide)] at hc
    obtain ⟨h', e, hq⟩ := hc
    simp only [store, deleter, ↓reduceIte, heapDelShallow, hl, Option.bind_some, hp, Bool.false_eq_true] at e
    cases e; exact hq
  word n hn h Q hq := by
    have h1 : (ofNat.lookup UnpackLoops.wordSym) = some .i64 := by decide
    have h2 : UnpackLoops.wordSym ≠ "lean_native_rt_is_scalar" := by decide
    exact .inr (.inr (.inr ⟨_, by simp only [nat, h1, h2, hn, ↓reduceIte, Option.map_some,
      LeanNative.Proofs.Passes.AiPccJoinProofs.i64_clamp]; rfl, hq⟩))
  range := joint_range

/-- Renaming keeps what `unbox` may give. -/
theorem unboxed_back {ρ : AMap} {v v' : Val} {w : BitVec 64} (hv : ValRel ρ v v') (hw : Unboxed v' w) : Unboxed v w := by
  rintro n rfl hn
  cases hv; exact hw _ rfl hn

theorem nat_noPtr {ρ : AMap} {f : String} {vs : List Val} {r : Val} (hn : nat f vs = some r) : ValRel ρ r r := by
  rcases nat_result hn with ⟨n, rfl, -⟩ | ⟨s, w, rfl, -⟩ <;> rfl

theorem joint_rename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf joint m) := by
  intro f vs ws hR hO ρ Q hc H hV
  rcases hc with ⟨rfl, v, rfl, hq⟩ | hc | ⟨h', hs, hq⟩ | ⟨r, hn, hq⟩
  · match ws, hV with
    | [v'], ⟨hv, _⟩ =>
      exact .inl ⟨rfl, v', rfl, fun w hw => ⟨ρ, aext_refl ρ, _, hR, hq w (unboxed_back hv hw), rfl, H⟩⟩
  · exact .inr (.inl (arr_rename n₀ m f vs ws hR hO ρ Q hc H hV))
  · obtain ⟨h'', e, H'⟩ := store_rel (moves_ren H) hV hs
    exact .inr (.inr (.inl ⟨h'', e, ρ, aext_refl ρ, .unit, h', hq, rfl, H'⟩))
  · exact .inr (.inr (.inr ⟨r, nat_rel hV hn, ρ, aext_refl ρ, r, hR, hq, nat_noPtr hn, H⟩))

theorem joint_dead (m : Module) : ExtDead (progOf joint m) := by
  intro f vs ws hR hO ρ Q hc H hV
  rcases hc with ⟨rfl, v, rfl, hq⟩ | hc | ⟨h', hs, hq⟩ | ⟨r, hn, hq⟩
  · match ws, hV with
    | [v'], ⟨hv, _⟩ =>
      exact .inl ⟨rfl, v', rfl, fun w hw => ⟨ρ, aext_refl ρ, _, hR, hq w (unboxed_back hv hw), rfl, H⟩⟩
  · exact .inr (.inl (arr_dead m f vs ws hR hO ρ Q hc H hV))
  · obtain ⟨h'', e, H'⟩ := store_rel (moves_dead H) hV hs
    exact .inr (.inr (.inl ⟨h'', e, ρ, aext_refl ρ, .unit, h', hq, rfl, H'⟩))
  · exact .inr (.inr (.inr ⟨r, nat_rel hV hn, ρ, aext_refl ρ, r, hR, hq, nat_noPtr hn, H⟩))

/-- The names that give no object have a signature that says so. -/
theorem objExt_bool {f : String} {sigs : List (String × List LNIRType × LNIRType)} {s} (hs : outside sigs f = some s)
    (hf : f ∈ "lean_native_rt_unbox" :: "lean_native_rt_array_size" :: storeNames ++
      ["lean_native_rt_is_scalar", "lean_native_rt_nat_dec_lt", "lean_native_rt_nat_dec_le", "lean_native_rt_nat_dec_eq"] ++
      ofNat.map (·.1)) : s.2 = false := by
  simp only [storeNames, ofNat, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  repeat' (first | (rcases hf with rfl | hf) | subst hf)
  all_goals (cases hs; rfl)

theorem nat_word {f : String} {vs : List Val} {t : ScalarTy} {w : BitVec 64} (hn : nat f vs = some (.word t w)) :
    f ∈ ["lean_native_rt_is_scalar", "lean_native_rt_nat_dec_lt", "lean_native_rt_nat_dec_le", "lean_native_rt_nat_dec_eq"] ++
      ofNat.map (·.1) := by
  unfold nat at hn
  split at hn
  · split at hn
    · rename_i e; subst e; decide
    split at hn
    · split at hn
      · cases hn
      split at hn <;> cases hn
    · split at hn
      · obtain ⟨s, e, -⟩ := Option.map_eq_some_iff.1 hn
        obtain ⟨l, r, hr, -⟩ := List.lookup_eq_some_iff.mp e
        exact List.mem_append_right _ (List.mem_map.2 ⟨(f, s), by rw [hr]; simp, rfl⟩)
      · cases hn
    · cases hn
  · split at hn
    · split at hn <;> cases hn
    · rename_i op _ h
      have e : cmpSym op = f := eq_of_beq (List.find?_some (p := (cmpSym · == f)) h)
      subst e; cases op <;> decide
    · cases hn
  · cases hn

theorem joint_norm (m : Module) : ExtNorm (progOf joint m) := by
  intro f vs h Q hc ha hh
  rcases hc with ⟨rfl, v, rfl, hq⟩ | hc | ⟨h', hs, hq⟩ | ⟨r, hn, hq⟩
  · exact .inl ⟨rfl, v, rfl, fun w hw => ⟨hq w hw, LeanNative.Proofs.Passes.AiPccJoinProofs.i64_clamp w, hh⟩⟩
  · exact .inr (.inl (arr_norm m f vs h Q hc ha hh))
  · exact .inr (.inr (.inl ⟨h', hs, hq, trivial, store_objs hs hh fun _ => ha⟩))
  · refine .inr (.inr (.inr ⟨r, hn, hq, ?_, hh⟩))
    rcases nat_result hn with ⟨n, rfl, -⟩ | ⟨s, w, rfl, e⟩
    · trivial
    · exact e

/-- What a call of `ctor_set` with a result looks like. -/
theorem store_inv {vs : List Val} {h h' : Heap} (hs : store setter vs h = some h') : ∃ a w v o,
    vs = [.ptr a, .word .i32 w, v] ∧ h.lookup? a = some o ∧ h' = h.writeCell a { o with objs := o.objs.set w.toNat v } := by
  have n1 : setter ≠ "lean_native_rt_del_object" := by decide
  have n2 : setter ≠ "lean_native_rt_ctor_set_tag" := by decide
  unfold store at hs
  rw [ite_eq_right n1] at hs
  split at hs
  · rename_i a vs
    obtain ⟨o, hl, he⟩ := Option.bind_eq_some_iff.1 hs
    split at he
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 he
      unfold upd at hp
      split at hp
      · rw [ite_eq_left rfl] at hp
        split at hp <;> cases hp
        exact ⟨_, _, _, o, rfl, hl, rfl⟩
      · rw [ite_eq_right n2] at hp; cases hp
      · cases hp
    · cases he
  · cases hs

theorem joint_objExt (sigs) : ObjExt sigs joint := by
  intro f s hs vs h Q hv hh hc
  rcases hc with ⟨rfl, v, rfl, hq⟩ | hc | ⟨h', hst, hq⟩ | ⟨r, hn, hq⟩
  · have b := objExt_bool hs (by decide)
    exact .inl ⟨rfl, v, rfl, fun w hw => ⟨hq w hw, fun e => absurd (b.symm.trans e) (by decide), hh⟩⟩
  · refine .inr (.inl (arr_mono (fun v h' q => ⟨q.1, fun e => q.2.1 ?_, q.2.2⟩) (arr_conf hh hc)))
    rintro rfl
    exact absurd ((objExt_bool hs (by decide)).symm.trans e) (by decide)
  · have b := objExt_bool hs (by
      have := store_mem hst
      simp only [List.cons_append, List.mem_cons, List.mem_append]; exact .inr (.inr (.inl (.inl this))))
    refine .inr (.inr (.inl ⟨h', hst, hq, fun e => absurd (b.symm.trans e) (by decide), ?_⟩))
    by_cases hf : f = setter
    · subst hf
      cases hs
      obtain ⟨a, w, v, o, rfl, hl, rfl⟩ := store_inv hst
      refine hh.writeCell a fun x hx => ?_
      rcases List.mem_or_eq_of_mem_set hx with h1 | rfl
      · exact hh.lookup hl x h1
      · exact hv.2.2.1 rfl
    · exact store_objs hst hh fun e => absurd e hf
  · refine .inr (.inr (.inr ⟨r, hn, hq, fun e => ?_, hh⟩))
    rcases nat_result hn with ⟨n, rfl, -⟩ | ⟨t, w, rfl, -⟩
    · rfl
    · have := nat_word hn
      refine absurd ((objExt_bool hs ?_).symm.trans e) (by decide)
      rw [List.mem_append] at this ⊢
      exact this.elim (fun h => .inl (List.mem_append_right _ h)) .inr

/-- The law of sums. No final theorem takes it: `RangeSpecBack.stay_ok` does, which says when a loop needs no way back. -/
theorem joint_sum : LeanNative.Proofs.Passes.RangeSpecBack.SumLaw joint := by
  rintro vs h ⟨Q, hc⟩
  rw [nat_only (by decide)] at hc ⊢
  obtain ⟨r, e, -⟩ := hc
  refine ⟨r, e, ?_⟩
  unfold nat at e
  split at e
  · exfalso
    exact absurd (e : nat "lean_native_rt_nat_add" [_] = _) (by
      rename_i v; cases v <;> simp [toNat, ofNat, List.lookup])
  · rename_i n m
    have ha : arith? "lean_native_rt_nat_add" = some .add := by decide
    simp only [ha] at e
    split at e <;> cases e
    intro v hv k hk he
    cases he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨n, rfl, Nat.le_add_right n m⟩
    · exact ⟨m, rfl, Nat.le_add_left m n⟩
  · cases e

/-- The functions that the ingested code calls to write a constructor, as `ShimAgreeOn` lists them. -/
theorem joint_shims {raw : Module} (hd : ∀ f ∈ storeNames, raw.decls.find? (·.name == f) = none) :
    ShimAgree (progOf joint raw) :=
  store_shimAgree (by
    rintro s (rfl | rfl | rfl | rfl | ⟨ty, sw, h⟩)
    · exact hd _ (by decide)
    · exact hd _ (by decide)
    · exact hd _ (by decide)
    · exact hd _ (by decide)
    · refine hd _ ?_
      unfold LeanNative.IR.LCNFIngest.ssetShim? at h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · split at h <;> cases h <;> decide)
    fun _ _ _ h' _ hs hq => .inr (.inr (.inl ⟨h', hs, hq⟩))

end LeanNative.Proofs.Continuity.Joint
