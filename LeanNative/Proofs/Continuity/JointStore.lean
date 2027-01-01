import LeanNative.Proofs.Passes.UnpackWitness
import LeanNative.Proofs.Ingest.IngestSimHeap

/-!
# One model of the runtime: stores and integer functions (`LeanNative.Proofs.Continuity.JointStore`)

The two heap-level parts of `JointModel.joint`. Each is a function, so a call has at most one result.

* `store`: the functions that write a constructor (`ctor_set`, `ctor_set_usize`, `ctor_set_uint8/16/32/64`,
  `ctor_set_tag`) and `del_object`.
* `nat`: `is_scalar`, `box` and the integer functions that range specialization knows.

A model shows that laws about the runtime can hold together. It does not show that the C code obeys them.
-/

namespace LeanNative.Proofs.Continuity.Joint

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Semantics.LCNFImpure LeanNative.Transform
open LeanNative.Semantics.Wave1Specs LeanNative.IR.LCNFIngest
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.UnpackExt LeanNative.Proofs.Passes.ValNorm
open LeanNative.Transform.UnpackLoops (setter)
open LeanNative.Proofs.Passes.ScalarSetter (SetterSpec Fields bytes bytes_layout fresh write_fresh)
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (small)
open LeanNative.Transform.RangeSpec (ofNat toNat arith? cmp? cmpSym sizes)
open LeanNative.Proofs.Ingest

/-! ## Stores -/

/-- The cell after a store of a word of type `s` at byte `w` from the first field. -/
def putScalar (o : HeapObj) (w : Nat) (s : ScalarTy) (b : BitVec 64) : Option HeapObj :=
  if w < o.objs.length * 8 then none
  else match slotAt? (w - o.objs.length * 8) .i8 o.scalars with
    | some i => (writeBytesLE? o.scalars i (s.clamp b) s.byteSize).map fun sc => { o with scalars := sc }
    | none => (slotAt? (w - o.objs.length * 8) s o.scalars).map fun j =>
        { o with scalars := o.scalars.set j (s, s.clamp b) }

/-- The cell after a store; the arguments are those after the address. -/
def upd (f : String) (vs : List Val) (o : HeapObj) : Option HeapObj :=
  match vs with
  | [.word .i32 w, v] =>
    if f = setter then if w.toNat < o.objs.length then some { o with objs := o.objs.set w.toNat v } else none
    else match v with
      | .word s b =>
        if f = "lean_native_rt_ctor_set_usize" ∧ s = .usize then
          (fieldSlot? o (w.toNat * 8) .usize).map fun j => { o with scalars := o.scalars.set j (.usize, ScalarTy.usize.clamp b) }
        else if FoldScalarInit.shim s = some f then putScalar o w.toNat s b
        else none
      | _ => none
  | [.word .i8 t] => if f = "lean_native_rt_ctor_set_tag" then some { o with tag := t.toNat } else none
  | _ => none

/-- A store changes an object that nobody shares. `del_object` frees a cell and leaves its fields alone. -/
def store (f : String) (vs : List Val) (h : Heap) : Option Heap :=
  if f = "lean_native_rt_del_object" then match vs with
    | [v] => heapDelShallow h v
    | _ => none
  else match vs with
    | .ptr a :: vs => (h.lookup? a).bind fun o => if o.rc = 1 then (upd f vs o).map (h.writeCell a) else none
    | _ => none

theorem putScalar_rel {ρ : AMap} {o o' p : HeapObj} {w : Nat} {s : ScalarTy} {b : BitVec 64} (hr : ObjRel ρ o o')
    (hp : putScalar o w s b = some p) : ∃ p', putScalar o' w s b = some p' ∧ ObjRel ρ p p' ∧ p.rc = o.rc ∧ p.pers = o.pers ∧
      p.objs = o.objs := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  unfold putScalar at hp ⊢
  rw [h3, valsRel_length h4]
  split at hp
  · cases hp
  · rename_i hlt; rw [ite_eq_right hlt]
    split at hp
    · obtain ⟨sc, hw, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact ⟨{ o' with scalars := sc }, by simp only [hw, Option.map_some], ⟨h1, h2, rfl, h4, h5⟩, rfl, rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact ⟨{ o' with scalars := o.scalars.set j (s, s.clamp b) }, by simp only [hj, Option.map_some], ⟨h1, h2, rfl, h4, h5⟩,
        rfl, rfl, rfl⟩

/-- A store keeps the count and the mark, and puts only its argument into the object. -/
theorem upd_rel {ρ : AMap} {f : String} {vs ws : List Val} {o o' p : HeapObj} (hr : ObjRel ρ o o') (hv : ValsRel ρ vs ws)
    (hp : upd f vs o = some p) : ∃ p', upd f ws o' = some p' ∧ ObjRel ρ p p' ∧ p.rc = o.rc ∧ p.pers = o.pers ∧
      ∀ x ∈ p.objs, x ∈ o.objs ∨ (f = setter ∧ x ∈ vs) := by
  have ⟨h1, h2, h3, h4, h5⟩ := hr
  unfold upd at hp
  split at hp
  · rename_i w v
    match ws, hv with
    | [_, v'], ⟨rfl, hv, _⟩ =>
      simp only [upd]
      split at hp
      · rename_i hf; rw [ite_eq_left hf]
        split at hp
        · rename_i hw; cases hp
          rw [ite_eq_left ((valsRel_length h4) ▸ hw)]
          refine ⟨_, rfl, ⟨h1, h2, h3, valsRel_set hv _ h4, h5⟩, rfl, rfl, fun x hx => ?_⟩
          rcases List.mem_or_eq_of_mem_set hx with h | rfl
          · exact .inl h
          · exact .inr ⟨hf, by simp⟩
        · cases hp
      · rename_i hf; rw [ite_eq_right hf]
        cases v with
        | word s b =>
          cases hv
          dsimp only at hp ⊢
          split at hp
          · rename_i hu; rw [ite_eq_left hu]
            obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hp
            refine ⟨{ o' with scalars := o.scalars.set j (.usize, ScalarTy.usize.clamp b) }, ?_, ⟨h1, h2, rfl, h4, h5⟩, rfl, rfl,
              fun x hx => .inl hx⟩
            have : fieldSlot? o' (w.toNat * 8) .usize = some j := by
              simpa only [fieldSlot?, h3, valsRel_length h4] using hj
            simp only [this, h3, Option.map_some]
          · rename_i hu; rw [ite_eq_right hu]
            split at hp
            · rename_i hs; rw [ite_eq_left hs]
              obtain ⟨p', e, hr', e1, e2, e3⟩ := putScalar_rel hr hp
              exact ⟨p', e, hr', e1, e2, fun x hx => .inl (e3 ▸ hx)⟩
            · cases hp
        | _ => cases hp
  · match ws, hv with
    | [_], ⟨rfl, _⟩ =>
      simp only [upd]
      split at hp
      · rename_i hf; rw [ite_eq_left hf]; cases hp
        exact ⟨_, rfl, ⟨h1, rfl, h3, h4, h5⟩, rfl, rfl, fun x hx => .inl hx⟩
      · cases hp
  · cases hp

/-- What a store needs of a relation between heaps. -/
structure Moves (R : Heap → Heap → Prop) (ρ : AMap) (hR hO : Heap) : Prop where
  look : LookRel ρ hR hO
  write : ∀ a b o o1 o2, ρ a = some b → hR.lookup? a = some o → o1.minRc ≤ o1.rc → ObjRel ρ o1 o2 →
    R (hR.writeCell a o1) (hO.writeCell b o2)
  erase : ∀ a b o, ρ a = some b → hR.lookup? a = some o → R (hR.eraseCell a) (hO.eraseCell b)
  same : R hR hO

theorem moves_ren {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) : Moves (HeapRel n₀ ρ) ρ hR hO :=
  ⟨H.look, fun _ _ _ _ _ hab _ ho hr => heapRel_write H hab ho hr, fun _ _ _ hab _ => heapRel_erase H hab, H⟩

theorem moves_dead {ρ : AMap} {hR hO : Heap} (H : DRel ρ hR hO) : Moves (DRel ρ) ρ hR hO :=
  ⟨H.look, fun _ _ _ _ _ hab hl ho hr => drel_write H hab (H.owns hab (by simp [Heap.isLive, hl])) ho hr,
    fun _ _ _ hab hl => drel_erase H hab (by simp [Heap.isLive, hl]), H⟩

theorem store_rel {R : Heap → Heap → Prop} {ρ : AMap} {hR hO h' : Heap} (M : Moves R ρ hR hO) {f : String} {vs ws : List Val}
    (hv : ValsRel ρ vs ws) (hs : store f vs hR = some h') : ∃ h'', store f ws hO = some h'' ∧ R h' h'' := by
  unfold store at hs
  split at hs
  · rename_i hf; subst hf
    split at hs
    · rename_i v
      match ws, hv with
      | [v'], ⟨hv, _⟩ =>
        simp only [store, ↓reduceIte]
        cases v with
        | ptr a =>
          obtain ⟨b, hab, rfl⟩ := hv
          obtain ⟨o, hl, he⟩ := Option.bind_eq_some_iff.1 hs
          obtain ⟨o', hl', -, -, -, -, h5⟩ := M.look a b o hab hl
          split at he
          · cases he
          · rename_i hp; cases he
            exact ⟨_, by simp only [heapDelShallow, hl', Option.bind_some, h5, hp, Bool.false_eq_true, ↓reduceIte], M.erase a b o hab hl⟩
        | imm n => cases hv; cases hs; exact ⟨_, rfl, M.same⟩
        | _ => cases hs
    · cases hs
  · rename_i hf
    split at hs
    · rename_i a vs
      match ws, hv with
      | _ :: ws, ⟨⟨b, hab, rfl⟩, hv⟩ =>
        obtain ⟨o, hl, he⟩ := Option.bind_eq_some_iff.1 hs
        obtain ⟨o', hl', hr⟩ := M.look a b o hab hl
        split at he
        · rename_i hrc
          obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 he
          obtain ⟨p', hp', hr', e1, e2, -⟩ := upd_rel hr hv hp
          refine ⟨hO.writeCell b p', ?_, M.write a b o p p' hab hl ?_ hr'⟩
          · simp only [store, ite_eq_right hf, hl', Option.bind_some, hr.1, hrc, ↓reduceIte, hp', Option.map_some]
          · have := Heap.lookup?_minRc hl
            simpa only [HeapObj.minRc, e1, e2] using this
        · cases he
    · cases hs

theorem valsRel_self {vs : List Val} (ρ : AMap) (hρ : ∀ a, ρ a = some a) : ValsRel ρ vs vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih⟩
    cases v with
    | ptr a => exact ⟨a, hρ a, rfl⟩
    | _ => rfl

/-- What the cells of the new heap hold: old contents, and for `ctor_set` the argument. -/
theorem store_objs {f : String} {vs : List Val} {h h' : Heap} {P : Val → Prop} (hs : store f vs h = some h')
    (hh : ∀ c ∈ h.cells, ∀ v ∈ c.2.objs, P v) (hv : f = setter → ∀ v ∈ vs, P v) : ∀ c ∈ h'.cells, ∀ v ∈ c.2.objs, P v := by
  have look : ∀ {a o}, h.lookup? a = some o → ∀ v ∈ o.objs, P v := by
    intro a o hl v hv
    unfold Heap.lookup? at hl
    split at hl
    · rename_i b o' hf
      split at hl
      · cases hl; exact hh _ (List.mem_of_find?_eq_some hf) v hv
      · cases hl
    · cases hl
  unfold store at hs
  split at hs
  · split at hs
    · rename_i v
      cases v with
      | ptr a =>
        obtain ⟨o, -, he⟩ := Option.bind_eq_some_iff.1 hs
        split at he
        · cases he
        · cases he; exact fun c hc => hh c (List.mem_filter.1 hc).1
      | imm => cases hs; exact hh
      | _ => cases hs
    · cases hs
  · split at hs
    · rename_i a vs
      obtain ⟨o, hl, he⟩ := Option.bind_eq_some_iff.1 hs
      split at he
      · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 he
        obtain ⟨-, -, -, -, -, hm⟩ := upd_rel (ρ := some) (o' := o)
          ⟨rfl, rfl, rfl, valsRel_self _ fun _ => rfl, rfl⟩ (valsRel_self _ fun _ => rfl) hp
        intro c hc x hx
        rcases List.mem_cons.1 hc with rfl | hc
        · rcases hm x hx with h1 | ⟨hf, h1⟩
          · exact look hl x h1
          · exact hv hf x (List.mem_cons_of_mem _ h1)
        · exact hh c (List.mem_filter.1 hc).1 x hx
      · cases he
    · cases hs

/-! ### A store into the scalar area, in bytes and in fields -/

theorem slotAt_pre (s : ScalarTy) (y : ScalarTy × BitVec 64) (hy : y.1 = s) (post : Fields) :
    ∀ pre : Fields, slotAt? (bytes pre) s (pre ++ y :: post) = some pre.length
  | [] => by obtain ⟨t, b⟩ := y; cases hy; simp [bytes, slotAt?]
  | (t, b) :: pre => by
    have : 0 < t.byteSize := by cases t <;> decide
    simp only [bytes, List.cons_append, slotAt?]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, slotAt_pre s y hy post pre]
    rfl

theorem bytesAt (A B : Fields) : ∀ (n : Nat) (old b : BitVec 64) (k : Nat), n ≤ 8 → k ≤ n →
    writeBytesLE? (A ++ byteSlots n old ++ B) A.length b k =
      some (A ++ (byteSlots n b).take k ++ (byteSlots n old).drop k ++ B) := by
  have len : ∀ n (b : BitVec 64), (byteSlots n b).length = n := by
    intro n; induction n with
    | zero => intro b; rfl
    | succ n ih => intro b; simp [byteSlots, ih]
  have get : ∀ n (b : BitVec 64) k, k < n → (byteSlots n b)[k]? = some (.i8, ScalarTy.i8.clamp (b >>> (8 * k))) := by
    intro n; induction n with
    | zero => intro b k hk; omega
    | succ n ih =>
      intro b k hk
      cases k with
      | zero => simp [byteSlots]
      | succ k =>
        simp only [byteSlots, List.getElem?_cons_succ]
        rw [ih _ k (by omega), ← BitVec.shiftRight_add, show 8 + 8 * k = 8 * (k + 1) by omega]
  intro n old b k hn
  induction k with
  | zero => intro _; simp [writeBytesLE?]
  | succ k ih =>
    intro hk
    have hd : (byteSlots n old).drop k = (.i8, ScalarTy.i8.clamp (old >>> (8 * k))) :: (byteSlots n old).drop (k + 1) := by
      have h1 := get n old k (by omega)
      obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 h1
      rw [← h3, List.getElem_cons_drop]
    have hL : (A ++ (byteSlots n b).take k).length = A.length + k := by simp [len]; omega
    have hs : b >>> BitVec.ofNat 64 (8 * k) = b >>> (8 * k) := by
      show b >>> (BitVec.ofNat 64 (8 * k)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [writeBytesLE?, ih (by omega), Option.bind_eq_bind, Option.bind_some, hd]
    rw [List.append_assoc (A ++ _), ← hL, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.bind_some, ↓reduceIte]
    rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, List.take_add_one, get n b k (by omega)]
    simp [hs]

/-- On a cell cut into fields, a store changes exactly the field at its byte. -/
theorem putScalar_fields {f : String} {s : ScalarTy} (hs : FoldScalarInit.shim s = some f) {rc tag : Nat} {os : List Val} {pers : Bool}
    {pre post : Fields} {old b : BitVec 64} {w : Nat} (hw : w = 8 * os.length + bytes pre) :
    putScalar ⟨rc, tag, os, layoutScalars (pre ++ (s, old) :: post), pers⟩ w s b =
      some ⟨rc, tag, os, layoutScalars (pre ++ (s, s.clamp b) :: post), pers⟩ := by
  have key : ∀ n : Nat, n ≤ 8 → s.byteSize = n → 0 < n →
      (∀ c, slotBytes (s, c) = byteSlots n c) ∨ (s = .i8 ∧ n = 1) := by
    intro n _ hn _
    cases s <;> cases hs <;> subst hn <;> first | exact .inl fun _ => rfl | exact .inr ⟨rfl, rfl⟩
  have e1 : ¬ w < os.length * 8 := by omega
  have e2 : w - os.length * 8 = bytes (layoutScalars pre) := by rw [bytes_layout]; omega
  have n8 : s.byteSize ≤ 8 := by cases s <;> decide
  have n0 : 0 < s.byteSize := by cases s <;> decide
  simp only [putScalar, ScalarLayout.layout_append, ScalarLayout.layout_cons]
  rw [ite_eq_right e1, e2]
  rcases key _ n8 rfl n0 with hb | ⟨rfl, -⟩
  · obtain ⟨n, hn⟩ : ∃ n, s.byteSize = n + 1 := ⟨s.byteSize - 1, by omega⟩
    have hy : slotBytes (s, old) ++ layoutScalars post =
        (.i8, ScalarTy.i8.clamp old) :: (byteSlots n (old >>> 8) ++ layoutScalars post) := by rw [hb, hn]; rfl
    have h1 := slotAt_pre .i8 (.i8, ScalarTy.i8.clamp old) rfl (byteSlots n (old >>> 8) ++ layoutScalars post) (layoutScalars pre)
    have h2 := bytesAt (layoutScalars pre) (layoutScalars post) s.byteSize old (s.clamp b) s.byteSize n8 (Nat.le_refl _)
    have len : ∀ n (b : BitVec 64), (byteSlots n b).length = n := by
      intro n; induction n with
      | zero => intro b; rfl
      | succ n ih => intro b; simp [byteSlots, ih]
    rw [List.take_of_length_le (by rw [len]; omega), List.drop_of_length_le (by rw [len]; omega), ← hb, ← hb,
      List.append_nil, List.append_assoc, List.append_assoc] at h2
    rw [← hy] at h1
    simp only [h1, h2, Option.map_some]
  · have h1 := slotAt_pre .i8 (.i8, old) rfl (layoutScalars post) (layoutScalars pre)
    simp only [slotBytes, List.cons_append, List.nil_append, h1, ScalarTy.byteSize, writeBytesLE?, Option.bind_eq_bind,
      Option.bind_some, Nat.add_zero, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      ↓reduceIte, List.set_append_right _ _ (Nat.le_refl _), List.set_cons_zero, Option.map_some]
    have e : ScalarTy.i8.clamp (ScalarTy.i8.clamp b >>> BitVec.ofNat 64 (8 * 0)) = ScalarTy.i8.clamp b := by
      show ScalarTy.i8.clamp (ScalarTy.i8.clamp b >>> (BitVec.ofNat 64 (8 * 0)).toNat) = _
      simp only [Nat.mul_zero, BitVec.toNat_ofNat, Nat.zero_mod, BitVec.ushiftRight_zero]
      exact LeanNative.Proofs.Passes.RangeSpecRules.clamp_idem _ _
    rw [e]

theorem clampNat (s : ScalarTy) {n : Nat} (hn : n < 2 ^ s.bits) : (s.clamp (BitVec.ofNat 64 n)).toNat = n := by
  have h : (BitVec.ofNat 64 n).toNat = n := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (LeanNative.Proofs.Passes.RangeSpecRules.bits_le s)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [LeanNative.Proofs.Passes.RangeSpecRules.clamp_fix (by rw [h]; exact hn), h]

theorem shim_inj {s t : ScalarTy} {f : String} (h : FoldScalarInit.shim s = some f) (h' : FoldScalarInit.shim t = some f) : s = t := by
  have e := h.trans h'.symm
  revert e h; cases s <;> cases t <;> simp [FoldScalarInit.shim]

/-- **The laws of the scalar setters hold for `store`**: what the ingested code needs (`ShimAgreeOn.sset`) gives what the
    pass for scalar fields needs (`SetterSpec`). -/
theorem store_setter : SetterSpec fun f vs h Q => ∃ h', store f vs h = some h' ∧ Q .unit h' := by
  rintro s f h tag os pre post old off v Q hs hb - ⟨h', he, hq⟩
  have hf : f ≠ "lean_native_rt_del_object" ∧ f ≠ setter ∧ f ≠ "lean_native_rt_ctor_set_usize" := by
    cases s <;> cases hs <;> decide
  have hl : (fresh h tag os (layoutScalars (pre ++ (s, old) :: post))).lookup? h.nextAddr =
      some ⟨1, tag, os, layoutScalars (pre ++ (s, old) :: post), false⟩ := by simp [fresh, Heap.lookup?, Heap.writeCell]
  simp only [store, hf.1, ↓reduceIte, hl, Option.bind_some, upd, hf.2.1] at he
  cases v with
  | word t w =>
    simp only [hf.2.2, false_and, ↓reduceIte] at he
    split at he
    · rename_i ht
      obtain rfl := shim_inj hs ht
      rw [putScalar_fields hs hb, Option.map_some, write_fresh] at he
      cases he
      exact ⟨w, rfl, hq⟩
    · cases he
  | _ => cases he

/-- The store of an object, as the unpacking pass needs it. -/
theorem store_obj {a : Addr} {w : BitVec 64} {v : Val} {h : Heap} {o : HeapObj} (hl : h.lookup? a = some o) (hr : o.rc = 1)
    (hi : w.toNat < o.objs.length) :
    store setter [.ptr a, .word .i32 w, v] h = some (h.writeCell a { o with objs := o.objs.set w.toNat v }) := by
  have hd : setter ≠ "lean_native_rt_del_object" := by decide
  simp only [store, hd, ↓reduceIte, hl, Option.bind_some, hr, upd, hi, Option.map_some]

/-- A store answers only for a name of the store functions. -/
theorem store_name {f : String} {vs : List Val} {h h' : Heap} (hs : store f vs h = some h') :
    f = "lean_native_rt_del_object" ∨ f = setter ∨ f = "lean_native_rt_ctor_set_usize" ∨ f = "lean_native_rt_ctor_set_tag" ∨
      ∃ s, FoldScalarInit.shim s = some f := by
  unfold store at hs
  split at hs
  · rename_i e; exact .inl e
  split at hs
  · obtain ⟨o, -, hs⟩ := Option.bind_eq_some_iff.1 hs
    split at hs
    · obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 hs
      unfold upd at hp
      split at hp
      · split at hp
        · rename_i e; exact .inr (.inl e)
        split at hp
        · split at hp
          · rename_i e; exact .inr (.inr (.inl e.1))
          split at hp
          · rename_i e; exact .inr (.inr (.inr (.inr ⟨_, e⟩)))
          · cases hp
        · cases hp
      · split at hp
        · rename_i e; exact .inr (.inr (.inr (.inl e)))
        · cases hp
      · cases hp
    · cases hs
  · cases hs

/-- **The contract of the ingested code holds for `store`**, on every object and so on constructors. -/
theorem store_shimAgree {progN : ProgEnv}
    (hd : ∀ s, (s = "lean_native_rt_ctor_set" ∨ s = "lean_native_rt_ctor_set_usize" ∨
      s = "lean_native_rt_ctor_set_tag" ∨ s = "lean_native_rt_del_object" ∨
      ∃ ty sw, ssetShim? ty = .ok (s, sw)) → progN.decls.find? (·.name == s) = none)
    (hE : ∀ f vs h h' Q, store f vs h = some h' → Q .unit h' → progN.extCall f vs h Q) : ShimAgree progN where
  ext := hd
  oset := by
    intro h h' a i v Q hi _ _ hs hq
    refine hE _ _ _ _ _ ?_ hq
    have hc : (ScalarTy.i32.clamp (BitVec.ofNat 64 i)).toNat = i := clampNat .i32 hi
    unfold heapObjSet at hs
    split at hs
    · rename_i o hl
      split at hs
      · rename_i hr
        split at hs
        · rename_i hlt
          split at hs
          · cases hs
            have := store_obj (v := v) hl hr (w := ScalarTy.i32.clamp (BitVec.ofNat 64 i)) (by omega)
            rwa [hc] at this
          · cases hs
        · cases hs
      · cases hs
    · cases hs
  uset := by
    intro h h' a o i j b Q hi hl hf _ hs hq
    refine hE _ _ _ _ _ ?_ hq
    have hc : (ScalarTy.i32.clamp (BitVec.ofNat 64 i)).toNat = i := clampNat .i32 hi
    have n1 : "lean_native_rt_ctor_set_usize" ≠ "lean_native_rt_del_object" := by decide
    have n2 : "lean_native_rt_ctor_set_usize" ≠ setter := by decide
    unfold heapScalarSet at hs
    rw [hl] at hs
    simp only at hs
    split at hs
    · split at hs
      · rename_i hr
        split at hs
        · cases hs
          simp only [store, n1, ↓reduceIte, hl, Option.bind_some, hr, upd, n2, and_self, hc, hf, Option.map_some]
        · cases hs
      · cases hs
    · cases hs
  sset := by
    intro ty shim sw s h h' a o i off b Q hshim hty hlt _ hl _ hs hq
    refine hE _ _ _ _ _ ?_ hq
    have hc : (ScalarTy.i32.clamp (BitVec.ofNat 64 (8 * i + off))).toNat = i * 8 + off := by rw [clampNat .i32 hlt]; omega
    have hf : FoldScalarInit.shim s = some shim := by
      have hk := classify_of_scalarOfType hty
      cases s <;> simp [ssetShim?, hk, bind, Except.bind] at hshim <;> simp [FoldScalarInit.shim, hshim.1]
    have n1 : shim ≠ "lean_native_rt_del_object" ∧ shim ≠ setter ∧ shim ≠ "lean_native_rt_ctor_set_usize" := by
      cases s <;> cases hf <;> decide
    unfold writeLcnfScalar? at hs
    rw [hl] at hs
    simp only [Option.bind_eq_bind, Option.bind_some] at hs
    split at hs
    · cases hs
    rename_i hr
    have hr : o.rc = 1 := Decidable.not_not.1 hr
    split at hs
    · cases hs
    rename_i hlo
    simp only [store, n1, ↓reduceIte, hl, Option.bind_some, hr, upd, false_and, hf, hc, putScalar, hlo]
    split at hs
    · rename_i k hk
      obtain ⟨sc, hw, he⟩ := Option.bind_eq_some_iff.1 hs
      cases he
      simp only [hk, hw, Option.map_some, hr]
    · rename_i hk
      obtain ⟨j, hj, he⟩ := Option.bind_eq_some_iff.1 hs
      simp only [hk, hj, Option.map_some]
      unfold heapScalarSet at he
      rw [hl] at he
      simp only [hr, ↓reduceIte] at he
      split at he
      · split at he
        · exact he
        · cases he
      · cases he
  setTag := by
    intro h h' a c Q hc _ hs hq
    refine hE _ _ _ _ _ ?_ hq
    have hc : (ScalarTy.i8.clamp (BitVec.ofNat 64 c)).toNat = c := clampNat .i8 (Nat.lt_trans hc (by decide))
    have n1 : "lean_native_rt_ctor_set_tag" ≠ "lean_native_rt_del_object" := by decide
    unfold heapTagSet at hs
    split at hs
    · rename_i o hl
      split at hs
      · rename_i hr
        cases hs
        simp only [store, n1, ↓reduceIte, hl, Option.bind_some, hr, upd, hc, Option.map_some]
      · cases hs
    · cases hs
  del := by
    intro h h' v Q hs hq
    exact hE _ _ _ _ _ (by simpa only [store, ↓reduceIte] using hs) hq

/-! ## Integers -/

/-- `is_scalar`, `box` and the integer functions of range specialization. They do not look at the heap. A result that an
    immediate number can not hold (`2 ^ 63` or more) is no answer, and `is_scalar` has none for a value that is no object:
    in memory `unit` is the immediate number 0. -/
def nat (f : String) (vs : List Val) : Option Val :=
  match vs with
  | [v] =>
    if f = "lean_native_rt_is_scalar" then if isObjVal v then some (.word .i8 (if small v then 1 else 0)) else none
    else match v with
      | .word s w =>
        if f = "lean_native_rt_box" ∧ s = .i64 ∧ w.toNat < 2 ^ 63 then some (.imm w.toNat)
        else if toNat.any (fun p => p.1 == f && p.2 == s) ∧ (s.clamp w).toNat < 2 ^ 63 then some (.imm (s.clamp w).toNat)
        else none
      | .imm n => if n < 2 ^ 63 then (ofNat.lookup f).map fun s => .word s (s.clamp (BitVec.ofNat 64 n)) else none
      | _ => none
  | [.imm n, .imm m] =>
    match arith? f, cmp? f with
    | some op, _ => if op.eval n m < 2 ^ 63 then some (.imm (op.eval n m)) else none
    | none, some op => some (.word .i8 (if op.eval n m then 1 else 0))
    | none, none => none
  | _ => none

/-- A renaming of addresses does not change the answer. -/
theorem nat_rel {ρ : AMap} {f : String} {vs ws : List Val} {r : Val} (hv : ValsRel ρ vs ws) (hn : nat f vs = some r) :
    nat f ws = some r := by
  match vs, ws, hv with
  | [], [], _ => exact hn
  | [v], [w], ⟨h, _⟩ =>
    cases v with
    | ptr a =>
      obtain ⟨b, -, rfl⟩ := h
      unfold nat at hn ⊢
      dsimp only at hn ⊢
      split at hn
      · rename_i e; rw [ite_eq_left e]; exact hn
      · cases hn
    | _ => cases h; exact hn
  | [v, u], [w, x], ⟨h, h', _⟩ =>
    cases v with
    | imm => cases u with
      | imm => cases h; cases h'; exact hn
      | _ => simp [nat] at hn
    | _ => simp [nat] at hn
  | _ :: _ :: _ :: _, _, _ => simp [nat] at hn

/-- The answer is an immediate number below `2 ^ 63` or a word in normal form. -/
theorem nat_result {f : String} {vs : List Val} {r : Val} (hn : nat f vs = some r) :
    (∃ n, r = .imm n ∧ n < 2 ^ 63) ∨ ∃ s w, r = .word s w ∧ s.clamp w = w := by
  have bit : ∀ c : Bool, ScalarTy.i8.clamp (if c then 1 else 0) = (if c then 1 else 0) := by decide
  unfold nat at hn
  split at hn
  · split at hn
    · split at hn
      · cases hn; exact .inr ⟨_, _, rfl, bit _⟩
      · cases hn
    split at hn
    · split at hn
      · rename_i h; cases hn; exact .inl ⟨_, rfl, h.2.2⟩
      split at hn
      · rename_i h; cases hn; exact .inl ⟨_, rfl, h.2⟩
      · cases hn
    · split at hn
      · obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 hn
        exact .inr ⟨_, _, rfl, LeanNative.Proofs.Passes.RangeSpecRules.clamp_idem _ _⟩
      · cases hn
    · cases hn
  · split at hn
    · split at hn
      · rename_i h; cases hn; exact .inl ⟨_, rfl, h⟩
      · cases hn
    · cases hn; exact .inr ⟨_, _, rfl, by simpa using bit _⟩
    · cases hn
  · cases hn

end LeanNative.Proofs.Continuity.Joint
