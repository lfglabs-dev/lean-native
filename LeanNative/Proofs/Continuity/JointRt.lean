import LeanNative.Proofs.Continuity.JointCalls
import LeanNative.Proofs.Continuity.RtModel
import LeanNative.Proofs.Continuity.RtEmit

/-!
# The joint model in memory (`LeanNative.Proofs.Continuity.JointRt`)

`joint` (`JointModel`) gives the external functions a meaning on heaps. Here memory gets a model that obeys it: the
construction of `RtModel`, with `pick` as the meaning of the declared functions. `base_laws` is the law structure `RtLaws` of
the emitted code for `joint` and the table `base`, which has the array functions and the integer functions; `isScalar_obeys` and
`box_obeys` add the two that lowering also calls by itself. `unbox` follows in `JointLaws`.

This is a witness: it shows that the laws do not contradict each other. It does not show that the C runtime obeys them.
-/

namespace LeanNative.Proofs.Continuity.Joint

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.RuntimeAbi
open LeanNative.Proofs.Lowering.RtSim LeanNative.Proofs.Continuity.RtModel
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.ArrayShim LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Ingest (isObjVal)
open LeanNative.Proofs.Passes.ValNorm (clamp_clamp)
open LeanNative.Transform.RangeSpec (ofNat toNat arith? cmp?)

/-! ## The functions of the table -/

/-- The declared integer functions, with their C types. `usize` is not among them: memory cannot tell it from `uint64`, and a
word of eight bits is no argument of the model's relation. -/
def ints : RtTable :=
  [("lean_native_rt_nat_add", [.ptr 0, .ptr 0], .obj), ("lean_native_rt_nat_sub", [.ptr 0, .ptr 0], .obj),
   ("lean_native_rt_nat_mul", [.ptr 0, .ptr 0], .obj), ("lean_native_rt_nat_div", [.ptr 0, .ptr 0], .obj),
   ("lean_native_rt_nat_mod", [.ptr 0, .ptr 0], .obj), ("lean_native_rt_nat_dec_lt", [.ptr 0, .ptr 0], .scalar .i8),
   ("lean_native_rt_nat_dec_le", [.ptr 0, .ptr 0], .scalar .i8), ("lean_native_rt_nat_dec_eq", [.ptr 0, .ptr 0], .scalar .i8),
   ("lean_native_rt_uint64_of_nat", [.ptr 0], .scalar .i64), ("lean_native_rt_uint32_of_nat", [.ptr 0], .scalar .i32),
   ("lean_native_rt_uint8_of_nat", [.ptr 0], .scalar .i8), ("lean_native_rt_uint64_to_nat", [.int .i64], .obj),
   ("lean_native_rt_uint32_to_nat", [.int .i32], .obj), ("lean_native_rt_uint16_to_nat", [.int .i16], .obj)]

/-- The declared array functions. Those with a `usize` index or result are left out for the same reason. -/
def arrays : RtTable :=
  [("lean_native_rt_mk_empty_array_with_capacity", [.ptr 0], .obj), ("lean_native_rt_mk_array", [.ptr 0, .ptr 0], .obj),
   ("lean_native_rt_array_push", [.ptr 0, .ptr 0], .obj), ("lean_native_rt_array_fget_borrowed", [.ptr 0, .ptr 0], .obj),
   ("lean_native_rt_array_fget", [.ptr 0, .ptr 0], .obj),
   ("lean_native_rt_array_fset", [.ptr 0, .ptr 0, .ptr 0], .obj), ("lean_native_rt_array_get_size", [.ptr 0], .obj)]

/-- One of the outcomes that `joint` allows. `push` works in place, as C does when the capacity is large enough. -/
def pick : Meaning := fun f vs h =>
  match f, vs with
  | "lean_native_rt_mk_empty_array_with_capacity", [.imm _] => some (.ptr h.nextAddr, freshArr h [])
  | "lean_native_rt_mk_array", [.imm len, .imm n] => some (.ptr h.nextAddr, freshArr h (List.replicate len (.imm n)))
  | "lean_native_rt_array_push", [.ptr a, .imm n] =>
    (h.lookup? a).map fun o => (.ptr a, h.writeCell a { o with objs := o.objs ++ [.imm n] })
  | "lean_native_rt_array_fget_borrowed", [.ptr a, .imm i] | "lean_native_rt_array_fget", [.ptr a, .imm i] =>
    (h.lookup? a).bind fun o => o.objs[i]?.map (·, h)
  | "lean_native_rt_array_fset", [.ptr a, .imm i, .imm n] =>
    (h.lookup? a).map fun o => (.ptr a, h.writeCell a { o with objs := o.objs.set i (.imm n) })
  | "lean_native_rt_array_get_size", [.ptr a] =>
    (h.lookup? a).bind fun o => if o.objs.length ≤ 2 ^ 61 - 1 then some (.imm o.objs.length, h) else none
  | f, vs => (nat f vs).map (·, h)

theorem mem_of_table {t : RtTable} {f ltys rty} (h : rtTable t f = some (ltys, rty)) : (f, ltys, rty) ∈ t := by
  obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.mp h
  exact e ▸ by simp

/-- An integer function treats a value and its image in memory alike. -/
theorem nat_nh {f ltys rty vs v} {r : Ren} (hf : (f, ltys, rty) ∈ ints) (hn : nat f vs = some v) :
    nat f (vs.map (nv r)) = some (nv r v) ∧ Fits rty v ∧ ∀ a, v ≠ .ptr a := by
  have h1 : f ≠ "lean_native_rt_is_scalar" ∧ f ≠ "lean_native_rt_box" ∧ ¬ (f = "lean_native_rt_usize_to_nat") ∧
      (∀ s, ofNat.lookup f = some s → s ≠ .usize ∧ rty = .scalar s) ∧
      (∀ s, toNat.any (fun p => p.1 == f && p.2 == s) = true → s ≠ .usize ∧ rty = .obj) ∧
      (∀ op, arith? f = some op → rty = .obj) ∧ (∀ op, arith? f = none → cmp? f = some op → rty = .scalar .i8) := by
    have all : ∀ e ∈ ints, e.1 ≠ "lean_native_rt_is_scalar" ∧ e.1 ≠ "lean_native_rt_box" ∧ ¬ (e.1 = "lean_native_rt_usize_to_nat") ∧
      (∀ s ∈ ofNat.lookup e.1, s ≠ .usize ∧ e.2.2 = .scalar s) ∧
      (∀ s ∈ [ScalarTy.i1, .i8, .i16, .i32, .i64, .usize], toNat.any (fun p => p.1 == e.1 && p.2 == s) = true → s ≠ .usize ∧ e.2.2 = .obj) ∧
      (∀ op ∈ arith? e.1, e.2.2 = .obj) ∧ (arith? e.1 = none → ∀ op ∈ cmp? e.1, e.2.2 = .scalar .i8) := by decide +kernel
    obtain ⟨a, b, c, d, e, g, h⟩ := all _ hf
    exact ⟨a, b, c, d, fun s => e s (by cases s <;> decide), g, fun op h1 => h h1 op⟩
  obtain ⟨hs, hb, -, ho, ht, ha, hc⟩ := h1
  match vs with
  | [v'] =>
    unfold nat at hn ⊢
    simp only [List.map_cons, List.map_nil]
    rw [ite_eq_right hs] at hn ⊢
    cases v' with
    | word s w =>
      simp only [hb, false_and, ↓reduceIte] at hn
      split at hn
      · rename_i h; cases hn
        obtain ⟨hu, rfl⟩ := ht s h.1
        have e : ns s = s := by cases s <;> first | rfl | exact absurd rfl hu
        refine ⟨?_, h.2, by simp⟩
        simp only [nv, e, hb, false_and, ↓reduceIte, h, and_self]
      · cases hn
    | imm n =>
      simp only at hn
      split at hn
      · rename_i h
        obtain ⟨s, e, rfl⟩ := Option.map_eq_some_iff.1 hn
        obtain ⟨hu, rfl⟩ := ho s e
        have e' : ns s = s := by cases s <;> first | rfl | exact absurd rfl hu
        exact ⟨by simp only [nv, h, e, e', ↓reduceIte, Option.map_some], ⟨rfl, clamp_clamp _ _⟩, by simp⟩
      · cases hn
    | _ => cases hn
  | [.imm n, .imm m] =>
    have e : nat f ([.imm n, .imm m].map (nv r)) = nat f [.imm n, .imm m] := rfl
    rw [e, hn]
    unfold nat at hn
    split at hn
    · rename_i op h
      split at hn
      · rename_i hlt; cases hn
        cases ha op h
        exact ⟨rfl, hlt, by simp⟩
      · cases hn
    · rename_i op h h'; cases hn
      cases hc op h h'
      exact ⟨rfl, fits_i8 _, by simp⟩
    · cases hn
  | [] => cases hn
  | [.ptr _, _] | [.unit, _] | [.word _ _, _] | [.imm _, .ptr _] | [.imm _, .unit] | [.imm _, .word _ _] => simp [nat] at hn
  | _ :: _ :: _ :: _ => simp [nat] at hn

/-- The declared functions of one model; `is_scalar`, `box` and `unbox` come later. -/
def base : RtTable := arrays ++ ints

theorem pick_ints {f ltys rty} (hf : (f, ltys, rty) ∈ ints) (vs h) : pick f vs h = (nat f vs).map (·, h) := by
  have hn : f ∈ ints.map (·.1) := List.mem_map.2 ⟨_, hf, rfl⟩
  have : ∀ g ∈ arrays.map (·.1), g ≠ f := by
    have all : ∀ f ∈ ints.map (·.1), ∀ g ∈ arrays.map (·.1), g ≠ f := by decide
    exact all f hn
  unfold pick
  split <;> first | rfl | exact absurd rfl (this _ (by decide))

/-- The heap after a new array of numbers. -/
theorem new_nh {r : Ren} {n : Nat} {h : Heap} {xs : List Val} (H : Inv r n h) (hx : ∀ v ∈ xs, ∃ k, v = .imm k ∧ k < 2 ^ 63) :
    Next r n h (put r h.nextAddr n) (n + 1) (freshArr h xs) ∧
      nv (put r h.nextAddr n) (.ptr h.nextAddr) = .ptr n ∧
      nh (put r h.nextAddr n) (n + 1) (freshArr h xs) = freshArr (nh r n h) xs := by
  have hw : xs.all (valWellFormed h) = true := List.all_eq_true.2 fun v hv => by obtain ⟨k, rfl, -⟩ := hx v hv; rfl
  have hc : heapAlloc h arrTag xs [] = some (.ptr h.nextAddr, freshArr h xs) := by
    unfold heapAlloc; rw [hw]; rfl
  obtain ⟨-, hn, H', e⟩ := alloc_nh hc H (fun v hv => by obtain ⟨k, rfl, hk⟩ := hx v hv; exact hk) (Nat.lt_succ_self n)
    (Nat.le_succ n) fun c hc => Nat.ne_of_lt (H.blocks _ (H.cells c hc).1)
  refine ⟨⟨H', Nat.le_refl _, by rw [hn]; exact Nat.le_succ _, fun a ha => put_lt r ha,
    by rw [hn]; exact Nat.le_of_eq (Nat.succ_add_eq_add_succ _ _)⟩, congrArg Val.ptr (put_self r _ n), e.trans ?_⟩
  have hm : xs.map (nv r) = xs := by
    refine (List.map_congr_left fun v hv => ?_).trans (List.map_id _)
    obtain ⟨k, rfl, -⟩ := hx v hv; rfl
  rw [hm]; rfl

/-- The heap after a write to an array. -/
theorem set_nh {r : Ren} {n : Nat} {h : Heap} {a : Addr} {o : HeapObj} {xs : List Val} (H : Inv r n h)
    (hl : h.lookup? a = some o) (hx : ∀ v ∈ xs, v ∈ o.objs ∨ ∃ k, v = .imm k ∧ k < 2 ^ 63) :
    Next r n h r n (h.writeCell a { o with objs := xs }) ∧
      nh r n (h.writeCell a { o with objs := xs }) = (nh r n h).writeCell (r a) { no r o with objs := xs.map (nv r) } :=
  ⟨(Same.write H hl fun v hv => by
      rcases hx v hv with h1 | ⟨k, rfl, hk⟩
      · exact (H.look hl).2 v h1
      · exact ⟨hk, fun _ e => by cases e⟩).to, nh_write (H.at hl) _⟩

theorem pick_arrays {f vs h r} (hf : f ∈ arrays.map (·.1)) (he : pick f vs h = some r) :
    (f = "lean_native_rt_mk_empty_array_with_capacity" ∧ ∃ c, vs = [.imm c] ∧ r = (.ptr h.nextAddr, freshArr h [])) ∨
    (f = "lean_native_rt_mk_array" ∧ ∃ len n, vs = [.imm len, .imm n] ∧
      r = (.ptr h.nextAddr, freshArr h (List.replicate len (.imm n)))) ∨
    (f = "lean_native_rt_array_push" ∧ ∃ a n o, vs = [.ptr a, .imm n] ∧ h.lookup? a = some o ∧
      r = (.ptr a, h.writeCell a { o with objs := o.objs ++ [.imm n] })) ∨
    ((f = "lean_native_rt_array_fget_borrowed" ∨ f = "lean_native_rt_array_fget") ∧ ∃ a i o v, vs = [.ptr a, .imm i] ∧
      h.lookup? a = some o ∧ o.objs[i]? = some v ∧ r = (v, h)) ∨
    (f = "lean_native_rt_array_fset" ∧ ∃ a i n o, vs = [.ptr a, .imm i, .imm n] ∧ h.lookup? a = some o ∧
      r = (.ptr a, h.writeCell a { o with objs := o.objs.set i (.imm n) })) ∨
    (f = "lean_native_rt_array_get_size" ∧ ∃ a o, vs = [.ptr a] ∧ h.lookup? a = some o ∧ o.objs.length ≤ 2 ^ 61 - 1 ∧
      r = (.imm o.objs.length, h)) := by
  unfold pick at he
  split at he
  · cases he; exact .inl ⟨rfl, _, rfl, rfl⟩
  · cases he; exact .inr (.inl ⟨rfl, _, _, rfl, rfl⟩)
  · obtain ⟨o, hl, rfl⟩ := Option.map_eq_some_iff.1 he
    exact .inr (.inr (.inl ⟨rfl, _, _, o, rfl, hl, rfl⟩))
  · obtain ⟨o, hl, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 he
    exact .inr (.inr (.inr (.inl ⟨.inl rfl, _, _, o, v, rfl, hl, hv, rfl⟩)))
  · obtain ⟨o, hl, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 he
    exact .inr (.inr (.inr (.inl ⟨.inr rfl, _, _, o, v, rfl, hl, hv, rfl⟩)))
  · obtain ⟨o, hl, rfl⟩ := Option.map_eq_some_iff.1 he
    exact .inr (.inr (.inr (.inr (.inl ⟨rfl, _, _, _, o, rfl, hl, rfl⟩))))
  · obtain ⟨o, hl, he⟩ := Option.bind_eq_some_iff.1 he
    split at he
    · rename_i hn; cases he
      exact .inr (.inr (.inr (.inr (.inr ⟨rfl, _, o, rfl, hl, hn, rfl⟩))))
    · cases he
  · obtain ⟨w, hn, -⟩ := Option.map_eq_some_iff.1 he
    have all : ∀ f ∈ arrays.map (·.1), f ∉ natNames := by decide
    exact absurd (nat_mem hn) (all _ hf)

theorem base_fits : ExtFits 0 (rtTable base) pick where
  shims := by decide +kernel
  args f ltys rty h := by
    have all : ∀ e ∈ base, LLVMType.int .i8 ∉ e.2.1 := by decide +kernel
    exact all _ (mem_of_table h)
  res f ltys rty r n h vs v h' hs H _ hv he := by
    have num : ∀ {k}, Val.imm k ∈ vs → k < 2 ^ 63 := fun hk => by
      obtain ⟨t, ht⟩ := hv _ hk
      cases t <;> first | exact ht | exact ht.elim
    rcases List.mem_append.1 (mem_of_table hs) with hm | hm
    · have ho : rty = .obj := by
        have all : ∀ e ∈ arrays, e.2.2 = .obj := by decide
        exact all _ hm
      subst ho
      rcases pick_arrays (List.mem_map.2 ⟨_, hm, rfl⟩) he with ⟨rfl, c, rfl, e⟩ | ⟨rfl, len, k, rfl, e⟩ | ⟨rfl, a, k, o, rfl, hl, e⟩ |
        ⟨hf, a, i, o, w, rfl, hl, hw, e⟩ | ⟨rfl, a, i, k, o, rfl, hl, e⟩ | ⟨rfl, a, o, rfl, hl, hn, e⟩ <;> cases e
      · obtain ⟨N, e1, e2⟩ := new_nh (xs := []) H (by simp)
        exact ⟨_, _, by rw [e1, e2]; rfl, N, trivial, by rintro _ ⟨⟩; exact Nat.lt_succ_self _⟩
      · obtain ⟨N, e1, e2⟩ := new_nh (xs := List.replicate len (.imm k)) H
          fun v hv => ⟨k, List.eq_of_mem_replicate hv, num (by simp)⟩
        exact ⟨_, _, by rw [e1, e2]; rfl, N, trivial, by rintro _ ⟨⟩; exact Nat.lt_succ_self _⟩
      · obtain ⟨N, e⟩ := set_nh (xs := o.objs ++ [.imm k]) H hl fun v hv => (List.mem_append.1 hv).imp id fun hv =>
          ⟨k, List.mem_singleton.1 hv, num (by simp)⟩
        refine ⟨r, n, ?_, N, trivial, by rintro _ ⟨⟩; exact (H.look hl).1⟩
        show ((nh r n h).lookup? (r a)).map _ = _
        rw [H.read hl, e]; simp [no, nv]
      · obtain ⟨hf1, hp⟩ := (H.look hl).2 _ (List.mem_of_getElem? hw)
        refine ⟨r, n, ?_, .refl H, hf1, hp⟩
        have e2 : ((nh r n h).lookup? (r a)).bind (fun o => o.objs[i]?.map (·, nh r n h)) = some (nv r v, nh r n h) := by
          rw [H.read hl]; simp [no, hw]
        rcases hf with rfl | rfl <;> exact e2
      · obtain ⟨N, e⟩ := set_nh (xs := o.objs.set i (.imm k)) H hl fun v hv => (List.mem_or_eq_of_mem_set hv).imp id fun hv =>
          ⟨k, hv, num (by simp)⟩
        refine ⟨r, n, ?_, N, trivial, by rintro _ ⟨⟩; exact (H.look hl).1⟩
        show ((nh r n h).lookup? (r a)).map _ = _
        rw [H.read hl, e]; simp [no, nv, List.map_set]
      · refine ⟨r, n, ?_, .refl H, ?_, by simp⟩
        · show ((nh r n h).lookup? (r a)).bind _ = _
          rw [H.read hl]; simp only [no, Option.bind_some, List.length_map, hn, ↓reduceIte, nv]
        · show o.objs.length < 2 ^ 63
          omega
    · rw [pick_ints hm] at he ⊢
      obtain ⟨w, hn, e⟩ := Option.map_eq_some_iff.1 he
      cases e
      obtain ⟨e, hf, hp⟩ := nat_nh (r := r) hm hn
      exact ⟨r, n, by rw [e]; rfl, .refl H, hf, fun a ha => absurd ha (hp a)⟩

/-- **The emitted code may take the outcome of `pick`**: an answer of `joint` holds for it. -/
theorem joint_pick {f s} (hs : rtTable base f = some s) {vs h Q} (hj : joint f vs h Q) : semOf pick f vs h Q := by
  rcases List.mem_append.1 (mem_of_table (ltys := s.1) (rty := s.2) hs) with hm | hm
  · have hm : f ∈ arrays.map (·.1) := List.mem_map.2 ⟨_, hm, rfl⟩
    have all : ∀ f ∈ arrays.map (·.1), f ∈ arrNames ∧ f ≠ "lean_native_rt_array_uget_borrowed" ∧
      f ≠ "lean_native_rt_array_uget" ∧ f ≠ "lean_native_rt_array_uset" ∧ f ≠ "lean_native_rt_array_size" := by decide
    obtain ⟨ha, n1, n2, n3, n4⟩ := all _ hm
    rw [arr_only ha] at hj
    rcases hj with ⟨rfl, c, rfl, q⟩ | ⟨rfl, len, k, rfl, q⟩ | ⟨rfl, a, k, xs, rfl, -, hl, q⟩ |
      ⟨hf, a, i, rc, xs, w, p, rfl, hl, hw, q⟩ | ⟨hf | hf, -⟩ | ⟨rfl, a, i, k, xs, w, rfl, hl, hw, q⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ |
      ⟨rfl, a, rc, xs, p, rfl, hl, -, q, hb⟩
    · exact ⟨_, rfl, q.1⟩
    · exact ⟨_, rfl, q.1⟩
    · refine ⟨_, show (h.lookup? a).map _ = _ by rw [hl]; rfl, (q _ _ (.inl ⟨rfl, rfl⟩)).1⟩
    · have e : (h.lookup? a).bind (fun o => o.objs[i]?.map (·, h)) = some (.imm w, h) := by rw [hl]; simp [hw]
      rcases hf with rfl | rfl <;> exact ⟨_, e, q.1⟩
    · exact absurd hf n1
    · exact absurd hf n2
    · exact ⟨_, show (h.lookup? a).map _ = _ by rw [hl]; rfl, q.1⟩
    · exact absurd hf n3
    · exact absurd hf n4
    · obtain ⟨n, hn, e⟩ := hb rfl
      cases e
      refine ⟨(.imm xs.length, h), ?_, q⟩
      show (h.lookup? a).bind _ = _
      rw [hl]; simp only [Option.bind_some, hn, ↓reduceIte]
  · have hn : f ∈ ints.map (·.1) := List.mem_map.2 ⟨_, hm, rfl⟩
    have all : ∀ f ∈ ints.map (·.1), f ∈ natNames := by decide
    rw [nat_only (all _ hn)] at hj
    obtain ⟨r, e, q⟩ := hj
    exact ⟨(r, h), by rw [pick_ints hm, e]; rfl, q⟩

/-- The heaps whose counts fit into the `int` of C, with a next free address of at most `2 ^ 60`. -/
def Small : SafeHeap := fun h => h.nextAddr ≤ 2 ^ 60 ∧ ∀ c ∈ h.cells, c.2.rc < 2 ^ 31

instance : DecidablePred Small := fun h => by unfold Small; infer_instance

/-- No call may stop. -/
abbrev Never : StopsAt := fun _ _ _ => False

/-- `Stops` and `Safe` fit the model of the table `base`. -/
abbrev Admits (Stops : StopsAt) (Safe : SafeHeap) : Prop := Allows 0 (rtTable base) pick Stops Safe (Holds 0)

theorem allows : Admits Never Small := allows_small fun _ h => h.1

theorem base_laws {Stops : StopsAt} {Safe : SafeHeap} (G : Admits Stops Safe) :
    RtLaws (model (rtTable base) pick) Stops Safe (Holds 0) (rtTable base) joint :=
  have L := laws_on base_fits G
  { L with ext := fun f l r hf => ObeysOn.weaken (L.ext f l r hf) fun _ _ _ q => ⟨joint_pick hf q.1, q.2⟩ }

/-! ## `is_scalar` and `box`, which lowering also calls by itself -/

theorem nat_two {f} (ha : arith? f = none) (hc : cmp? f = none) (v w l) : nat f (v :: w :: l) = none := by
  unfold nat; split <;> simp_all

theorem isScalar_obeys {Stops : StopsAt} {Safe : SafeHeap} (G : Admits Stops Safe) :
    ObeysOn (model (rtTable base) pick) Stops (Holds 0) (Holds 0) "lean_native_rt_is_scalar" [.ptr 0]
    (.scalar .i8) fun vs h Q => joint "lean_native_rt_is_scalar" vs h Q ∧ ∀ v h', Q v h' → Safe h' := by
  refine obeys G _ (step_shim (base_fits.shims _ (by decide))) (by decide) ?_
  rintro r n h vs Q H - hv ⟨hj, -⟩
  rw [nat_only (by decide)] at hj
  obtain ⟨w, hn, hq⟩ := hj
  match vs, hn with
  | [.imm k], hn =>
    have hk : k < 2 ^ 63 := by obtain ⟨t, ht⟩ := hv (.imm k) (by simp); cases t <;> first | exact ht | cases ht
    have e : w = .word .i8 1 := by simpa [nat, Proofs.Ingest.isObjVal, Passes.NatCountdownSpecProofs.small, hk, eq_comm] using hn
    subst e; exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨⟨rfl, by decide⟩, rfl⟩⟩
  | [.ptr _], hn =>
    have e : w = .word .i8 0 := by simpa [nat, Proofs.Ingest.isObjVal, Passes.NatCountdownSpecProofs.small, eq_comm] using hn
    subst e; exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨⟨rfl, by decide⟩, rfl⟩⟩
  | [.word _ _], hn => simp [nat, Proofs.Ingest.isObjVal] at hn
  | [.unit], hn => simp [nat, Proofs.Ingest.isObjVal] at hn
  | [], hn => simp [nat] at hn
  | _ :: _ :: _, hn => rw [nat_two (by decide) (by decide)] at hn; cases hn

theorem box_obeys {Stops : StopsAt} {Safe : SafeHeap} (G : Admits Stops Safe) :
    ObeysOn (model (rtTable base) pick) Stops (Holds 0) (Holds 0) "lean_native_rt_box" [.int .i64]
    .obj fun vs h Q => joint "lean_native_rt_box" vs h Q ∧ ∀ v h', Q v h' → Safe h' := by
  refine obeys G _ (step_shim (base_fits.shims _ (by decide))) (by decide) ?_
  rintro r n h vs Q H - - ⟨hj, -⟩
  rw [nat_only (by decide)] at hj
  obtain ⟨w, hn, hq⟩ := hj
  have no : ∀ s, toNat.any (fun p => p.1 == "lean_native_rt_box" && p.2 == s) = false := by intro s; cases s <;> decide
  match vs, hn with
  | [.word s b], hn =>
    unfold nat at hn
    simp only [no, Bool.false_eq_true, false_and, ↓reduceIte, true_and] at hn
    rw [ite_eq_right (by decide)] at hn
    split at hn
    · rename_i hb; cases hn
      obtain ⟨rfl, hb⟩ := hb
      exact ⟨_, h, r, n, hq, .refl H, .inl rfl, by simp, Or.inr ⟨hb, rfl⟩⟩
    · cases hn
  | [.imm k], hn => simp [nat, ofNat, List.lookup] at hn
  | [.ptr _], hn => simp [nat] at hn
  | [.unit], hn => simp [nat] at hn
  | [], hn => simp [nat] at hn
  | _ :: _ :: _, hn => rw [nat_two (by decide) (by decide)] at hn; cases hn

end LeanNative.Proofs.Continuity.Joint
