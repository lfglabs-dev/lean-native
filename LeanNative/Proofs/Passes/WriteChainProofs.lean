import LeanNative.Transform.WriteChain
import LeanNative.Proofs.Passes.GuardedProofs

/-!
# One sharing check for a chain of writes: the second guarded replacement (`LeanNative.Proofs.Passes.WriteChainProofs`)

`guardChain_ok` is `replace_ok` for a transformation whose fact lives in the heap. The fact is `Un v h`:
nothing else refers to the array `v` in `h`. `UnsharedSpec` is what the shims have to do; `model` does it.
`unguarded_wrong` is the planted fault: without the test, the chain writes into an array that the caller
still holds.
-/

namespace LeanNative.Proofs.Passes.WriteChain
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.Guarded LeanNative.Transform.WriteChain LeanNative.Proofs.Passes.Guarded
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-- Contract on the shims. It constrains an oracle; it does not prove the C shims. -/
structure UnsharedSpec (t : ProgEnv) (Un : Val → Heap → Prop) : Prop where
  free : ∀ f, f = "lean_native_rt_is_exclusive_obj" ∨ f ∈ sets.map (·.2) → t.decls.find? (·.name == f) = none
  test : ∀ v h, ∃ b, (b = true → Un v h) ∧
    ∀ Q : Val → Heap → Prop, Q (byte b) h → t.extCall "lean_native_rt_is_exclusive_obj" [v] h Q
  set : ∀ p ∈ sets, ∀ a vs h Q, Un a h → t.extCall p.1 (a :: vs) h Q →
    t.extCall p.2 (a :: vs) h fun r h' => Q r h' ∧ Un r h'
  /-- A write is a shim of the module, not a function in it. -/
  own : ∀ p ∈ sets, t.decls.find? (·.name == p.1) = none

variable {t : ProgEnv} {Un : Val → Heap → Prop} {ks : JPEnv} {Q : Val → Heap → Prop}

theorem chain_ok (S : UnsharedSpec t Un) : ∀ {c : Code} {u : VarId} {v : Val} {e : VarEnv} {h : Heap},
    e.lookup? u = some v → Un v h → OmniEval t e ks h c Q → OmniEval t e ks h (chain u c) Q
  | .letLit d ty l k, u, v, e, h, hu, hn, he => by
    simp only [chain]
    cases he with
    | letLit he =>
      split
      · exact .letLit he
      · rename_i hne
        exact .letLit (chain_ok S (by rw [lookup_bind, ite_eq_right (Ne.symm hne)]; exact hu) hn he)
  | .letOp d ty o xs k, u, v, e, h, hu, hn, he => by
    simp only [chain]
    cases he with
    | letOp ha hv he =>
      split
      · exact .letOp ha hv he
      · rename_i hne
        exact .letOp ha hv (chain_ok S (by rw [lookup_bind, ite_eq_right (Ne.symm hne)]; exact hu) hn he)
  | .call d ty f (x :: xs) k, u, v, e, h, hu, hn, he => by
    simp only [chain]
    split
    · rename_i f0 f' hf
      split
      · rename_i hx
        have hm := List.mem_of_find?_eq_some hf
        have hf0 : f0 = f := by simpa using List.find?_some hf
        cases he with
        | callInternal _ hd => rw [← hf0, S.own _ hm] at hd; cases hd
        | callExtern ha _ hq hk =>
          have ha' := ha
          rw [List.mapM_cons, hx, hu] at ha'
          cases hvs : xs.mapM e.lookup? with
          | none => rw [hvs] at ha'; cases ha'
          | some vs =>
            rw [hvs] at ha'; cases ha'
            exact .callExtern ha (S.free _ (.inr (List.mem_map.mpr ⟨_, hm, rfl⟩)))
              (S.set _ hm _ _ _ _ hn (hf0 ▸ hq)) fun r h' ⟨h1, h2⟩ =>
                chain_ok S (by rw [lookup_bind, ite_eq_left rfl]) h2 (hk r h' h1)
      · exact he
    · exact he
  | .call _ _ _ [] _, _, _, _, _, _, _, he | .alloc .., _, _, _, _, _, _, he | .reuse .., _, _, _, _, _, _, he
  | .rcInc .., _, _, _, _, _, _, he | .rcDec .., _, _, _, _, _, _, he | .cases .., _, _, _, _, _, _, he
  | .jp .., _, _, _, _, _, _, he | .jmp .., _, _, _, _, _, _, he | .guard .., _, _, _, _, _, _, he
  | .ret _, _, _, _, _, _, _, he | .unreachable, _, _, _, _, _, _, he => he

/-- **The second instance of guarded replacement.** -/
theorem guardChain_ok (S : UnsharedSpec t Un) {g u : VarId} {v : Val} {c : Code} {e : VarEnv} {h : Heap}
    (hg : g ≠ u) (hu : e.lookup? u = some v) (he : OmniEval t e ks h c Q) :
    OmniEval t e ks h (guardChain g u c) Q := by
  unfold guardChain
  split
  · refine replace_ok he fun hn => ?_
    obtain ⟨b, hb, hx⟩ := S.test v h
    refine ⟨[v], byte b, by simp [hu], S.free _ (.inl rfl), hx, b, by rw [lookup_bind, ite_eq_left rfl], fun h1 => ?_⟩
    refine chain_ok S (by rw [lookup_bind, ite_eq_right (Ne.symm hg)]; exact hu) (hb h1)
      (omniEval_frame he (fun x hx => ?_) (.refl _))
    exact (same_of_fresh hn (fun y hy => by rw [lookup_bind]; exact ite_eq_right (hy _ (List.mem_singleton_self _))) x hx).symm
  · exact he

/-! ## A model, a chain and the planted fault -/

def unshared : Val → Heap → Bool
  | .ptr a, h => (h.lookup? a).any (·.rc == 1)
  | _, _ => false

/-- Write `v` at `i`: in place, or into a copy. Arrays here hold immediates, so a copy counts nothing. -/
def write (inPlace : Bool) (a : Addr) (i : BitVec 64) (v : Val) (h : Heap) : Option (Val × Heap) :=
  match h.lookup? a with
  | none => none
  | some o =>
    let o' := { o with objs := o.objs.set i.toNat v }
    if inPlace || o.rc == 1 then some (.ptr a, h.writeCell a o')
    else some (.ptr h.nextAddr, { (h.writeCell a { o with rc := o.rc - 1 }).writeCell h.nextAddr { o' with rc := 1 } with nextAddr := h.nextAddr + 1 })

def model : ProgEnv := { extCall := fun f args h Q =>
  if f = "lean_native_rt_is_exclusive_obj" then match args with
    | [v] => Q (byte (unshared v h)) h
    | _ => False
  else match args with
    | [.ptr a, .word .i64 i, v] =>
      if sets.any (·.1 == f) then ∃ r h', write false a i v h = some (r, h') ∧ Q r h'
      else if sets.any (·.2 == f) then ∃ r h', write true a i v h = some (r, h') ∧ Q r h'
      else False
    | _ => False }

theorem lookup_write {h : Heap} {a : Addr} {o : HeapObj} (ho : 1 ≤ o.rc) : (h.writeCell a o).lookup? a = some o := by
  simp [Heap.lookup?, Heap.writeCell, ho]

theorem write_unshared {a : Addr} {i : BitVec 64} {v r : Val} {h h' : Heap} (hn : unshared (.ptr a) h = true)
    (hw : write false a i v h = some (r, h')) : write true a i v h = some (r, h') ∧ unshared r h' = true := by
  simp only [unshared] at hn
  unfold write at hw ⊢
  split at hw
  · cases hw
  · rename_i o ho
    rw [ho] at hn
    have hrc : o.rc = 1 := by simpa using hn
    simp only [hrc, beq_self_eq_true, Bool.or_true, ↓reduceIte] at hw ⊢
    cases hw
    exact ⟨rfl, by simp only [unshared]; rw [lookup_write (by simp [hrc])]; simp⟩

theorem model_set {f f' : String} (h1 : f ≠ "lean_native_rt_is_exclusive_obj") (h2 : f' ≠ "lean_native_rt_is_exclusive_obj")
    (h3 : sets.any (·.1 == f) = true) (h4 : sets.any (·.1 == f') = false) (h5 : sets.any (·.2 == f') = true)
    {a : Val} {vs : List Val} {h : Heap} {Q : Val → Heap → Prop} (hn : unshared a h = true)
    (hx : model.extCall f (a :: vs) h Q) : model.extCall f' (a :: vs) h fun r h' => Q r h' ∧ unshared r h' = true := by
  simp only [model, ite_eq_right h1, ite_eq_right h2, h3, h4, h5, ↓reduceIte, Bool.false_eq_true] at hx ⊢
  split at hx
  · rename_i heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨r, h', hw, hq⟩ := hx
    obtain ⟨h6, h7⟩ := write_unshared hn hw
    exact ⟨r, h', h6, hq, h7⟩
  · exact hx.elim

theorem model_spec : UnsharedSpec model fun v h => unshared v h = true where
  free _ _ := rfl
  own _ _ := rfl
  test v h := ⟨unshared v h, id, fun _ hq => hq⟩
  set p hp a vs h Q hn hx := by
    simp only [sets, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      exact model_set (by decide) (by decide) (by decide) (by decide) (by decide) hn hx

/-- `(a.set 0 v).set 1 v` with `a` in 0, `v` in 1 and the indices in 2 and 3. -/
def twice : Code :=
  .call 4 .obj "lean_native_rt_array_uset" [0, 2, 1] <| .call 5 .obj "lean_native_rt_array_uset" [4, 3, 1] <| .ret 5

theorem twice_fires : writes 0 twice = 2 ∧ chain 0 twice =
    (.call 4 .obj "lean_native_rt_array_uset_unshared" [0, 2, 1] <|
      .call 5 .obj "lean_native_rt_array_uset_unshared" [4, 3, 1] <| .ret 5) := ⟨rfl, rfl⟩

/-- One write alone keeps its own question. -/
theorem once_idle : guardChain 9 0 (.call 4 .obj "lean_native_rt_array_uset" [0, 2, 1] <| .ret 4) =
    (.call 4 .obj "lean_native_rt_array_uset" [0, 2, 1] <| .ret 4) := rfl

/-- A count may share the array: the chain ends. -/
theorem inc_ends : writes 0 (.call 4 .obj "lean_native_rt_array_uset" [0, 2, 1] <| .rcInc 4 1 <|
    .call 5 .obj "lean_native_rt_array_uset" [4, 3, 1] <| .ret 5) = 1 := by decide +kernel

def held (rc : Nat) : Heap := { cells := [(0, { rc, tag := 0, objs := [.imm 0, .imm 0], scalars := [] })], nextAddr := 1 }
def vars : VarEnv := [(0, .ptr 0), (1, .imm 7), (2, .word .i64 0), (3, .word .i64 1)]

/-- The caller's array, still at address 0, holds zeros. -/
def intact : Val → Heap → Prop := fun _ h => (h.lookup? 0).map (·.objs) = some [.imm 0, .imm 0]

theorem twice_keeps : OmniEval model vars [] (held 2) twice intact := by
  refine .callExtern (Qmid := fun r h => (r, h) = ((write false 0 0 (.imm 7) (held 2)).get (by decide +kernel))) rfl rfl ⟨_, _, rfl, rfl⟩ ?_
  rintro r h hr; cases hr
  refine .callExtern (Qmid := fun r h => valWellFormed h r = true ∧ intact r h) rfl rfl ⟨_, _, rfl, by decide +kernel, rfl⟩ ?_
  rintro r h ⟨h1, h2⟩
  exact .ret rfl h1 h2

/-- With the test the shared array stays as it was. -/
theorem guarded_keeps : OmniEval model vars [] (held 2) (guardChain 9 0 twice) intact :=
  guardChain_ok model_spec (by decide) rfl twice_keeps

/-- **Planted fault.** Without the test the chain changes it. -/
theorem unguarded_wrong : ¬ OmniEval model vars [] (held 2) (chain 0 twice) intact := by
  rw [twice_fires.2]
  intro he
  cases he with
  | callInternal _ hf => cases hf
  | callExtern ha _ hx hk =>
  cases ha
  obtain ⟨r, h, hw, hq⟩ := hx
  cases hw
  cases hk _ _ hq with
  | callInternal _ hf => cases hf
  | callExtern ha _ hx hk =>
  cases ha
  obtain ⟨r, h, hw, hq⟩ := hx
  cases hw
  cases hk _ _ hq with
  | ret _ _ hq => revert hq; unfold intact; decide +kernel

end LeanNative.Proofs.Passes.WriteChain
