import LeanNative.Proofs.Continuity.JointLaws

/-!
# Runs under the joint model, by evaluation (`LeanNative.Proofs.Continuity.JointEval`)

`runs m n env jps h c K` evaluates the code `c` with the external functions of `joint`. Where the model allows several results,
as for `push`, all of them must satisfy `K`. The answer `true` gives three facts about the run:

* `runs_omni`: the run exists, and each result satisfies `K` (`OmniEval`);
* `runs_keeps`: each heap of the run is in `Small` (`Keeps`);
* `runs_reads`: each field is read from a constructor object (`ReadsCtors`).

The evaluator refuses what the kernel cannot evaluate or what no module here needs: `reuse`, `guard`, and an `unbox` of a
pointer. `false` says nothing about a run.
-/

namespace LeanNative.Proofs.Continuity.Joint

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Lowering.RtSim
open LeanNative.Proofs.Lowering.ObjRel (scPair)
open LeanNative.Proofs.Continuity.RtModel (dec1 dec1_eq)
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.ArrayShim

/-- What a run still has to satisfy. -/
abbrev Test := Val → Heap → Bool

/-- `o` has a value, and the value satisfies `k`. -/
def holds {α : Type} (o : Option α) (k : α → Bool) : Bool := match o with
  | some a => k a
  | none => false

theorem holds_iff {α : Type} {o : Option α} {k : α → Bool} : holds o k = true ↔ ∃ a, o = some a ∧ k a = true := by
  cases o <;> simp [holds]

def isImm : Val → Bool
  | .imm _ => true
  | _ => false

/-- `a` is an array; `own`: and nobody shares it. -/
def arrayAt (h : Heap) (a : Addr) (own : Bool) (k : List Val → Bool) : Bool :=
  holds (h.lookup? a) fun o => o.tag == arrTag && o.scalars.isEmpty && (!own || (o.rc == 1 && !o.pers)) && k o.objs

/-- The results of `joint`, one branch for each function. -/
def ans (f : String) (vs : List Val) (h : Heap) (K : Test) : Bool :=
  if f = "lean_native_rt_unbox" then match vs with
    | [.imm n] => decide (n < 2 ^ 63) && K (.word .i64 (BitVec.ofNat 64 n)) h
    | _ => false
  else if f = "lean_native_rt_mk_empty_array_with_capacity" then match vs with
    | [.imm _] => K (.ptr h.nextAddr) (freshArr h [])
    | _ => false
  else if f = "lean_native_rt_mk_array" then match vs with
    | [.imm len, .imm n] => K (.ptr h.nextAddr) (freshArr h (List.replicate len (.imm n)))
    | _ => false
  else if f = "lean_native_rt_array_push" then match vs with
    | [.ptr a, .imm n] => arrayAt h a true fun xs => xs.all isImm &&
      K (.ptr a) (h.writeCell a ⟨1, arrTag, xs ++ [.imm n], [], false⟩) &&
      K (.ptr h.nextAddr) (freshArr (h.eraseCell a) (xs ++ [.imm n]))
    | _ => false
  else if f = "lean_native_rt_array_fget_borrowed" ∨ f = "lean_native_rt_array_fget" then match vs with
    | [.ptr a, .imm i] => arrayAt h a false fun xs => holds xs[i]? fun v => isImm v && K v h
    | _ => false
  else if f = "lean_native_rt_array_fset" then match vs with
    | [.ptr a, .imm i, .imm n] => arrayAt h a true fun xs => holds xs[i]? fun v => isImm v &&
      K (.ptr a) (h.writeCell a ⟨1, arrTag, xs.set i (.imm n), [], false⟩)
    | _ => false
  else if f = "lean_native_rt_array_get_size" then match vs with
    | [.ptr a] => arrayAt h a false fun xs => decide (xs.length ≤ 2 ^ 61 - 1) && K (.imm xs.length) h
    | _ => false
  else holds (nat f vs) (K · h)

theorem isImm_iff {v : Val} : isImm v = true ↔ ∃ n, v = .imm n := by cases v <;> simp [isImm]

theorem arrayAt_own {h a k} (H : arrayAt h a true k = true) :
    ∃ xs, h.lookup? a = some ⟨1, arrTag, xs, [], false⟩ ∧ k xs = true := by
  obtain ⟨⟨rc, tag, xs, sc, p⟩, hl, H⟩ := holds_iff.1 H
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or, List.isEmpty_iff, Bool.not_eq_true'] at H
  obtain ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, H⟩ := H
  exact ⟨xs, hl, H⟩

theorem arrayAt_any {h a k} (H : arrayAt h a false k = true) :
    ∃ rc xs p, h.lookup? a = some ⟨rc, arrTag, xs, [], p⟩ ∧ k xs = true := by
  obtain ⟨⟨rc, tag, xs, sc, p⟩, hl, H⟩ := holds_iff.1 H
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_false, Bool.true_or, List.isEmpty_iff, and_true] at H
  obtain ⟨⟨rfl, rfl⟩, H⟩ := H
  exact ⟨rc, xs, p, hl, H⟩

/-- **The results that `ans` tries are all results of `joint`.** -/
theorem ans_sound {f vs h} {K : Test} (H : ans f vs h K = true) : joint f vs h fun v h' => K v h' = true := by
  have nb : ∀ {f v}, f ≠ "lean_native_rt_array_get_size" → Bound f v := fun n e => absurd e n
  unfold ans at H
  split at H
  · rename_i hf; subst hf
    split at H
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at H
      exact .inl ⟨rfl, _, rfl, fun w hw => by rw [hw _ rfl H.1]; exact H.2⟩
    · cases H
  split at H
  · rename_i hf; subst hf
    split at H
    · exact .inr (.inl (.inl ⟨rfl, _, rfl, H, nb (by decide)⟩))
    · cases H
  split at H
  · rename_i hf; subst hf
    split at H
    · exact .inr (.inl (.inr (.inl ⟨rfl, _, _, rfl, H, nb (by decide)⟩)))
    · cases H
  split at H
  · rename_i hf; subst hf
    split at H
    · obtain ⟨xs, hl, H⟩ := arrayAt_own H
      simp only [Bool.and_eq_true, List.all_eq_true] at H
      refine .inr (.inl (.inr (.inr (.inl ⟨rfl, _, _, xs, rfl, fun v hv => isImm_iff.1 (H.1.1 v hv), hl, ?_⟩))))
      rintro v h' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨H.1.2, nb (by decide)⟩
      · exact ⟨H.2, nb (by decide)⟩
    · cases H
  split at H
  · rename_i hf
    split at H
    · obtain ⟨rc, xs, p, hl, H⟩ := arrayAt_any H
      obtain ⟨v, hv, H⟩ := holds_iff.1 H
      simp only [Bool.and_eq_true] at H
      obtain ⟨n, rfl⟩ := isImm_iff.1 H.1
      exact .inr (.inl (.inr (.inr (.inr (.inl ⟨hf, _, _, rc, xs, n, p, rfl, hl, hv, H.2,
        nb (by rcases hf with rfl | rfl <;> decide)⟩)))))
    · cases H
  split at H
  · rename_i hf; subst hf
    split at H
    · obtain ⟨xs, hl, H⟩ := arrayAt_own H
      obtain ⟨v, hv, H⟩ := holds_iff.1 H
      simp only [Bool.and_eq_true] at H
      obtain ⟨n, rfl⟩ := isImm_iff.1 H.1
      exact .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, _, _, _, xs, n, rfl, hl, hv, H.2, nb (by decide)⟩)))))))
    · cases H
  split at H
  · rename_i hf; subst hf
    split at H
    · obtain ⟨rc, xs, p, hl, H⟩ := arrayAt_any H
      simp only [Bool.and_eq_true, decide_eq_true_eq] at H
      exact .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, _, rc, xs, p, rfl, hl,
        Nat.lt_of_le_of_lt H.1 (by decide), H.2, fun _ => ⟨_, H.1, rfl⟩⟩)))))))))
    · cases H
  · obtain ⟨r, hn, H⟩ := holds_iff.1 H
    exact .inr (.inr (.inr ⟨r, hn, H⟩))

/-! ## The evaluator -/

def readsB (op : PrimOp) (vals : List Val) (h : Heap) : Bool := match op with
  | .projObj _ | .projScalar _ _ => vals.all fun
    | .ptr a => (h.lookup? a).all (·.tag < 244)
    | _ => true
  | _ => true

theorem readsB_sound {op vals h} (H : readsB op vals h = true) : ReadsCtor op vals h := by
  unfold ReadsCtor; unfold readsB at H
  split at H <;> simp_all only [CtorObj] <;> try (split <;> simp_all)
  all_goals
    intro v hv a o e hl; subst e
    have := List.all_eq_true.1 H _ hv
    simpa [hl] using this

/-- `heapRcDec h v 1`, in a form that the kernel evaluates also for the last reference to an array of numbers. -/
def drop1 (h : Heap) (v : Val) : Option Heap := match v with
  | .ptr a => match h.lookup? a with
    | some o => if o.pers = false ∧ o.rc = 1 ∧ o.objs.all isImm = true then some (h.eraseCell a) else dec1 h v
    | none => none
  | _ => some h

theorem decList_imm {n : Nat} {h : Heap} : ∀ {vs : List Val}, vs.all isImm = true → heapRcDecList n h vs = some h
  | [], _ => by simp [heapRcDecList]
  | v :: vs, H => by
    rw [List.all_cons, Bool.and_eq_true] at H
    obtain ⟨k, rfl⟩ := isImm_iff.1 H.1
    simp [heapRcDecList, heapRcDecAux, decList_imm H.2]

theorem drop1_eq (h : Heap) (v : Val) : drop1 h v = heapRcDec h v 1 := by
  cases v with
  | ptr a =>
    cases hl : h.lookup? a with
    | none => simp [drop1, heapRcDec, heapRcDecAux, hl]
    | some o =>
      by_cases H : o.pers = false ∧ o.rc = 1 ∧ o.objs.all isImm = true
      · obtain ⟨n, hn⟩ : ∃ n, h.cells.length = n + 1 := by
          cases hc : h.cells with
          | nil => simp [Heap.lookup?, hc] at hl
          | cons c r => exact ⟨r.length, rfl⟩
        have e := decList_imm (n := n) (h := h.eraseCell a) H.2.2
        simp only [drop1, hl, H, and_self, ↓reduceIte, heapRcDec, hn]
        simp [heapRcDecAux, hl, H.1, H.2.1, e]
      · simp only [drop1, hl, H, ↓reduceIte, dec1_eq]
  | _ => simp [drop1, heapRcDec, heapRcDecAux]

/-- The run of `c` under `joint` has at most `n` steps in depth, and all its results satisfy `K`. -/
def runs (m : Module) : Nat → VarEnv → JPEnv → Heap → Code → Test → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, env, jps, h, c, K => decide (Small h) && match c with
    | .ret x => holds (env.lookup? x) fun v => valWellFormed h v && K v h
    | .letLit d _ l k => runs m n (env.bind d (evalLit l)) jps h k K
    | .letOp d _ op args k => holds (args.mapM env.lookup?) fun vals => readsB op vals h &&
        holds (evalPrimOp op vals h) fun v => runs m n (env.bind d v) jps h k K
    | .alloc d tag objs scs k => holds (objs.mapM env.lookup?) fun vals => holds (scs.mapM (scPair env)) fun ps =>
        holds (heapAlloc h tag vals (layoutScalars ps)) fun r => runs m n (env.bind d r.1) jps r.2 k K
    | .rcInc x i k => i == 1 && holds (env.lookup? x) fun v => holds (heapRcInc h v 1) fun h' => runs m n env jps h' k K
    | .rcDec x i k => i == 1 && holds (env.lookup? x) fun v => holds (drop1 h v) fun h' => runs m n env jps h' k K
    | .call dst _ f args k => holds (args.mapM env.lookup?) fun vals =>
        match m.decls.find? (·.name == f) with
        | some d => holds (bindParamList d.params vals []) fun cenv =>
            runs m n cenv [] h d.body fun v h' => runs m n (env.bind dst v) jps h' k K
        | none => ans f vals h fun v h' => runs m n (env.bind dst v) jps h' k K
    | .cases x alts d? => holds (env.lookup? x) fun v => holds (matchCases v h env alts d?) fun r =>
        runs m n r.1 jps h r.2 K
    | .jp id params body k => runs m n env (JPEntry.mk id params env jps body :: jps.filter (fun e => e.id != id)) h k K
    | .jmp id args => holds (args.mapM env.lookup?) fun vals => holds (jps.find? (fun e => e.id == id)) fun
        | .mk i params cenv cjps body => i == id && holds (bindParamList params vals cenv) fun env' =>
          runs m n env' (JPEntry.mk i params cenv cjps body :: cjps.filter (fun e => e.id != i)) h body K
    | _ => false

/-- **A run that the evaluator accepts is a run of the semantics.** -/
theorem runs_omni {m : Module} : ∀ {n env jps h c} {K : Test}, runs m n env jps h c K = true →
    OmniEval (progOf joint m) env jps h c fun v h' => K v h' = true
  | 0, _, _, _, _, _, H => by cases H
  | n + 1, env, jps, h, c, K, H => by
    have ih := @runs_omni m n
    simp only [runs, Bool.and_eq_true] at H
    obtain ⟨-, H⟩ := H
    cases c with
    | ret x =>
      obtain ⟨v, hv, H⟩ := holds_iff.1 H
      simp only [Bool.and_eq_true] at H
      exact .ret hv H.1 H.2
    | letLit => exact .letLit (ih H)
    | letOp =>
      obtain ⟨vals, h1, H⟩ := holds_iff.1 H
      simp only [Bool.and_eq_true] at H
      obtain ⟨v, h2, H⟩ := holds_iff.1 H.2
      exact .letOp h1 h2 (ih H)
    | alloc =>
      obtain ⟨vals, h1, H⟩ := holds_iff.1 H
      obtain ⟨ps, h2, H⟩ := holds_iff.1 H
      obtain ⟨⟨v, h'⟩, h3, H⟩ := holds_iff.1 H
      exact .alloc h1 h2 h3 (ih H)
    | rcInc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at H
      obtain ⟨rfl, H⟩ := H
      obtain ⟨v, h1, H⟩ := holds_iff.1 H
      obtain ⟨h', h2, H⟩ := holds_iff.1 H
      exact .rcInc h1 h2 (ih H)
    | rcDec =>
      simp only [Bool.and_eq_true, beq_iff_eq] at H
      obtain ⟨rfl, H⟩ := H
      obtain ⟨v, h1, H⟩ := holds_iff.1 H
      obtain ⟨h', h2, H⟩ := holds_iff.1 H
      exact .rcDec h1 (drop1_eq h v ▸ h2) (ih H)
    | call dst ty f args k =>
      obtain ⟨vals, h1, H⟩ := holds_iff.1 H
      split at H
      · rename_i d hd
        obtain ⟨cenv, h2, H⟩ := holds_iff.1 H
        exact .callInternal h1 hd h2 (ih H) fun v h' hq => ih hq
      · rename_i hd
        exact .callExtern (Qmid := fun v h' => runs m n (env.bind dst v) jps h' k K = true) h1 hd (ans_sound H) fun v h' hq => ih hq
    | cases =>
      obtain ⟨v, h1, H⟩ := holds_iff.1 H
      obtain ⟨⟨env', b⟩, h2, H⟩ := holds_iff.1 H
      exact .cases h1 h2 (ih H)
    | jp => exact .jp (ih H)
    | jmp =>
      obtain ⟨vals, h1, H⟩ := holds_iff.1 H
      obtain ⟨⟨i, params, cenv, cjps, body⟩, h2, H2⟩ := holds_iff.1 H
      simp only [Bool.and_eq_true, beq_iff_eq] at H2
      obtain ⟨rfl, H2⟩ := H2
      obtain ⟨env', h3, H2⟩ := holds_iff.1 H2
      exact .jmp h1 h2 h3 (ih H2)
    | _ => cases H

/-- The configurations that the evaluator accepts. -/
def Accepted (m : Module) : Configs := fun env jps h c S => ∃ n K, runs m n env jps h c K = true ∧ ∀ v h', K v h' = true → S v h'

theorem rcInc_zero {h h1 v} (e : heapRcInc h v 0 = some h1) : h1 = h := by
  simp only [heapRcInc, beq_self_eq_true, ↓reduceIte] at e; split at e <;> cases e; rfl

theorem rcDec_zero {h h1 v} (e : heapRcDec h v 0 = some h1) : h1 = h := by
  cases v <;> simp only [heapRcDec, heapRcDecAux] at e <;> split at e <;> cases e <;> rfl

theorem runs_small {m n env jps h c K} (H : runs m n env jps h c K = true) : Small h := by
  cases n with
  | zero => cases H
  | succ n => simp only [runs, Bool.and_eq_true, decide_eq_true_eq] at H; exact H.1

/-- **The accepted configurations are an invariant**: each step stays in them, and their heaps are in `Small`. -/
theorem accepted_inv (m : Module) : Inv Small (progOf joint m) (Accepted m) := by
  have open' : ∀ {env jps h c S}, Accepted m env jps h c S → ∃ n K, runs m (n + 1) env jps h c K = true ∧ ∀ v h', K v h' = true → S v h' := by
    rintro _ _ _ _ _ ⟨n, K, H, s⟩
    cases n with
    | zero => cases H
    | succ n => exact ⟨n, K, H, s⟩
  constructor
  case safe => rintro _ _ _ _ _ ⟨n, K, H, -⟩; exact runs_small H
  case ret =>
    intro _ _ _ _ _ _ i a
    obtain ⟨n, K, H, s⟩ := open' i
    simp only [runs, a, holds, Bool.and_eq_true] at H
    exact s _ _ H.2.2
  case letLit =>
    intro _ _ _ _ _ _ _ _ i
    obtain ⟨n, K, H, s⟩ := open' i
    simp only [runs, Bool.and_eq_true] at H
    exact ⟨n, K, H.2, s⟩
  case letOp =>
    intro _ _ _ _ _ _ _ _ _ _ _ i a b
    obtain ⟨n, K, H, s⟩ := open' i
    simp only [runs, a, b, holds, Bool.and_eq_true] at H
    exact ⟨n, K, H.2.2, s⟩
  case alloc =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ i a b c
    obtain ⟨n, K, H, s⟩ := open' i
    simp only [runs, a, b, c, holds, Bool.and_eq_true] at H
    exact ⟨n, K, H.2, s⟩
  case reuse =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i
    obtain ⟨n, K, H, s⟩ := open' i
    simp [runs] at H
  case rcInc =>
    intro _ _ h _ _ _ _ v h' i a b
    obtain ⟨n, K, H, s⟩ := open' i
    simp only [runs, a, holds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at H
    obtain ⟨hs, rfl, H⟩ := H
    simp only [b] at H
    refine ⟨fun j h1 hj e => ?_, n, K, H, s⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rcInc_zero e ▸ hs
    · rw [b] at e; cases e; exact runs_small H
  case rcDec =>
    intro _ _ h _ _ _ _ v h' i a b
    obtain ⟨n, K, H, s⟩ := open' i
    simp only [runs, a, holds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at H
    obtain ⟨hs, rfl, H⟩ := H
    simp only [drop1_eq, b] at H
    refine ⟨fun j h1 hj e => ?_, n, K, H, s⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rcDec_zero e ▸ hs
    · rw [b] at e; cases e; exact runs_small H
  case callInternal =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ i a b c
    obtain ⟨n, K, H, s⟩ := open' i
    simp only [progOf] at b
    simp only [runs, a, b, c, holds, Bool.and_eq_true] at H
    exact ⟨n, _, H.2, fun v h' q => ⟨n, K, q, s⟩⟩
  case callExtern =>
    intro env jps _ dst _ _ _ k _ _ Q i a b c
    obtain ⟨n, K, H, s⟩ := open' i
    simp only [progOf] at b
    simp only [runs, a, b, holds, Bool.and_eq_true] at H
    exact ⟨_, joint_det m _ _ _ Q (fun v h' => runs m n (env.bind dst v) jps h' k K = true) c (ans_sound H.2), fun v h' q => ⟨q.1, n, K, q.2, s⟩⟩
  case cases =>
    intro _ _ _ _ _ _ _ _ _ _ i a b
    obtain ⟨n, K, H, s⟩ := open' i
    simp only [runs, a, b, holds, Bool.and_eq_true] at H
    exact ⟨n, K, H.2, s⟩
  case jp =>
    intro _ _ _ _ _ _ _ _ i
    obtain ⟨n, K, H, s⟩ := open' i
    simp only [runs, Bool.and_eq_true] at H
    exact ⟨n, K, H.2, s⟩
  case jmp =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ i a b c
    obtain ⟨n, K, H, s⟩ := open' i
    simp only [runs, a, b, c, holds, Bool.and_eq_true] at H
    exact ⟨n, K, H.2.2, s⟩

theorem accepted_reads (m : Module) : ReadsIn (Accepted m) where
  letOp := by
    rintro _ _ _ _ _ _ _ _ _ _ ⟨_ | n, K, H, s⟩ a
    · cases H
    simp only [runs, a, holds, Bool.and_eq_true] at H
    exact readsB_sound H.2.1
  reuse := by
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨_ | n, K, H, s⟩ a
    · cases H
    simp [runs] at H

theorem runs_keeps {m n env h c K} (H : runs m n env [] h c K = true) : Keeps Small (progOf joint m) env h c :=
  ⟨_, accepted_inv m, n, K, H, fun _ _ _ => trivial⟩

theorem runs_reads {m n env h c K} (H : runs m n env [] h c K = true) : ReadsCtors (progOf joint m) env h c :=
  have L := accepted_inv m
  ⟨_, { L with
        safe := fun _ => trivial
        rcInc := fun i a b => ⟨fun _ _ _ _ => trivial, (L.rcInc i a b).2⟩
        rcDec := fun i a b => ⟨fun _ _ _ _ => trivial, (L.rcDec i a b).2⟩ },
    accepted_reads m, n, K, H, fun _ _ _ => trivial⟩

end LeanNative.Proofs.Continuity.Joint
