import LeanNative.Proofs.Passes.RangeSpecProofs

/-!
# The way back to the fast loop (`LeanNative.Transform.RangeSpec`)

`runModule_passSound` says that a rewritten program does what the original does. It says nothing about which arm runs, so
a slow arm that never goes back would be sound too. Here is what holds of every accepted plan with a loop, whatever the
planner does:

* `trDecl_back`: the slow arm is a loop of its own only if `stay` accepts the body. Otherwise the code is the shared fast
  loop, the tests, and a loop around a second copy of them.
* `slow_back`: in that loop a returned call of the declaration itself is a jump to that second copy.
* `cut_back`: where `site` names that loop, it becomes a function of its own behind the shared fast loop, if its name is free, it
  reads only the parameters and it does not call the declaration. What is left of the declaration is the fast loop, the tests
  and one call, so the fast loop has one way in. `OutlineProofs.cut_calls`: a cut function never calls back.
* `stay_ok`: if `stay` accepts, then on every path from the start of a round to such a call (`reach`) the arguments are
  such that a test which fails for this round fails for the next one too (`Later`, `Later.passes`), a test of a field as
  long as nobody writes to that field. So nothing is lost there. `reach_runs` ties `reach` to the semantics: a call it finds is run, in the heap it says.

**What this does not say.** It is no bound on time: how many rounds the slow arm needs until the tests hold is up to the
program, and so is what the fast loop then does. For the test of a field, `Later` says that the next round gets the same
object, not that nobody wrote to it in between. That `reach` misses no call of a run is its definition, not a theorem. A
loop made of join points without a call of itself is tested once, on entry. `stay_ok` needs one law of the runtime that the
soundness of the pass does not: `SumLaw`.
-/

namespace LeanNative.Proofs.Passes.RangeSpecBack
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Analysis.RangeFacts LeanNative.Transform.RangeSpec
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.RangeSpecRules
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## The form of accepted code -/

/-- The slow arm has no way back to the tests only where `stay` shows that it would be of no use. -/
theorem trDecl_back {p : Plan} {d : Decl} {L : Loop} {c : Code} (hL : p.cfg.loop = some L) (hc : trDecl p d = .ok c) :
    (stay d.name d.params p.tests (d.params.map fun q => (q.id, q.id, true)) d.body = true ∧
      ∃ fast slow, c = branch p.cfg.M p.tests fast slow) ∨
    ∃ fast enter slow start, tr (p.cfg.slow L) false [] [] d.body = .ok slow ∧
      jumpLoop p.cfg.M (testFacts p.tests) L.shared (d.params.map (·.id)) = .ok enter ∧
      jumpLoop p.cfg.M [] L.outer (d.params.map (·.id)) = .ok start ∧
      c = .jp L.shared.id (keptParams L.shared ++ wordParams p.cfg.M L.cert) fast (branch p.cfg.M p.tests enter
        (.jp L.outer.id (keptParams L.outer ++ wordParams p.cfg.M []) (branch p.cfg.M p.tests enter slow) start)) := by
  unfold trDecl at hc
  dsimp only at hc
  split at hc <;> try contradiction
  split at hc
  · rename_i h; rw [hL] at h; cases h
  rename_i L' h
  rw [hL] at h; cases h
  split at hc <;> try contradiction
  split at hc
  · rename_i hs
    obtain ⟨fast, -, hc⟩ := ok_bind hc
    obtain ⟨slow, -, hc⟩ := ok_bind hc
    cases hc
    exact .inl ⟨hs, _, _, rfl⟩
  · obtain ⟨fast, -, hc⟩ := ok_bind hc
    obtain ⟨en, he, hc⟩ := ok_bind hc
    obtain ⟨slow, hs, hc⟩ := ok_bind hc
    obtain ⟨start, hst, hc⟩ := ok_bind hc
    cases hc
    exact .inr ⟨_, _, _, _, hs, he, hst, rfl⟩

theorem keptArgs_all {L : Loop} (hd : L.dropped = []) : ∀ {ps : List Param} {args : List VarId},
    ps.length = args.length → keptArgs { L with params := ps } args = args
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | p :: ps, a :: args, h => by
    have := keptArgs_all hd (ps := ps) (args := args) (Nat.succ.inj h)
    simp only [keptArgs, hd] at this ⊢
    simpa using this

/-- The loop around the tests gets its arguments as they are. -/
theorem jumpLoop_outer {M : Nat} {Γ : Facts} {L : Loop} {args : List VarId} {c : Code}
    (hj : jumpLoop M Γ L.outer args = .ok c) : c = .jmp L.outer.id args := by
  unfold jumpLoop at hj
  split at hj <;> try contradiction
  rename_i hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  have hK : keptArgs L.outer args = args := keptArgs_all (L := L.outer) rfl hl.1
  simp only [Loop.outer] at hK hj
  simp only [missing, natsOf, hK] at hj
  simpa [Loop.outer] using hj.symm

/-- Tests bind no variable below `M`. -/
theorem testSteps_dst {M : Nat} {t : Test} {s : Transform.Guarded.Instr} (hs : s ∈ testSteps M t) : M ≤ OutlineProofs.dst s := by
  suffices h : (testSteps M t).all (fun s => decide (M ≤ OutlineProofs.dst s)) = true from of_decide_eq_true (List.all_eq_true.mp h s hs)
  cases t <;> simp only [testSteps, OutlineProofs.dst, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] <;>
    (repeat' apply And.intro) <;> exact decide_eq_true (by show @LE.le Nat _ _ _; omega)

/-- **The fast loop of a cut declaration has one way in.** `c` is the code of `trDecl_back`. The loop around the tests and the
    shared fast loop become the body of the new function, and the declaration keeps the fast loop, the tests and a call. -/
theorem cut_back {M : Nat} {ts : List Test} {d : Decl} {L : Loop} {fast enter slow start back : Code}
    (hst : jumpLoop M [] L.outer (d.params.map (·.id)) = .ok start)
    (hb : back = .jp L.outer.id (keptParams L.outer ++ wordParams M []) (branch M ts enter slow) start)
    (hd : d.body = .jp L.shared.id (keptParams L.shared ++ wordParams M L.cert) fast (branch M ts enter back))
    (hM : ∀ x ∈ d.params.map (·.id), x < M)
    (hr : Transform.Outline.readsOnly (d.params.map (·.id)) (.jp L.shared.id (keptParams L.shared ++ wordParams M L.cert) fast back) = true)
    (hf : d.name ∉ (Code.jp L.shared.id (keptParams L.shared ++ wordParams M L.cert) fast back).callees) :
    Transform.Outline.cut L.outer.id d = some
      ({ d with body := .jp L.shared.id (keptParams L.shared ++ wordParams M L.cert) fast (branch M ts enter
                 (.call (d.maxVar + 1) d.retTy (coldName d.name) (d.params.map (·.id)) (.ret (d.maxVar + 1)))) },
       { d with name := coldName d.name, body := .jp L.shared.id (keptParams L.shared ++ wordParams M L.cert) fast back,
                recursive := true }) := by
  refine OutlineProofs.cut_form (by rw [hb, jumpLoop_outer hst]) hd (fun t ht hx => ?_) hr hf
  have := hM _ hx
  rcases List.mem_cons.mp ht with rfl | ht
  · simp only [OutlineProofs.dst] at this; omega
  · obtain ⟨_, _, ht⟩ := List.mem_flatMap.mp ht
    have := testSteps_dst ht
    omega

/-- Wherever the slow arm of `trDecl_back` was made from a returned call of the declaration itself, with one argument for
    each parameter, it jumps to the tests: `tr` passes its settings on unchanged, and no fact is needed. -/
theorem slow_back {cfg : Cfg} {L : Loop} {split : Bool} {Δ : List Header} {Γ : Facts} {d : VarId} {ty : LNIRType}
    {args : List VarId} {k c : Code} (hk : isRet d k = true) (hn : L.params.length = args.length)
    (hc : tr (cfg.slow L) split Δ Γ (.call d ty L.fn args k) = .ok c) : c = .jmp L.outer.id args := by
  simp only [tr, bound] at hc
  split at hc <;> try contradiction
  rename_i ha
  simp only [List.all_cons, Bool.and_eq_true] at ha
  have hj : tail? (cfg.slow L) Γ d L.fn args k = some (.ok (.jmp L.outer.id args)) := by
    have hK : keptArgs L.outer args = args := keptArgs_all (L := L.outer) rfl hn
    simp only [tail?, Cfg.slow, Loop.outer, beq_self_eq_true, hk, Bool.and_self, ite_true, jumpLoop, hn] at hK ⊢
    rw [ite_eq_left (by simpa [Cfg.slow] using ha.2)]
    simp [missing, natsOf, hK]
  rw [hj] at hc
  cases hc; rfl

/-! ## The calls that end a round -/

/-- `f vs` can be run from `h` with every outcome in `Q`. -/
def Runs (P : ProgEnv) (f : String) (vs : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  match P.decls.find? (·.name == f) with
  | some d => ∃ e, bindParamList d.params vs [] = some e ∧ OmniEval P e [] h d.body Q
  | none => P.extCall f vs h Q

/-- `(v, h')` is an outcome of `f vs` from `h`: the call can be run, and no postcondition leaves this outcome out. -/
def Outcome (P : ProgEnv) (f : String) (vs : List Val) (h : Heap) (v : Val) (h' : Heap) : Prop :=
  (∃ Q, Runs P f vs h Q) ∧ ∀ Q, Runs P f vs h Q → Q v h'

/-- Within `n` steps the run gets to a returned call of `fn`, with the arguments `us` in the heap `h'`. -/
def reach (P : ProgEnv) (fn : String) : Nat → VarEnv → JPEnv → Heap → Code → List Val → Heap → Prop
  | 0, _, _, _, _, _, _ => False
  | n + 1, e, js, h, c, us, h' =>
    match c with
    | .letLit d _ l k => reach P fn n (e.bind d (evalLit l)) js h k us h'
    | .letOp d _ op args k => ∃ vs v, args.mapM e.lookup? = some vs ∧ evalPrimOp op vs h = some v ∧
        reach P fn n (e.bind d v) js h k us h'
    | .alloc d t os ss k => ∃ vs sc v h₁, os.mapM e.lookup? = some vs ∧
        ss.mapM (fun (x, s) => do
          match ← e.lookup? x with
          | .word s' bv => if s == s' then some (s, s.clamp bv) else none
          | _ => none) = some sc ∧
        heapAlloc h t vs (layoutScalars sc) = some (v, h₁) ∧ reach P fn n (e.bind d v) js h₁ k us h'
    | .reuse d x t os ss k => ∃ w vs sc v h₁, e.lookup? x = some w ∧ os.mapM e.lookup? = some vs ∧
        ss.mapM (fun (x, s) => do
          match ← e.lookup? x with
          | .word s' bv => if s == s' then some (s, s.clamp bv) else none
          | _ => none) = some sc ∧
        heapReuse h w t vs (layoutScalars sc) = some (v, h₁) ∧ reach P fn n (e.bind d v) js h₁ k us h'
    | .rcInc x m k => ∃ v h₁, e.lookup? x = some v ∧ heapRcInc h v m = some h₁ ∧ reach P fn n e js h₁ k us h'
    | .rcDec x m k => ∃ v h₁, e.lookup? x = some v ∧ heapRcDec h v m = some h₁ ∧ reach P fn n e js h₁ k us h'
    | .call d _ f args k =>
      if (f == fn && isRet d k) = true then args.mapM e.lookup? = some us ∧ h' = h
      else ∃ vs v h₁, args.mapM e.lookup? = some vs ∧ Outcome P f vs h v h₁ ∧ reach P fn n (e.bind d v) js h₁ k us h'
    | .cases x as df => ∃ v e' b, e.lookup? x = some v ∧ matchCases v h e as df = some (e', b) ∧ reach P fn n e' js h b us h'
    | .jp i ps b k => reach P fn n e (.mk i ps e js b :: js.filter (·.id != i)) h k us h'
    | .jmp i args => ∃ vs ps ce cj b e', args.mapM e.lookup? = some vs ∧ js.find? (·.id == i) = some (.mk i ps ce cj b) ∧
        bindParamList ps vs ce = some e' ∧ reach P fn n e' (.mk i ps ce cj b :: cj.filter (·.id != i)) h b us h'
    | .guard g a b => ∃ t, evalGuard g e h = some t ∧ reach P fn n e js h (if t then a else b) us h'
    | .ret _ | .unreachable => False

/-- A call that `reach` finds in a run is run: from its arguments and its heap, to the same postcondition. -/
theorem reach_runs {P : ProgEnv} {D : Decl} {fn : String} (hD : P.decls.find? (·.name == fn) = some D) {us : List Val}
    {h' : Heap} {Q : Val → Heap → Prop} : ∀ (n : Nat) {e : VarEnv} {js : JPEnv} {h : Heap} {c : Code},
    OmniEval P e js h c Q → reach P fn n e js h c us h' →
    ∃ e', bindParamList D.params us [] = some e' ∧ OmniEval P e' [] h' D.body Q
  | 0, _, _, _, _, _, hr => hr.elim
  | n + 1, e, js, h, c, hev, hr => by
    cases hev with
    | ret => exact hr.elim
    | letLit hk => exact reach_runs hD n hk hr
    | letOp ha hv hk =>
      obtain ⟨_, _, ha', hv', hr⟩ := hr
      rw [ha] at ha'; cases ha'; rw [hv] at hv'; cases hv'
      exact reach_runs hD n hk hr
    | alloc ha hs hv hk =>
      obtain ⟨_, _, _, _, ha', hs', hv', hr⟩ := hr
      rw [ha] at ha'; cases ha'; cases hs.symm.trans hs'; rw [hv] at hv'; cases hv'
      exact reach_runs hD n hk hr
    | reuse hx ha hs hv hk =>
      obtain ⟨_, _, _, _, _, hx', ha', hs', hv', hr⟩ := hr
      rw [hx] at hx'; cases hx'; rw [ha] at ha'; cases ha'; cases hs.symm.trans hs'; rw [hv] at hv'; cases hv'
      exact reach_runs hD n hk hr
    | rcInc hx hh hk =>
      obtain ⟨_, _, hx', hh', hr⟩ := hr
      rw [hx] at hx'; cases hx'; rw [hh] at hh'; cases hh'
      exact reach_runs hD n hk hr
    | rcDec hx hh hk =>
      obtain ⟨_, _, hx', hh', hr⟩ := hr
      rw [hx] at hx'; cases hx'; rw [hh] at hh'; cases hh'
      exact reach_runs hD n hk hr
    | @callInternal _ _ _ d ty f args _ D' ce k _ Qm ha hf hb hbody hk =>
      simp only [reach] at hr
      split at hr
      · rename_i ht
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        obtain ⟨rfl, ht⟩ := ht
        obtain ⟨ha', rfl⟩ := hr
        rw [ha] at ha'; cases ha'; rw [hD] at hf; cases hf
        refine ⟨_, hb, hbody.mono fun v hm q => ?_⟩
        have := hk v hm q
        cases k <;> simp only [isRet, Bool.false_eq_true] at ht
        cases beq_iff_eq.mp ht
        cases this with
        | ret hl _ hq => rw [lookup_bind, ite_eq_left rfl] at hl; cases hl; exact hq
      · obtain ⟨_, v, h₁, ha', ho, hr⟩ := hr
        rw [ha] at ha'; cases ha'
        exact reach_runs hD n (hk v h₁ (ho.2 _ (by unfold Runs; rw [hf]; exact ⟨_, hb, hbody⟩))) hr
    | callExtern ha hf hx hk =>
      simp only [reach] at hr
      split at hr
      · rename_i ht
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        rw [ht.1, hD] at hf; cases hf
      · obtain ⟨_, v, h₁, ha', ho, hr⟩ := hr
        rw [ha] at ha'; cases ha'
        exact reach_runs hD n (hk v h₁ (ho.2 _ (by unfold Runs; rw [hf]; exact hx))) hr
    | cases hx hm hk =>
      obtain ⟨_, _, _, hx', hm', hr⟩ := hr
      rw [hx] at hx'; cases hx'; rw [hm] at hm'; cases hm'
      exact reach_runs hD n hk hr
    | jp hk => exact reach_runs hD n hk hr
    | jmp ha hf hb hk =>
      obtain ⟨_, _, _, _, _, _, ha', hf', hb', hr⟩ := hr
      rw [ha] at ha'; cases ha'; rw [hf] at hf'; cases hf'; rw [hb] at hb'; cases hb'
      exact reach_runs hD n hk hr
    | guardTrue hg hk =>
      obtain ⟨_, hg', hr⟩ := hr
      rw [hg] at hg'; cases hg'
      exact reach_runs hD n hk hr
    | guardFalse hg hk =>
      obtain ⟨_, hg', hr⟩ := hr
      rw [hg] at hg'; cases hg'
      exact reach_runs hD n hk hr

/-! ## Tests that keep failing -/

/-- If `w` is a small number, so is `v`, and `v ≤ w`. -/
def Up (v w : Val) : Prop := ∀ n, n < 2 ^ 63 → w = .imm n → ∃ m, v = .imm m ∧ m ≤ n

theorem Up.refl (v : Val) : Up v v := fun n _ h => ⟨n, h, Nat.le_refl n⟩

theorem Up.trans {u v w : Val} (h : Up u v) (h' : Up v w) : Up u w := fun n hn hw =>
  let ⟨m, hv, hm⟩ := h' n hn hw
  let ⟨l, hu, hl⟩ := h m (Nat.lt_of_le_of_lt hm hn) hv
  ⟨l, hu, Nat.le_trans hl hm⟩

/-- **A law of the runtime that only `stay_ok` uses.** A sum that is a small number has small summands, none above it.
    `RangeShimSpec.arith` speaks of small summands only. -/
def SumLaw (ext : ExtOracle) : Prop := ∀ vs h, (∃ Q, ext "lean_native_rt_nat_add" vs h Q) →
  ext "lean_native_rt_nat_add" vs h fun r _ => ∀ v ∈ vs, Up v r

/-- What an entry test asks of the parameters. -/
def Passes (e : VarEnv) (h : Heap) : Test → Prop
  | .small x hi | .upto x hi => ∃ n, e.lookup? x = some (.imm n) ∧ n < 2 ^ 63 ∧ n ≤ hi
  | .least x lo => ∃ n, e.lookup? x = some (.imm n) ∧ n < 2 ^ 63 ∧ lo ≤ n
  | .le x y => ∃ n m, e.lookup? x = some (.imm n) ∧ e.lookup? y = some (.imm m) ∧ m < 2 ^ 63 ∧ n ≤ m
  | .field x i hi => ∃ v n, e.lookup? x = some v ∧ evalPrimOp (.projObj i) [v] h = some (.imm n) ∧ n < 2 ^ 63 ∧ n ≤ hi

/-- From the parameters `e` of a round to those of the next, `e'`: what the test looks at is the same, or not smaller. For
    the test of a field that is the object; what stands in it is up to the heap. -/
def Later (e e' : VarEnv) : Test → Prop
  | .small x _ | .upto x _ => ∃ a b, e.lookup? x = some a ∧ e'.lookup? x = some b ∧ Up a b
  | .least x _ | .field x _ _ => e'.lookup? x = e.lookup? x
  | .le x y => (∃ a b, e.lookup? x = some a ∧ e'.lookup? x = some b ∧ Up a b) ∧ e'.lookup? y = e.lookup? y

/-- A test that fails for a round fails for the next, in the same heap `h`. Only the test of a field looks at the heap: if the
    round writes to the field, this says nothing about it. -/
theorem Later.passes {e e' : VarEnv} {h : Heap} : ∀ {t : Test}, Later e e' t → Passes e' h t → Passes e h t
  | .small .., ⟨_, _, ha, hb, hu⟩, ⟨n, hn, h1, h2⟩ | .upto .., ⟨_, _, ha, hb, hu⟩, ⟨n, hn, h1, h2⟩ => by
    rw [hb] at hn; cases hn
    obtain ⟨m, rfl, hm⟩ := hu n h1 rfl
    exact ⟨m, ha, Nat.lt_of_le_of_lt hm h1, Nat.le_trans hm h2⟩
  | .least .., hl, hp => by simpa only [Passes, show _ = _ from hl] using hp
  | .field .., hl, hp => by simpa only [Passes, show _ = _ from hl] using hp
  | .le .., ⟨⟨_, _, ha, hb, hu⟩, hy⟩, ⟨n, m, hn, hm, h1, h2⟩ => by
    rw [hb] at hn; cases hn
    obtain ⟨l, rfl, hl⟩ := hu n (Nat.lt_of_le_of_lt h2 h1) rfl
    exact ⟨l, m, ha, hy ▸ hm, h1, Nat.le_trans hl h2⟩

/-- What `U` says is true: `e₀` holds the parameters `ids` of the round, `e` the variables now. -/
def Good (ids : List VarId) (e₀ : VarEnv) (U : Ups) (e : VarEnv) : Prop := ∀ u ∈ U, u.2.1 ∈ ids ∧
  ∃ a c, e₀.lookup? u.2.1 = some a ∧ e.lookup? u.1 = some c ∧ (u.2.2 = true → c = a) ∧ Up a c

variable {ids : List VarId} {e₀ e : VarEnv} {U : Ups}

theorem Good.bind (g : Good ids e₀ U e) (d : VarId) (v : Val) : Good ids e₀ (U.drop d) (e.bind d v) := fun u hu => by
  simp only [Ups.drop, List.mem_filter, bne_iff_ne, ne_eq] at hu
  rw [lookup_bind, ite_eq_right hu.2]
  exact g u hu.1

theorem Good.copy (g : Good ids e₀ U e) (d : VarId) {x : VarId} {v : Val} (hx : e.lookup? x = some v) :
    Good ids e₀ (U.copy d x) (e.bind d v) := fun u hu => by
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    simp only [List.mem_filter, beq_iff_eq] at hw
    obtain ⟨h1, a, c, ha, hc, h2⟩ := g w hw.1
    rw [hw.2, hx] at hc; cases hc
    exact ⟨h1, a, v, ha, by rw [lookup_bind, ite_eq_left rfl], h2⟩
  · exact g.bind d v u hu

theorem Good.above (g : Good ids e₀ U e) (d : VarId) {xs : List VarId} {r : Val}
    (hx : ∀ x ∈ xs, ∀ v, e.lookup? x = some v → Up v r) : Good ids e₀ (U.above d xs) (e.bind d r) := fun u hu => by
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hu)
    simp only [List.mem_filter, List.contains_iff_mem] at hw
    obtain ⟨h1, a, c, ha, hc, -, h2⟩ := g w hw.1
    exact ⟨h1, a, r, ha, by rw [lookup_bind, ite_eq_left rfl], (nomatch ·), h2.trans (hx _ hw.2 _ hc)⟩
  · exact g.bind d r u hu

theorem mem_drops {u : VarId × VarId × Bool} : ∀ {xs : List VarId} {U : Ups}, u ∈ xs.foldl Ups.drop U → u ∈ U ∧ u.1 ∉ xs
  | [], _, h => ⟨h, List.not_mem_nil⟩
  | x :: xs, U, h => by
    obtain ⟨h1, h2⟩ := mem_drops (xs := xs) h
    simp only [Ups.drop, List.mem_filter, bne_iff_ne, ne_eq] at h1
    exact ⟨h1.1, fun h => (List.mem_cons.mp h).elim h1.2 h2⟩

/-- Variables other than `xs` are as they were. -/
theorem Good.drops (g : Good ids e₀ U e) {xs : List VarId} {e' : VarEnv} (he : ∀ x, x ∉ xs → e'.lookup? x = e.lookup? x) :
    Good ids e₀ (xs.foldl Ups.drop U) e' := fun u hu => by
  obtain ⟨h1, h2⟩ := mem_drops hu
  rw [he _ h2]
  exact g u h1

theorem binds_old {x : VarId} : ∀ {l : List (VarId × Val)} {e : VarEnv}, (∀ p ∈ l, p.1 ≠ x) →
    (l.foldl (fun e (x, v) => e.bind x v) e).lookup? x = e.lookup? x
  | [], _, _ => rfl
  | p :: l, e, h => by
    rw [List.foldl_cons, binds_old (l := l) fun q hq => h q (List.mem_cons_of_mem _ hq), lookup_bind,
      ite_eq_right (h p (List.mem_cons_self ..)).symm]

theorem mapM_mem {x : VarId} {w : Val} : ∀ {xs : List VarId} {vs : List Val}, xs.mapM e.lookup? = some vs → x ∈ xs →
    e.lookup? x = some w → w ∈ vs
  | [], _, _, hx, _ => absurd hx List.not_mem_nil
  | y :: xs, _, ha, hx, hw => by
    obtain ⟨v, vs, h1, h2, rfl⟩ := mapM_cons_some ha
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hw] at h1; cases h1; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mapM_mem h2 hx hw)

variable {fn : String} {ps : List Param} {ts : List Test}

theorem stay_match {v : Val} {h : Heap} {df : Option Code} (g : Good ids e₀ U e) (hd : stayOpt fn ps ts U df = true) :
    ∀ {as : List (Alt Code)} {e' : VarEnv} {b : Code}, stayAlts fn ps ts U as = true →
    matchCases v h e as df = some (e', b) → ∃ U', Good ids e₀ U' e' ∧ stay fn ps ts U' b = true
  | [], e', b, _, hm => by
    cases df with
    | none => cases hm
    | some c => cases hm; exact ⟨U, g, by simpa only [stayOpt] using hd⟩
  | .litAlt l c :: as, e', b, ha, hm => by
    simp only [stayAlts, Bool.and_eq_true] at ha
    simp only [matchCases] at hm
    split at hm
    · cases hm; exact ⟨U, g, ha.1⟩
    · exact stay_match g hd ha.2 hm
  | .ctorAlt t os ss c :: as, e', b, ha, hm => by
    simp only [stayAlts, Bool.and_eq_true] at ha
    have same : (os.isEmpty && ss.isEmpty) = true → ∃ U', Good ids e₀ U' e ∧ stay fn ps ts U' c = true := fun _ =>
      ⟨_, g.drops fun _ _ => rfl, ha.1⟩
    simp only [matchCases] at hm
    split at hm
    · split at hm
      · rename_i h1
        simp only [Bool.and_assoc, Bool.and_eq_true] at h1
        cases hm; exact same (by simp [h1.2])
      · exact stay_match g hd ha.2 hm
    · split at hm
      · cases hm
      split at hm
      · split at hm
        · rename_i h1; cases hm; exact same h1
        split at hm
        · split at hm
          · cases hm
            refine ⟨_, g.drops fun x hx => ?_, ha.1⟩
            simp only [List.mem_append, not_or] at hx
            rw [binds_old fun p hp e => hx.2 (by subst e; exact (List.of_mem_zip hp).1),
              binds_old fun p hp e => hx.1 (by subst e; exact (List.of_mem_zip hp).1)]
          · cases hm
        · cases hm
      · exact stay_match g hd ha.2 hm
    · cases hm

mutual
/-- The body of a join point passes the check, from what was known where it was bound. -/
def JStay (fn : String) (ps : List Param) (ts : List Test) (e₀ : VarEnv) : JPEntry → Prop
  | .mk _ qs ce cj b => (∃ U, Good (ps.map (·.id)) e₀ U ce ∧ stay fn ps ts ((qs.map (·.id)).foldl Ups.drop U) b = true) ∧
      JsStay fn ps ts e₀ cj

def JsStay (fn : String) (ps : List Param) (ts : List Test) (e₀ : VarEnv) : JPEnv → Prop
  | [] => True
  | j :: js => JStay fn ps ts e₀ j ∧ JsStay fn ps ts e₀ js
end

theorem jsStay_filter (i : JoinPointId) : ∀ {js : JPEnv}, JsStay fn ps ts e₀ js → JsStay fn ps ts e₀ (js.filter (·.id != i))
  | [], _ => by simp [JsStay]
  | j :: js, h => by
    simp only [JsStay] at h
    simp only [List.filter_cons]
    split
    · exact ⟨h.1, jsStay_filter i h.2⟩
    · exact jsStay_filter i h.2

theorem jsStay_find {q : JPEntry → Bool} : ∀ {js : JPEnv} {j : JPEntry}, JsStay fn ps ts e₀ js → js.find? q = some j →
    JStay fn ps ts e₀ j
  | [], _, _, hf => by simp at hf
  | j' :: js, j, h, hf => by
    simp only [JsStay] at h
    simp only [List.find?_cons] at hf
    split at hf
    · cases hf; exact h.1
    · exact jsStay_find h.2 hf

theorem stays_later {args : List VarId} {us : List Val} {e' : VarEnv} (g : Good (ps.map (·.id)) e₀ U e)
    (hn : noDup (ps.map (·.id)) = true) (ha : args.mapM e.lookup? = some us) (hb : bindParamList ps us [] = some e') :
    ∀ {t : Test}, t.stays U (pick ps args) = true → Later e₀ e' t := by
  have up : ∀ x, U.any (fun (v, y, _) => v == pick ps args x && y == x) = true →
      ∃ a b, e₀.lookup? x = some a ∧ e'.lookup? x = some b ∧ Up a b := fun x hx => by
    obtain ⟨⟨v, y, b⟩, hu, hx⟩ := List.any_eq_true.mp hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨h1, a, c, h2, h3, -, h4⟩ := g _ hu
    exact ⟨a, c, h2, by rw [(params_new ha hb hn h1).1]; exact h3, h4⟩
  have same : ∀ x, U.contains (pick ps args x, x, true) = true → e'.lookup? x = e₀.lookup? x := fun x hx => by
    obtain ⟨h1, a, c, h2, h3, h4, -⟩ := g _ (List.contains_iff_mem.mp hx)
    rw [(params_new ha hb hn h1).1, h2, ← h4 rfl]; exact h3
  intro t ht
  cases t with
  | small x hi => exact up x ht
  | upto x hi => exact up x ht
  | least x lo => exact same x ht
  | field x i hi => exact same x ht
  | le x y =>
    simp only [Test.stays, Bool.and_eq_true] at ht
    exact ⟨up x ht.1, same y ht.2⟩

theorem reach_later {P : ProgEnv} (hS : SumLaw P.extCall) (hN : P.decls.find? (·.name == "lean_native_rt_nat_add") = none)
    (hn : noDup (ps.map (·.id)) = true) {us : List Val} {h' : Heap} {e' : VarEnv} (hb : bindParamList ps us [] = some e') :
    ∀ (n : Nat) {e : VarEnv} {U : Ups} {js : JPEnv} {h : Heap} {c : Code}, Good (ps.map (·.id)) e₀ U e →
    JsStay fn ps ts e₀ js → stay fn ps ts U c = true → reach P fn n e js h c us h' → ∀ t ∈ ts, Later e₀ e' t
  | 0, _, _, _, _, _, _, _, _, hr => hr.elim
  | n + 1, e, U, js, h, c, g, hj, hs, hr => by
    cases c with
    | ret | unreachable => exact hr.elim
    | letLit d ty l k => exact reach_later hS hN hn hb n (g.bind _ _) hj (by simpa only [stay] using hs) hr
    | letOp d ty op args k =>
      obtain ⟨vs, v, ha, hv, hr⟩ := hr
      unfold stay at hs
      split at hs <;> try contradiction
      all_goals rename_i heq
      all_goals cases heq
      · rename_i x
        obtain ⟨w, _, hw, h0, rfl⟩ := mapM_cons_some ha
        cases h0
        have : valWellFormed h w = true ∧ w = v := by simpa [evalPrimOp] using hv
        exact reach_later hS hN hn hb n (g.copy _ (this.2 ▸ hw)) hj hs hr
      · exact reach_later hS hN hn hb n (g.bind _ _) hj hs hr
    | alloc d t os ss k =>
      obtain ⟨_, _, _, _, _, _, _, hr⟩ := hr
      exact reach_later hS hN hn hb n (g.bind _ _) hj (by simpa only [stay] using hs) hr
    | reuse d x t os ss k =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hr⟩ := hr
      exact reach_later hS hN hn hb n (g.bind _ _) hj (by simpa only [stay] using hs) hr
    | rcInc x m k =>
      obtain ⟨_, _, _, _, hr⟩ := hr
      exact reach_later hS hN hn hb n g hj (by simpa only [stay] using hs) hr
    | rcDec x m k =>
      obtain ⟨_, _, _, _, hr⟩ := hr
      exact reach_later hS hN hn hb n g hj (by simpa only [stay] using hs) hr
    | call d ty f args k =>
      simp only [reach] at hr
      simp only [stay] at hs
      split at hr
      · rename_i ht
        rw [ite_eq_left ht] at hs
        exact fun t h => stays_later g hn hr.1 hb (List.all_eq_true.mp hs t h)
      · rename_i ht
        rw [ite_eq_right ht] at hs
        obtain ⟨vs, v, h₁, ha, ho, hr⟩ := hr
        split at hs
        · rename_i hf
          have hf : "lean_native_rt_nat_add" = f := arith?_sym (op := .add) (beq_iff_eq.mp hf)
          subst hf
          have hr' : ∀ Q, Runs P "lean_native_rt_nat_add" vs h Q ↔ P.extCall "lean_native_rt_nat_add" vs h Q := fun Q => by
            unfold Runs; rw [hN]
          have hu := ho.2 _ ((hr' _).mpr (hS vs h (ho.1.imp fun Q => (hr' Q).mp)))
          exact reach_later hS hN hn hb n (g.above _ fun x hx w hw => hu w (mapM_mem ha hx hw)) hj hs hr
        · exact reach_later hS hN hn hb n (g.bind _ _) hj hs hr
    | cases x as df =>
      obtain ⟨_, _, _, _, hm, hr⟩ := hr
      simp only [stay, Bool.and_eq_true] at hs
      obtain ⟨U', g', hs'⟩ := stay_match g hs.2 hs.1 hm
      exact reach_later hS hN hn hb n g' hj hs' hr
    | jp i qs b k =>
      simp only [stay, Bool.and_eq_true] at hs
      exact reach_later hS hN hn hb n g
        (by simp only [JsStay, JStay]; exact ⟨⟨⟨U, g, by rw [List.foldl_map]; exact hs.1⟩, hj⟩, jsStay_filter _ hj⟩) hs.2 hr
    | jmp i args =>
      obtain ⟨_, _, _, _, _, _, _, hf, hp, hr⟩ := hr
      have hb' := jsStay_find hj hf
      simp only [JStay] at hb'
      obtain ⟨⟨U', g', hs'⟩, hc⟩ := hb'
      exact reach_later hS hN hn hb n (g'.drops fun x hx => params_old hp hx)
        (by simp only [JsStay, JStay]; exact ⟨⟨⟨U', g', hs'⟩, hc⟩, jsStay_filter _ hc⟩) hs' hr
    | guard c a b =>
      obtain ⟨t, _, hr⟩ := hr
      simp only [stay, Bool.and_eq_true] at hs
      cases t
      · exact reach_later hS hN hn hb n g hj hs.2 hr
      · exact reach_later hS hN hn hb n g hj hs.1 hr

/-- **No way back is lost where `stay` accepts.** `e` holds the parameters of a round of `d`, which gets to a returned call
    of `d` with the arguments `us`; `e'` holds the parameters of the next round. Then for each entry test `Later e e'`, so
    one that fails for this round fails for the next (`Later.passes`), for the test of a field only if the field still holds
    the same. -/
theorem stay_ok {ext : ExtOracle} {m : Module} (hS : SumLaw ext) (hm : clear m = true) {d : Decl} {ts : List Test}
    (hn : noDup (d.params.map (·.id)) = true)
    (hs : stay d.name d.params ts (d.params.map fun q => (q.id, q.id, true)) d.body = true)
    {vs us : List Val} {e e' : VarEnv} {h h' : Heap} {n : Nat} (he : bindParamList d.params vs [] = some e)
    (hr : reach (progOf ext m) d.name n e [] h d.body us h') (he' : bindParamList d.params us [] = some e') :
    ∀ t ∈ ts, Later e e' t := by
  refine reach_later (P := progOf ext m) hS (List.find?_eq_none.mpr fun D hD => ?_) hn he' n (fun u hu => ?_) (by simp [JsStay]) hs hr
  · have := List.all_eq_true.mp hm D hD
    intro h
    rw [beq_iff_eq.mp h] at this
    exact absurd this (by decide)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    have hq := List.mem_map_of_mem (f := (·.id)) hq
    obtain ⟨v, hv⟩ := params_bound he _ hq
    exact ⟨hq, v, v, hv, hv, fun _ => rfl, .refl v⟩

end LeanNative.Proofs.Passes.RangeSpecBack
