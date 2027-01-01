import LeanNative.Proofs.Passes.UnpackWorker

/-!
# `Nat` operations of `UnpackLoops` (`LeanNative.Proofs.Passes.UnpackGuard`)

`small_ok`: the test and the fast path that `small` puts in front of a call of the runtime. `tails_ok`: the join points
that `tails` makes for the inlined calls behind such a call.
-/

namespace LeanNative.Proofs.Passes.UnpackGuard

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState LeanNative.Proofs.Passes.UnpackShapes
open LeanNative.Proofs.Passes.UnpackCalls LeanNative.Proofs.Passes.UnpackWorker
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind i64_clamp)
open LeanNative.Proofs.Passes.RangeFactsProofs (word64)
open LeanNative.Proofs.Passes.RangeSpecRules (bit toNat_small beq64 eval_add eval_mul eval_sub eval_wrap eval_div
  eval_mod eval_cmp eval_widen eval_and emit_op emit_call one two arith?_sym cmp?_sym)
open LeanNative.Transform.RangeSpec (Arith cmpOp i64 arith? cmp?)
open LeanNative.Transform.UnpackLoops

section
variable {prog : ProgEnv} {env : VarEnv} {jo : JPEnv} {h : Heap} {R : Val → Heap → Prop} {n a b x y : Nat} {u v : Val}

/-- `r` is what the runtime gives for `op` on the small numbers `x` and `y`. -/
def Result : NatOp → Nat → Nat → Val → Prop
  | .cmp o, x, y, r => r = .word .i8 (if o.eval x y then 1 else 0)
  | .arith o, x, y, r => o.eval x y < 2 ^ 63 ∧ r = .imm (o.eval x y)

/-- Operands below `L` have a small result. -/
def Fits (op : NatOp) (L : Nat × Nat) : Prop :=
  (op = .arith .add → L.1 + L.2 ≤ 2 ^ 63) ∧ (op = .arith .mul → L.1 * L.2 ≤ 2 ^ 63)

theorem bounds_fits (op : Arith) (vs : List SV) : Fits (.arith op) (bounds op vs) := by
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> cases e <;> unfold bounds
  · show 2 ^ 62 + 2 ^ 62 ≤ 2 ^ 63
    decide
  · split
    · exact Nat.div_mul_le_self _ _
    · rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    · decide
    · contradiction

theorem eval_ult (hx : x < 2 ^ 63) (l : Nat) :
    evalPrimOp (.ult .i64) [word64 x, .word .i64 (BitVec.ofNat 64 l)] h =
      some (bit .i1 (decide (x < (BitVec.ofNat 64 l).toNat))) := by
  simp only [evalPrimOp, word64, i64_clamp, beq64, Bool.and_self, ↓reduceIte, bit, BitVec.ult, toNat_small hx]

theorem eval_band1 (c c' : Bool) : evalPrimOp (.band .i1) [bit .i1 c, bit .i1 c'] h = some (bit .i1 (c && c')) := by
  cases c <;> cases c' <;> rfl

theorem eval_pick (c : Bool) (p q : BitVec 64) :
    evalPrimOp (.select .i64) [bit .i1 c, .word .i64 p, .word .i64 q] h = some (.word .i64 (if c then p else q)) := by
  have h0 : ScalarTy.i1.clamp 0#64 = 0#64 := by decide
  have h1 : ScalarTy.i1.clamp 1#64 ≠ 0#64 := by decide
  cases c <;> simp [evalPrimOp, bit, h0, h1]

/-- A branch on a bit. -/
theorem branch {s : ScalarTy} {c : Bool} {d : Nat} {p q : Code} (hd : env.lookup? d = some (bit s c))
    (hp : c = true → OmniEval prog env jo h p R) (hq : c = false → OmniEval prog env jo h q R) :
    OmniEval prog env jo h (.cases d [.litAlt (.word s 1) p] (some q)) R := by
  refine .cases hd (env' := env) (branch := if c then p else q) ?_ ?_
  · cases c <;> cases s <;> rfl
  · cases c
    · exact hq rfl
    · exact hp rfl

local macro "lk" : tactic => `(tactic| repeat (first | assumption | exact lookup_bind_self _ _ _ |
  (refine (lookup_bind_lt _ _ ?_).trans ?_; focus omega)))

/-- `k` runs with the boxed result of the machine operation. -/
theorem box_ok (hs : SetterOK prog) {w d : Nat} {r : Nat} {k : Code} (hr : r < 2 ^ 63) (hw : env.lookup? w = some (word64 r))
    (hk : OmniEval prog (env.bind d (.imm r)) jo h k R) : OmniEval prog env jo h (.call d .obj boxSym [w] k) R :=
  emit_call (one hw) (hs.free _ (by simp [reserved])) (fun _ q => hs.spec.box r hr _ _ q) hk

theorem wordOp_ok (hs : SetterOK prog) {op : NatOp} {L : Nat × Nat} (hL : Fits op L) {miss k : Code} (ha : a < n)
    (hb : b < n) (hxa : env.lookup? a = some (word64 x)) (hyb : env.lookup? b = some (word64 y)) (hx : x < 2 ^ 63)
    (hy : y < 2 ^ 63) (hmiss : ∀ env', OmniEval prog env' jo h miss R)
    (hk : ∀ r env', Result op x y r → (∀ z, z < n → env'.lookup? z = env.lookup? z) → env'.lookup? (n + 6) = some r →
      OmniEval prog env' jo h k R) : OmniEval prog env jo h (wordOp op L n a b miss k) R := by
  have below : ∀ {env' : VarEnv} {d : Nat} {w : Val}, n ≤ d → (∀ z, z < n → env'.lookup? z = env.lookup? z) →
      ∀ z, z < n → (env'.bind d w).lookup? z = env.lookup? z := fun hd he z hz =>
    (lookup_bind_lt _ _ (Nat.lt_of_lt_of_le hz hd)).trans (he z hz)
  have b0 : ∀ z, z < n → env.lookup? z = env.lookup? z := fun _ _ => rfl
  have bounded : ∀ (o : PrimOp) (r : Nat), (x < (BitVec.ofNat 64 L.1).toNat → y < (BitVec.ofNat 64 L.2).toNat →
      r < 2 ^ 63 ∧ Result op x y (.imm r)) → (∀ h, evalPrimOp o [word64 x, word64 y] h = some (word64 r)) →
      OmniEval prog env jo h (.letLit n i64 (.word .i64 (BitVec.ofNat 64 L.1)) <|
        .letLit (n + 1) i64 (.word .i64 (BitVec.ofNat 64 L.2)) <|
        .letOp (n + 2) (.scalar .i1) (.ult .i64) [a, n] <| .letOp (n + 3) (.scalar .i1) (.ult .i64) [b, n + 1] <|
        .letOp (n + 4) (.scalar .i1) (.band .i1) [n + 2, n + 3] <|
        .cases (n + 4) [.litAlt (.word .i1 1) (.letOp (n + 5) i64 o [a, b] (.call (n + 6) .obj boxSym [n + 5] k))]
          (some miss)) R := by
    intro o r hr ho
    refine .letLit (.letLit ?_)
    simp only [evalLit, i64_clamp]
    refine emit_op (two (u := word64 x) (w := .word .i64 (BitVec.ofNat 64 L.1)) (by lk) (by lk) rfl) (eval_ult hx _) ?_
    refine emit_op (two (u := word64 y) (w := .word .i64 (BitVec.ofNat 64 L.2)) (by lk) (by lk) rfl) (eval_ult hy _) ?_
    refine emit_op (two (u := bit .i1 _) (w := bit .i1 _) (by lk) (by lk) rfl) (eval_band1 _ _) ?_
    refine branch (lookup_bind_self _ _ _) (fun c => ?_) fun _ => hmiss _
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c
    obtain ⟨h1, h2⟩ := hr c.1 c.2
    refine emit_op (two (u := word64 x) (w := word64 y) (by lk) (by lk) rfl) (ho _) ?_
    refine box_ok hs h1 (lookup_bind_self _ _ _) (hk _ _ h2 ?_ (lookup_bind_self _ _ _))
    exact below (by omega) (below (by omega) (below (by omega) (below (by omega) (below (by omega)
      (below (by omega) (below (by omega) b0))))))
  have le1 : ∀ l : Nat, (BitVec.ofNat 64 l).toNat ≤ l := fun l => by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  have machine : ∀ (o : PrimOp) (r : Nat), r < 2 ^ 63 → Result op x y (.imm r) →
      (∀ h, evalPrimOp o [word64 x, word64 y] h = some (word64 r)) →
      OmniEval prog env jo h (.letOp n i64 o [a, b] (.call (n + 6) .obj boxSym [n] k)) R := by
    intro o r h1 h2 ho
    refine emit_op (two hxa hyb rfl) (ho _) ?_
    exact box_ok hs h1 (lookup_bind_self _ _ _) (hk _ _ h2 (below (by omega) (below (by omega) b0))
      (lookup_bind_self _ _ _))
  unfold wordOp
  cases op with
  | cmp o =>
    refine emit_op (two hxa hyb rfl) (eval_cmp hx hy) (emit_op (one (lookup_bind_self _ _ _)) (eval_widen _) ?_)
    refine hk _ _ ?_ (below (by omega) (below (by omega) b0)) (lookup_bind_self _ _ _)
    simp only [Result, bit]; rfl
  | arith o =>
    cases o with
    | add =>
      refine bounded _ (x + y) (fun h1 h2 => ?_) fun _ => eval_add _ _
      have := hL.1 rfl
      have := le1 L.1
      have := le1 L.2
      have hr : x + y < 2 ^ 63 := by omega
      exact ⟨hr, hr, rfl⟩
    | mul =>
      refine bounded _ (x * y) (fun h1 h2 => ?_) fun _ => eval_mul _ _
      have hr : x * y < 2 ^ 63 := Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul'' (Nat.lt_of_lt_of_le h1 (le1 _)) (Nat.lt_of_lt_of_le h2 (le1 _))) (hL.2 rfl)
      exact ⟨hr, hr, rfl⟩
    | div =>
      have hr : x / y < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
      exact machine _ _ hr ⟨hr, rfl⟩ fun _ => eval_div hx hy
    | mod =>
      have hr : x % y < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
      exact machine _ _ hr ⟨hr, rfl⟩ fun _ => eval_mod hx hy
    | sub =>
      have hr : x - y < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx
      obtain ⟨w, hw⟩ := eval_wrap (h := h) x y
      refine .letLit ?_
      simp only [evalLit, i64_clamp]
      refine emit_op (two (u := word64 x) (w := word64 y) (by lk) (by lk) rfl) (eval_cmp (op := .lt) hx hy) ?_
      refine emit_op (two (u := word64 x) (w := word64 y) (by lk) (by lk) rfl) hw ?_
      have hres : (if Analysis.RangeFacts.Cmp.eval .lt x y then 0#64 else w) = BitVec.ofNat 64 (x - y) := by
        by_cases c : x < y
        · simp [Analysis.RangeFacts.Cmp.eval, c, Nat.sub_eq_zero_of_le (Nat.le_of_lt c)]
        · rw [eval_sub hx (Nat.le_of_not_lt c)] at hw
          simp only [word64, Option.some.injEq, Val.word.injEq, true_and] at hw
          simp [Analysis.RangeFacts.Cmp.eval, c, hw]
      refine emit_op (vs := [bit .i1 (Analysis.RangeFacts.Cmp.eval .lt x y), .word .i64 0, .word .i64 w]) ?_ (eval_pick (Analysis.RangeFacts.Cmp.eval .lt x y) _ _) ?_
      · have e1 : ∀ e : VarEnv, ((e.bind n (.word .i64 0)).bind (n + 1) (bit .i1 (Analysis.RangeFacts.Cmp.eval .lt x y))
            |>.bind (n + 2) (.word .i64 w)).lookup? (n + 1) = some (bit .i1 (Analysis.RangeFacts.Cmp.eval .lt x y)) :=
          fun e => by lk
        have e2 : ∀ e : VarEnv, ((e.bind n (.word .i64 0)).bind (n + 1) (bit .i1 (Analysis.RangeFacts.Cmp.eval .lt x y))
            |>.bind (n + 2) (.word .i64 w)).lookup? n = some (.word .i64 0) := fun e => by lk
        simp only [List.mapM_cons, List.mapM_nil, e1, e2, lookup_bind_self]; rfl
      · refine box_ok hs hr ?_ (hk _ _ ⟨hr, rfl⟩ ?_ (lookup_bind_self _ _ _))
        · rw [lookup_bind, ite_eq_left rfl, show (0 : BitVec 64) = 0#64 from rfl, hres]; rfl
        · exact below (by omega) (below (by omega) (below (by omega) (below (by omega) (below (by omega) b0))))

/-- **The fast path and the slow path.** `slow` runs where the join point was made; `fast` runs with the result of the
    runtime, and only if both operands are small. -/
theorem small_ok (hs : SetterOK prog) {op : NatOp} {L : Nat × Nat} (hL : Fits op L) {fast slow : Code} (ha : a < n)
    (hb : b < n) (hu : env.lookup? a = some u) (hv : env.lookup? b = some v)
    (hslow : OmniEval prog env (.mk n [] env jo slow :: jo.filter (fun e => e.id != n)) h slow R)
    (hfast : ∀ x y r env', x < 2 ^ 63 → y < 2 ^ 63 → u = .imm x → v = .imm y → Result op x y r →
      (∀ z, z < n → env'.lookup? z = env.lookup? z) → env'.lookup? (n + 12) = some r →
      OmniEval prog env' (.mk n [] env jo slow :: jo.filter (fun e => e.id != n)) h fast R) :
    OmniEval prog env jo h (small op L n a b fast slow) R := by
  have miss : ∀ env', OmniEval prog env' (.mk n [] env jo slow :: jo.filter (fun e => e.id != n)) h (.jmp n []) R :=
    fun env' => .jmp (argVals := []) rfl (by simp [JPEntry.id]) rfl hslow
  have test : ∀ v h q, q (bit .i8 (NatCountdownSpecProofs.small v)) h → prog.extCall scalarSym [v] h q := fun v h q hq =>
    hs.spec.test v h q (by unfold bit at hq; exact hq)
  have isNat : ∀ {v : Val}, NatCountdownSpecProofs.small v = true → ∃ x, v = .imm x ∧ x < 2 ^ 63 := by
    intro v hv
    cases v with
    | imm x => exact ⟨x, rfl, by simpa [NatCountdownSpecProofs.small] using hv⟩
    | _ => cases hv
  unfold small
  refine .jp ?_
  refine emit_call (one hu) (hs.free _ (by simp [reserved])) (fun _ q => test u _ _ q) ?_
  refine emit_call (one (u := v) (by lk)) (hs.free _ (by simp [reserved])) (fun _ q => test v _ _ q) ?_
  refine emit_op (two (u := bit .i8 _) (w := bit .i8 _) (by lk) (by lk) rfl) (eval_and _ _) ?_
  refine branch (lookup_bind_self _ _ _) (fun c => ?_) fun _ => miss _
  rw [Bool.and_eq_true] at c
  obtain ⟨x, rfl, hx⟩ := isNat c.1
  obtain ⟨y, rfl, hy⟩ := isNat c.2
  refine emit_call (one (u := .imm x) (by lk)) (hs.free _ (by simp [reserved])) (fun _ q => hs.spec.word x hx _ _ q) ?_
  refine emit_call (one (u := .imm y) (by lk)) (hs.free _ (by simp [reserved])) (fun _ q => hs.spec.word y hy _ _ q) ?_
  refine wordOp_ok hs hL (x := x) (y := y) (by omega) (by omega) (by lk) (by lk) hx hy miss fun r env' hr he hl => ?_
  refine hfast x y r env' hx hy rfl rfl hr (fun z hz => (he z (by omega)).trans ?_) hl
  repeat rw [lookup_bind_lt _ _ (by omega)]
end

/-! ## Join points for the inlined calls -/

section
variable {P : Plan} {decls : List Decl} {prog : ProgEnv} {n₀ : Nat}

theorem Bnd.mono {n n' : Nat} {s : Cells} (h : Bnd n s) (le : n ≤ n') : Bnd n' s :=
  ⟨fun c o e => Nat.lt_of_lt_of_le (h.1 c o e) le, fun c rc tag os ss e =>
    have ⟨b1, b2, b3, b4⟩ := h.2.1 c rc tag os ss e
    ⟨fun y m => Nat.lt_of_lt_of_le (b1 y m) le, fun y m => Nat.lt_of_lt_of_le (b2 y m) le,
      fun t y m => Nat.lt_of_lt_of_le (b3 t y m) le, fun t y m => Nat.lt_of_lt_of_le (b4 t y m) le⟩,
    fun c y e => Nat.lt_of_lt_of_le (h.2.2 c y e) le⟩

theorem joins_append : ∀ (a b : List (Nat × LNIRType × Code)) (k : Code), joins (a ++ b) k = joins a (joins b k)
  | [], _, _ => rfl
  | (_, _, _) :: a, b, k => by simp only [List.cons_append, joins, joins_append a b k]

/-- **The frames of `tails` return to where the old ones do**, each by a jump to its join point. -/
theorem tails_ok (hs : SetterOK prog) {s : Cells} {R : Val → Heap → Prop} : ∀ (f : Nat) {W : World} {K K' : List Frame}
    {Q : Val → Heap → Prop} {ts : List (Nat × LNIRType × Code)} {n' : Nat},
    tails P decls f W.n s K = .ok (ts, n', K') → KOK P decls prog n₀ W Q K R → Bnd W.n s →
    ∃ W', W.Le W' ∧ W'.n = n' ∧ W'.env = W.env ∧ W'.ρ = W.ρ ∧ W'.α = W.α ∧ KOKn P decls prog n₀ K.length W' Q K' R ∧
      ∀ h k R', OmniEval prog W.env W'.jo h k R' → OmniEval prog W.env W.jo h (joins ts k) R'
  | 0, _, _, _, _, _, _, h, _, _ => by simp [tails] at h
  | _ + 1, W, [], _, _, _, _, h, hK, _ => by
    simp only [tails] at h
    cases h
    exact ⟨W, .refl W, rfl, rfl, rfl, rfl, hK, fun _ _ _ h => h⟩
  | f + 1, W, fr :: K, _, Q, _, m2, h, ⟨Qf, h1, h2⟩, hb => by
    simp only [tails] at h
    obtain ⟨⟨ts, n1, K1⟩, e1, h⟩ := bind_ok h
    obtain ⟨⟨body, n2⟩, e2, h⟩ := bind_ok h
    dsimp only at h
    split at h
    case isFalse => cases h
    rename_i hn
    cases h
    obtain ⟨W1, le1, rfl, henv, hρ, hα, hK1, hj⟩ := tails_ok hs f e1 h2 hb
    have hb1 := Bnd.mono hb le1.n
    have le2 := le_joinWorld W1 [{ id := W1.n + 1, ty := fr.ty }] body (Nat.le_of_succ_le (Nat.le_of_succ_le hn))
    have le := le1.trans le2
    have hKf : KOK P decls prog n₀ W1 Q (fr :: K1) R := kokn_kok (n := K.length + 1) ⟨Qf, h1.mono le1, hK1⟩
    refine ⟨joinWorld W1 _ body m2, le, rfl, henv, hρ, hα, ⟨Qf, ⟨(h1.mono le).1, (h1.mono le).2.1, ?_⟩,
      kokn_mono le2 hK1⟩, fun h k R' e => ?_⟩
    · rintro j s0 e0 W3 le3 G hR hO v y H hq hw hv
      cases e0
      obtain ⟨hy, w, hl, hvw⟩ := hv
      have hlt : W1.n < (joinWorld W1 [{ id := W1.n + 1, ty := fr.ty }] body m2).n := by
        show W1.n < m2; omega
      have entry := (le3.jo _ hlt).trans (show _ = some (JPEntry.mk W1.n [{ id := W1.n + 1, ty := fr.ty }] W1.env W1.jo body) by
        simp [joinWorld, JPEntry.id])
      refine .jmp (argVals := [w]) (by simp [hl]) entry rfl ?_
      let Wx : World := ⟨W3.ρ, W1.env.bind (W1.n + 1) w, .mk W1.n [{ id := W1.n + 1, ty := fr.ty }] W1.env W1.jo body ::
        W1.jo.filter (fun e => e.id != W1.n), W3.α, W1.n + 2⟩
      have l13 := le2.trans le3
      have lx : W1.Le Wx := ⟨l13.rho, Nat.le_add_right _ 2, fun z hz => lookup_bind_lt _ _ (Nat.lt_succ_of_lt hz),
        fun i hi => find_cons_filter _ _ hi .., l13.al⟩
      exact kok_ret hs hKf Wx lx G s hR hO v (.var (W1.n + 1)) f 0 body m2 (St.move H hb1 l13 lx rfl rfl) hq hw
        ⟨Nat.lt_succ_self _, w, lookup_bind_self _ _ _, hvw⟩ e2
    · rw [joins_append]
      refine hj h _ R' ?_
      simp only [joins]
      refine .jp ?_
      rw [← henv]
      rw [← henv] at e
      exact e

theorem imm_of_rel {ρ : AMap} {v : Val} {x : Nat} (h : ValRel ρ v (.imm x)) : v = .imm x := by
  rcases valRel_cases h with ⟨_, _, _, e, _⟩ | ⟨e, _⟩
  · cases e
  · exact e.symm

/-- **A `Nat` operation with a fast path.** The objects stay in pieces where both operands are small; elsewhere all of them
    are built and the runtime is called as before. -/
theorem guard_ok (hs : SetterOK prog) {W : World} {G : Addr → Bool} {s s0 s1 : Cells} {hR hO : Heap}
    {envR : VarEnv} {jpsR : JPEnv} {x : VarId} {ty : LNIRType} {fn : String} {k fast slow : Code} {op : NatOp}
    {Qm Q R : Val → Heap → Prop} {env : SEnv} {jps : List SJP} {K K' : List Frame} {svs : List SV} {vs : List Val}
    {y z : VarId} {a b : List Step} {ts : List (Nat × LNIRType × Code)} {n n1 n2 n3 n4 f g g' : Nat} {L : Nat × Nat}
    (hop : natOp? fn = some op) (hL : Fits op L) (hx : prog.extCall fn vs hR Qm) (C : CallOK prog n₀ fn vs hR Qm)
    (hB : ∀ v h, Qm v h → BOf P decls prog n₀ (envR.bind x v) jpsR h k Q) (H : St n₀ [] W G s hR hO)
    (he : EnvOK W env envR) (hj : JSR P decls prog n₀ Q R W jps jpsR) (hK : KOK P decls prog n₀ W Q K R)
    (hvs : SVsRel W svs vs) (hh : holdAll 100 W.n s svs = some ([y, z], a, n, s0))
    (h1 : emit P decls f g (n + 13) s0 (env.set x (.var (n + 12))) jps K k = .ok (fast, n1)) (hn : n + 13 ≤ n1)
    (hf : flush n1 s0 = some (b, n2, s1)) (ht : tails P decls f n2 s1 K = .ok (ts, n3, K'))
    (h2 : emit P decls f g' (n3 + 1) s1 (env.set x (.var n3)) jps K' k = .ok (slow, n4)) :
    OmniEval prog W.env W.jo hO (wrap a (small op L n y z fast (wrap b (joins ts (.call n3 ty fn [y, z] slow))))) R := by
  obtain ⟨W1, G1, hO1, X, hys⟩ := holdAll_ok hs _ _ _ hh H hvs
  obtain rfl := X.n
  have hys' := varsRel_vals hys
  obtain ⟨v1, vs, rfl⟩ : ∃ v1 vs', vs = v1 :: vs' := by
    cases vs with
    | nil => exact hys.elim
    | cons v1 vs' => exact ⟨v1, vs', rfl⟩
  obtain ⟨v2, rfl⟩ : ∃ v2, vs = [v2] := by
    cases vs with
    | nil => exact hys.2.elim
    | cons v2 vs' => cases vs' with
      | nil => exact ⟨v2, rfl⟩
      | cons _ _ => exact hys.2.2.elim
  obtain ⟨⟨hy, u, hu, hvu⟩, ⟨hz, w, hw, hvw⟩, _⟩ := hys
  have hb1 := St.bnd X.st
  refine X.goes _ _ ?_
  rw [← X.jo]
  refine small_ok hs hL hy hz hu hw ?_ fun p q r env' hp hq e1 e2 hr hlt hl => ?_
  · have leJ := le_joinWorld W1 [] (wrap b (joins ts (.call n3 ty fn [y, z] slow)))
      (Nat.le_trans (Nat.le_add_right _ 13) hn)
    obtain ⟨W2, G2, hO2, Y, hv⟩ := flush_ok (W := joinWorld W1 [] _ n1) hs hf (X.st.lift leJ X.st.rel)
    obtain rfl := Y.n
    have le2 := X.le.trans (leJ.trans Y.le)
    obtain ⟨W3, le3, rfl, henv, hρ, hα, hK3, hjs⟩ := tails_ok hs f ht (kok_mono le2 hK) (St.bnd Y.st)
    have Z := St.move Y.st (St.bnd Y.st) (.refl _) le3 hρ hα
    obtain ⟨ws, hm, hv', _⟩ := varsRel_vals (varsRel_mono ((leJ.trans Y.le).trans le3)
      (show VarsRel W1 [y, z] [v1, v2] from ⟨⟨hy, u, hu, hvu⟩, ⟨hz, w, hw, hvw⟩, trivial⟩))
    refine Y.goes _ _ ?_
    rw [← Y.jo]
    refine hjs hO2 _ R ?_
    rw [← henv]
    refine C W3.ρ hO2 ws (Z.clear hv) hv' _ _ _ _ _ _ _ hm ?_
    rintro w h' ⟨ρ', v, hR', e1, e2, e3, e4⟩
    have le4 : W3.Le ⟨ρ', W3.env.bind W3.n w, W3.jo, W3.α, W3.n + 1⟩ :=
      ⟨e1, Nat.le_succ _, fun y hy => lookup_bind_lt _ _ hy, fun _ _ => rfl, fun _ _ => rfl⟩
    have le := (le2.trans le3).trans le4
    exact hB v hR' e2 _ _ s1 h' _ jps K' R f g' slow n4 (Z.after hv le4 e4)
      (envOK_set (sv := .var _) (envOK_mono le he) _ ⟨Nat.lt_succ_self _, w, lookup_bind_self _ _ _, e3⟩) (jsr_mono le hj)
      (kokn_kok (kokn_mono le4 hK3)) h2
  · subst e1 e2
    obtain rfl := imm_of_rel hvu
    obtain rfl := imm_of_rel hvw
    have hr' : Qm r hR ∧ ∀ c, r ≠ .ptr c := by
      unfold natOp? at hop
      cases op with
      | cmp o =>
        have e : cmp? fn = some o := by
          cases h : cmp? fn <;> cases h' : arith? fn <;> simp_all
        rw [← cmp?_sym e] at hx
        obtain rfl := hr
        exact ⟨hs.spec.cmp o p q hp hq _ _ hx, fun _ h => by cases h⟩
      | arith o =>
        have e : arith? fn = some o := by
          cases h : cmp? fn <;> cases h' : arith? fn <;> simp_all
        rw [← arith?_sym e] at hx
        obtain ⟨hr, rfl⟩ := hr
        exact ⟨hs.spec.arith o p q hp hq hr _ _ hx, fun _ h => by cases h⟩
    let Wf : World := ⟨W1.ρ, env', .mk W1.n [] W1.env W1.jo (wrap b (joins ts (.call n3 ty fn [y, z] slow))) ::
      W1.jo.filter (fun e => e.id != W1.n), W1.α, W1.n + 13⟩
    have lf : W1.Le Wf := ⟨aext_refl _, Nat.le_add_right _ 13, hlt, fun i hi => find_cons_filter _ _ hi .., fun _ _ => rfl⟩
    have le := X.le.trans lf
    exact hB r hR hr'.1 Wf G1 s0 hO1 _ jps K R f g fast n1 (St.move X.st hb1 (.refl _) lf rfl rfl)
      (envOK_set (sv := .var _) (envOK_mono le he) _
        ⟨Nat.lt_succ_self _, r, hl, valRel_refl_nonptr hr'.2⟩) (jsr_mono le hj) (kok_mono le hK) h1
end

end LeanNative.Proofs.Passes.UnpackGuard
