import LeanNative.Proofs.Passes.ObjTypesProofs
import LeanNative.Proofs.Passes.OmniEvalUnused

namespace LeanNative.Proofs.Passes.NatCountdownSpecProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.NatCountdownSpec LeanNative.Proofs.Passes.ModRefines
open LeanNative.Analysis.ObjTypes (typed objParams outside)
open LeanNative.Proofs.Passes.ObjTypes (Rules Objs ObjExt objAdm typed_run)
open LeanNative.Proofs.Ingest (isObjVal HeapConf)
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some i64_clamp obsClosed_word)

abbrev Post := Val → Heap → Prop
def word (n : Nat) := Val.word .i64 (BitVec.ofNat 64 n)
def small : Val → Bool
  | .imm n => decide (n < 2^63)
  | _ => false

/-- Only representable tags enter the fast path. `test` speaks only of objects: the C code of `is_scalar`
    looks at the lowest bit of its argument, so it answers `1` for the word `3` too. `ObjTypes.typed_run`
    shows the premise for the parameter that the guard tests. -/
structure NatShimSpec (ext : ExtOracle) : Prop where
  test : ∀ v, isObjVal v = true → ∀ h Q, ext "lean_native_rt_is_scalar" [v] h Q ↔
    Q (.word .i8 (if small v then 1 else 0)) h
  unbox : ∀ n, n < 2^63 → ∀ h Q, ext "lean_native_rt_unbox" [.imm n] h Q ↔ Q (word n) h
  eq : ∀ n m, n < 2^63 → m < 2^63 → ∀ h Q, ext "lean_native_rt_nat_dec_eq" [.imm n,.imm m] h Q ↔
    Q (.word .i8 (if n = m then 1 else 0)) h
  sub : ∀ n m, n < 2^63 → m < 2^63 → ∀ h Q,
    ext "lean_native_rt_nat_sub" [.imm n,.imm m] h Q ↔ Q (.imm (n-m)) h
  cast : ∀ n, n < 2^63 → ∀ h Q, ext "lean_native_rt_uint64_of_nat" [.imm n] h Q ↔ Q (word n) h

/-- On entry the accumulator has a value, and what is declared `.obj` holds an object. -/
def admitted : DeclAdmitted := fun fn ps roots e h =>
  (∀ nId accId n a, ps = paramsAt nId accId n a → e.lookup? accId ≠ none) ∧ objAdm fn ps roots e h

variable {p t : ProgEnv} {e o cap : VarEnv} {h : Heap} {Q R : Post} {k j : Code}
  {fn : String} {m : Module} {ext : ExtOracle} {n : Nat}

private theorem extractBase_ok {nId accId : VarId} {c : Code}
    (h : extractBase? nId accId c = true) : c = .rcDec nId 1 (.ret accId) := by
  unfold extractBase? at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, h.2]

private theorem extractStep_ok {nId accId z0 eq : VarId} {ord : ArmOrder} {c : Code} {sh : Shape}
    (h : extractStep? nId accId z0 eq ord c = some (sh, k)) :
    sh.nId = nId ∧ sh.accId = accId ∧ sh.z0 = z0 ∧ sh.eq = eq ∧ sh.order = ord ∧ sh.ok = true ∧
      c = .letLit sh.one .obj (.imm 1) (.call sh.pred .obj subSym [nId, sh.one]
            (.rcDec nId 1 (match sh.predW with
              | some pw => .call pw (.scalar .i64) castSym [sh.pred] k
              | none => k))) := by
  unfold extractStep? at h
  split at h <;> try contradiction
  rename_i one pred g n2 one' n3 tailArm
  split at h <;> try contradiction
  rename_i hg
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hg
  split at h
  · rename_i pw u pred' k'
    split at h
    · rename_i hu
      simp only [Bool.and_eq_true, beq_iff_eq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      dsimp only at h
      split at h <;> try contradiction
      rename_i hok
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, hok, rfl⟩
    · dsimp only at h
      split at h <;> try contradiction
      rename_i hok
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, hok, rfl⟩
  · dsimp only at h
    split at h <;> try contradiction
    rename_i hok
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, hok, rfl⟩

private theorem extractedAt {nId accId : VarId} {c : Code} {sh : Shape}
    (h : extractAt nId accId c = some (sh, k)) :
    sh.nId = nId ∧ sh.accId = accId ∧ sh.ok = true ∧ c = sourceAt sh k := by
  unfold extractAt at h
  split at h <;> try contradiction
  rename_i z0 eq f n0 z0' eq' alts df
  split at h <;> try contradiction
  rename_i hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hf
  split at h <;> try contradiction
  · rename_i b armA c' armB
    split at h
    · rename_i hb1
      simp only [Bool.and_eq_true, beq_iff_eq] at hb1
      obtain ⟨⟨rfl, rfl⟩, hbase⟩ := hb1
      have hA := extractBase_ok hbase
      obtain ⟨hn, ha, hz, heq, hord, hok, hB⟩ := extractStep_ok h
      refine ⟨hn, ha, hok, ?_⟩
      simp only [sourceAt, mkCases, hn, ha, hz, heq, hord, hA, hB]; rfl
    · split at h <;> try contradiction
      rename_i hb0
      simp only [Bool.and_eq_true, beq_iff_eq] at hb0
      obtain ⟨⟨rfl, rfl⟩, hbase⟩ := hb0
      have hB := extractBase_ok hbase
      obtain ⟨hn, ha, hz, heq, hord, hok, hA⟩ := extractStep_ok h
      refine ⟨hn, ha, hok, ?_⟩
      simp only [sourceAt, mkCases, hn, ha, hz, heq, hord, hA, hB]; rfl
  · rename_i b armA armB
    split at h
    · rename_i hb0
      simp only [Bool.and_eq_true, beq_iff_eq] at hb0
      obtain ⟨rfl, hbase⟩ := hb0
      have hB := extractBase_ok hbase
      obtain ⟨hn, ha, hz, heq, hord, hok, hA⟩ := extractStep_ok h
      refine ⟨hn, ha, hok, ?_⟩
      simp only [sourceAt, mkCases, hn, ha, hz, heq, hord, hA, hB]; rfl
    · split at h <;> try contradiction
      rename_i hb1
      simp only [Bool.and_eq_true, beq_iff_eq] at hb1
      obtain ⟨rfl, hbase⟩ := hb1
      have hA := extractBase_ok hbase
      obtain ⟨hn, ha, hz, heq, hord, hok, hB⟩ := extractStep_ok h
      refine ⟨hn, ha, hok, ?_⟩
      simp only [sourceAt, mkCases, hn, ha, hz, heq, hord, hA, hB]; rfl

private theorem external {f : String} {x : VarId} {ty : LNIRType} {xs : List VarId}
    {vs : List Val} {v : Val} (he : OmniEval p e [] h (.call x ty f xs k) Q)
    (hf : p.decls.find? (·.name == f) = none) (ha : xs.mapM e.lookup? = some vs)
    (hx : ∀ q, p.extCall f vs h q ↔ q v h) : OmniEval p (e.bind x v) [] h k Q := by
  cases he with
  | callInternal _ hd => rw [hf] at hd; contradiction
  | callExtern hm _ ho hk => rw [ha] at hm; cases hm; exact hk _ _ ((hx _).mp ho)

private theorem eval_mkCases_one {eq : VarId} {ord : ArmOrder} {baseArm stepArm : Code}
    (he : OmniEval p e [] h (mkCases eq ord baseArm stepArm) Q)
    (heq : e.lookup? eq = some (.word .i8 1)) :
    OmniEval p e [] h baseArm Q := by
  cases ord <;> simp only [mkCases] at he <;> cases he with
  | cases hx hm hb =>
    rw [heq] at hx; cases hx
    change some (e, baseArm) = some (_, _) at hm
    cases hm; exact hb

private theorem eval_mkCases_zero {eq : VarId} {ord : ArmOrder} {baseArm stepArm : Code}
    (he : OmniEval p e [] h (mkCases eq ord baseArm stepArm) Q)
    (heq : e.lookup? eq = some (.word .i8 0)) :
    OmniEval p e [] h stepArm Q := by
  cases ord <;> simp only [mkCases] at he <;> cases he with
  | cases hx hm hb =>
    rw [heq] at hx; cases hx
    change some (e, stepArm) = some (_, _) at hm
    cases hm; exact hb

def frame (cap : VarEnv) (n : Nat) (v : Val) := (cap.bind 0 (word n)).bind 1 v
def stack (cap : VarEnv) (j : Code) : JPEnv := [.mk 0 words cap [] (loop j)]

/-- Environment correspondence between source step variables and canonical `loop` slots (`1`, `6`, `> 6`). -/
structure RhoInv (ρ : List (VarId × VarId)) (next : Nat) (e o : VarEnv) : Prop where
  gt6    : 6 < next
  ltNext : ∀ p ∈ ρ, p.2 < next
  agree  : ∀ u u', ρ.lookup u = some u' → ∀ v, e.lookup? u = some v → o.lookup? u' = some v

private theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: l, k, v, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      cases h
      rw [beq_iff_eq.mp heq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

private theorem freshSlot_props {ρ : List (VarId × VarId)} {next : Nat}
    (hgt : 6 < next) (hlt : ∀ p ∈ ρ, p.2 < next) (x : VarId) :
    6 < (freshSlot ρ next x).1 ∧ 6 < (freshSlot ρ next x).2 ∧
      (∀ p ∈ (x, (freshSlot ρ next x).1) :: ρ, p.2 < (freshSlot ρ next x).2) ∧
      (∀ u u', (u, u') ∈ ρ → u ≠ x → u' ≠ (freshSlot ρ next x).1) := by
  unfold freshSlot
  by_cases hc : (decide (6 < x) && !(ρ.any fun (u, u') => u != x && u' == x)) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at hc
    refine ⟨hc.1, Nat.lt_of_lt_of_le hc.1 (Nat.le_trans (Nat.le_succ _) (Nat.le_max_right _ _)),
      fun p hp => ?_, fun u u' hmem hne heq => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
      · exact Nat.lt_of_lt_of_le (hlt p hp) (Nat.le_max_left _ _)
    · have := hc.2 (u, u') hmem
      simp [hne, heq] at this
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hgt, Nat.lt_of_lt_of_le hgt (Nat.le_max_left _ _),
      fun p hp => ?_, fun u u' hmem _ heq => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
      · exact Nat.lt_of_lt_of_le (hlt p hp) (Nat.le_max_left _ _)
    · exact Nat.ne_of_lt (hlt (u, u') hmem) heq

private theorem RhoInv.bind {ρ : List (VarId × VarId)} {next : Nat}
    (inv : RhoInv ρ next e o) (x : VarId) (v : Val) :
    6 < (freshSlot ρ next x).1 ∧
      RhoInv ((x, (freshSlot ρ next x).1) :: ρ) (freshSlot ρ next x).2
        (e.bind x v) (o.bind (freshSlot ρ next x).1 v) := by
  have ⟨hx6, hn6, hlt', hsep⟩ := freshSlot_props inv.gt6 inv.ltNext x
  refine ⟨hx6, ⟨hn6, hlt', fun u u' hlk w hw => ?_⟩⟩
  simp only [List.lookup] at hlk
  by_cases hux : (u == x) = true
  · rw [hux] at hlk; cases hlk
    rw [beq_iff_eq.mp hux] at hw
    rw [lookup_bind, ite_eq_left rfl] at hw ⊢
    exact hw
  · have hne : u ≠ x := fun eq => hux (beq_iff_eq.mpr eq)
    have hux_f : (u == x) = false := Bool.eq_false_iff.mpr hux
    rw [hux_f] at hlk
    have hne' : u' ≠ (freshSlot ρ next x).1 := hsep u u' (mem_of_lookup hlk) hne
    rw [lookup_bind, ite_eq_right hne] at hw
    rw [lookup_bind, ite_eq_right hne']
    exact inv.agree u u' hlk w hw

private theorem remapArgs_ok {ρ : List (VarId × VarId)} {next : Nat} (inv : RhoInv ρ next e o) :
    ∀ {xs xs' : List VarId} {vs : List Val},
      remapArgs ρ xs = some xs' → xs.mapM e.lookup? = some vs → xs'.mapM o.lookup? = some vs
  | [], _, vs, hr, ha => by
    simp [remapArgs] at hr; subst hr; exact ha
  | x :: xs, xs'', vs, hr, ha => by
    obtain ⟨v, ws, hx, hs, rfl⟩ := mapM_cons_some ha
    simp only [remapArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
    obtain ⟨x', hlk, xs', hrs, rfl⟩ := hr
    simp [List.mapM_cons, inv.agree x x' hlk v hx, remapArgs_ok inv hrs hs]

private theorem tailSim {body : Code} {d : Decl} {nId accId : VarId} {a b : String}
    {pred : VarId} {ρ : List (VarId × VarId)} {next : Nat}
    (hd : p.decls.find? (·.name == fn) = some d) (hp : d.params = paramsAt nId accId a b)
    (hne_na : nId ≠ accId)
    (ih : ∀ v q, OmniEval p [(accId, v), (nId, .imm n)] [] h d.body q →
      (∀ w h', q w h' → R w h') → OmniEval t (frame cap n v) (stack cap body) h (loop body) R)
    (ok : jumpAt? fn pred ρ next k = some j) (he : OmniEval p e [] h k Q)
    (inv : RhoInv ρ next e o)
    (hn : e.lookup? pred = some (.imm n)) (hw : o.lookup? 6 = some (word n))
    (post : ∀ w h', Q w h' → R w h') : OmniEval t o (stack cap body) h j R := by
  generalize ([] : JPEnv) = js at he
  induction he generalizing ρ next o j with
  | letLit he rec =>
    rw [jumpAt_eq] at ok
    split at ok <;> try contradiction
    rename_i x s t' w k1 hshape
    cases hshape
    split at ok <;> try contradiction
    rename_i good
    dsimp only at ok
    obtain ⟨j1, hj1, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [Bool.and_eq_true, bne_iff_ne] at good
    refine .letLit (rec ih hj1 (inv.bind _ _).2 ?_ ?_ post)
    · rw [lookup_bind, ite_eq_right (Ne.symm good.1), hn]
    · rw [lookup_bind, ite_eq_right (Nat.ne_of_lt (freshSlot_props inv.gt6 inv.ltNext _).1), hw]
  | letOp ha hv _ rec =>
    rw [jumpAt_eq] at ok
    split at ok <;> try contradiction
    rename_i x s op xs k1 hshape
    cases hshape
    split at ok <;> try contradiction
    rename_i good
    split at ok <;> try contradiction
    rename_i xs' hrem
    dsimp only at ok
    obtain ⟨j1, hj1, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [Bool.and_eq_true, bne_iff_ne] at good
    refine .letOp (remapArgs_ok inv hrem ha) hv (rec ih hj1 (inv.bind _ _).2 ?_ ?_ post)
    · rw [lookup_bind, ite_eq_right (Ne.symm good.1), hn]
    · rw [lookup_bind, ite_eq_right (Nat.ne_of_lt (freshSlot_props inv.gt6 inv.ltNext _).1), hw]
  | callInternal ha hf hb hc hk =>
    rw [jumpAt_eq] at ok
    split at ok <;> try contradiction
    rename_i x f p1 y z hshape
    cases hshape
    split at ok <;> try contradiction
    rename_i good
    split at ok <;> try contradiction
    rename_i y' hly
    cases ok
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := good
    rw [hd] at hf; cases hf
    obtain ⟨_, _, hp1, hs, rfl⟩ := mapM_cons_some ha
    obtain ⟨v, _, hv, ht, rfl⟩ := mapM_cons_some hs
    rw [hn] at hp1; cases hp1; cases ht
    rw [hp] at hb
    have hne_b : (nId != accId) = true := bne_iff_ne.mpr hne_na
    simp only [paramsAt, bindParamList, VarEnv.bind, List.filter, List.reverse_nil, hne_b, Option.some.injEq] at hb
    subst hb
    refine .jmp (argVals := [word n, v]) (params := words) (capEnv := cap) (capJps := [])
      (body := loop body) (by simp [List.mapM_cons, hw, inv.agree y y' hly v hv]) rfl rfl (ih v _ hc ?_)
    intro w h' q
    cases hk w h' q with
    | ret hx _ hr => simp [lookup_bind] at hx; subst_vars; exact post _ _ hr
  | callExtern _ hf =>
    rw [jumpAt_eq] at ok
    split at ok <;> try contradiction
    rename_i x f p1 y z hshape
    cases hshape
    split at ok <;> try contradiction
    rename_i good
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    rw [good.1.1, hd] at hf; contradiction
  | _ => simp [jumpAt?, stepAt] at ok

private theorem predWord (n : Nat) (h : Heap) :
    evalPrimOp (.sub .i64) [word (n+1), evalLit (.word .i64 1)] h = some (word n) := by
  have add : BitVec.ofNat 64 (n+1) = BitVec.ofNat 64 n + 1 := by rw [BitVec.ofNat_add]; rfl
  simp [evalPrimOp, word, evalLit, i64_clamp, add, BitVec.add_sub_cancel]

private theorem nonzero (bound : n + 1 < 2^63) :
    (evalLit (Lit.word .i64 0).normalized == word (n+1)) = false := by
  change (Val.word .i64 0 == Val.word .i64 (BitVec.ofNat 64 (n+1))) = false
  change (true && (0#64 == BitVec.ofNat 64 (n+1))) = false
  simp only [Bool.true_and, beq_eq_false_iff_ne]
  intro eq
  have := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at this
  simp at this

private theorem fast {d : Decl} {a b : String} {v : Val} {sh : Shape}
    (spec : NatShimSpec ext) (cl : clear m)
    (hd : m.decls.find? (·.name == fn) = some d) (hp : d.params = paramsAt sh.nId sh.accId a b)
    (hok : sh.ok = true)
    (src : d.body = sourceAt sh k) (ok : jumpAt? fn sh.pred (initMap sh) 7 k = some j)
    (bound : n < 2^63) (hn : e.lookup? sh.nId = some (.imm n)) (hv : e.lookup? sh.accId = some v)
    (he : OmniEval (progOf ext m) e [] h (sourceAt sh k) Q) (post : ∀ w h', Q w h' → R w h') :
    OmniEval t (frame cap n v) (stack cap j) h (loop j) R := by
  simp only [Shape.ok, Bool.and_eq_true, bne_iff_ne] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hne_na, hne_z0n⟩, hne_z0a⟩, hne_eqn⟩, hne_eqa⟩, hne_onen⟩, hne_onea⟩, hne_pn⟩, hne_pa⟩, hpw_ok⟩ := hok
  induction n generalizing e v Q with
  | zero =>
    simp only [sourceAt] at he
    cases he with
    | letLit hc =>
      have hn1 : (e.bind sh.z0 (evalLit (.imm 0))).lookup? sh.nId = some (.imm 0) := by
        rw [lookup_bind, ite_eq_right (Ne.symm hne_z0n), hn]
      have hz1 : (e.bind sh.z0 (evalLit (.imm 0))).lookup? sh.z0 = some (.imm 0) := by
        rw [lookup_bind, ite_eq_left rfl]; rfl
      have hb := external hc (cl _ (by simp [eqSym]))
        (by simp [List.mapM_cons, hn1, hz1]) (spec.eq 0 0 bound bound h)
      simp only [↓reduceIte] at hb
      have hbase := eval_mkCases_one hb (by rw [lookup_bind, ite_eq_left rfl])
      cases hbase with
      | rcDec hx hh hr =>
        rw [lookup_bind, ite_eq_right (Ne.symm hne_eqn), hn1] at hx
        cases hx
        simp only [heapRcDec, heapRcDecAux, Option.some.injEq] at hh; subst hh
        cases hr with
        | ret hx hw hq =>
          rw [lookup_bind, ite_eq_right (Ne.symm hne_eqa), lookup_bind, ite_eq_right (Ne.symm hne_z0a), hv] at hx
          cases hx
          exact .cases (scrutVal := word 0) (by simp [frame, lookup_bind]) rfl
            (.ret (by simp [frame, lookup_bind]) hw (post _ _ hq))
  | succ n ih =>
    simp only [sourceAt] at he
    cases he with
    | letLit hc =>
      have hn1 : (e.bind sh.z0 (evalLit (.imm 0))).lookup? sh.nId = some (.imm (n + 1)) := by
        rw [lookup_bind, ite_eq_right (Ne.symm hne_z0n), hn]
      have hz1 : (e.bind sh.z0 (evalLit (.imm 0))).lookup? sh.z0 = some (.imm 0) := by
        rw [lookup_bind, ite_eq_left rfl]; rfl
      have hb := external hc (cl _ (by simp [eqSym]))
        (by simp [List.mapM_cons, hn1, hz1]) (spec.eq (n + 1) 0 bound (by decide) h)
      simp only [Nat.add_one_ne_zero, ↓reduceIte] at hb
      have hstep := eval_mkCases_zero hb (by rw [lookup_bind, ite_eq_left rfl])
      cases hstep with
      | letLit hs =>
        let e2 := ((e.bind sh.z0 (evalLit (.imm 0))).bind sh.eq (.word .i8 0)).bind sh.one (evalLit (.imm 1))
        have hn2 : e2.lookup? sh.nId = some (.imm (n + 1)) := by
          simp only [e2, lookup_bind, ite_eq_right (Ne.symm hne_onen), ite_eq_right (Ne.symm hne_eqn), hn1]
        have hone2 : e2.lookup? sh.one = some (.imm 1) := by
          rw [show e2 = _ from rfl, lookup_bind, ite_eq_left rfl]; rfl
        have hargs2 : [sh.nId, sh.one].mapM e2.lookup? = some [.imm (n + 1), .imm 1] := by
          simp [List.mapM_cons, hn2, hone2]
        have hr := external hs (cl _ (by simp [subSym])) hargs2
          (spec.sub (n + 1) 1 bound (by decide) h)
        cases hr with
        | rcDec hx hh hu =>
          have hn3 : (e2.bind sh.pred (.imm (n + 1 - 1))).lookup? sh.nId = some (.imm (n + 1)) := by
            rw [lookup_bind, ite_eq_right (Ne.symm hne_pn), hn2]
          rw [hn3] at hx; cases hx
          simp only [heapRcDec, heapRcDecAux, Option.some.injEq] at hh; subst hh
          simp only [Nat.add_sub_cancel] at hu
          let e3 := e2.bind sh.pred (.imm n)
          have ha3 : e3.lookup? sh.accId = some v := by
            simp only [e3, e2, lookup_bind, ite_eq_right (Ne.symm hne_pa), ite_eq_right (Ne.symm hne_onea),
              ite_eq_right (Ne.symm hne_eqa), ite_eq_right (Ne.symm hne_z0a), hv]
          have hp3 : e3.lookup? sh.pred = some (.imm n) := by
            rw [show e3 = _ from rfl, lookup_bind, ite_eq_left rfl]
          let o_step := ((frame cap (n + 1) v).bind 4 (evalLit (.word .i64 1))).bind 6 (word n)
          have ho6 : o_step.lookup? 6 = some (word n) := by
            simp [o_step, lookup_bind]
          have ho1 : o_step.lookup? 1 = some v := by
            simp [o_step, frame, lookup_bind]
          have hih : ∀ w q, OmniEval (progOf ext m) [(sh.accId, w), (sh.nId, .imm n)] [] h d.body q →
              (∀ w' h', q w' h' → R w' h') → OmniEval t (frame cap n w) (stack cap j) h (loop j) R := by
            intro w q ref imp
            rw [src] at ref
            refine ih (by omega) ?_ (by simp [VarEnv.lookup?]) ref imp
            simp [VarEnv.lookup?, beq_eq_false_iff_ne.mpr (Ne.symm hne_na)]
          refine .cases (scrutVal := word (n + 1)) (by simp [frame, lookup_bind])
            (by rw [matchCases, nonzero bound]; rfl) (.letLit (.letOp
              (by simp [List.mapM_cons, frame, lookup_bind]) (predWord n h) ?_))
          cases hpw : sh.predW with
          | none =>
            simp only [hpw] at hu ok
            refine tailSim (n := n) (d := d) (p := progOf ext m) (fn := fn) hd hp hne_na hih ok hu
              ⟨by decide, fun p hp => by simp only [initMap, hpw, List.mem_singleton] at hp; subst hp; exact Nat.lt_of_sub_eq_succ rfl,
                fun u u' hlk w hw => ?_⟩
              hp3 ho6 post
            simp only [initMap, hpw, List.lookup] at hlk
            by_cases hua : (u == sh.accId) = true
            · rw [hua] at hlk; injection hlk with hlk; subst hlk
              rw [beq_iff_eq.mp hua, ha3] at hw; cases hw
              exact ho1
            · rw [Bool.eq_false_iff.mpr hua] at hlk; contradiction
          | some pw =>
            simp only [hpw] at hu ok hpw_ok
            simp only [Bool.and_eq_true, bne_iff_ne] at hpw_ok
            have hargs_pw : [sh.pred].mapM e3.lookup? = some [.imm n] := by
              rw [List.mapM_cons, Option.bind_eq_bind, hp3, Option.bind_some, List.mapM_nil]; rfl
            have hk := external hu (cl _ (by simp [castSym])) hargs_pw (spec.cast n (by omega) h)
            refine tailSim (n := n) (d := d) (p := progOf ext m) (fn := fn) hd hp hne_na hih ok hk
              ⟨by decide, fun p hp => by
                  simp only [initMap, hpw, List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl
                  · exact Nat.lt_succ_self 6
                  · exact Nat.lt_of_sub_eq_succ rfl,
                fun u u' hlk w hw => ?_⟩
              (by rw [lookup_bind, ite_eq_right (Ne.symm hpw_ok.1), hp3]) ho6 post
            simp only [initMap, hpw, List.lookup] at hlk
            by_cases hupw : (u == pw) = true
            · rw [hupw] at hlk; injection hlk with hlk; subst hlk
              rw [beq_iff_eq.mp hupw, lookup_bind, ite_eq_left rfl] at hw; cases hw
              exact ho6
            · have hupw_f : (u == pw) = false := Bool.eq_false_iff.mpr hupw
              rw [hupw_f] at hlk
              by_cases hua : (u == sh.accId) = true
              · rw [hua] at hlk; injection hlk with hlk; subst hlk
                have hne_upw : u ≠ pw := fun eq => hupw (beq_iff_eq.mpr eq)
                rw [lookup_bind, ite_eq_right hne_upw, beq_iff_eq.mp hua, ha3] at hw; cases hw
                exact ho1
              · rw [Bool.eq_false_iff.mpr hua] at hlk; contradiction

private theorem findDecl (m : Module) (f : String) :
    (mapped m).decls.find? (·.name == f) = (m.decls.find? (·.name == f)).map runDecl := by
  unfold mapped
  rw [List.find?_map]; rfl

private theorem invokeAt {nId x : VarId} {s : ScalarTy} {f : String} {v r : Val}
    (hf : m.decls.find? (·.name == f) = none) (hv : e.lookup? nId = some v)
    (spec : ∀ q, ext f [v] h q ↔ q r h)
    (hk : OmniEval (progOf ext (mapped m)) (e.bind x r) [] h k Q) :
    OmniEval (progOf ext (mapped m)) e [] h (.call x (.scalar s) f [nId] k) Q := by
  refine .callExtern (argVals := [v]) (Qmid := fun w h' => w = r ∧ h' = h)
    (by simp [List.mapM_cons, hv]) ((findDecl m f).trans (by rw [hf]; rfl))
    ((spec _).mpr ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩; exact hk

private theorem foldl_max_lt_contains_false {x : VarId} :
    ∀ (l : List VarId) (init : Nat), l.foldl max init < x → init < x ∧ l.contains x = false
  | [], _, h => ⟨h, rfl⟩
  | z :: zs, init, h => by
    obtain ⟨h1, h2⟩ := foldl_max_lt_contains_false zs (max init z) h
    rw [Nat.max_lt] at h1
    have hzx : (z == x) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h1.2)
    have hcz : (z :: zs).contains x = (x == z || zs.contains x) := List.contains_cons
    have hxz : (x == z) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt h1.2)
    exact ⟨h1.1, by rw [hcz, hxz, h2]; rfl⟩

private theorem foldl_max_fst_lt_any_false {x : VarId} :
    ∀ (l : List (VarId × ScalarTy)) (init : Nat),
      l.foldl (fun acc (v, _) => max acc v) init < x → init < x ∧ (l.any (·.1 == x)) = false
  | [], _, h => ⟨h, rfl⟩
  | (z, _) :: zs, init, h => by
    obtain ⟨h1, h2⟩ := foldl_max_fst_lt_any_false zs (max init z) h
    rw [Nat.max_lt] at h1
    have hzx : (z == x) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h1.2)
    exact ⟨h1.1, by simp [List.any_cons, hzx, h2]⟩

mutual
private theorem maxVarAlt_lt_usesVarAlt {x : VarId} :
    ∀ (a : Alt Code), Code.maxVarAlt a < x → Code.usesVarAlt x a = false
  | .ctorAlt _ _ _ body, hlt => by
    simp only [Code.maxVarAlt, Nat.max_lt] at hlt
    simp only [Code.usesVarAlt, maxVar_lt_usesVar body hlt.2, ite_self]
  | .litAlt _ body, hlt => by
    simp only [Code.maxVarAlt] at hlt
    exact maxVar_lt_usesVar body hlt

private theorem maxVarAltList_lt_usesVarAltList {x : VarId} :
    ∀ (as : List (Alt Code)), Code.maxVarAltList as < x → Code.usesVarAltList x as = false
  | [], _ => rfl
  | a :: as, hlt => by
    simp only [Code.maxVarAltList, Nat.max_lt] at hlt
    simp only [Code.usesVarAltList, maxVarAlt_lt_usesVarAlt a hlt.1, maxVarAltList_lt_usesVarAltList as hlt.2, Bool.false_or]

private theorem maxVar_lt_usesVar : ∀ (c : Code) {x : VarId}, c.maxVar < x → c.usesVar x = false
  | .letLit _ _ _ k, _, hlt => by
    simp only [Code.maxVar, Nat.max_lt] at hlt
    simp only [Code.usesVar, maxVar_lt_usesVar k hlt.2, ite_self]
  | .letOp _ _ _ args k, _, hlt => by
    simp only [Code.maxVar, Nat.max_lt] at hlt
    simp only [Code.usesVar, (foldl_max_lt_contains_false args 0 hlt.2.1).2, maxVar_lt_usesVar k hlt.2.2, ite_self, Bool.false_or]
  | .alloc _ _ objs scalars k, _, hlt => by
    simp only [Code.maxVar, Nat.max_lt] at hlt
    obtain ⟨hm1, hsc⟩ := foldl_max_fst_lt_any_false scalars _ hlt.1
    rw [Nat.max_lt] at hm1
    simp only [Code.usesVar, (foldl_max_lt_contains_false objs 0 hm1.2).2, hsc, maxVar_lt_usesVar k hlt.2, ite_self, Bool.false_or]
  | .reuse _ _ _ objs scalars k, _, hlt => by
    simp only [Code.maxVar, Nat.max_lt] at hlt
    obtain ⟨hm1, hsc⟩ := foldl_max_fst_lt_any_false scalars _ hlt.1
    simp only [Nat.max_lt] at hm1
    simp only [Code.usesVar, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hm1.1.2), (foldl_max_lt_contains_false objs 0 hm1.2).2, hsc, maxVar_lt_usesVar k hlt.2, ite_self, Bool.false_or]
  | .rcInc _ _ k, _, hlt => by
    simp only [Code.maxVar, Nat.max_lt] at hlt
    simp only [Code.usesVar, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt.1), maxVar_lt_usesVar k hlt.2, Bool.false_or]
  | .rcDec _ _ k, _, hlt => by
    simp only [Code.maxVar, Nat.max_lt] at hlt
    simp only [Code.usesVar, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt.1), maxVar_lt_usesVar k hlt.2, Bool.false_or]
  | .call _ _ _ args k, _, hlt => by
    simp only [Code.maxVar, Nat.max_lt] at hlt
    simp only [Code.usesVar, (foldl_max_lt_contains_false args 0 hlt.2.1).2, maxVar_lt_usesVar k hlt.2.2, ite_self, Bool.false_or]
  | .cases _ alts df, _, hlt => by
    cases df with
    | none =>
      simp only [Code.maxVar, Nat.max_lt] at hlt
      simp only [Code.usesVar, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt.1), maxVarAltList_lt_usesVarAltList alts hlt.2.1, Bool.false_or]
    | some d =>
      simp only [Code.maxVar, Nat.max_lt] at hlt
      simp only [Code.usesVar, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt.1), maxVarAltList_lt_usesVarAltList alts hlt.2.1, maxVar_lt_usesVar d hlt.2.2, Bool.false_or]
  | .jp _ ps body k, x, hlt => by
    simp only [Code.maxVar, Nat.max_lt] at hlt
    dsimp only [Code.usesVar]
    rw [maxVar_lt_usesVar body hlt.2.1, maxVar_lt_usesVar k hlt.2.2]
    cases (ps.any (·.id == x)) <;> rfl
  | .jmp _ args, _, hlt => by
    simp only [Code.maxVar] at hlt
    exact (foldl_max_lt_contains_false args 0 hlt).2
  | .guard cond fast slow, _, hlt => by
    simp only [Code.maxVar, Nat.max_lt] at hlt
    simp only [Code.usesVar, (foldl_max_lt_contains_false cond.readVars 0 hlt.1).2, maxVar_lt_usesVar fast hlt.2.1, maxVar_lt_usesVar slow hlt.2.2, Bool.false_or]
  | .ret _, _, hlt => by
    simp only [Code.maxVar] at hlt
    exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt)
  | .unreachable, _, _ => rfl
end

private theorem guardSlots_props (nId accId : VarId) (orig : Code) :
    orig.usesVar (guardSlots nId accId orig).1 = false ∧
    (guardSlots nId accId orig).1 ≠ nId ∧
    (guardSlots nId accId orig).1 ≠ accId ∧
    (guardSlots nId accId orig).2 ≠ accId := by
  unfold guardSlots
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨rfl, rfl⟩, hu⟩ := hc
    exact ⟨hu, by decide, by decide, by decide⟩
  · refine ⟨maxVar_lt_usesVar orig (Nat.lt_succ_of_le (Nat.le_max_right _ _)),
      Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))),
      Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))),
      Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_succ_of_le
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))⟩

private theorem entry {d : Decl} (spec : NatShimSpec ext) (cl : clear m)
    (hd : m.decls.find? (·.name == fn) = some d)
    (ad : ∀ nId accId a b, d.params = paramsAt nId accId a b → e.lookup? accId ≠ none)
    (ho : Objs (objParams d.params) e)
    (he : OmniEval (progOf ext m) e [] h d.body Q)
    (same : OmniEval (progOf ext (mapped m)) e [] h d.body Q) :
    OmniEval (progOf ext (mapped m)) e [] h (runDecl d).body Q := by
  simp only [runDecl, candidate_eq]
  split <;> try exact same
  rename_i j ok
  split at ok <;> try contradiction
  rename_i nId a accId b hp _ _
  split at ok <;> try contradiction
  rename_i sh k0 hx
  obtain ⟨hn_eq, ha_eq, hok, src⟩ := extractedAt hx
  subst hn_eq ha_eq
  have name := List.find?_some hd
  simp only [beq_iff_eq] at name
  subst fn
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (ad sh.nId sh.accId a b hp)
  have hne_an : sh.accId ≠ sh.nId := Ne.symm (by
    simp only [Shape.ok, Bool.and_eq_true, bne_iff_ne] at hok
    exact hok.1.1.1.1.1.1.1.1.1)
  obtain ⟨u, hu, hob⟩ := ho sh.nId (by
    simp [hp, objParams, Analysis.ObjTypes.bindParams, Analysis.ObjTypes.bindTy, hne_an])
  simp only [hp, wrapGuarded, guardedAt]
  have ⟨hutag, htag_n, htag_a, htmp_a⟩ := guardSlots_props sh.nId sh.accId d.body
  refine invokeAt (cl _ (by simp [isScalarSym])) hu (spec.test u hob h) ?_
  cases hs : small u with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine .cases (scrutVal := .word .i8 0) (by simp [lookup_bind]) rfl ?_
    exact OmniEvalUnused.omniEval_drop_list_unused (D := [(guardSlots sh.nId sh.accId d.body).1])
      (fun y hy => (OmniEvalUnused.envEqExcept_bind_left _ _ e y hy).symm)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hutag) same
  | true =>
    cases u <;> simp only [small, decide_eq_true_eq] at hs <;> try contradiction
    rename_i n
    simp only [↓reduceIte]
    refine .cases (scrutVal := .word .i8 1) (by simp [lookup_bind]) rfl ?_
    refine invokeAt (cl _ (by simp [unboxSym]))
      (by rw [lookup_bind, ite_eq_right (Ne.symm htag_n), hu])
      (spec.unbox n hs h) ?_
    have hv' : ((e.bind (guardSlots sh.nId sh.accId d.body).1 (.word .i8 1#64)).bind
        (guardSlots sh.nId sh.accId d.body).2 (word n)).lookup? sh.accId = some v := by
      rw [lookup_bind, ite_eq_right (Ne.symm htmp_a), lookup_bind, ite_eq_right (Ne.symm htag_a), hv]
    have htmp' : ((e.bind (guardSlots sh.nId sh.accId d.body).1 (.word .i8 1#64)).bind
        (guardSlots sh.nId sh.accId d.body).2 (word n)).lookup?
        (guardSlots sh.nId sh.accId d.body).2 = some (word n) := by
      rw [lookup_bind, ite_eq_left rfl]
    have hargs_jmp : [(guardSlots sh.nId sh.accId d.body).2, sh.accId].mapM
        ((e.bind (guardSlots sh.nId sh.accId d.body).1 (.word .i8 1#64)).bind
          (guardSlots sh.nId sh.accId d.body).2 (word n)).lookup? = some [word n, v] := by
      simp [List.mapM_cons, htmp', hv']
    refine .jp (.jmp (params := words) (capJps := []) (body := loop j) (argVals := [word n, v])
      hargs_jmp rfl rfl ?_)
    rw [src] at he
    exact fast (d := d) (fn := d.name)
      (cap := (e.bind (guardSlots sh.nId sh.accId d.body).1 (.word .i8 1)).bind
        (guardSlots sh.nId sh.accId d.body).2 (word n))
      spec cl hd hp hok src ok hs hu hv he (fun _ _ q => q)

private theorem sim (spec : NatShimSpec ext) (cl : clear m) : Rules (progOf ext m) fun e js h k Q =>
    OmniEval (progOf ext m) e js h k Q ∧ OmniEval (progOf ext (mapped m)) e js h k Q where
  ret a b c := ⟨.ret a b c, .ret a b c⟩
  letLit i := ⟨.letLit i.1, .letLit i.2⟩
  letOp a b _ i := ⟨.letOp a b i.1, .letOp a b i.2⟩
  alloc a b c i := ⟨.alloc a b c i.1, .alloc a b c i.2⟩
  reuse a b c d i := ⟨.reuse a b c d i.1, .reuse a b c d i.2⟩
  rcInc a b i := ⟨.rcInc a b i.1, .rcInc a b i.2⟩
  rcDec a b i := ⟨.rcDec a b i.1, .rcDec a b i.2⟩
  callInternal {env js heap dst ty fn xs vs d ce k q r} ha hd hp ho ib _ ik := by
    refine ⟨.callInternal ha hd hp ib.1 fun v t q => (ik v t q).1, .callInternal (d := runDecl _) ha ((findDecl m _).trans
      (congrArg (Option.map runDecl) hd)) hp (entry spec cl hd ?_ ho ib.1 ib.2) fun v t q => (ik v t q).2⟩
    intro nId accId a b eq
    rw [eq] at hp
    cases vs with
    | nil => cases hp
    | cons v vs =>
      cases vs with
      | nil => cases hp
      | cons w vs => cases vs <;> cases hp; simp [lookup_bind]
  callExtern ha hd hx _ ik := ⟨.callExtern ha hd hx fun v t q => (ik v t q).1, .callExtern ha ((findDecl m _).trans
    (congrArg (Option.map runDecl) hd)) hx fun v t q => (ik v t q).2⟩
  cases a b i := ⟨.cases a b i.1, .cases a b i.2⟩
  jp i := ⟨.jp i.1, .jp i.2⟩
  jmp a b c _ i := ⟨.jmp a b c i.1, .jmp a b c i.2⟩
  guardTrue a i := ⟨.guardTrue a i.1, .guardTrue a i.2⟩
  guardFalse a i := ⟨.guardFalse a i.1, .guardFalse a i.2⟩

theorem natCountdownSpec_passSound (spec : NatShimSpec ext) :
    PassSound ext admitted (fun m => ObjExt m.externSigs ext) runModule := by
  intro m X
  refine ⟨by unfold runModule; split <;> exact X, ?_⟩
  unfold runModule
  split
  case isFalse => exact ModRefines.refl _ _ _
  rename_i on
  obtain ⟨on, ty⟩ := Bool.and_eq_true_iff.mp on
  have cl := of_decide_eq_true (Bool.and_eq_true_iff.mp on).2
  intro fn d hd
  refine ⟨runDecl d, by rw [findDecl, hd]; rfl, rfl, ?_⟩
  intro roots e h Q ad _ he
  have run := typed_run (sim spec cl) ty X (List.mem_of_find?_eq_some hd) ad.2 he
  exact (entry spec cl hd ad.1 ad.2.1 run.1 run.2).mono fun _ _ q => q.1

/- A total model of the five required equations. The pointer case is an
   abstract boxed zero. Unboxing a pointer has no derivation. -/
def model : ExtOracle
  | "lean_native_rt_is_scalar", [v], h, q => q (.word .i8 (if small v then 1 else 0)) h
  | "lean_native_rt_unbox", [.imm n], h, q => q (word n) h
  | "lean_native_rt_nat_dec_eq", [.imm n,.imm b], h, q => q (.word .i8 (if n = b then 1 else 0)) h
  | "lean_native_rt_nat_dec_eq", [.ptr 0,.imm 0], h, q => q (.word .i8 1) h
  | "lean_native_rt_nat_sub", [.imm n,.imm b], h, q => q (.imm (n-b)) h
  | "lean_native_rt_uint64_of_nat", [.imm n], h, q => q (word n) h
  | _, _, _, _ => False

theorem model_spec : NatShimSpec model := by
  constructor <;> intros <;> rfl

/-- The model keeps to the C signatures. -/
theorem model_objExt (sigs) : ObjExt sigs model := by
  intro f s hs vs h Q _ hh he
  unfold model at he
  split at he <;> first
    | exact he.elim
    | (cases hs; exact ⟨he, fun hb => (by first | rfl | exact absurd hb (by decide)), hh⟩)

def exampleTail : Code := .call 7 (.scalar .i64) "count" [5,6] (.ret 7)
def sample (c : Code) : Decl :=
  { name := "count", params := params "n" "a", retTy := .scalar .i64, recursive := true, body := c }
def singleton (c : Code) : Module := { moduleName := "test", decls := [sample c] }
def ref := singleton (source exampleTail)
def inner : Code := .jmp 0 [6,6]
def unguarded : Code := .call 3 (.scalar .i64) "lean_native_rt_unbox" [0]
  (.jp 0 words (loop inner) (.jmp 0 [3,1]))

theorem countdown_fires : runModule ref = singleton (guarded (source exampleTail) inner) := rfl

/-- A function `main x w` that calls `count` with the argument `x`. -/
def caller (x : VarId) : Decl where
  name := "main"
  params := LeanNative.Transform.NatCountdownSpec.params "x" "w"
  retTy := .scalar .i64
  body := .call 2 (.scalar .i64) "count" [x, 1] (.ret 2)

/-- With the word `w` as argument the guard would test a word, so nothing is rewritten. -/
theorem word_argument_silent : enabled { ref with decls := caller 0 :: ref.decls } = true ∧
    enabled { ref with decls := caller 1 :: ref.decls } = false := by decide +kernel

private theorem base {u : Val} {h' : Heap} {v : Val}
    (eq : ∀ q, model "lean_native_rt_nat_dec_eq" [u,.imm 0] h q ↔ q (.word .i8 1) h)
    (dec : heapRcDec h u 1 = some h') (wf : valWellFormed h' v = true) (q : Q v h') :
    OmniEval (progOf model ref) [(1,v),(0,u)] [] h (source exampleTail) Q := by
  refine .letLit (.callExtern (argVals := [u,.imm 0]) (Qmid := fun w s => w = .word .i8 1 ∧ s = h)
    rfl rfl ((eq _).mpr ⟨rfl,rfl⟩) ?_)
  rintro _ _ ⟨rfl,rfl⟩
  exact .cases rfl rfl (.rcDec rfl dec (.ret rfl wf q))

private theorem objs_entry {u v : Val} (hu : isObjVal u = true) :
    Objs (objParams (params "n" "a")) [(1,v),(0,u)] := by
  intro x hx; rw [List.mem_singleton.mp hx]; exact ⟨u, rfl, hu⟩

theorem countdown_positive :
    OmniEval (progOf model (runModule ref)) [(1,word 9),(0,.imm 1)] [] {}
      (guarded (source exampleTail) inner) (fun v _ => v = word 0) := by
  have he : OmniEval (progOf model ref) [(1,word 9),(0,.imm 1)] [] {}
      (source exampleTail) (fun v _ => v = word 0) := by
    refine .letLit (.callExtern (Qmid := fun w s => w = .word .i8 0 ∧ s = {}) rfl rfl ?_ ?_)
    · exact ⟨rfl,rfl⟩
    rintro _ _ ⟨rfl,rfl⟩
    refine .cases rfl rfl (.letLit (.callExtern (Qmid := fun w s => w = .imm 0 ∧ s = {}) rfl rfl ?_ ?_))
    · exact ⟨rfl,rfl⟩
    rintro _ _ ⟨rfl,rfl⟩
    refine .rcDec (h' := {}) rfl (by simp [heapRcDec,heapRcDecAux]) (.callExtern
      (Qmid := fun w s => w = word 0 ∧ s = {}) rfl rfl ?_ ?_)
    · exact ⟨rfl,rfl⟩
    rintro _ _ ⟨rfl,rfl⟩
    refine .callInternal (d := sample (source exampleTail)) (Qmid := fun w _ => w = word 0)
      rfl rfl rfl (base (u := .imm 0) (v := word 0) (h' := {}) (fun _ => Iff.rfl)
        (by simp [heapRcDec,heapRcDecAux]) rfl rfl) ?_
    rintro _ _ rfl; exact .ret rfl rfl rfl
  obtain ⟨d,hd,_,hr⟩ := (natCountdownSpec_passSound model_spec ref (model_objExt _)).2
    "count" (sample (source exampleTail)) rfl
  rw [countdown_fires] at hd
  change some (sample (guarded (source exampleTail) inner)) = some d at hd
  cases hd
  exact hr [] _ _ _ ⟨fun _ _ _ _ hpeq => by
      simp only [sample, params, paramsAt, List.cons.injEq, Param.mk.injEq] at hpeq
      rw [← hpeq.2.1.1]; exact Option.some_ne_none (word 9), objs_entry rfl,
      fun _ hp => nomatch hp⟩
    (obsClosed_word 0) he

theorem unguarded_not_modRefines : ¬ ModRefines model admitted ref (singleton unguarded) := by
  intro r
  obtain ⟨d,hd,_,hr⟩ := r "count" (sample (source exampleTail)) rfl
  change some (sample unguarded) = some d at hd
  cases hd
  let heap : Heap := { nextAddr := 1, cells := [(0,⟨2,0,[],[],false⟩)] }
  have heapConf : HeapConf heap := by
    intro p hp v hv
    cases List.mem_singleton.mp hp
    cases hv
  have he : OmniEval (progOf model ref) [(1,word 9),(0,.ptr 0)] [] heap
      (source exampleTail) (fun v _ => v = word 9) :=
    base (u := .ptr 0) (v := word 9) (fun _ => Iff.rfl) (by rw [heapRcDec,heapRcDecAux] <;> first | rfl | decide) rfl rfl
  have bad := hr [] [(1,word 9),(0,.ptr 0)] heap _
    ⟨fun _ _ _ _ hpeq => by
      simp only [sample, params, paramsAt, List.cons.injEq, Param.mk.injEq] at hpeq
      rw [← hpeq.2.1.1]; exact Option.some_ne_none (word 9), objs_entry rfl, heapConf⟩
    (obsClosed_word 9) he
  cases bad with
  | callInternal _ hf => cases hf
  | callExtern ha _ hx =>
    change some [Val.ptr 0] = _ at ha
    cases ha; exact hx

/-- Non-canonical `VarId`s (`[10, 20]`, LCNF `.zeroDefault` `cases` layout, no `uint64_of_nat` cast)
    are now matched and rewritten into canonical guarded countdown loops. -/
def noncanonShape : Shape :=
  { nId := 10, accId := 20, z0 := 11, eq := 12, one := 13, pred := 14, predW := none, order := .zeroDefault }

def noncanonDecl : Decl :=
  { name := "shiftDown"
    params := paramsAt 10 20 "n" "acc"
    retTy := .scalar .i64
    recursive := true
    body := sourceAt noncanonShape
      (.letLit 15 (.scalar .i64) (.word .i64 1) <|
        .letOp 16 (.scalar .i64) (.lshr .i64) [20, 15] <|
        .call 17 (.scalar .i64) "shiftDown" [14, 16] (.ret 17)) }

theorem noncanon_countdown_fires :
    (candidate noncanonDecl) =
      some (.letLit 15 (.scalar .i64) (.word .i64 1) <|
        .letOp 16 (.scalar .i64) (.lshr .i64) [1, 15] (.jmp 0 [6, 16])) := rfl

/-- Aliased parameter IDs (`nId = accId`) are rejected by `Shape.ok`. -/
def aliasedParamDecl : Decl :=
  { noncanonDecl with
    params := paramsAt 10 10 "n" "acc"
    body := sourceAt { noncanonShape with accId := 10 }
      (.call 17 (.scalar .i64) "shiftDown" [14, 10] (.ret 17)) }

theorem aliased_params_rejected : candidate aliasedParamDecl = none := rfl

end LeanNative.Proofs.Passes.NatCountdownSpecProofs
