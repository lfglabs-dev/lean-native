import LeanNative.Proofs.Passes.FoldScalarInitProofs
import LeanNative.Proofs.Passes.UnboxPass
import LeanNative.Proofs.Passes.JoinInitProofs
import LeanNative.Transform.ScalarJoinArgs

namespace LeanNative.Proofs.Passes.ScalarJoinArgsProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform LeanNative.Transform.ScalarJoinArgs
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.ScalarSetter
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

variable {n arity j : Nat} {e o cap : VarEnv} {js outer : JPEnv} {h : Heap} {b k : Code}
    {p : Param} {l : Layout} {Q : Val → Heap → Prop} {prog : ProgEnv}
    {ds : List Decl} {ts : FoldScalarInit.Facts} {ext : ExtOracle} {m : Module}

def Agree (n arity : Nat) (e o : VarEnv) :=
  ∀ x, (x < n ∨ n + arity ≤ x) → o.lookup? x = e.lookup? x

theorem Agree.bind (a : Agree n arity e o) (d : VarId) (v : Val) :
    Agree n arity (e.bind d v) (o.bind d v) := by
  intro x hx; simp only [lookup_bind, a x hx]

theorem Agree.args (a : Agree n arity e o) {xs : List VarId} (hc : clean n arity xs) :
    xs.mapM o.lookup? = xs.mapM e.lookup? := by
  simp only [clean, List.all_eq_true, decide_eq_true_eq] at hc
  exact UnboxSim.mapM_congr' fun x hx => a x (hc x hx)

theorem Agree.one (a : Agree n arity e o) {x : VarId} (hc : clean n arity [x]) :
    o.lookup? x = e.lookup? x := by
  simp only [clean, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hc
  exact a x hc

/-- The nonrecursive consumer cannot observe the extra bindings or jump
back to the changed closure. Internal calls start with an empty stack. -/
theorem linear_sim (he : OmniEval prog e js h b Q) (hc : linear n arity b)
    (a : Agree n arity e o) (ks : JPEnv) : OmniEval prog o ks h b Q := by
  induction he generalizing o <;> simp only [linear, Bool.and_eq_true] at hc <;> try contradiction
  case ret hx hw hq => exact .ret ((a.one hc).trans hx) hw hq
  case letLit ih => exact .letLit (ih hc (a.bind _ _))
  case letOp ha hv _ ih => exact .letOp ((a.args hc.1).trans ha) hv (ih hc.2 (a.bind _ _))
  case rcDec hx hh _ ih => exact .rcDec ((a.one hc.1).trans hx) hh (ih hc.2 a)
  case callInternal ha hd hp hb _ _ ik =>
    exact .callInternal ((a.args hc.1).trans ha) hd hp hb fun v h q => ik v h q hc.2 (a.bind _ _)
  case callExtern ha hd hx _ ik =>
    exact .callExtern ((a.args hc.1).trans ha) hd hx fun v h q => ik v h q hc.2 (a.bind _ _)

def push (j : Nat) (ps : List Param) (cap : VarEnv) (outer : JPEnv) (body : Code) :=
  JPEntry.mk j ps cap outer body :: outer.filter (·.id != j)

def target (j n : Nat) (p : Param) (l : Layout) (cap : VarEnv) (outer : JPEnv) (b : Code) :=
  push j (l.params n) cap outer (.alloc p.id l.tag [] (l.freshSlots n) b)

private theorem bindParams_lookup_lt :
    ∀ (fs : List ScalarTy) (n : Nat) (avs : List Val) (c c' : VarEnv),
      bindParamList (paramsFrom n fs) avs c = some c' → ∀ x, x < n → c'.lookup? x = c.lookup? x
  | [], _, [], c, c', h, _, _ => by
    simp only [paramsFrom, bindParamList, Option.some.injEq] at h; subst h; rfl
  | [], _, _ :: _, _, _, h, _, _ => by simp [paramsFrom, bindParamList] at h
  | _ :: _, _, [], _, _, h, _, _ => by simp [paramsFrom, bindParamList] at h
  | _ :: fs, n, v :: avs, c, c', h, x, hx => by
    simp only [paramsFrom, bindParamList] at h
    rw [bindParams_lookup_lt fs (n + 1) avs (c.bind n v) c' h x (by omega),
        lookup_bind, ite_eq_right (show x ≠ n by omega)]

private theorem bind_slots_of_readSlot :
    ∀ (vs : FoldScalarInit.Slots) (scPairs : List (ScalarTy × BitVec 64)),
      vs.mapM (FoldScalarInitProofs.readSlot e) = some scPairs →
      ∃ argVals, (vs.map Prod.fst).mapM e.lookup? = some argVals ∧
        ∀ (n : Nat) (cap : VarEnv),
          ∃ env', bindParamList (paramsFrom n (vs.map Prod.snd)) argVals cap = some env' ∧
            (slotsFrom n (vs.map Prod.snd)).mapM (FoldScalarInitProofs.readSlot env') = some scPairs ∧
            Agree n vs.length cap env'
  | [], scPairs, hs => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hs; subst hs
    exact ⟨[], rfl, fun n cap => ⟨cap, rfl, rfl, fun _ _ => rfl⟩⟩
  | (x, s) :: rest, scPairs, hs => by
    obtain ⟨w, post, rfl, hrest⟩ := FoldScalarInitProofs.slot_cons hs
    have hxSome : ∃ vx, e.lookup? x = some vx ∧
        FoldScalarInitProofs.readSlot e (x, s) = some (s, w) := by
      rw [List.mapM_cons] at hs
      cases hx : e.lookup? x with
      | none => simp [FoldScalarInitProofs.readSlot, hx] at hs
      | some vx =>
        refine ⟨vx, rfl, ?_⟩
        rw [hrest] at hs
        cases hrx : FoldScalarInitProofs.readSlot e (x, s) with
        | none => simp [hrx] at hs
        | some pr => simp [hrx] at hs; obtain ⟨rfl, _⟩ := hs; rfl
    obtain ⟨vx, hvx, hread⟩ := hxSome
    obtain ⟨argRest, hargRest, hbindRest⟩ := bind_slots_of_readSlot rest post hrest
    refine ⟨vx :: argRest, ?_, fun n cap => ?_⟩
    · simp [List.mapM_cons, hvx, hargRest]
    · obtain ⟨env', hbp, hslots, hag⟩ := hbindRest (n + 1) (cap.bind n vx)
      refine ⟨env', hbp, ?_, ?_⟩
      · have hln : env'.lookup? n = some vx := by
          rw [bindParams_lookup_lt (rest.map Prod.snd) (n + 1) argRest (cap.bind n vx) env' hbp n (by omega)]
          simp [lookup_bind]
        have hrn : FoldScalarInitProofs.readSlot env' (n, s) = some (s, w) := by
          simpa [FoldScalarInitProofs.readSlot, hln, hvx] using hread
        simp [slotsFrom, List.mapM_cons, hrn, hslots]
      · intro z hz
        simp only [List.length_cons] at hz
        have hz' : z < n + 1 ∨ (n + 1) + rest.length ≤ z := by omega
        rw [hag z hz', lookup_bind, ite_eq_right (show z ≠ n by omega)]

/-- Allocation and jump commute for any `k`-field scalar constructor: the `k` scalar arguments are
evaluated before leaving the arm; the allocation reads the same values in the captured scope. -/
theorem jump_sim {vs : FoldScalarInit.Slots} {d : VarId}
    (hfs : vs.map Prod.snd = l.fields) (hc : linear n l.fields.length b)
    (he : OmniEval prog e (push j [p] cap outer b) h (.alloc d l.tag [] vs (.jmp j [d])) Q) :
    OmniEval prog e (target j n p l cap outer b) h (.jmp j (vs.map Prod.fst)) Q := by
  cases he with
  | alloc ha hs hh ev =>
    cases ha
    cases ev with
    | jmp args hj hp body =>
      simp [push, JPEntry.id] at hj
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hj
      simp [List.mapM_cons, lookup_bind] at args
      subst_vars
      simp [bindParamList] at hp
      subst_vars
      change vs.mapM (FoldScalarInitProofs.readSlot e) = _ at hs
      obtain ⟨argVals, hargs, hbind⟩ := bind_slots_of_readSlot vs _ hs
      obtain ⟨env', hbp, hslots, hag⟩ := hbind n cap
      have hlen : vs.length = l.fields.length := by rw [← hfs, List.length_map]
      rw [hfs] at hbp hslots
      rw [hlen] at hag
      exact .jmp (argVals := argVals) (params := l.params n) (capEnv := cap) (capJps := outer)
        (body := .alloc p.id l.tag [] (l.freshSlots n) b)
        hargs (by simp [target, push, JPEntry.id]) hbp
        (.alloc (objs := []) (objVals := []) rfl hslots hh (linear_sim body hc (Agree.bind hag _ _) _))

theorem arms_sim {as bs : List (Alt Code)} {v : Val} {e' : VarEnv}
    (ha : arms ds l j ts as = some bs) (hm : matchCases v h e as none = some (e',b)) :
    ∃ b', edges ds l j ts b = some b' ∧ matchCases v h e bs none = some (e',b') := by
  induction as generalizing bs with
  | nil => cases hm
  | cons a as ih =>
    cases a with
    | ctorAlt => cases ha
    | litAlt lit body =>
      rw [arms] at ha
      cases hf : edges ds l j ts body <;> simp [hf] at ha
      cases hr : arms ds l j ts as <;> simp [hr] at ha
      subst bs
      simp only [matchCases] at hm ⊢
      split at hm
      · rename_i hit; cases hm; exact ⟨_,hf,by simp [hit]⟩
      · rename_i miss; rw [ite_eq_right miss]; exact ih hr hm

theorem edge_sim {d tag : Nat} {os : List VarId} {ss : FoldScalarInit.Slots} {out : Code}
    (law : SetterSpec ext)
    (hn : ∀ fn : String, ds.find? (·.name == fn) = none → m.decls.find? (·.name == fn) = none)
    (hc : linear n l.fields.length b) (hf : edge ds l j ts d tag os ss k = some out)
    (he : OmniEval (progOf ext m) e (push j [p] cap outer b) h (.alloc d tag os ss k) Q) :
    OmniEval (progOf ext m) e (target j n p l cap outer b) h out Q := by
  unfold edge at hf
  split at hf <;> try contradiction
  rename_i ok
  obtain ⟨rfl, rfl, _⟩ := ok
  split at hf <;> try contradiction
  rename_i vs hs
  split at hf <;> try contradiction
  rename_i checked
  cases hf
  exact jump_sim checked.1 hc (JoinInitProofs.sources_sim law hn hs he)

theorem edges_sim {out : Code} (law : SetterSpec ext)
    (hn : ∀ fn : String, ds.find? (·.name == fn) = none → m.decls.find? (·.name == fn) = none)
    (hc : linear n l.fields.length b) (hf : edges ds l j ts k = some out)
    (he : OmniEval (progOf ext m) e (push j [p] cap outer b) h k Q) :
    OmniEval (progOf ext m) e (target j n p l cap outer b) h out Q := by
  generalize eq : push j [p] cap outer b = js at he
  induction he generalizing ts out <;> subst_vars
  all_goals try simp only [edges] at hf
  all_goals try contradiction
  case letLit ih =>
    obtain ⟨_,hr,rfl⟩ := Option.map_eq_some_iff.mp hf
    exact .letLit (ih hr rfl)
  case letOp ha hv _ ih =>
    split at hf <;> try contradiction
    obtain ⟨_,hr,rfl⟩ := Option.map_eq_some_iff.mp hf
    exact .letOp ha hv (ih hr rfl)
  case alloc ha hs hh ev _ => exact edge_sim law hn hc hf (.alloc ha hs hh ev)
  case cases df _ _ _ hx hm _ ih =>
    cases df <;> simp only [edges] at hf <;> try contradiction
    split at hf <;> try contradiction
    obtain ⟨_,hr,rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨_,hf',hm'⟩ := arms_sim hr hm
    exact .cases hx hm' (ih hf' rfl)

theorem factor_sim {base stride : Nat} {ps : List Param} (law : SetterSpec ext)
    (hn : ∀ fn : String, ds.find? (·.name == fn) = none → m.decls.find? (·.name == fn) = none)
    (he : OmniEval (progOf ext m) e js h (.jp j ps b k) Q) :
    OmniEval (progOf ext m) e js h (factor ds base stride ts j ps b k) Q := by
  unfold factor
  dsimp only
  split <;> try exact he
  split <;> try exact he
  rename_i checked
  split <;> try exact he
  rename_i _ hf
  cases he with
  | jp ev => exact .jp (edges_sim law hn checked.2.2.2.2.2.2.1 hf ev)

theorem factor_passSound (law : SetterSpec ext) (Adm : DeclAdmitted) :
    PassSound ext Adm (fun _ => True) factorModule := by
  intro m _
  refine ⟨trivial, FoldScalarInitProofs.apply_refines (ds := rules m.decls) ?_ Adm⟩
  intro d
  unfold rules
  split
  · refine ⟨fun _ _ _ _ _ _ _ _ _ _ he => he, ?_⟩
    intro ts j ps b k e js h Q he
    exact factor_sim law (fun fn hn => by rw [FoldScalarInitProofs.findApply, hn]; rfl) he
  · exact ⟨fun _ _ _ _ _ _ _ _ _ _ he => he, fun _ _ _ _ _ _ _ _ _ he => he⟩

/-- The factorization preserves the exact heap. Only the subsequent verified
unboxing needs normalization and address-insensitivity. -/
theorem scalarJoinArgs_passSound (law : SetterSpec ext)
    (hX : ∀ n₀ m, HeapRename.ExtRename n₀ (progOf ext m))
    (hN : ∀ m, ValNorm.ExtNorm (progOf ext m)) :
    PassSound ext UnboxSim.unboxAdm (fun _ => True) runModule := by
  intro m _
  exact ⟨trivial, (factor_passSound law _ m trivial).2.trans
    (UnboxSim.unbox_passSound hX hN _ trivial).2⟩

end LeanNative.Proofs.Passes.ScalarJoinArgsProofs
