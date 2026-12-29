import LeanNative.Proofs.Passes.ModRefines

/-!
# Evaluation with a relaxed `copy` (`LeanNative.Proofs.Passes.LaxEval`)

`InlineCases` binds parameters and fields by `copy`, which is stuck on a dangling pointer, while the
call it replaces passes the same pointer unchecked. `CopyForward`, the next stage, deletes these
copies. To relate the two stages directly, the code between them is evaluated with an unchecked `copy`.

* `Step ev prog R` is one `OmniEval` rule per constructor, with primitives evaluated by `ev` and
  premises in `R`. `Closed ev prog R`: `R` is closed under these rules; `Closed.ret`, … are the rules.
* `Eval ev prog` is the least closed relation, and `eval_iff`: `Eval evalPrimOp` is `OmniEval`.
* `evalLax`: primitives, except that `copy` returns its argument unchecked. `Eval evalLax` is
  only used between two stages and occurs in no final statement.
-/

namespace LeanNative.Proofs.Passes.Lax

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

/-- An evaluation relation, of the type of `OmniEval prog`. -/
abbrev Rel := VarEnv → JPEnv → Heap → Code → (Val → Heap → Prop) → Prop

abbrev OpEval := PrimOp → List Val → Heap → Option Val

/-- Scalar-field arguments, as `OmniEval.alloc` reads them. -/
def scalarsOf (env : VarEnv) (ss : List (VarId × ScalarTy)) : Option (List (ScalarTy × BitVec 64)) :=
  ss.mapM (fun (x, s) => do
    match ← env.lookup? x with
    | .word s' bv => if s == s' then some (s, s.clamp bv) else none
    | _ => none)

/-- One evaluation rule, with primitives given by `ev` and premises in `R`. -/
def Step (ev : OpEval) (prog : ProgEnv) (R : Rel) (env : VarEnv) (jps : JPEnv) (h : Heap) (c : Code)
    (Q : Val → Heap → Prop) : Prop :=
  match c with
  | .ret x => ∃ v, env.lookup? x = some v ∧ valWellFormed h v = true ∧ Q v h
  | .letLit d _ l k => R (env.bind d (evalLit l)) jps h k Q
  | .letOp d _ op as k => ∃ vs v, as.mapM env.lookup? = some vs ∧ ev op vs h = some v ∧ R (env.bind d v) jps h k Q
  | .alloc d tag os ss k => ∃ ovs sps v h', os.mapM env.lookup? = some ovs ∧ scalarsOf env ss = some sps ∧
      heapAlloc h tag ovs (layoutScalars sps) = some (v, h') ∧ R (env.bind d v) jps h' k Q
  | .reuse d sl tag os ss k => ∃ slv ovs sps v h', env.lookup? sl = some slv ∧ os.mapM env.lookup? = some ovs ∧
      scalarsOf env ss = some sps ∧ heapReuse h slv tag ovs (layoutScalars sps) = some (v, h') ∧ R (env.bind d v) jps h' k Q
  | .rcInc s n k => ∃ v h', env.lookup? s = some v ∧ heapRcInc h v n = some h' ∧ R env jps h' k Q
  | .rcDec s n k => ∃ v h', env.lookup? s = some v ∧ heapRcDec h v n = some h' ∧ R env jps h' k Q
  | .call d _ fn as k => ∃ vs Qmid, as.mapM env.lookup? = some vs ∧
      ((∃ dd ce, prog.decls.find? (·.name == fn) = some dd ∧ bindParamList dd.params vs [] = some ce ∧
          R ce [] h dd.body Qmid) ∨
        (prog.decls.find? (·.name == fn) = none ∧ prog.extCall fn vs h Qmid)) ∧
      ∀ v h', Qmid v h' → R (env.bind d v) jps h' k Q
  | .cases s alts df => ∃ sv env' br, env.lookup? s = some sv ∧ matchCases sv h env alts df = some (env', br) ∧
      R env' jps h br Q
  | .jp i ps b k => R env (.mk i ps env jps b :: jps.filter (·.id != i)) h k Q
  | .jmp i as => ∃ vs ps ce cj b env', as.mapM env.lookup? = some vs ∧
      jps.find? (·.id == i) = some (.mk i ps ce cj b) ∧ bindParamList ps vs ce = some env' ∧
      R env' (.mk i ps ce cj b :: cj.filter (·.id != i)) h b Q
  | .guard g f r => ∃ b, evalGuard g env h = some b ∧ R env jps h (if b then f else r) Q
  | .unreachable => False

/-- `ev` is `evalPrimOp`, except that `copy` may return its argument unchecked. -/
def CopyOnly (ev : OpEval) : Prop :=
  (∀ {op vs h v}, evalPrimOp op vs h = some v → ev op vs h = some v) ∧
  ∀ {op vs h v}, ev op vs h = some v → evalPrimOp op vs h = some v ∨ op = .copy ∧ vs = [v]

/-- `R` is closed under the evaluation rules. -/
def Closed (ev : OpEval) (prog : ProgEnv) (R : Rel) : Prop :=
  ∀ env jps h c Q, Step ev prog R env jps h c Q → R env jps h c Q

theorem Step.mono {ev : OpEval} {prog : ProgEnv} {R R' : Rel} (hR : ∀ env jps h c Q, R env jps h c Q → R' env jps h c Q)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop} (hs : Step ev prog R env jps h c Q) :
    Step ev prog R' env jps h c Q := by
  cases c <;> simp only [Step] at hs ⊢
  case ret => exact hs
  case letLit | jp => exact hR _ _ _ _ _ hs
  case letOp => exact hs.imp fun _ => Exists.imp fun _ => And.imp_right (And.imp_right (hR _ _ _ _ _))
  case alloc =>
    obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := hs; exact ⟨a, b, c, d, h1, h2, h3, hR _ _ _ _ _ h4⟩
  case reuse =>
    obtain ⟨a, b, c, d, e, h1, h2, h3, h4, h5⟩ := hs; exact ⟨a, b, c, d, e, h1, h2, h3, h4, hR _ _ _ _ _ h5⟩
  case rcInc | rcDec => exact hs.imp fun _ => Exists.imp fun _ => And.imp_right (And.imp_right (hR _ _ _ _ _))
  case call =>
    obtain ⟨vs, Qm, hm, hc, hk⟩ := hs
    refine ⟨vs, Qm, hm, hc.imp (fun ⟨dd, ce, h1, h2, h3⟩ => ⟨dd, ce, h1, h2, hR _ _ _ _ _ h3⟩) id,
      fun v h' hq => hR _ _ _ _ _ (hk v h' hq)⟩
  case cases => obtain ⟨a, b, c, h1, h2, h3⟩ := hs; exact ⟨a, b, c, h1, h2, hR _ _ _ _ _ h3⟩
  case jmp =>
    obtain ⟨a, b, c, d, e, f, h1, h2, h3, h4⟩ := hs; exact ⟨a, b, c, d, e, f, h1, h2, h3, hR _ _ _ _ _ h4⟩
  case guard => obtain ⟨b, h1, h2⟩ := hs; exact ⟨b, h1, hR _ _ _ _ _ h2⟩

/-! ## The rules of a closed relation -/

section
variable {ev : OpEval} {prog : ProgEnv} {R : Rel} {env env' ce : VarEnv} {jps cj : JPEnv} {h h' : Heap}
  {Q Qmid : Val → Heap → Prop} {d s x : VarId} {t : LNIRType} {k b : Code} {v w : Val} {vs : List Val}
  {as : List VarId} {ss : List (VarId × ScalarTy)} {sps : List (ScalarTy × BitVec 64)} {tag n : Nat}
  {fn : String} {i : JoinPointId} {ps : List Param} {g : GuardCond} {f r : Code} {dd : Decl}

theorem Closed.ret (hR : Closed ev prog R) (h1 : env.lookup? x = some v) (h2 : valWellFormed h v = true)
    (h3 : Q v h) : R env jps h (.ret x) Q := hR _ _ _ _ _ ⟨v, h1, h2, h3⟩

theorem Closed.letLit (hR : Closed ev prog R) {l : Lit} (h1 : R (env.bind d (evalLit l)) jps h k Q) :
    R env jps h (.letLit d t l k) Q := hR _ _ _ _ _ h1

theorem Closed.letOp (hR : Closed ev prog R) {op : PrimOp} (h1 : as.mapM env.lookup? = some vs)
    (h2 : ev op vs h = some v) (h3 : R (env.bind d v) jps h k Q) : R env jps h (.letOp d t op as k) Q :=
  hR _ _ _ _ _ ⟨vs, v, h1, h2, h3⟩

theorem Closed.alloc (hR : Closed ev prog R) (h1 : as.mapM env.lookup? = some vs)
    (h2 : scalarsOf env ss = some sps) (h3 : heapAlloc h tag vs (layoutScalars sps) = some (v, h'))
    (h4 : R (env.bind d v) jps h' k Q) : R env jps h (.alloc d tag as ss k) Q :=
  hR _ _ _ _ _ ⟨vs, sps, v, h', h1, h2, h3, h4⟩

theorem Closed.reuse (hR : Closed ev prog R) (h0 : env.lookup? s = some w) (h1 : as.mapM env.lookup? = some vs)
    (h2 : scalarsOf env ss = some sps) (h3 : heapReuse h w tag vs (layoutScalars sps) = some (v, h'))
    (h4 : R (env.bind d v) jps h' k Q) : R env jps h (.reuse d s tag as ss k) Q :=
  hR _ _ _ _ _ ⟨w, vs, sps, v, h', h0, h1, h2, h3, h4⟩

theorem Closed.rcInc (hR : Closed ev prog R) (h1 : env.lookup? s = some v) (h2 : heapRcInc h v n = some h')
    (h3 : R env jps h' k Q) : R env jps h (.rcInc s n k) Q := hR _ _ _ _ _ ⟨v, h', h1, h2, h3⟩

theorem Closed.rcDec (hR : Closed ev prog R) (h1 : env.lookup? s = some v) (h2 : heapRcDec h v n = some h')
    (h3 : R env jps h' k Q) : R env jps h (.rcDec s n k) Q := hR _ _ _ _ _ ⟨v, h', h1, h2, h3⟩

theorem Closed.callInternal (hR : Closed ev prog R) (h1 : as.mapM env.lookup? = some vs)
    (h2 : prog.decls.find? (·.name == fn) = some dd) (h3 : bindParamList dd.params vs [] = some ce)
    (h4 : R ce [] h dd.body Qmid) (h5 : ∀ v h', Qmid v h' → R (env.bind d v) jps h' k Q) :
    R env jps h (.call d t fn as k) Q := hR _ _ _ _ _ ⟨vs, Qmid, h1, .inl ⟨dd, ce, h2, h3, h4⟩, h5⟩

theorem Closed.callExtern (hR : Closed ev prog R) (h1 : as.mapM env.lookup? = some vs)
    (h2 : prog.decls.find? (·.name == fn) = none) (h3 : prog.extCall fn vs h Qmid)
    (h4 : ∀ v h', Qmid v h' → R (env.bind d v) jps h' k Q) : R env jps h (.call d t fn as k) Q :=
  hR _ _ _ _ _ ⟨vs, Qmid, h1, .inr ⟨h2, h3⟩, h4⟩

theorem Closed.cases (hR : Closed ev prog R) {alts : List (Alt Code)} {df : Option Code}
    (h1 : env.lookup? s = some v) (h2 : matchCases v h env alts df = some (env', b)) (h3 : R env' jps h b Q) :
    R env jps h (.cases s alts df) Q := hR _ _ _ _ _ ⟨v, env', b, h1, h2, h3⟩

theorem Closed.jp (hR : Closed ev prog R) (h1 : R env (.mk i ps env jps b :: jps.filter (·.id != i)) h k Q) :
    R env jps h (.jp i ps b k) Q := hR _ _ _ _ _ h1

theorem Closed.jmp (hR : Closed ev prog R) (h1 : as.mapM env.lookup? = some vs)
    (h2 : jps.find? (·.id == i) = some (.mk i ps ce cj b)) (h3 : bindParamList ps vs ce = some env')
    (h4 : R env' (.mk i ps ce cj b :: cj.filter (·.id != i)) h b Q) : R env jps h (.jmp i as) Q :=
  hR _ _ _ _ _ ⟨vs, ps, ce, cj, b, env', h1, h2, h3, h4⟩

theorem Closed.guard (hR : Closed ev prog R) (b : Bool) (h1 : evalGuard g env h = some b)
    (h2 : R env jps h (if b then f else r) Q) : R env jps h (.guard g f r) Q := hR _ _ _ _ _ ⟨b, h1, h2⟩

theorem Closed.guardTrue (hR : Closed ev prog R) (h1 : evalGuard g env h = some true) (h2 : R env jps h f Q) :
    R env jps h (.guard g f r) Q := hR.guard true h1 h2

theorem Closed.guardFalse (hR : Closed ev prog R) (h1 : evalGuard g env h = some false) (h2 : R env jps h r Q) :
    R env jps h (.guard g f r) Q := hR.guard false h1 h2

end

theorem omniEval_closed (prog : ProgEnv) : Closed evalPrimOp prog (OmniEval prog) := by
  intro env jps h c Q hs
  cases c <;> simp only [Step] at hs
  case ret => obtain ⟨v, h1, h2, h3⟩ := hs; exact .ret h1 h2 h3
  case letLit => exact .letLit hs
  case letOp => obtain ⟨vs, v, h1, h2, h3⟩ := hs; exact .letOp h1 h2 h3
  case alloc => obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := hs; exact .alloc h1 h2 h3 h4
  case reuse => obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5⟩ := hs; exact .reuse h1 h2 h3 h4 h5
  case rcInc => obtain ⟨_, _, h1, h2, h3⟩ := hs; exact .rcInc h1 h2 h3
  case rcDec => obtain ⟨_, _, h1, h2, h3⟩ := hs; exact .rcDec h1 h2 h3
  case call =>
    obtain ⟨_, _, hm, ⟨_, _, h1, h2, h3⟩ | ⟨h1, h2⟩, hk⟩ := hs
    · exact .callInternal hm h1 h2 h3 hk
    · exact .callExtern hm h1 h2 hk
  case cases => obtain ⟨_, _, _, h1, h2, h3⟩ := hs; exact .cases h1 h2 h3
  case jp => exact .jp hs
  case jmp => obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4⟩ := hs; exact .jmp h1 h2 h3 h4
  case guard => obtain ⟨b, h1, h2⟩ := hs; cases b <;> first | exact .guardFalse h1 h2 | exact .guardTrue h1 h2

/-! ## The least closed relation -/

/-- **Evaluation with primitives `ev`**: the least relation closed under the rules. -/
def Eval (ev : OpEval) (prog : ProgEnv) : Rel := fun env jps h c Q => ∀ R, Closed ev prog R → R env jps h c Q

theorem eval_closed (ev : OpEval) (prog : ProgEnv) : Closed ev prog (Eval ev prog) :=
  fun _ _ _ _ _ hs R hR => hR _ _ _ _ _ (hs.mono fun _ _ _ _ _ h => h R hR)

theorem copyOnly_prim : CopyOnly evalPrimOp := ⟨id, .inl⟩

theorem omni_closed {ev : OpEval} (hev : CopyOnly ev) {prog : ProgEnv} {R : Rel} (hR : Closed ev prog R)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop} (he : OmniEval prog env jps h c Q) :
    R env jps h c Q := by
  induction he with
  | ret h1 h2 h3 => exact hR.ret h1 h2 h3
  | letLit _ ih => exact hR.letLit ih
  | letOp h1 h2 _ ih => exact hR.letOp h1 (hev.1 h2) ih
  | alloc h1 h2 h3 _ ih => exact hR.alloc h1 h2 h3 ih
  | reuse h0 h1 h2 h3 _ ih => exact hR.reuse h0 h1 h2 h3 ih
  | rcInc h1 h2 _ ih => exact hR.rcInc h1 h2 ih
  | rcDec h1 h2 _ ih => exact hR.rcDec h1 h2 ih
  | callInternal h1 h2 h3 _ _ i1 i2 => exact hR.callInternal h1 h2 h3 i1 i2
  | callExtern h1 h2 h3 _ i2 => exact hR.callExtern h1 h2 h3 i2
  | cases h1 h2 _ ih => exact hR.cases h1 h2 ih
  | jp _ ih => exact hR.jp ih
  | jmp h1 h2 h3 _ ih => exact hR.jmp h1 h2 h3 ih
  | guardTrue h1 _ ih => exact hR.guardTrue h1 ih
  | guardFalse h1 _ ih => exact hR.guardFalse h1 ih

theorem eval_iff {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop} :
    Eval evalPrimOp prog env jps h c Q ↔ OmniEval prog env jps h c Q :=
  ⟨fun he => he _ (omniEval_closed prog), fun he => omni_closed copyOnly_prim (eval_closed _ _) he⟩

/-- Primitives, with an unchecked `copy`. -/
def evalLax : OpEval := fun op vs h =>
  match op, vs with
  | .copy, [v] => some v
  | op, vs => evalPrimOp op vs h

theorem copyOnly_lax : CopyOnly evalLax := by
  constructor <;> intro op vs h v hv
  · unfold evalLax
    split
    · simp only [evalPrimOp] at hv; split at hv
      · exact hv
      · cases hv
    · exact hv
  · unfold evalLax at hv
    split at hv
    · cases hv; exact .inr ⟨rfl, rfl⟩
    · exact .inl hv

end LeanNative.Proofs.Passes.Lax
