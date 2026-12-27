import LeanNative.Transform.SignedDivBranch
import LeanNative.Proofs.Passes.ModRefines

/-!
# The branch around a signed division is a refinement

Both sides keep the same environment and heap. The rewritten side has extra join points, all named `J`,
which the source never binds or jumps to; `Stack` relates the two stacks up to those.
-/

namespace LeanNative.Proofs.Passes.SignedDivBranchProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.SignedDivBranch LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

variable {J : JoinPointId} {Y : VarId} {ext : ExtOracle} {m : Module} {e : VarEnv} {h : Heap}
    {Q : Val → Heap → Prop} {prog : ProgEnv}

/- No join point of the code, bound or jumped to, is `j`. -/
mutual
def avoids (j : JoinPointId) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .call _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => avoids j k
  | .cases _ as df => avoidsAlts j as && avoidsOpt j df
  | .jp i _ b k => i != j && avoids j b && avoids j k
  | .jmp i _ => i != j
  | .guard _ f r => avoids j f && avoids j r
  | .ret _ | .unreachable => true
def avoidsAlts (j : JoinPointId) : List (Alt Code) → Bool
  | [] => true
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => avoids j b && avoidsAlts j as
def avoidsOpt (j : JoinPointId) : Option Code → Bool
  | none => true
  | some b => avoids j b
end

mutual
theorem avoids_of_lt {j : JoinPointId} : ∀ {c : Code}, c.maxJp < j → avoids j c = true
  | .letLit _ _ _ k, h | .letOp _ _ _ _ k, h | .alloc _ _ _ _ k, h | .reuse _ _ _ _ _ k, h
  | .call _ _ _ _ k, h | .rcInc _ _ k, h | .rcDec _ _ k, h => by
    simp only [Code.maxJp] at h; simp only [avoids]; exact avoids_of_lt h
  | .cases _ as none, h => by
    simp only [Code.maxJp] at h
    simp only [avoids, avoidsOpt, Bool.and_true]; exact avoidsAlts_of_lt (by omega)
  | .cases _ as (some b), h => by
    simp only [Code.maxJp] at h
    simp only [avoids, avoidsOpt, Bool.and_eq_true]
    exact ⟨avoidsAlts_of_lt (by omega), avoids_of_lt (by omega)⟩
  | .jp i _ b k, h => by
    simp only [Code.maxJp] at h
    simp only [avoids, Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨Nat.ne_of_lt (by omega), avoids_of_lt (by omega)⟩, avoids_of_lt (by omega)⟩
  | .jmp i _, h => by
    simp only [Code.maxJp] at h
    simp only [avoids, bne_iff_ne]; exact Nat.ne_of_lt h
  | .guard _ f r, h => by
    simp only [Code.maxJp] at h
    simp only [avoids, Bool.and_eq_true]
    exact ⟨avoids_of_lt (by omega), avoids_of_lt (by omega)⟩
  | .ret _, _ | .unreachable, _ => by simp only [avoids]
theorem avoidsAlts_of_lt {j : JoinPointId} : ∀ {as : List (Alt Code)}, Code.maxJpAltList as < j →
    avoidsAlts j as = true
  | [], _ => by simp only [avoidsAlts]
  | .litAlt _ b :: as, h | .ctorAlt _ _ _ b :: as, h => by
    simp only [Code.maxJpAltList, Code.maxJpAlt] at h
    simp only [avoidsAlts, Bool.and_eq_true]
    exact ⟨avoids_of_lt (by omega), avoidsAlts_of_lt (by omega)⟩
end

mutual
def Entry (J : JoinPointId) : JPEntry → JPEntry → Prop
  | .mk i ps e js b, .mk i' ps' o ks b' =>
    i = i' ∧ ps = ps' ∧ e = o ∧ Stack J js ks ∧ avoids J b = true ∧ ∃ y nz, b' = go J y nz b
def Stack (J : JoinPointId) : JPEnv → JPEnv → Prop
  | [], [] => True
  | _ :: _, [] => False
  | js, s :: ks => (s.id = J ∧ Stack J js ks) ∨
      (s.id ≠ J ∧ match js with
        | [] => False
        | r :: rs => Entry J r s ∧ Stack J rs ks)
end

theorem sameId {r s : JPEntry} (a : Entry J r s) : r.id = s.id := by
  cases r; cases s; simp only [Entry] at a; exact a.1

theorem stack_skip {js ks : JPEnv} {s : JPEntry} (hs : s.id = J) (a : Stack J js ks) :
    Stack J js (s :: ks) := by
  cases js <;> (simp only [Stack]; exact .inl ⟨hs, a⟩)

theorem stack_cons {js ks : JPEnv} {r s : JPEntry} (hs : s.id ≠ J) (hr : Entry J r s)
    (a : Stack J js ks) : Stack J (r :: js) (s :: ks) := by
  simp only [Stack]; exact .inr ⟨hs, hr, a⟩

/-- The rewritten stack without its extra entries is still related. -/
theorem dropStack : ∀ {ks js : JPEnv}, Stack J js ks → Stack J js (ks.filter (·.id != J))
  | [], _, a => a
  | s :: ks, js, a => by
    cases js with
    | nil =>
      simp only [Stack, and_false, or_false] at a
      simp only [List.filter_cons, a.1, bne_self_eq_false]
      exact dropStack a.2
    | cons r rs =>
      simp only [Stack] at a
      rcases a with ⟨hs, a⟩ | ⟨hs, hr, a⟩
      · simp only [List.filter_cons, hs, bne_self_eq_false]; exact dropStack a
      · simp only [List.filter_cons, bne_iff_ne.mpr hs, ↓reduceIte]
        exact stack_cons hs hr (dropStack a)

theorem filterStack (i : JoinPointId) : ∀ {ks js : JPEnv}, Stack J js ks →
    Stack J (js.filter (·.id != i)) (ks.filter (·.id != i))
  | [], [], a => a
  | [], _ :: _, a => by simp only [Stack] at a
  | s :: ks, js, a => by
    have skip : s.id = J → Stack J js ks →
        Stack J (js.filter (·.id != i)) ((s :: ks).filter (·.id != i)) := by
      intro hs a
      rw [List.filter_cons]
      split
      · exact stack_skip hs (filterStack i a)
      · exact filterStack i a
    cases js with
    | nil =>
      simp only [Stack, and_false, or_false] at a
      exact skip a.1 a.2
    | cons r rs =>
      simp only [Stack] at a
      rcases a with ⟨hs, a⟩ | ⟨hs, hr, a⟩
      · exact skip hs a
      · simp only [List.filter_cons, sameId hr]
        split
        · exact stack_cons hs hr (filterStack i a)
        · exact filterStack i a

theorem findStack {i : JoinPointId} (hi : i ≠ J) : ∀ {ks js : JPEnv} {r : JPEntry}, Stack J js ks →
    js.find? (·.id == i) = some r → ∃ s, ks.find? (·.id == i) = some s ∧ Entry J r s
  | [], [], _, _, hf => by cases hf
  | [], _ :: _, _, a, _ => by simp only [Stack] at a
  | s :: ks, js, r, a, hf => by
    have skip : s.id = J → Stack J js ks →
        ∃ s', (s :: ks).find? (·.id == i) = some s' ∧ Entry J r s' := by
      intro hs a
      rw [List.find?_cons, hs, show (J == i) = false from by simpa using Ne.symm hi]
      exact findStack hi a hf
    cases js with
    | nil => cases hf
    | cons r' rs =>
      simp only [Stack] at a
      rcases a with ⟨hs, a⟩ | ⟨_, hr, a⟩
      · exact skip hs a
      · rw [List.find?_cons, sameId hr] at hf
        rw [List.find?_cons]
        split at hf
        · cases hf; exact ⟨_, rfl, hr⟩
        · exact findStack hi a hf

theorem branchSim {v : Val} {as : List (Alt Code)} {df : Option Code} {e' : VarEnv} {b : Code}
    (y : VarId) (nz : List VarId) (ha : avoidsAlts J as = true) (hd : avoidsOpt J df = true)
    (hm : matchCases v h e as df = some (e', b)) :
    matchCases v h e (goAlts J y nz as) (goOpt J y nz df) = some (e', go J y nz b) ∧
      avoids J b = true := by
  induction as with
  | nil => cases df <;> cases hm; exact ⟨rfl, hd⟩
  | cons alt as ih =>
    cases alt with
    | litAlt l body =>
      simp only [avoidsAlts, Bool.and_eq_true] at ha
      simp only [goAlts, matchCases] at hm ⊢
      split at hm
      · rename_i hit; rw [ite_eq_left hit]; cases hm; exact ⟨rfl, ha.1⟩
      · rename_i miss; rw [ite_eq_right miss]; exact ih ha.2 hm
    | ctorAlt t os ss body =>
      simp only [avoidsAlts, Bool.and_eq_true] at ha
      cases v <;> simp only [goAlts, matchCases] at hm ⊢
      all_goals repeat' first | split at hm | contradiction
      all_goals first
        | (rename_i miss; rw [ite_eq_right miss]; exact ih ha.2 hm)
        | (cases hm; refine ⟨?_, ha.1⟩; simp_all only [↓reduceIte, Bool.false_eq_true])
        | exact ih ha.2 hm

theorem args_two {a b : VarId} {vs : List Val} (ha : [a, b].mapM e.lookup? = some vs) :
    ∃ v w, e.lookup? a = some v ∧ e.lookup? b = some w ∧ vs = [v, w] := by
  obtain ⟨v, _, hv, h1, rfl⟩ := mapM_cons_some ha
  obtain ⟨w, _, hw, h2, rfl⟩ := mapM_cons_some h1
  cases h2; exact ⟨v, w, hv, hw, rfl⟩

theorem ty_eq {s t : ScalarTy} (h : (s == t) = true) : s = t := by
  cases s <;> cases t <;> first | rfl | exact absurd h (by decide)

theorem ty_refl (s : ScalarTy) : (s == s) = true := by cases s <;> rfl

theorem nonZero_eval {s : ScalarTy} {b : VarId} {w : BitVec 64} (hb : e.lookup? b = some (.word s w)) :
    evalGuard (.nonZero s b) e h = some (s.clamp w != 0#64) := by
  simp only [evalGuard, hb]
  show (if (s == s) = true then _ else _) = _
  rw [ite_eq_left (ty_refl s)]

/-- The arm for a zero divisor computes `v` into the scratch variable. -/
def ZeroArm (prog : ProgEnv) (e : VarEnv) (h : Heap) (y : VarId) (v : Val) (zero : Code → Code) : Prop :=
  ∀ ks k Q, OmniEval prog (e.bind y v) ks h k Q → OmniEval prog e ks h (zero k) Q

/-- One split: the rest of the code runs once, on the value of the division, in the environment of the
    division, whichever arm is taken. -/
theorem split_sim {d : VarId} {t : LNIRType} {op : PrimOp} {s : ScalarTy} {a b : VarId} {zero : Code → Code}
    {k : Code} {ks : JPEnv} {vs : List Val} {v : Val} {x w : BitVec 64}
    (ha : [a, b].mapM e.lookup? = some vs) (hb : e.lookup? b = some (.word s w))
    (hv : evalPrimOp op vs h = some v)
    (hz : s.clamp w = 0#64 → ZeroArm prog e h Y v zero)
    (hk : OmniEval prog (e.bind d v)
      (JPEntry.mk J [{ id := d, ty := t }] e ks k :: ks.filter (·.id != J)) h k Q) :
    OmniEval prog e ks h (split J Y d t op s a b zero k) Q := by
  have jump : OmniEval prog (e.bind Y v)
      (JPEntry.mk J [{ id := d, ty := t }] e ks k :: ks.filter (·.id != J)) h (.jmp J [Y]) Q := by
    refine .jmp (argVals := [v]) ?_ (List.find?_cons_of_pos (by simp [JPEntry.id])) rfl hk
    simp [List.mapM_cons, lookup_bind]
  refine .jp ?_
  by_cases hw : s.clamp w = 0#64
  · refine .guardFalse ?_ (hz hw _ _ _ jump)
    rw [nonZero_eval hb, hw]; rfl
  · refine .guardTrue ?_ (.letOp ha hv jump)
    rw [nonZero_eval hb, bne_iff_ne.mpr hw]

/-- The rewritten division step. -/
theorem letOp_sim {nz : List VarId} {d : VarId} {t : LNIRType} {op : PrimOp} {args : List VarId}
    {k : Code} {js ks : JPEnv} {vs : List Val} {v : Val}
    (ha : args.mapM e.lookup? = some vs) (hv : evalPrimOp op vs h = some v) (hs : Stack J js ks)
    (hk : ∀ ks', Stack J js ks' → OmniEval prog (e.bind d v) ks' h k Q) :
    OmniEval prog e ks h (letOp J Y nz d t op args k) Q := by
  have plain := OmniEval.letOp (ty := t) ha hv (hk ks hs)
  have inner := hk (JPEntry.mk J [{ id := d, ty := t }] e ks k :: ks.filter (·.id != J))
    (stack_skip rfl (dropStack hs))
  unfold letOp
  split
  · split
    · exact plain
    · rename_i s a b _
      obtain ⟨va, vb, hva, hvb, rfl⟩ := args_two ha
      cases va <;> cases vb <;> simp only [evalPrimOp, reduceCtorEq] at hv
      rename_i s1 x s2 w
      split at hv <;> try contradiction
      rename_i hty
      rw [Bool.and_eq_true] at hty
      obtain rfl := ty_eq hty.1
      obtain rfl := ty_eq hty.2
      refine split_sim (x := x) ha hvb (by simp only [evalPrimOp, ty_refl, Bool.and_self, ↓reduceIte]; exact hv) ?_ inner
      intro hw ks k Q ev
      refine .letOp (argVals := [.word s x, .word s x]) (by simp [List.mapM_cons, hva]) ?_ ev
      simp only [hw, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      simp [evalPrimOp, ty_refl]
  · split
    · exact plain
    · rename_i s a b _
      obtain ⟨va, vb, hva, hvb, rfl⟩ := args_two ha
      cases va <;> cases vb <;> simp only [evalPrimOp, reduceCtorEq] at hv
      rename_i s1 x s2 w
      split at hv <;> try contradiction
      rename_i hty
      rw [Bool.and_eq_true] at hty
      obtain rfl := ty_eq hty.1
      obtain rfl := ty_eq hty.2
      refine split_sim (x := x) ha hvb (by simp only [evalPrimOp, ty_refl, Bool.and_self, ↓reduceIte]; exact hv) ?_ inner
      intro hw ks k Q ev
      simp only [hw, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      refine .letLit ?_
      cases s <;> exact ev
  · exact plain

theorem findDecl (m : Module) (fn : String) :
    (runModule m).decls.find? (·.name == fn) = (m.decls.find? (·.name == fn)).map runDecl := by
  unfold runModule
  rw [List.find?_map]; rfl

theorem go_sim {js : JPEnv} {c : Code} (he : OmniEval (progOf ext m) e js h c Q) :
    ∀ J Y nz ks, Stack J js ks → avoids J c = true →
      OmniEval (progOf ext (runModule m)) e ks h (go J Y nz c) Q := by
  induction he <;> intro J Y nz ks j ok <;> simp only [avoids, Bool.and_eq_true, bne_iff_ne] at ok <;>
    rw [go]
  case ret hx hw hq => exact .ret hx hw hq
  case letLit ih => exact .letLit (ih _ _ _ _ j ok)
  case letOp ha hv _ ih => exact letOp_sim ha hv j fun ks' j' => ih _ _ _ _ j' ok
  case alloc ha hs hh _ ih => exact .alloc ha hs hh (ih _ _ _ _ j ok)
  case reuse hx ha hs hh _ ih => exact .reuse hx ha hs hh (ih _ _ _ _ j ok)
  case rcInc hx hh _ ih => exact .rcInc hx hh (ih _ _ _ _ j ok)
  case rcDec hx hh _ ih => exact .rcDec hx hh (ih _ _ _ _ j ok)
  case callInternal ha hd hp _ _ ib ik =>
    refine .callInternal (d := runDecl _) ha ((findDecl m _).trans (congrArg (Option.map runDecl) hd)) hp
      (ib _ _ _ [] (by simp only [Stack]) (avoids_of_lt (Nat.lt_succ_self _))) ?_
    exact fun v h q => ik v h q _ _ _ _ j ok
  case callExtern ha hd hx _ ik =>
    refine .callExtern ha ((findDecl m _).trans (congrArg (Option.map runDecl) hd)) hx ?_
    exact fun v h q => ik v h q _ _ _ _ j ok
  case cases hx hm _ ih =>
    obtain ⟨hm', hb⟩ := branchSim Y nz ok.1 ok.2 hm
    exact .cases hx hm' (ih _ _ _ _ j hb)
  case jp ih =>
    refine .jp (ih _ _ _ _ (stack_cons ok.1.1 ?_ (filterStack _ j)) ok.2)
    simp only [Entry]
    exact ⟨trivial, trivial, trivial, j, ok.1.2, _, _, rfl⟩
  case jmp ha hj hp _ ih =>
    obtain ⟨⟨i, ps, cap, cj, body⟩, hf, hr⟩ := findStack ok j hj
    have entry := hr
    simp only [Entry] at hr
    obtain ⟨rfl, rfl, rfl, jc, hb, y, us, rfl⟩ := hr
    exact .jmp ha hf hp (ih _ _ _ _ (stack_cons ok entry (filterStack _ jc)) hb)
  case guardTrue hg _ ih => exact .guardTrue hg (ih _ _ _ _ j ok.1)
  case guardFalse hg _ ih => exact .guardFalse hg (ih _ _ _ _ j ok.2)

/-- The pass refines every module, for every oracle and without an admission. -/
theorem signedDivBranch_passSound (ext : ExtOracle) (Adm : DeclAdmitted) :
    PassSound ext Adm (fun _ => True) runModule := by
  intro m _
  refine ⟨trivial, ?_⟩
  intro fn d hd
  refine ⟨runDecl d, by rw [findDecl, hd]; rfl, rfl, ?_⟩
  intro roots env h Q _ _ he
  exact go_sim he _ _ _ [] (by simp only [Stack]) (avoids_of_lt (Nat.lt_succ_self _))

/-! ## It fires, and a wrong value for a zero divisor is refuted -/

def remDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }],
    retTy := .scalar .i64, body := .letOp 2 (.scalar .i64) (.srem .i64) [0, 1] (.ret 2) }

theorem rem_fires : (runDecl remDecl).body =
    .jp 1 [{ id := 2, ty := .scalar .i64 }] (.ret 2) (.guard (.nonZero .i64 1)
      (.letOp 3 (.scalar .i64) (.srem .i64) [0, 1] (.jmp 1 [3]))
      (.letOp 3 (.scalar .i64) (.band .i64) [0, 0] (.jmp 1 [3]))) := rfl

/-- C's reading `a % 0 = 0` in the arm for a zero divisor. -/
def remMutant : Decl :=
  { remDecl with
    body := .jp 1 [{ id := 2, ty := .scalar .i64 }] (.ret 2) (.guard (.nonZero .i64 1)
      (.letOp 3 (.scalar .i64) (.srem .i64) [0, 1] (.jmp 1 [3]))
      (.letLit 3 (.scalar .i64) (.word .i64 0) (.jmp 1 [3]))) }

theorem rem_zero_mutant_not_modRefines :
    ¬ ModRefines (fun _ _ _ _ => False) (fun _ _ _ _ _ => True)
      { moduleName := "M", decls := [remDecl] } { moduleName := "M", decls := [remMutant] } := by
  intro hR
  obtain ⟨d', hd', -, hr⟩ := hR "f" remDecl rfl
  simp only [remMutant, remDecl, List.find?, beq_self_eq_true, Option.some.injEq] at hd'
  subst hd'
  have hRef : OmniEval (progOf (fun _ _ _ _ => False) { moduleName := "M", decls := [remDecl] })
      [(0, .word .i64 7#64), (1, .word .i64 0#64)] [] {} remDecl.body (fun v _ => v = .word .i64 7#64) :=
    .letOp (argVals := [.word .i64 7#64, .word .i64 0#64]) rfl rfl (.ret rfl rfl rfl)
  have hOpt := hr [] _ {} _ trivial (AiPccJoinProofs.obsClosed_word 7#64) hRef
  cases hOpt with
  | jp hk => cases hk with
    | guardTrue hg _ => exact absurd hg (by decide)
    | guardFalse _ hz => cases hz with
      | letLit hj => cases hj with
        | jmp ha hf hp hb =>
          cases ha; cases hf; cases hp
          cases hb with
          | ret hx _ hQ => cases hx; exact absurd hQ (by decide)

end LeanNative.Proofs.Passes.SignedDivBranchProofs
