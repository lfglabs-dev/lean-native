import LeanNative.Transform.SmallLoop
import LeanNative.Proofs.Passes.NatCountdownSpecProofs
import LeanNative.Proofs.Passes.WordPeepholeSimEnv

/-! `SmallLoop` refines every module. One induction over the source run covers both copies of a
body: with no context the code is unchanged, with a context it is the loop copy, whose
environment holds the source one below `bound` and whose join points include the loop. -/
namespace LeanNative.Proofs.Passes.SmallLoopProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.SmallLoop LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)
open LeanNative.Proofs.Passes.WordPeepholeSim (le_foldl_max le_foldl_maxf foldl_maxf_ge_init)
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec word)

/-- Boxing the word of a small natural gives the tagged immediate. -/
def BoxSpec (ext : ExtOracle) : Prop :=
  ∀ n, n < 2^63 → ∀ h Q, ext "lean_native_rt_box" [word n] h Q ↔ Q (.imm n) h

/-- Every parameter has a value on entry. Calls always satisfy this. -/
def admitted : DeclAdmitted := fun _ ps _ e _ => ∀ p ∈ ps, e.lookup? p.id ≠ none

abbrev isSmall := NatCountdownSpecProofs.small
abbrev Post := Val → Heap → Prop

variable {t : ProgEnv} {e o cap : VarEnv} {js ks : JPEnv} {h : Heap} {Q R : Post} {b c k : Code}
  {d : Decl} {m : Module} {ext : ExtOracle}

/-! ### Entering the loop -/

def raw : Val → Val
  | .imm n => word n
  | v => v

/-- The loop arguments, when all marked values are small. -/
def pass : List (Bool × Val) → Option (List Val)
  | [] => some []
  | (false, v) :: r => (pass r).map (v :: ·)
  | (true, v) :: r => if isSmall v then (pass r).map (raw v :: ·) else none

private theorem invoke {x y : VarId} {ty : LNIRType} {f : String} {v r : Val}
    (hf : t.decls.find? (·.name == f) = none) (hv : e.lookup? y = some v)
    (spec : ∀ q, t.extCall f [v] h q ↔ q r h) (hk : OmniEval t (e.bind x r) js h k Q) :
    OmniEval t e js h (.call x ty f [y] k) Q := by
  refine .callExtern (argVals := [v]) (Qmid := fun w h' => w = r ∧ h' = h)
    (by simp [List.mapM_cons, hv]) hf ((spec _).mpr ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩; exact hk

private theorem lookup_ne {x y : VarId} {v : Val} (ne : y ≠ x) : (e.bind x v).lookup? y = e.lookup? y := by
  rw [lookup_bind, ite_eq_right ne]

private theorem lookup_eq {x : VarId} {v : Val} : (e.bind x v).lookup? x = some v := by
  rw [lookup_bind, ite_eq_left rfl]

structure Shims (ext : ExtOracle) (m : Module) (t : ProgEnv) : Prop where
  nat : NatShimSpec ext
  box : BoxSpec ext
  call : t.extCall = ext
  clear : ∀ f ∈ ["lean_native_rt_is_scalar", "lean_native_rt_unbox", "lean_native_rt_box"],
    t.decls.find? (·.name == f) = none
  decls : ∀ f, t.decls.find? (·.name == f) = (m.decls.find? (·.name == f)).map runDecl

private theorem enter_sim (S : Shims ext m t) {j : JoinPointId} {B : Nat} :
    ∀ {ms : List (Bool × VarId)} {vs avs : List Val} {o : VarEnv} {n : Nat} {acc : List VarId},
    (ms.map (·.2)).mapM o.lookup? = some vs → (∀ q ∈ ms, q.2 < B) → B ≤ n → (∀ a ∈ acc, a < n) →
    acc.reverse.mapM o.lookup? = some avs →
    (∀ o', (∀ x, x < B → o'.lookup? x = o.lookup? x) → OmniEval t o' ks h c R) →
    (∀ ws, pass ((ms.map (·.1)).zip vs) = some ws → ∀ o' ids,
      ids.mapM o'.lookup? = some (avs ++ ws) → OmniEval t o' ks h (.jmp j ids) R) →
    OmniEval t o ks h (enter j c n ms acc) R
  | [], vs, avs, o, n, acc, hv, _, _, _, ha, _, yes => by
    cases hv
    exact yes [] rfl o _ (by simpa using ha)
  | (false, x) :: r, vs, avs, o, n, acc, hv, hB, hn, hacc, ha, no, yes => by
    obtain ⟨v, vs, hx, hr, rfl⟩ := mapM_cons_some hv
    refine enter_sim S (ms := r) (avs := avs ++ [v]) hr (fun q hq => hB q (List.mem_cons_of_mem _ hq)) hn ?_ ?_ no ?_
    · intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.lt_of_lt_of_le (hB _ (List.mem_cons_self ..)) hn
      · exact hacc a h
    · simp [List.mapM_append, ha, hx]
    · intro ws hw o' ids hi
      refine yes (v :: ws) ?_ o' ids (by simpa using hi)
      show (pass ((r.map (·.1)).zip vs)).map (v :: ·) = _
      rw [hw]; rfl
  | (true, x) :: r, vs, avs, o, n, acc, hv, hB, hn, hacc, ha, no, yes => by
    obtain ⟨v, vs, hx, hr, rfl⟩ := mapM_cons_some hv
    have hxB : x < B := hB (true, x) (List.mem_cons_self ..)
    refine invoke (S.clear _ (by simp)) hx (by rw [S.call]; exact S.nat.test v h) ?_
    cases hs : isSmall v with
    | false =>
      simp only [show NatCountdownSpecProofs.small v = false from hs, Bool.false_eq_true, ite_false]
      refine .cases (scrutVal := .word .i8 0) lookup_eq rfl (no _ fun y hy => lookup_ne ?_)
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hn)
    | true =>
      simp only [show NatCountdownSpecProofs.small v = true from hs, ite_true]
      refine .cases (scrutVal := .word .i8 1) lookup_eq rfl ?_
      have hu : ∀ q, t.extCall "lean_native_rt_unbox" [v] h q ↔ q (raw v) h := by
        rw [S.call]
        cases v <;> simp only [NatCountdownSpecProofs.small, decide_eq_true_eq] at hs <;> try contradiction
        exact S.nat.unbox _ hs h
      refine invoke (S.clear _ (by simp))
        (by rw [lookup_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hxB hn))]; exact hx) hu ?_
      have keep : ∀ y, y < n → (((o.bind n (.word .i8 1)).bind (n+1) (raw v)).lookup? y) = o.lookup? y := by
        intro y hy
        rw [lookup_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hy)), lookup_ne (Nat.ne_of_lt hy)]
      refine enter_sim S (ms := r) (avs := avs ++ [raw v]) (vs := vs) ?_ (fun q hq => hB q (List.mem_cons_of_mem _ hq))
        (Nat.le_succ_of_le (Nat.le_succ_of_le hn)) ?_ ?_ ?_ ?_
      · rw [← hr]
        refine WordPeepholeSim.mapM_congr fun y hy => keep y ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        exact Nat.lt_of_lt_of_le (hB q (List.mem_cons_of_mem _ hq)) hn
      · intro a h
        rcases List.mem_cons.mp h with rfl | h
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hacc a h))
      · rw [List.reverse_cons, List.mapM_append,
          WordPeepholeSim.mapM_congr (fun y hy => keep y (hacc y (List.mem_reverse.mp hy))), ha]
        simp [lookup_eq]
      · intro o' ho
        exact no o' fun y hy => (ho y hy).trans (keep y (Nat.lt_of_lt_of_le hy hn))
      · intro ws hw o' ids hi
        refine yes (raw v :: ws) ?_ o' ids (by simpa using hi)
        show (if isSmall v then (pass ((r.map (·.1)).zip vs)).map (raw v :: ·) else none) = _
        rw [hs, hw]; rfl

/-! ### The loop head -/

def slot (w : Nat) (q : Bool × Param) : VarId := if q.1 then w + q.2.id else q.2.id

/-- The loop parameters hold the source arguments. -/
def Holds (w : Nat) (o : VarEnv) : List (Bool × Param) → List Val → Prop
  | [], [] => True
  | q :: r, v :: vs => (o.lookup? (slot w q) = some (if q.1 then raw v else v) ∧
      (q.1 = true → isSmall v = true)) ∧ Holds w o r vs
  | _, _ => False

private theorem Holds.congr {w : Nat} : ∀ {mp : List (Bool × Param)} {vs : List Val},
    (∀ q ∈ mp, o.lookup? (slot w q) = e.lookup? (slot w q)) → Holds w e mp vs → Holds w o mp vs
  | [], [], _, _ => trivial
  | q :: _, _ :: _, a, hh => ⟨⟨(a q (List.mem_cons_self ..)).trans hh.1.1, hh.1.2⟩,
      Holds.congr (fun q hq => a q (List.mem_cons_of_mem _ hq)) hh.2⟩
  | [], _ :: _, _, hh | _ :: _, [], _, hh => hh

private theorem words_bind {w : Nat} : ∀ {mp : List (Bool × Param)} {vs ws : List Val} {o : VarEnv},
    pass ((mp.map (·.1)).zip vs) = some ws → vs.length = mp.length → (mp.map (slot w)).Nodup →
    ∃ o', bindParamList (words w mp) ws o = some o' ∧ Holds w o' mp vs ∧
      ∀ x, x ∉ mp.map (slot w) → o'.lookup? x = o.lookup? x
  | [], [], ws, o, hp, _, _ => by cases hp; exact ⟨o, rfl, trivial, fun _ _ => rfl⟩
  | [], _ :: _, _, _, _, hl, _ | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | (m, p) :: r, v :: vs, ws, o, hp, hl, nd => by
    simp only [List.map_cons, List.nodup_cons] at nd
    have step : ∃ us, pass ((r.map (·.1)).zip vs) = some us ∧
        ws = (if m then raw v else v) :: us ∧ (m = true → isSmall v = true) := by
      cases m with
      | false =>
        obtain ⟨us, h, rfl⟩ := Option.map_eq_some_iff.mp (show (pass ((r.map (·.1)).zip vs)).map (v :: ·) = _ from hp)
        exact ⟨us, h, rfl, nofun⟩
      | true =>
        change (if isSmall v then (pass ((r.map (·.1)).zip vs)).map (raw v :: ·) else none) = _ at hp
        split at hp
        · rename_i hs
          obtain ⟨us, h, rfl⟩ := Option.map_eq_some_iff.mp hp
          exact ⟨us, h, rfl, fun _ => hs⟩
        · cases hp
    obtain ⟨us, hu, rfl, hs⟩ := step
    obtain ⟨o', hb, hh, fr⟩ := words_bind (o := o.bind (slot w (m, p)) (if m then raw v else v)) hu
      (Nat.succ.inj hl) nd.2
    refine ⟨o', ?_, ⟨⟨(fr _ nd.1).trans lookup_eq, hs⟩, hh⟩, ?_⟩
    · cases m <;> exact hb
    · intro x hx
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      exact (fr x hx.2).trans (lookup_ne hx.1)

private theorem rebox_sim (S : Shims ext m t) {w : Nat} :
    ∀ {mp : List (Bool × Param)} {vs : List Val} {o : VarEnv}, Holds w o mp vs →
    (mp.map (·.2.id)).Nodup → (∀ q ∈ mp, q.2.id < w) →
    (∀ o', (∀ q ∈ (mp.map (·.2.id)).zip vs, o'.lookup? q.1 = some q.2) →
      (∀ x, x < w → x ∉ mp.map (·.2.id) → o'.lookup? x = o.lookup? x) → OmniEval t o' js h b R) →
    OmniEval t o js h (rebox w b mp) R
  | [], [], o, _, _, _, fin => fin o (by simp) (fun _ _ _ => rfl)
  | [], _ :: _, _, hh, _, _, _ | _ :: _, [], _, hh, _, _, _ => hh.elim
  | (m, p) :: r, v :: vs, o, hh, nd, lt, fin => by
    simp only [List.map_cons, List.nodup_cons] at nd
    have lp : p.id < w := lt (m, p) (List.mem_cons_self ..)
    have lr : ∀ q ∈ r, q.2.id < w := fun q hq => lt q (List.mem_cons_of_mem _ hq)
    have done : ∀ o₁ : VarEnv, o₁.lookup? p.id = some v → (∀ x, x ≠ p.id → o₁.lookup? x = o.lookup? x) →
        Holds w o₁ r vs → OmniEval t o₁ js h (rebox w b r) R := by
      intro o₁ hv same hr
      refine rebox_sim S hr nd.2 lr fun o' full fr => fin o' ?_ ?_
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (fr _ lp nd.1).trans hv
        · exact full q hq
      · intro x hx hn
        simp only [List.map_cons, List.mem_cons, not_or] at hn
        exact (fr x hx hn.2).trans (same x hn.1)
    cases m with
    | false => exact done o hh.1.1 (fun _ _ => rfl) hh.2
    | true =>
      have hs := hh.1.2 rfl
      cases v <;> simp only [NatCountdownSpecProofs.small, decide_eq_true_eq] at hs <;> try contradiction
      refine invoke (S.clear _ (by simp)) hh.1.1 (by rw [S.call]; exact S.box _ hs h) ?_
      refine done _ lookup_eq (fun x hx => lookup_ne hx) (hh.2.congr fun q hq => lookup_ne ?_)
      intro eq
      cases hq1 : q.1 with
      | false =>
        simp only [slot, hq1] at eq
        exact nd.1 (eq ▸ List.mem_map_of_mem (f := fun q : Bool × Param => q.2.id) hq)
      | true =>
        simp only [slot, hq1, ite_true] at eq
        exact absurd lp (by rw [← eq]; exact Nat.not_lt.mpr (Nat.le_add_right ..))

private theorem bind_source : ∀ {ps : List Param} {vs : List Val} {e r : VarEnv},
    bindParamList ps vs e = some r → vs.length = ps.length ∧ ∀ x v, r.lookup? x = some v →
      (x, v) ∈ (ps.map (·.id)).zip vs ∨ (x ∉ ps.map (·.id) ∧ e.lookup? x = some v)
  | [], [], _, _, hb => by cases hb; exact ⟨rfl, fun x v hx => .inr ⟨by simp, hx⟩⟩
  | [], _ :: _, _, _, hb | _ :: _, [], _, _, hb => by simp [bindParamList] at hb
  | p :: ps, v :: vs, e, r, hb => by
    obtain ⟨hl, hx⟩ := bind_source (ps := ps) (vs := vs) hb
    refine ⟨congrArg (· + 1) hl, fun x u hu => ?_⟩
    rcases hx x u hu with h | ⟨hn, h⟩
    · exact .inl (List.mem_cons_of_mem _ h)
    · by_cases eq : x = p.id
      · subst eq; rw [lookup_eq] at h; cases h; exact .inl (List.mem_cons_self ..)
      · rw [lookup_ne eq] at h
        exact .inr ⟨by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨eq, hn⟩, h⟩

/-! ### Contexts -/

structure Ctx where
  d : Decl
  cap : VarEnv

abbrev get (js : JPEnv) (i : JoinPointId) := js.find? (fun r => r.id == i)

def first (d : Decl) (e : VarEnv) : JPEntry := .mk (orig d) [] e [] d.body
def loop (d : Decl) (e : VarEnv) : JPEntry :=
  .mk (loopOf d).j (words (bound d) (marked d)) e [first d e] (head d)

def In : Option Ctx → Nat → Prop
  | none, _ => True
  | some C, x => x < bound C.d
def InJ : Option Ctx → Nat → Prop
  | none, _ => True
  | some C, i => i < (loopOf C.d).j
def Ok (C : Option Ctx) (c : Code) : Prop := In C c.maxVar ∧ InJ C c.maxJp
def tr : Option Ctx → Code → Code
  | none, c => c
  | some C, c => tails (loopOf C.d) c
def Has : Option Ctx → JPEnv → Prop
  | none, _ => True
  | some C, ks => get ks (loopOf C.d).j = some (loop C.d C.cap)
def Good (m : Module) : Option Ctx → Prop
  | none => True
  | some C => m.decls.find? (·.name == C.d.name) = some C.d ∧ fires C.d = true
def Sub (C : Option Ctx) (e o : VarEnv) : Prop :=
  ∀ x, In C x → ∀ v, e.lookup? x = some v → o.lookup? x = some v

inductive JR (C : Option Ctx) : JPEntry → JPEntry → Prop
  | mk {i : JoinPointId} {ps : List Param} {e o : VarEnv} {js ks : JPEnv} {b : Code} :
    Ok C b → Sub C e o → Has C ks → (∀ i r, get js i = some r → get ks i ≠ none) →
    (∀ i r r', get js i = some r → get ks i = some r' → JR C r r') →
    JR C (.mk i ps e js b) (.mk i ps o ks (tr C b))

structure Js (C : Option Ctx) (js ks : JPEnv) : Prop where
  has : Has C ks
  dom : ∀ i r, get js i = some r → get ks i ≠ none
  rel : ∀ i r r', get js i = some r → get ks i = some r' → JR C r r'

private theorem get_push (r : JPEntry) (i : JoinPointId) :
    get (r :: js.filter (fun s => s.id != r.id)) i = if r.id = i then some r else get js i := by
  unfold get
  rw [List.find?_cons]
  by_cases eq : r.id = i
  · simp [eq]
  · rw [ite_eq_right eq, show (r.id == i) = false from beq_eq_false_iff_ne.mpr eq]
    simp only [List.find?_filter]
    congr 1; funext s
    by_cases hs : s.id = i
    · simp [hs, Ne.symm eq]
    · simp [hs]

variable {C : Option Ctx}

private theorem Js.nil (hh : Has C ks) : Js C [] ks := ⟨hh, nofun, nofun⟩

private theorem Js.push {i : JoinPointId} {ps : List Param} {c' : Code} {js' ks' : JPEnv} (a : Js C js ks)
    (hi : InJ C i) (r : JR C (.mk i ps e js' b) (.mk i ps o ks' c')) :
    Js C (.mk i ps e js' b :: js.filter (fun s => s.id != i)) (.mk i ps o ks' c' :: ks.filter (fun s => s.id != i)) := by
  have g1 : ∀ k, get (.mk i ps e js' b :: js.filter (fun s => s.id != i)) k =
      if i = k then some (.mk i ps e js' b) else get js k := fun k => get_push _ k
  have g2 : ∀ k, get (.mk i ps o ks' c' :: ks.filter (fun s => s.id != i)) k =
      if i = k then some (.mk i ps o ks' c') else get ks k := fun k => get_push _ k
  refine ⟨?_, ?_, ?_⟩
  · cases C with
    | none => trivial
    | some C => exact (g2 _).trans ((ite_eq_right (Nat.ne_of_lt hi)).trans a.has)
  · intro k s hs
    rw [g1] at hs; rw [g2]
    split at hs
    · simp [*]
    · simp only [*, ite_false]; exact a.dom k s hs
  · intro k s s' hs hs'
    rw [g1] at hs; rw [g2] at hs'
    split at hs
    · rename_i eq; subst eq; simp only [ite_true] at hs'; cases hs; cases hs'; exact r
    · simp only [*, ite_false] at hs'; exact a.rel k s s' hs hs'

private theorem Sub.bind (a : Sub C e o) (x : VarId) (v : Val) : Sub C (e.bind x v) (o.bind x v) := by
  intro y hy w hw
  rw [lookup_bind] at hw ⊢
  split at hw <;> simp_all only [ite_true, ite_false]
  exact a y hy w hw

private theorem Sub.foldl : ∀ (l : List (VarId × Val)) {e o : VarEnv}, Sub C e o →
    Sub C (l.foldl (fun e (x, v) => e.bind x v) e) (l.foldl (fun e (x, v) => e.bind x v) o)
  | [], _, _, a => a
  | (x, v) :: r, _, _, a => Sub.foldl r (a.bind x v)

private theorem Sub.params : ∀ {ps : List Param} {vs : List Val} {e o r : VarEnv}, Sub C e o →
    bindParamList ps vs e = some r → ∃ r', bindParamList ps vs o = some r' ∧ Sub C r r'
  | [], [], _, o, _, a, hb => by cases hb; exact ⟨o, rfl, a⟩
  | p :: ps, v :: vs, _, _, _, a, hb => Sub.params (ps := ps) (vs := vs) (a.bind p.id v) hb
  | [], _ :: _, _, _, _, _, hb | _ :: _, [], _, _, _, _, hb => by simp [bindParamList] at hb

private theorem mapM_imp {α β : Type} {f g : α → Option β} : ∀ {xs : List α} {vs : List β},
    (∀ x ∈ xs, ∀ v, f x = some v → g x = some v) → xs.mapM f = some vs → xs.mapM g = some vs
  | [], _, _, hm => hm
  | x :: xs, vs, a, hm => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm ⊢
    obtain ⟨v, hv, us, hu, eq⟩ := hm
    exact ⟨v, a x (List.mem_cons_self ..) v hv, us,
      mapM_imp (fun y hy => a y (List.mem_cons_of_mem _ hy)) hu, eq⟩

private theorem Sub.args {xs : List VarId} {vs : List Val} (a : Sub C e o) (hx : ∀ x ∈ xs, In C x)
    (hm : xs.mapM e.lookup? = some vs) : xs.mapM o.lookup? = some vs :=
  mapM_imp (fun x h v hv => a x (hx x h) v hv) hm

private theorem Sub.scalars {ss : List (VarId × ScalarTy)} {vs : List (ScalarTy × BitVec 64)}
    (a : Sub C e o) (hx : ∀ x ∈ ss, In C x.1)
    (hm : ss.mapM (fun (x, s) => do
      match ← e.lookup? x with
      | .word s' bv => if s == s' then some (s, s.clamp bv) else none
      | _ => none) = some vs) :
    ss.mapM (fun (x, s) => do
      match ← o.lookup? x with
      | .word s' bv => if s == s' then some (s, s.clamp bv) else none
      | _ => none) = some vs := by
  refine mapM_imp (fun x h v hv => ?_) hm
  obtain ⟨x, s⟩ := x
  cases hl : e.lookup? x with
  | none => simp [hl] at hv
  | some u => simpa [hl, a x (hx _ h) u hl] using hv

private theorem Sub.guard (a : Sub C e o) : ∀ {g : GuardCond} {r : Bool}, (∀ x ∈ g.readVars, In C x) →
    evalGuard g e h = some r → evalGuard g o h = some r
  | .constBool _, _, _, hg => hg
  | .varTrue x, _, hx, hg | .nonZero _ x, _, hx, hg | .hasTag x _, _, hx, hg | .isUniqueObj x, _, hx, hg => by
    cases hl : e.lookup? x with
    | none => simp [evalGuard, hl] at hg
    | some u => simpa [evalGuard, hl, a x (hx x (by simp [GuardCond.readVars])) u hl] using hg
  | .wordEq _ x y, _, hx, hg | .wordUlt _ x y, _, hx, hg | .ptrDisjoint x y, _, hx, hg => by
    cases hl : e.lookup? x with
    | none => simp [evalGuard, hl] at hg
    | some u =>
      cases hr : e.lookup? y with
      | none => simp [evalGuard, hl, hr] at hg
      | some v =>
        have hl' := a x (hx x (by simp [GuardCond.readVars])) u hl
        have hr' := a y (hx y (by simp [GuardCond.readVars])) v hr
        simpa [evalGuard, hl, hr, hl', hr'] using hg
  | .conj f g, _, hx, hg => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg ⊢
    obtain ⟨p, hp, q, hq, eq⟩ := hg
    exact ⟨p, a.guard (fun x h => hx x (by simp [GuardCond.readVars, h])) hp, q,
      a.guard (fun x h => hx x (by simp [GuardCond.readVars, h])) hq, eq⟩

private theorem In.le {x y : Nat} (h : x ≤ y) (a : In C y) : In C x := by
  cases C with
  | none => trivial
  | some C => exact Nat.lt_of_le_of_lt h a

private theorem InJ.le {x y : Nat} (h : x ≤ y) (a : InJ C y) : InJ C x := by
  cases C with
  | none => trivial
  | some C => exact Nat.lt_of_le_of_lt h a

private theorem Ok.le (a : Ok C c) (hv : b.maxVar ≤ c.maxVar) (hj : b.maxJp ≤ c.maxJp) : Ok C b :=
  ⟨a.1.le hv, a.2.le hj⟩

private theorem Ok.cases {x : VarId} {as : List (Alt Code)} {df : Option Code} (a : Ok C (.cases x as df)) :
    In C x ∧ In C (Code.maxVarAltList as) ∧ InJ C (Code.maxJpAltList as) ∧ ∀ c, df = some c → Ok C c := by
  obtain ⟨hv, hj⟩ := a
  cases df <;> simp only [Code.maxVar, Code.maxJp] at hv hj
  · exact ⟨hv.le (by omega), hv.le (by omega), hj.le (by omega), nofun⟩
  · exact ⟨hv.le (by omega), hv.le (by omega), hj.le (by omega),
      fun c eq => by cases eq; exact ⟨hv.le (by omega), hj.le (by omega)⟩⟩

def trAlts : Option Ctx → List (Alt Code) → List (Alt Code)
  | none, as => as
  | some C, as => tailsAlts (loopOf C.d) as
def trOpt : Option Ctx → Option Code → Option Code
  | none, as => as
  | some C, as => tailsOpt (loopOf C.d) as

private theorem cases_sim {v : Val} {df : Option Code} {e' : VarEnv} (a : Sub C e o)
    (hd : ∀ c, df = some c → Ok C c) : ∀ {as : List (Alt Code)},
    In C (Code.maxVarAltList as) → InJ C (Code.maxJpAltList as) →
    matchCases v h e as df = some (e', b) →
    ∃ o', matchCases v h o (trAlts C as) (trOpt C df) = some (o', tr C b) ∧ Sub C e' o' ∧ Ok C b
  | [], _, _, hm => by
    cases df with
    | none => simp [matchCases] at hm
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨o, by cases C <;> rfl, a, hd _ rfl⟩
  | .litAlt l k :: as, hv, hj, hm => by
    simp only [Code.maxVarAltList, Code.maxVarAlt, Code.maxJpAltList, Code.maxJpAlt] at hv hj
    have ih := cases_sim (v := v) (e' := e') a hd (as := as) (hv.le (Nat.le_max_right ..)) (hj.le (Nat.le_max_right ..))
    have ok : Ok C k := ⟨hv.le (Nat.le_max_left ..), hj.le (Nat.le_max_left ..)⟩
    rw [show trAlts C (.litAlt l k :: as) = .litAlt l (tr C k) :: trAlts C as by cases C <;> rfl]
    simp only [matchCases] at hm ⊢
    split at hm
    · rename_i hc
      cases hm
      exact ⟨o, by rw [ite_eq_left hc], a, ok⟩
    · rename_i hc
      rw [ite_eq_right hc]; exact ih hm
  | .ctorAlt tag os ss k :: as, hv, hj, hm => by
    simp only [Code.maxVarAltList, Code.maxVarAlt, Code.maxJpAltList, Code.maxJpAlt] at hv hj
    have ih := cases_sim (v := v) (e' := e') a hd (as := as) (hv.le (Nat.le_max_right ..)) (hj.le (Nat.le_max_right ..))
    have ok : Ok C k := ⟨hv.le (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)),
      hj.le (Nat.le_max_left ..)⟩
    rw [show trAlts C (.ctorAlt tag os ss k :: as) = .ctorAlt tag os ss (tr C k) :: trAlts C as by
      cases C <;> rfl]
    simp only [matchCases] at hm ⊢
    split at hm
    · split at hm
      · rename_i hc; cases hm; exact ⟨o, by simp only [hc, ite_true], a, ok⟩
      · rename_i hc; simp only [hc]; exact ih hm
    · split at hm
      · cases hm
      · split at hm
        · rename_i ht
          simp only [ht, ite_true]
          split at hm
          · rename_i hc; cases hm; exact ⟨o, by simp only [hc, ite_true], a, ok⟩
          · rename_i hc
            simp only [hc]
            split at hm
            · rename_i hl; cases hm
              exact ⟨_, by simp only [hl, ite_true]; rfl, Sub.foldl _ (Sub.foldl _ a), ok⟩
            · cases hm
        · rename_i ht; simp only [ht]; exact ih hm
    · cases hm

/-! ### Simulation -/

private theorem tails_call (l : Loop) (z : VarId) (ty : LNIRType) (f : String) (xs : List VarId) (k : Code) :
    tails l (.call z ty f xs k) = .call z ty f xs (tails l k) ∨
    (k = .ret z ∧ f = l.fn ∧ xs.length = l.mask.length ∧
      tails l (.call z ty f xs k) = enter l.j (.call z ty f xs (.ret z)) l.n (l.mask.zip xs) []) := by
  cases k with
  | ret z' =>
    by_cases ok : (f == l.fn && z == z' && xs.length == l.mask.length) = true
    · right
      have ok' := ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok'
      obtain ⟨⟨rfl, rfl⟩, hl⟩ := ok'
      exact ⟨rfl, rfl, hl, by simp only [tails, ok, ite_true]⟩
    · left; simp only [tails, ok]; rfl
  | _ => left; simp only [tails]

private theorem params_lt : ∀ q ∈ marked d, q.2.id < bound d := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact Nat.lt_succ_of_le (Nat.le_trans (le_foldl_maxf (fun p : Param => p.id) 0 hp) (Nat.le_max_left ..))

private theorem marked_ids : (marked d).map (·.2.id) = d.params.map (·.id) := by
  simp [marked]

private theorem slot_inj {w x y : Nat} {a b : Bool} (hx : x < w) (hy : y < w)
    (eq : (if a then w + x else x) = if b then w + y else y) : x = y := by
  cases a <;> cases b <;> simp at eq <;> omega

private theorem slots_nodup {w : Nat} : ∀ {mp : List (Bool × Param)}, (mp.map (·.2.id)).Nodup →
    (∀ q ∈ mp, q.2.id < w) → (mp.map (slot w)).Nodup
  | [], _, _ => List.nodup_nil
  | q :: r, nd, lt => by
    simp only [List.map_cons, List.nodup_cons] at nd ⊢
    refine ⟨fun hm => ?_, slots_nodup nd.2 fun q hq => lt q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp hm
    have h1 := lt q (List.mem_cons_self ..)
    have h2 := lt p (List.mem_cons_of_mem _ hp)
    have : p.2.id = q.2.id := slot_inj h2 h1 eq
    exact nd.1 (this ▸ List.mem_map_of_mem (f := fun q : Bool × Param => q.2.id) hp)

private theorem body_ok : Ok (some ⟨d, cap⟩) d.body :=
  ⟨Nat.lt_succ_of_le (Nat.le_max_right ..), Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩

/-- What the proof uses of a declaration without a reason against the loop. -/
theorem fires_spec (on : fires d = true) :
    (marked d).any (·.1) = true ∧ (d.params.map (·.id)).Nodup := by
  unfold fires refusal? at on
  split at on; · cases on
  split at on; · cases on
  rename_i h
  split at on; · cases on
  split at on; · cases on
  split at on
  · rename_i nd
    exact ⟨by simpa using h, nd⟩
  · cases on

/-- A module that is not blocked defines none of the runtime calls of the loop. -/
theorem blocked_spec (off : (blocked? m).isNone = true) {f : String}
    (hf : f ∈ ["lean_native_rt_is_scalar", "lean_native_rt_unbox", "lean_native_rt_box"]) :
    m.decls.find? (·.name == f) = none := by
  rw [blocked?, Option.isNone_map, Option.isNone_iff_eq_none, List.find?_eq_none] at off
  exact Option.not_isSome_iff_eq_none.mp (off f hf)

/-- A jump to the loop runs its copy of the body on the source arguments. -/
private theorem loop_sim (S : Shims ext m t) {ids : List VarId} {vs ws : List Val}
    (fd : fires d = true) (hk : get ks (loopOf d).j = some (loop d cap))
    (hp : pass ((loopOf d).mask.zip vs) = some ws) (hl : vs.length = d.params.length)
    (hi : ids.mapM o.lookup? = some ws)
    (src : ∀ x v, e.lookup? x = some v → (x, v) ∈ (d.params.map (·.id)).zip vs ∨
      (x ∉ d.params.map (·.id) ∧ cap.lookup? x = some v))
    (ih : ∀ o' ks', Sub (some ⟨d, cap⟩) e o' → Has (some ⟨d, cap⟩) ks' →
      OmniEval t o' ks' h (tails (loopOf d) d.body) R) :
    OmniEval t o ks h (.jmp (loopOf d).j ids) R := by
  have nd : (d.params.map (·.id)).Nodup := (fires_spec fd).2
  rw [← marked_ids] at nd src
  obtain ⟨o', hb, hh, fr⟩ := words_bind (w := bound d) (mp := marked d) (o := cap) hp
    (by simpa [marked] using hl) (slots_nodup nd params_lt)
  refine .jmp hi hk hb (rebox_sim S hh nd params_lt fun o₂ full fr₂ => ih o₂ _ ?_ ?_)
  · intro x hx v hv
    rcases src x v hv with hm | ⟨hn, hc⟩
    · exact full _ hm
    · rw [fr₂ x hx hn, fr x ?_, hc]
      intro hm
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp hm
      unfold slot at eq
      split at eq
      · exact absurd hx (by rw [← eq]; exact Nat.not_lt.mpr (Nat.le_add_right ..))
      · exact hn (eq ▸ List.mem_map_of_mem (f := fun q : Bool × Param => q.2.id) hq)
  · exact (get_push (js := [first d cap]) (loop d cap) _).trans (ite_eq_left rfl)

/-- What the induction proves about a source run. -/
def Runs (m : Module) (t : ProgEnv) (e : VarEnv) (js : JPEnv) (h : Heap) (c : Code) (Q : Post) : Prop :=
  ∀ C o ks, Good m C → Sub C e o → Js C js ks → Ok C c → OmniEval t o ks h (tr C c) Q

private theorem zip_mem {f : VarId → Option Val} : ∀ {xs : List VarId} {vs : List Val} {x : VarId} {v : Val},
    xs.mapM f = some vs → x ∈ xs → f x = some v → (x, v) ∈ xs.zip vs
  | y :: xs, vs, x, v, hm, hx, hv => by
    obtain ⟨u, us, hu, hr, rfl⟩ := mapM_cons_some hm
    by_cases eq : x = y
    · subst eq; rw [hu] at hv; cases hv; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (zip_mem hr ((List.mem_cons.mp hx).resolve_left eq) hv)

private theorem mapM_total {f : VarId → Option Val} : ∀ {xs : List VarId},
    (∀ x ∈ xs, f x ≠ none) → ∃ vs, xs.mapM f = some vs ∧ vs.length = xs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | x :: xs, a => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (a x (List.mem_cons_self ..))
    obtain ⟨vs, hs, hl⟩ := mapM_total fun y hy => a y (List.mem_cons_of_mem x hy)
    exact ⟨v :: vs, by simp [List.mapM_cons, hv, hs], congrArg (· + 1) hl⟩

private theorem entry (S : Shims ext m t) (hd : m.decls.find? (·.name == d.name) = some d)
    (ad : ∀ p ∈ d.params, e.lookup? p.id ≠ none) (ih : Runs m t e [] h d.body Q) :
    OmniEval t e [] h (runDecl d).body Q := by
  have plain : ∀ ks, OmniEval t e ks h d.body Q := fun ks =>
    ih none e ks trivial (fun _ _ _ q => q) (.nil trivial) ⟨trivial, trivial⟩
  unfold runDecl
  split
  case isFalse => exact plain []
  rename_i fd
  have hids : ((marked d).map fun q => (q.1, q.2.id)).map (·.2) = d.params.map (·.id) := by simp [marked]
  have hmask : ((marked d).map fun q => (q.1, q.2.id)).map (·.1) = (loopOf d).mask := by simp [marked, loopOf]
  obtain ⟨vs, hv, hl⟩ := mapM_total (f := e.lookup?) (xs := d.params.map (·.id)) (by
    intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact ad p hp)
  have ne : (loopOf d).j ≠ orig d := Nat.succ_ne_self _
  refine .jp (.jp ?_)
  refine enter_sim S (B := bound d) (avs := []) (hids ▸ hv) ?_ (Nat.le_add_right ..) nofun rfl ?_ ?_
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact params_lt p hp
  · intro o' _
    have hf : get [first d e] (orig d) = some (first d e) := by simp [get, first, JPEntry.id]
    exact .jmp (argVals := []) rfl ((get_push (js := [first d e]) (loop d e) (orig d)).trans
      ((ite_eq_right ne).trans hf)) rfl (plain _)
  · intro ws hw o' ids hi
    rw [hmask] at hw
    refine loop_sim S (cap := e) (e := e) fd ((get_push (js := [first d e]) (loop d e) _).trans (ite_eq_left rfl))
      hw (by simpa using hl) hi ?_ fun o' ks' hs hk => ih (some ⟨d, e⟩) o' ks' ⟨hd, fd⟩ hs (.nil hk) body_ok
    intro x v hx
    by_cases hm : x ∈ d.params.map (·.id)
    · exact .inl (zip_mem hv hm hx)
    · exact .inr ⟨hm, hx⟩

private theorem runDecl_params (d : Decl) : (runDecl d).params = d.params := by
  unfold runDecl; split <;> rfl

private theorem bound_params : ∀ {ps : List Param} {vs : List Val} {e r : VarEnv},
    bindParamList ps vs e = some r → (∀ x, e.lookup? x ≠ none → r.lookup? x ≠ none) ∧
      ∀ p ∈ ps, r.lookup? p.id ≠ none
  | [], [], _, _, hb => by cases hb; exact ⟨fun _ q => q, nofun⟩
  | [], _ :: _, _, _, hb | _ :: _, [], _, _, hb => by simp [bindParamList] at hb
  | p :: ps, v :: vs, e, r, hb => by
    obtain ⟨h1, h2⟩ := bound_params (ps := ps) (vs := vs) hb
    refine ⟨fun x hx => h1 x ?_, fun q hq => ?_⟩
    · rw [lookup_bind]; split <;> simp_all
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact h1 _ (by rw [lookup_eq]; nofun)
      · exact h2 q hq

private theorem sim (S : Shims ext m t) (he : OmniEval (progOf ext m) e js h c Q) : Runs m t e js h c Q := by
  induction he with
  | ret hx hw hq =>
    intro C o ks _ s _ ok
    rw [show ∀ x, tr C (.ret x) = .ret x by intro x; cases C <;> rfl]
    exact .ret (s _ ok.1 _ hx) hw hq
  | letLit _ ih =>
    intro C o ks g s a ok
    rw [show ∀ x ty l k, tr C (.letLit x ty l k) = .letLit x ty l (tr C k) by intros; cases C <;> rfl]
    exact .letLit (ih C _ ks g (s.bind _ _) a (ok.le (Nat.le_max_right ..) (Nat.le_refl _)))
  | letOp ha hv _ ih =>
    intro C o ks g s a ok
    rw [show ∀ x ty l xs k, tr C (.letOp x ty l xs k) = .letOp x ty l xs (tr C k) by intros; cases C <;> rfl]
    refine .letOp (s.args (fun x hx => ok.1.le ?_) ha) hv (ih C _ ks g (s.bind _ _) a (ok.le ?_ (Nat.le_refl _)))
    · have := le_foldl_max 0 hx; simp only [Code.maxVar]; omega
    · simp only [Code.maxVar]; omega
  | @alloc _ _ _ _ _ _ os ss _ _ _ k _ ha hs hh _ ih =>
    intro C o ks g s a ok
    rw [show ∀ x tag os ss k, tr C (.alloc x tag os ss k) = .alloc x tag os ss (tr C k) by
      intros; cases C <;> rfl]
    refine .alloc (s.args (fun x hx => ok.1.le ?_) ha) (s.scalars (fun x hx => ok.1.le ?_) hs) hh
      (ih C _ ks g (s.bind _ _) a (ok.le ?_ (Nat.le_refl _)))
    · have h1 := le_foldl_max 0 hx
      refine Nat.le_trans ?_ (Nat.le_max_left ..)
      exact Nat.le_trans (Nat.le_trans h1 (Nat.le_max_right ..)) (foldl_maxf_ge_init Prod.fst ss _)
    · exact Nat.le_trans (le_foldl_maxf Prod.fst (l := ss) _ hx) (Nat.le_max_left ..)
    · exact Nat.le_max_right ..
  | @reuse _ _ _ _ _ _ _ _ os ss _ _ _ k _ hx ha hs hh _ ih =>
    intro C o ks g s a ok
    rw [show ∀ x y tag os ss k, tr C (.reuse x y tag os ss k) = .reuse x y tag os ss (tr C k) by
      intros; cases C <;> rfl]
    refine .reuse (s _ (ok.1.le ?_) _ hx) (s.args (fun x hx => ok.1.le ?_) ha)
      (s.scalars (fun x hx => ok.1.le ?_) hs) hh (ih C _ ks g (s.bind _ _) a (ok.le ?_ (Nat.le_refl _)))
    · refine Nat.le_trans ?_ (Nat.le_max_left ..)
      exact Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)) (foldl_maxf_ge_init Prod.fst ss _)
    · have h1 := le_foldl_max 0 hx
      refine Nat.le_trans ?_ (Nat.le_max_left ..)
      exact Nat.le_trans (Nat.le_trans h1 (Nat.le_max_right ..)) (foldl_maxf_ge_init Prod.fst ss _)
    · exact Nat.le_trans (le_foldl_maxf Prod.fst (l := ss) _ hx) (Nat.le_max_left ..)
    · exact Nat.le_max_right ..
  | rcInc hx hh _ ih =>
    intro C o ks g s a ok
    rw [show ∀ x n k, tr C (.rcInc x n k) = .rcInc x n (tr C k) by intros; cases C <;> rfl]
    exact .rcInc (s _ (ok.1.le (Nat.le_max_left ..)) _ hx) hh
      (ih C o ks g s a (ok.le (Nat.le_max_right ..) (Nat.le_refl _)))
  | rcDec hx hh _ ih =>
    intro C o ks g s a ok
    rw [show ∀ x n k, tr C (.rcDec x n k) = .rcDec x n (tr C k) by intros; cases C <;> rfl]
    exact .rcDec (s _ (ok.1.le (Nat.le_max_left ..)) _ hx) hh
      (ih C o ks g s a (ok.le (Nat.le_max_right ..) (Nat.le_refl _)))
  | @callInternal _ _ _ z ty fn xs vs d ce k r q ha hd hp hc hk ihc ihk =>
    intro C o ks g s a ok
    have name : d.name = fn := by simpa using List.find?_some hd
    subst name
    have hxs : ∀ x ∈ xs, In C x := fun x hx => ok.1.le (by
      have := le_foldl_max 0 hx; simp only [Code.maxVar]; omega)
    have okk : Ok C k := ok.le (by simp only [Code.maxVar]; omega) (Nat.le_refl _)
    have plain : ∀ o, Sub C _ o → OmniEval t o ks _ (.call z ty d.name xs (tr C k)) r := fun o s =>
      .callInternal (d := runDecl d) (s.args hxs ha) ((S.decls _).trans (congrArg (Option.map runDecl) hd))
        ((runDecl_params d).symm ▸ hp) (entry S hd (bound_params hp).2 ihc)
        fun v h' hq => ihk v h' hq C _ ks g (s.bind _ _) a okk
    cases C with
    | none => exact plain o s
    | some C =>
      rcases tails_call (loopOf C.d) z ty d.name xs k with eq | ⟨rfl, fn, hl, eq⟩
      · exact (show tr (some C) _ = _ from eq) ▸ plain o s
      · obtain ⟨d', cap⟩ := C
        obtain rfl : d = d' := by
          have := g.1
          rw [show d'.name = d.name from fn.symm] at this
          exact Option.some.inj (hd.symm.trans this)
        change OmniEval t o ks _ (tails (loopOf d) (.call z ty d.name xs (.ret z))) _
        rw [show tails (loopOf d) _ = _ from eq]
        have h2 : ((loopOf d).mask.zip xs).map (·.2) = xs := List.map_snd_zip (Nat.le_of_eq hl)
        have h1 : ((loopOf d).mask.zip xs).map (·.1) = (loopOf d).mask := List.map_fst_zip (Nat.le_of_eq hl.symm)
        have hv := s.args hxs ha
        obtain ⟨len, src⟩ := bind_source hp
        refine enter_sim S (B := bound d) (avs := []) (h2.symm ▸ hv) ?_ (Nat.le_add_right ..) nofun rfl ?_ ?_
        · intro q hq; exact hxs _ (List.of_mem_zip hq).2
        · intro o' same
          exact plain o' fun x hx v hv => (same x hx).trans (s x hx v hv)
        · intro ws hw o' ids hi
          rw [h1] at hw
          refine loop_sim S (cap := cap) (e := ce) g.2 a.has hw len hi ?_ fun o₂ ks₂ hs hh =>
            (ihc (some ⟨d, cap⟩) o₂ ks₂ g hs (.nil hh) body_ok).mono ?_
          · intro x v hx
            rcases src x v hx with hm | ⟨_, hn⟩
            · exact .inl hm
            · cases hn
          · intro v h' hq
            cases hk v h' hq with
            | ret hx _ hr => rw [lookup_eq] at hx; cases hx; exact hr
  | @callExtern _ _ _ z ty fn xs vs k r q ha hd hx _ ihk =>
    intro C o ks g s a ok
    have hxs : ∀ x ∈ xs, In C x := fun x hx => ok.1.le (by
      have := le_foldl_max 0 hx; simp only [Code.maxVar]; omega)
    have okk : Ok C k := ok.le (by simp only [Code.maxVar]; omega) (Nat.le_refl _)
    have plain : OmniEval t o ks _ (.call z ty fn xs (tr C k)) r :=
      .callExtern (s.args hxs ha) ((S.decls _).trans (congrArg (Option.map runDecl) hd))
        (by rw [S.call]; exact hx) fun v h' hq => ihk v h' hq C _ ks g (s.bind _ _) a okk
    cases C with
    | none => exact plain
    | some C =>
      rcases tails_call (loopOf C.d) z ty fn xs k with eq | ⟨_, fn, _, _⟩
      · exact (show tr (some C) _ = _ from eq) ▸ plain
      · subst fn
        exact absurd (g.1.symm.trans hd) nofun
  | @cases _ _ _ x v as df _ _ _ hx hm _ ih =>
    intro C o ks g s a ok
    rw [show tr C (.cases x as df) = .cases x (trAlts C as) (trOpt C df) by cases C <;> rfl]
    obtain ⟨okx, okv, okj, okd⟩ := ok.cases
    obtain ⟨o', hm', s', ok'⟩ := cases_sim s okd okv okj hm
    exact .cases (s _ okx _ hx) hm' (ih C o' ks g s' a ok')
  | @jp _ _ _ i ps b k _ _ ih =>
    intro C o ks g s a ok
    rw [show tr C (.jp i ps b k) = .jp i ps (tr C b) (tr C k) by cases C <;> rfl]
    have hv := ok.1; have hj := ok.2
    simp only [Code.maxVar, Code.maxJp] at hv hj
    have okb : Ok C b := ⟨hv.le (by omega), hj.le (by omega)⟩
    exact .jp (ih C o _ g s (a.push (hj.le (by omega)) (.mk okb s a.has a.dom a.rel))
      ⟨hv.le (by omega), hj.le (by omega)⟩)
  | @jmp _ _ _ i xs vs ps ce cj b _ _ ha hf hb _ ih =>
    intro C o ks g s a ok
    rw [show tr C (.jmp i xs) = .jmp i xs by cases C <;> rfl]
    obtain ⟨r', hr⟩ := Option.ne_none_iff_exists'.mp (a.dom i _ hf)
    have rel := a.rel i _ r' hf hr
    have rel' := rel
    cases rel with
    | mk okb sub has dom re =>
      obtain ⟨o', hb', s'⟩ := sub.params hb
      exact .jmp (s.args (fun x hx => ok.1.le (le_foldl_max 0 hx)) ha) hr hb'
        (ih C o' _ g s' (Js.push ⟨has, dom, re⟩ ok.2 rel') okb)
  | guardTrue hg _ ih =>
    intro C o ks g s a ok
    rw [show ∀ g f r, tr C (.guard g f r) = .guard g (tr C f) (tr C r) by intros; cases C <;> rfl]
    have hv := ok.1; have hj := ok.2
    simp only [Code.maxVar, Code.maxJp] at hv hj
    exact .guardTrue (s.guard (fun x hx => hv.le (Nat.le_trans (le_foldl_max 0 hx) (Nat.le_max_left ..))) hg)
      (ih C o ks g s a ⟨hv.le (by omega), hj.le (by omega)⟩)
  | guardFalse hg _ ih =>
    intro C o ks g s a ok
    rw [show ∀ g f r, tr C (.guard g f r) = .guard g (tr C f) (tr C r) by intros; cases C <;> rfl]
    have hv := ok.1; have hj := ok.2
    simp only [Code.maxVar, Code.maxJp] at hv hj
    exact .guardFalse (s.guard (fun x hx => hv.le (Nat.le_trans (le_foldl_max 0 hx) (Nat.le_max_left ..))) hg)
      (ih C o ks g s a ⟨hv.le (by omega), hj.le (by omega)⟩)

theorem find_runDecl (m : Module) (f : String) :
    (m.decls.map runDecl).find? (·.name == f) = (m.decls.find? (·.name == f)).map runDecl := by
  rw [List.find?_map]
  congr 2; funext d
  simp only [Function.comp, runDecl]; split <;> rfl

theorem smallLoop_passSound (nat : NatShimSpec ext) (box : BoxSpec ext) :
    PassSound ext admitted (fun _ => True) runModule := by
  intro m _
  refine ⟨trivial, ?_⟩
  unfold runModule
  split
  case isFalse => exact ModRefines.refl _ _ _
  rename_i on
  have cl := fun f hf => blocked_spec (f := f) (Bool.and_eq_true_iff.mp on).2 hf
  have S : Shims ext m (progOf ext { m with decls := m.decls.map runDecl }) :=
    ⟨nat, box, rfl, fun f hf => (find_runDecl m f).trans (by rw [cl f hf]; rfl), find_runDecl m⟩
  intro fn d hd
  refine ⟨runDecl d, (find_runDecl m fn).trans (by rw [hd]; rfl), runDecl_params d, ?_⟩
  intro roots e h Q ad _ he
  have name : d.name = fn := by simpa using List.find?_some hd
  exact entry S (name ▸ hd) ad (sim S he)

theorem runModule_off (off : enabled m = false) : runModule m = m := by
  rw [runModule, off]; rfl

/-! ### Witnesses -/

open NatCountdownSpecProofs (model model_spec ref sample singleton base exampleTail)

theorem model_box : BoxSpec model := by
  intro n hn h Q
  show Q (.imm (BitVec.ofNat 64 n).toNat) h ↔ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

def example₁ : Decl := sample (Transform.NatCountdownSpec.source exampleTail)

/-- The countdown example also has the general loop shape: the natural becomes a word and the
    accumulator stays as it is. -/
theorem fires_example : runModule ref = singleton (looped example₁) ∧
    words (bound example₁) (marked example₁) =
      [{ id := 8, ty := .scalar .i64 }, { id := 1, name := "a", ty := .scalar .i64 }] := by
  refine ⟨rfl, rfl⟩

theorem example_refines : ModRefines model admitted ref (singleton (looped example₁)) :=
  fires_example.1 ▸ (smallLoop_passSound model_spec model_box ref trivial).2

/-- Entering the loop without the tag test. -/
def untested : Code :=
  .jp (loopOf example₁).j (words (bound example₁) (marked example₁)) (head example₁) <|
    .call 16 (.scalar .i64) "lean_native_rt_unbox" [0] (.jmp (loopOf example₁).j [16, 1])

/-- Without the test a big natural has no run, while the source program does. -/
theorem untested_not_modRefines : ¬ ModRefines model admitted ref (singleton untested) := by
  intro r
  obtain ⟨d, hd, _, hr⟩ := r "count" example₁ rfl
  change some (sample untested) = some d at hd
  cases hd
  let heap : Heap := { nextAddr := 1, cells := [(0, ⟨2, 0, [], []⟩)] }
  have he : OmniEval (progOf model ref) [(1, word 9), (0, .ptr 0)] [] heap
      example₁.body (fun v _ => v = word 9) :=
    base (u := .ptr 0) (v := word 9) (fun _ => Iff.rfl)
      (by rw [heapRcDec, heapRcDecAux] <;> first | rfl | decide) rfl rfl
  have bad := hr [] [(1, word 9), (0, .ptr 0)] heap _ (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Option.some_ne_none (Val.ptr 0)
    · cases List.mem_singleton.mp hp; exact Option.some_ne_none (word 9))
    (AiPccJoinProofs.obsClosed_word 9) he
  cases bad with
  | jp bad =>
    cases bad with
    | callInternal _ hf => cases hf
    | callExtern ha _ hx =>
      change some [Val.ptr 0] = _ at ha
      cases ha; exact hx

end LeanNative.Proofs.Passes.SmallLoopProofs
