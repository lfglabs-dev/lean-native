import X86Lower.Tidy
import LeanNative.Roadmap.Loop.Mach.VecProof

/-!
# Tests and masked operations

`told` goes through the code once, with the values that some vector registers have at each place, and uses them: `x &&& c != 0` is one test, and
an operation with `if x op y then t else e` is a masked operation if it changes nothing with `e`. What is then not read any more, `assign` drops.
The rules are for all operations, tests and lanes.
-/

namespace X86Lower

open LeanNative.Loop.Mach
open LeanNative.Loop (VBin CmpOp)

/-- What registers are equal to. -/
abbrev Facts := List (VR × VRhs VR)

/-- Is the value one of vector registers and constants alone? -/
def steady : VRhs VR → Bool
  | .bin .. | .sel .. | .splat _ (.imm _) => true
  | _ => false

/-- The facts that remain when the vector registers `ws` are written. -/
def calm (ws : List VR) (F : Facts) : Facts := F.filter fun p => p.1 ∉ ws ∧ ∀ w ∈ ws, (true, w) ∉ p.2.uses

def note (F : Facts) : Instr VR → Facts
  | .vset d r => (if steady r ∧ (true, d) ∉ r.uses then [(d, r)] else []) ++ calm [d] F
  | _ => F

def touched : Code VR → List VR
  | .ins (.vset d _) => [d]
  | .seq a b | .ite _ a b | .loop a _ b => touched a ++ touched b
  | _ => []

/-! ## The rules -/

/-- Does `a op e = a` hold for all `a`? -/
def neutral {k : Nat} (op : VBin) (e : BitVec k) : Bool :=
  match op with
  | .add | .sub | .or_ | .xor | .umax => decide (e = 0)
  | .and_ | .umin => decide (e = BitVec.allOnes k)
  | .mul => decide (e = 1)
  | _ => false

/-- The word in all lanes of `r`, if that is known. -/
def Facts.word (F : Facts) (k : Nat) (r : VR) : Option (BitVec k) :=
  match F.lookup r with
  | some (.splat l (.imm v)) => if l = k then some (v.setWidth k) else none
  | _ => none

/-- The two words of which `r` is the conjunction. -/
def Facts.meet (F : Facts) (k : Nat) (r : VR) : VR × VR :=
  match F.lookup r with
  | some (.bin l .and_ a b) => if l = k then (a, b) else (r, r)
  | _ => (r, r)

/-- A comparison with 0 as a test of bits. -/
def Facts.test (F : Facts) (k : Nat) (op : Test) (x y : VR) : Test × VR × VR :=
  if F.word k y = some 0 then
    match op with
    | .cmp .ne => (.overlap, F.meet k x)
    | .cmp .eq => (.disjoint, F.meet k x)
    | _ => (op, x, y)
  else (op, x, y)

/-- `u op m` with a masked operation, if `m` is a choice between a word and one that changes nothing. -/
def Facts.gated (F : Facts) (k : Nat) (op : VBin) (u m : VR) : VRhs VR :=
  match F.lookup m with
  | some (.sel l t x y a z) => if l = k ∧ (F.word k z).any (neutral op) then .gate k t x y op u a else .bin k op u m
  | _ => .bin k op u m

def Facts.vrhs (F : Facts) : VRhs VR → VRhs VR
  | .sel k op x y a b =>
    if 64 % k = 0 then
      if op = .cmp .ult ∧ a = x ∧ b = y then F.gated k .umin x y
      else if op = .cmp .ult ∧ a = y ∧ b = x then F.gated k .umax x y
      else .sel k (F.test k op x y).1 (F.test k op x y).2.1 (F.test k op x y).2.2 a b
    else .sel k op x y a b
  | .pack k op x y a =>
    if 64 % k = 0 then .pack k (F.test k op x y).1 (F.test k op x y).2.1 (F.test k op x y).2.2 a else .pack k op x y a
  | .bin k op u m => if 64 % k = 0 then F.gated k op u m else .bin k op u m
  | r => r

def Facts.instr (F : Facts) : Instr VR → Instr VR
  | .vset d r => .vset d (F.vrhs r)
  | .set d (.tally k op x y) =>
    if 64 % k = 0 then .set d (.tally k (F.test k op x y).1 (F.test k op x y).2.1 (F.test k op x y).2.2) else .set d (.tally k op x y)
  | i => i

/-- The code with the rules, and what is known after it. A loop starts with what no turn of it changes. -/
def told (F : Facts) : Code VR → Code VR × Facts
  | .skip => (.skip, F)
  | .ins i => (.ins (F.instr i), note F (F.instr i))
  | .seq a b => let a := told F a; let b := told a.2 b; (.seq a.1 b.1, b.2)
  | .ite c a b => (.ite c (told F a).1 (told F b).1, calm (touched a ++ touched b) F)
  | .loop p c b =>
    let G := calm (touched p ++ touched b) F
    let p := told G p
    (.loop p.1 c (told p.2 b).1, G)

/-! ## Proofs -/

variable {W : Nat} {rd wr : BitVec 64 → Prop} {s t : MSt W VR} {F : Facts}

def Holds (F : Facts) (s : MSt W VR) : Prop := ∀ p ∈ F, steady p.2 = true ∧ s.v p.1 = p.2.eval s

theorem steady_eval {r : VRhs VR} (hr : steady r = true) (h : ∀ d, (true, d) ∈ r.uses → t.v d = s.v d) : r.eval t = r.eval s := by
  cases r with
  | bin k op a b => simp only [VRhs.eval, h a (by simp [VRhs.uses]), h b (by simp [VRhs.uses])]
  | sel k op x y a b =>
    simp only [VRhs.eval, h a (by simp [VRhs.uses]), h b (by simp [VRhs.uses]), h x (by simp [VRhs.uses]), h y (by simp [VRhs.uses])]
  | splat k a => cases a with | imm v => rfl | reg => cases hr
  | _ => cases hr

theorem calm_holds {ws : List VR} (h : Holds F s) (e : ∀ d, d ∉ ws → t.v d = s.v d) : Holds (calm ws F) t := by
  intro p hp
  obtain ⟨hp, q⟩ := List.mem_filter.1 hp
  obtain ⟨q1, q2⟩ := of_decide_eq_true q
  obtain ⟨h1, h2⟩ := h p hp
  exact ⟨h1, (e _ q1).trans (h2.trans (steady_eval h1 fun d hd => e d fun m => q2 d m hd).symm)⟩

theorem touched_keep {c : Code VR} (h : Runs rd wr c s t) : ∀ d, d ∉ touched c → t.v d = s.v d := by
  induction h with
  | skip => intros; rfl
  | @ins i s h =>
    intro d hd
    cases i with
    | vset e r => exact upd_ne _ _ (by simpa [touched] using hd)
    | _ => rfl
  | seq _ _ ih jh => exact fun d hd => (jh d fun m => hd (List.mem_append_right _ m)).trans (ih d fun m => hd (List.mem_append_left _ m))
  | iteT _ _ ih => exact fun d hd => ih d fun m => hd (List.mem_append_left _ m)
  | iteF _ _ ih => exact fun d hd => ih d fun m => hd (List.mem_append_right _ m)
  | stop _ _ ih => exact fun d hd => ih d fun m => hd (List.mem_append_left _ m)
  | next _ _ _ _ ih jh kh =>
    exact fun d hd => (kh d hd).trans ((jh d fun m => hd (List.mem_append_right _ m)).trans (ih d fun m => hd (List.mem_append_left _ m)))

theorem lookup_holds (h : Holds F s) {d : VR} {r : VRhs VR} (e : F.lookup d = some r) : s.v d = r.eval s := by
  induction F with
  | nil => cases e
  | cons p F ih =>
    rw [List.lookup_cons] at e
    split at e
    · rename_i q
      cases e
      rw [beq_iff_eq.1 q]
      exact (h p (.head _)).2
    · exact ih (fun q m => h q (.tail _ m)) e

theorem word_lane (h : Holds F s) {k i : Nat} {r : VR} {v : BitVec k} (e : F.word k r = some v) (fits_lane : (i + 1) * k ≤ W) :
    laneAt k (s.v r) i = v := by
  unfold Facts.word at e
  split at e
  · rename_i l u q
    split at e
    · subst l
      cases e
      rw [lookup_holds h q]
      exact laneAt_vec _ fits_lane
    · cases e
  · cases e

theorem meet_lane (h : Holds F s) {k i : Nat} {r : VR} (fits_lane : (i + 1) * k ≤ W) :
    laneAt k (s.v (F.meet k r).1) i &&& laneAt k (s.v (F.meet k r).2) i = laneAt k (s.v r) i := by
  unfold Facts.meet
  split
  · rename_i l a b q
    split
    · subst l
      rw [lookup_holds h q]
      exact (laneAt_vec (fun i => laneAt k (s.v a) i &&& laneAt k (s.v b) i) fits_lane).symm
    · exact BitVec.and_self
  · exact BitVec.and_self

theorem test_lane (h : Holds F s) {k i : Nat} {op : Test} {x y : VR} (fits_lane : (i + 1) * k ≤ W) :
    let t := F.test k op x y
    t.1.eval (laneAt k (s.v t.2.1) i) (laneAt k (s.v t.2.2) i) = op.eval (laneAt k (s.v x) i) (laneAt k (s.v y) i) := by
  unfold Facts.test
  split
  · rename_i e
    have z := word_lane h e fits_lane
    split
    · exact (congrArg (· != 0) (meet_lane h fits_lane)).trans (by rw [z]; rfl)
    · exact (congrArg (· == 0) (meet_lane h fits_lane)).trans (by rw [z]; rfl)
    · rfl
  · rfl

theorem neutral_eval {k : Nat} {op : VBin} {e : BitVec k} (h : neutral op e = true) (a : BitVec k) : op.eval a e = a := by
  cases op <;> first | (cases h; done) | skip
  all_goals (simp only [neutral, decide_eq_true_eq] at h; subst h)
  · exact BitVec.add_zero a
  · exact BitVec.sub_zero a
  · exact BitVec.mul_one a
  · exact BitVec.and_allOnes
  · exact BitVec.or_zero
  · exact BitVec.xor_zero
  · show (if _ then _ else _) = _
    split
    · rfl
    · rename_i q
      refine BitVec.eq_of_toNat_eq ?_
      have := a.isLt
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_allOnes] at q ⊢
      omega
  · show (if _ then _ else _) = _
    split
    · rename_i q
      simp [BitVec.ult] at q
    · rfl

theorem whole {k : Nat} (hW : W % 64 = 0) (hk : 64 % k = 0) : W / k * k = W :=
  Nat.div_mul_cancel (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hk) (Nat.dvd_of_mod_eq_zero hW))

theorem fits_lane {k i : Nat} (w : W / k * k = W) (hi : i < W / k) : (i + 1) * k ≤ W :=
  Nat.le_trans (Nat.mul_le_mul_right k hi) (Nat.le_of_eq w)

theorem sel_vec {k : Nat} (w : W / k * k = W) (op : Test) (x y a b : VR) : (VRhs.sel k op x y a b).eval s = vec k fun i =>
    if op.eval (laneAt k (s.v x) i) (laneAt k (s.v y) i) then laneAt k (s.v a) i else laneAt k (s.v b) i := by
  refine lanes_ext w fun i hi => ?_
  have f := fits_lane w hi
  rw [laneAt_vec _ f, VRhs.eval, blend_lane f _ _ _ (laneAt_vec _ f)]

theorem gated_eval (h : Holds F s) {k : Nat} (w : W / k * k = W) (op : VBin) (u m : VR) :
    (F.gated k op u m).eval s = (VRhs.bin k op u m).eval s := by
  unfold Facts.gated
  split
  · rename_i l t x y a z q
    split
    · rename_i c
      obtain ⟨rfl, c⟩ := c
      obtain ⟨e, he, hn⟩ := Option.any_eq_true _ _ |>.1 c
      have hm := (lookup_holds h q).trans (sel_vec w ..)
      simp only [VRhs.eval]
      refine vec_congr w fun i hi => ?_
      rw [hm, laneAt_vec _ (fits_lane w hi), word_lane h he (fits_lane w hi)]
      split
      · rfl
      · exact (neutral_eval hn _).symm
    · rfl
  · rfl

theorem masks (h : Holds F s) {k : Nat} (w : W / k * k = W) (op : Test) (x y : VR) :
    let t := F.test k op x y
    (vec k fun i => mask k (t.1.eval (laneAt k (s.v t.2.1) i) (laneAt k (s.v t.2.2) i)) : BitVec W) =
      vec k fun i => mask k (op.eval (laneAt k (s.v x) i) (laneAt k (s.v y) i)) :=
  vec_congr w fun _ hi => congrArg (mask k) (test_lane h (fits_lane w hi))

theorem vrhs_eval (h : Holds F s) (hW : W % 64 = 0) (r : VRhs VR) : (F.vrhs r).eval s = r.eval s := by
  unfold Facts.vrhs
  split
  · rename_i k op x y a b
    split
    · rename_i hk
      have w := whole hW hk
      split
      · rename_i c
        obtain ⟨rfl, rfl, rfl⟩ := c
        rw [gated_eval h w, sel_vec w]; rfl
      · split
        · rename_i c
          obtain ⟨rfl, rfl, rfl⟩ := c
          rw [gated_eval h w, sel_vec w]; rfl
        · have e := masks h w op x y
          simp only [VRhs.eval] at e ⊢
          rw [e]
    · rfl
  · split
    · rename_i k op x y a hk
      have e := masks h (whole hW hk) op x y
      simp only [VRhs.eval] at e ⊢
      rw [e]
    · rfl
  · split
    · rename_i hk
      exact gated_eval h (whole hW hk) ..
    · rfl
  · rfl

theorem instr_exec (h : Holds F s) (hW : W % 64 = 0) (i : Instr VR) : (F.instr i).exec s = i.exec s := by
  unfold Facts.instr
  split
  · rename_i d r
    exact congrArg (fun v => ({ s with v := upd s.v d v } : MSt W VR)) (vrhs_eval h hW r)
  · split
    · rename_i d k op x y hk
      have e := masks h (whole hW hk) op x y
      simp only [Instr.exec, Rhs.eval] at e ⊢
      rw [e]
    · rfl
  · rfl

theorem instr_ok {i : Instr VR} (h : i.Ok rd wr s) : (F.instr i).Ok rd wr s := by
  unfold Facts.instr
  split
  · rename_i d r
    show (F.vrhs r).Ok rd wr s
    unfold Facts.vrhs
    have g : ∀ k op u m, (F.gated k op u m).Ok rd wr s := fun k op u m => by
      unfold Facts.gated
      split
      · split <;> trivial
      · trivial
    split
    · split
      · split
        · exact g ..
        · split
          · exact g ..
          · trivial
      · trivial
    · split <;> trivial
    · split
      · exact g ..
      · trivial
    · exact h
  · split <;> trivial
  · exact h

theorem holds_v (h : Holds F s) (e : t.v = s.v) : Holds F t := fun p hp =>
  ⟨(h p hp).1, e ▸ (h p hp).2.trans (steady_eval (t := t) (h p hp).1 fun _ _ => by rw [e]).symm⟩

theorem note_holds (h : Holds F s) (i : Instr VR) : Holds (note F i) (i.exec s) := by
  cases i with
  | vset d r =>
    have k : Holds (calm [d] F) ((Instr.vset d r).exec s) := calm_holds h fun e he => upd_ne _ _ (by simpa using he)
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · split at hp
      · rename_i c
        cases List.mem_singleton.1 hp
        refine ⟨c.1, (upd_same _ _ _).trans (steady_eval c.1 fun e he => upd_ne _ _ ?_).symm⟩
        rintro rfl
        exact c.2 he
      · cases hp
    · exact k p hp
  | _ => exact holds_v h rfl

theorem calm_again {ws : List VR} (h : Holds (calm ws F) s) (e : ∀ d, d ∉ ws → t.v d = s.v d) : Holds (calm ws F) t := by
  intro p hp
  obtain ⟨q1, q2⟩ := of_decide_eq_true (List.mem_filter.1 hp).2
  obtain ⟨h1, h2⟩ := h p hp
  exact ⟨h1, (e _ q1).trans (h2.trans (steady_eval h1 fun d hd => e d fun m => q2 d m hd).symm)⟩

theorem loop_runs {p b p' b' : Code VR} {c : Cond VR} {G H : Facts}
    (hp : ∀ {s t : MSt W VR}, Runs rd wr p s t → Holds G s → Runs rd wr p' s t ∧ Holds H t)
    (hb : ∀ {s t : MSt W VR}, Runs rd wr b s t → Holds H s → Runs rd wr b' s t)
    (hG : ∀ {s t : MSt W VR}, Holds G s → (∀ d, d ∉ touched p ++ touched b → t.v d = s.v d) → Holds G t)
    (h : Runs rd wr (.loop p c b) s t) (g : Holds G s) : Runs rd wr (.loop p' c b') s t := by
  generalize e : Code.loop p c b = l at h
  induction h with
  | stop h hc => cases e; exact .stop (hp h g).1 hc
  | next h hc h' _ _ _ ih =>
    cases e
    have ⟨x, k⟩ := hp h g
    refine .next x hc (hb h' k) (ih (hG g fun d hd => ?_) rfl)
    exact (touched_keep h' d fun m => hd (List.mem_append_right _ m)).trans (touched_keep h d fun m => hd (List.mem_append_left _ m))
  | _ => cases e

/-- The rewritten code does the same, and what is known after it is true. -/
theorem told_runs (hW : W % 64 = 0) (c : Code VR) : ∀ {F : Facts} {s t : MSt W VR}, Runs rd wr c s t → Holds F s →
    Runs rd wr (told F c).1 s t ∧ Holds (told F c).2 t := by
  induction c with
  | skip => intro F s t h f; cases h; exact ⟨.skip, f⟩
  | ins i =>
    intro F s t h f
    cases h with
    | ins ok =>
      have e := instr_exec f hW i
      exact ⟨e ▸ .ins (instr_ok ok), e ▸ note_holds f _⟩
  | seq a b iha ihb =>
    intro F s t h f
    cases h with
    | seq h h' =>
      have ⟨x, f⟩ := iha h f
      have ⟨y, f⟩ := ihb h' f
      exact ⟨.seq x y, f⟩
  | ite c a b iha ihb =>
    intro F s t h f
    refine ⟨?_, calm_holds f (touched_keep h)⟩
    cases h with
    | iteT hc h => exact .iteT hc (iha h f).1
    | iteF hc h => exact .iteF hc (ihb h f).1
  | loop p c b ihp ihb =>
    intro F s t h f
    refine ⟨?_, calm_holds f (touched_keep h)⟩
    have g := calm_holds (ws := touched p ++ touched b) f (fun _ _ => rfl)
    show Runs rd wr (.loop (told (calm (touched p ++ touched b) F) p).1 c (told (told (calm (touched p ++ touched b) F) p).2 b).1) s t
    exact loop_runs (fun h g => ihp h g) (fun h g => (ihb h g).1) (fun h => calm_again h) h g

/-- `told` for vectors of a whole number of 64-bit words. -/
def sharp (W : Nat) (c : Code VR) : Code VR := if W % 64 = 0 then (told [] c).1 else c

theorem sharp_runs {c : Code VR} (h : Runs rd wr c s t) : Runs rd wr (sharp W c) s t := by
  unfold sharp
  split
  · rename_i hW
    exact (told_runs hW c h fun _ m => (List.not_mem_nil m).elim).1
  · exact h

end X86Lower
