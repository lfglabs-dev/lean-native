import LeanNative.Proofs.Par.Fold.Affine
import LeanNative.Proofs.Par.Red

/-! # The joining law, once for the whole family

`Fold.join_law`: for every accepted fold `F`, every state `s` below `m` and every list of bytes, the fold from
`s` is `joinV s r L`, where `r` is the fold of the same bytes from the zero state and `L` their number.
Only `Fold.ok` is used: the rows that `S.row` derives and the check `N * N = 0`, or that the step is a reduction. -/

namespace ThreadRules

/-- `Σ_{j < d} f j`, as `Fold.square0` writes it. -/
abbrev sg (d : Nat) (f : Nat → Nat) : Nat := ((List.range d).map f).sum

theorem sg_succ (d : Nat) (f : Nat → Nat) : sg (d + 1) f = sg d f + f d := by simp [sg, List.range_succ]

theorem sg_congr {m : Nat} : ∀ {d : Nat} {f g : Nat → Nat}, (∀ j < d, f j % m = g j % m) → sg d f % m = sg d g % m
  | 0, _, _, _ => rfl
  | d + 1, f, g, h => by
    rw [sg_succ, sg_succ]; exact mod_add_congr (sg_congr fun j hj => h j (by omega)) (h d (by omega))

theorem sg_add (f g : Nat → Nat) : ∀ d, sg d (fun j => f j + g j) = sg d f + sg d g
  | 0 => rfl
  | d + 1 => by rw [sg_succ, sg_succ, sg_succ, sg_add f g d]; omega

theorem sg_mul (k : Nat) (f : Nat → Nat) : ∀ d, sg d (fun j => k * f j) = k * sg d f
  | 0 => rfl
  | d + 1 => by rw [sg_succ, sg_succ, sg_mul k f d, Nat.mul_add]

theorem sg_zero : ∀ d, sg d (fun _ => 0) = 0
  | 0 => rfl
  | d + 1 => by rw [sg_succ, sg_zero d]

theorem sg_swap (f : Nat → Nat → Nat) (e : Nat) : ∀ d, sg d (fun i => sg e (f i)) = sg e (fun j => sg d (fun i => f i j))
  | 0 => by rw [show (fun j => sg 0 (fun i => f i j)) = fun _ => 0 from rfl, sg_zero]; rfl
  | d + 1 => by
    rw [sg_succ, sg_swap f e d, ← sg_add]; congr 1; funext j; rw [sg_succ]

theorem lin_eq_sg : ∀ {d : Nat} {a s : List Nat}, a.length = d → s.length = d → lin a s = sg d (fun j => a.getD j 0 * s.getD j 0)
  | 0, [], [], _, _ => rfl
  | d + 1, a :: as, s :: ss, h, h' => by
    simp only [sg, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, lin]
    rw [lin_eq_sg (d := d) (a := as) (s := ss) (by simpa using h) (by simpa using h')]
    rfl

/-! ## The law for any affine step with `N * N = 0` -/

/-- States of `d` components below `m`. -/
structure Below (d m : Nat) (s : List Nat) : Prop where
  len : s.length = d
  lt : ∀ i, s.getD i 0 < m

theorem Below.ext {d m s t} (h : Below d m s) (h' : Below d m t) (e : ∀ i < d, s.getD i 0 = t.getD i 0) : s = t := by
  apply List.ext_getElem (h.len.trans h'.len.symm)
  intro i h1 h2
  have := e i (h.len ▸ h1)
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

theorem below_zero {d m : Nat} (hm : 0 < m) : Below d m (List.replicate d 0) :=
  ⟨by simp, fun i => by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simpa⟩

theorem zero_getD (d i : Nat) : (List.replicate d 0).getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp

/-- `f` is the step `s ↦ s + N s + c(x)`. -/
structure Affine {β : Type} (d m : Nat) (N : Nat → Nat → Nat) (good : β → Prop) (f : List Nat → β → List Nat) (c : β → Nat → Nat) : Prop where
  below : ∀ {s x}, Below d m s → good x → Below d m (f s x)
  step : ∀ {s x i}, Below d m s → good x → i < d →
    (f s x).getD i 0 % m = (s.getD i 0 + sg d (fun j => N i j * s.getD j 0) + c x i) % m

theorem Affine.below_fold {β d m N good f c} (h : @Affine β d m N good f c) :
    ∀ {xs : List β} {s}, Below d m s → (∀ x ∈ xs, good x) → Below d m (xs.foldl f s)
  | [], _, hs, _ => hs
  | x :: xs, s, hs, hx => h.below_fold (xs := xs) (h.below hs (hx x (by simp))) (fun y hy => hx y (by simp [hy]))

theorem Affine.law {β d m N good f c} (h : @Affine β d m N good f c) (hm : 0 < m)
    (hN : ∀ i < d, ∀ j < d, sg d (fun k => N i k * N k j) % m = 0) {s : List Nat} (hs : Below d m s) (xs : List β) :
    (∀ x ∈ xs, good x) → ∀ i < d,
    (xs.foldl f s).getD i 0 % m =
      (s.getD i 0 + (xs.foldl f (List.replicate d 0)).getD i 0 + xs.length * sg d (fun j => N i j * s.getD j 0)) % m := by
  -- `N (N s) = 0`
  have nn : ∀ i < d, sg d (fun j => N i j * sg d (fun k => N j k * s.getD k 0)) % m = 0 := by
    intro i hi
    have e : sg d (fun j => N i j * sg d (fun k => N j k * s.getD k 0)) = sg d (fun k => s.getD k 0 * sg d (fun j => N i j * N j k)) := by
      simp only [← sg_mul]
      rw [sg_swap]
      simp only [sg]; congr 1; apply List.map_congr_left; intro k _; congr 1; apply List.map_congr_left; intro j _; grind
    rw [e, sg_congr (g := fun _ => 0), sg_zero, Nat.zero_mod]
    intro k hk
    rw [Nat.mul_mod, hN i hi k hk, Nat.mul_zero]
  have := List.reverse_reverse xs
  generalize xs.reverse = ys at this
  subst this
  induction ys with
  | nil => intro _ i hi; simp only [List.reverse_nil, List.foldl_nil, zero_getD, List.length_nil, Nat.zero_mul, Nat.add_zero]
  | cons x ys ih =>
    intro hg i hi
    simp only [List.reverse_cons, List.mem_append, List.mem_singleton] at hg
    have hy := fun y hy => hg y (.inl hy)
    have hx := hg x (.inr rfl)
    have ih := ih hy
    have b1 := h.below_fold hs hy
    have b0 := h.below_fold (below_zero (d := d) hm) hy
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_cons, List.length_nil]
    generalize ys.reverse.foldl f s = t at *
    generalize ys.reverse.foldl f (List.replicate d 0) = r at *
    generalize ys.reverse.length = L at *
    have k : sg d (fun j => N i j * t.getD j 0) % m =
        (sg d (fun j => N i j * s.getD j 0) + sg d (fun j => N i j * r.getD j 0)) % m := by
      rw [sg_congr (g := fun j => (N i j * s.getD j 0 + N i j * r.getD j 0) + L * (N i j * sg d (fun k => N j k * s.getD k 0))),
        sg_add, sg_add, sg_mul]
      · conv => rhs; rw [← Nat.add_zero (_ + _)]
        exact mod_add_congr rfl (by rw [Nat.mul_mod, nn i hi]; simp)
      · intro j hj
        rw [mod_mul_congr rfl (ih j hj)]
        congr 1; grind
    rw [h.step b1 hx hi, mod_add_congr (mod_add_congr (ih i hi) k) rfl]
    have := mod_add_congr (a := s.getD i 0 + (L + 1) * sg d (fun j => N i j * s.getD j 0)) rfl (h.step b0 hx hi)
    rw [show s.getD i 0 + (f r x).getD i 0 + (L + (0 + 1)) * sg d (fun j => N i j * s.getD j 0) =
      s.getD i 0 + (L + 1) * sg d (fun j => N i j * s.getD j 0) + (f r x).getD i 0 by grind, this]
    congr 1; grind

/-- Values stay inside their word. -/
theorem S.val_lt {ws : List W} {bo : Bool} {s : List Nat} {x : Nat} (hx : x ≤ 255) (hw : ∀ i < ws.length, s.getD i 0 < (ws.getD i .w8).card) :
    ∀ e : S, e.typed ws bo = true → e.val s x < (e.width ws).card := by
  intro e
  induction e with
  | comp i => intro h; exact hw i (by simpa [S.typed] using h)
  | byte => intro _; simp only [S.val, S.width, W.card, W.bits]; omega
  | lit w n => intro _; exact Nat.mod_lt _ w.card_pos
  | cast w a _ => intro _; exact Nat.mod_lt _ w.card_pos
  | bin w op a b iha ihb =>
    intro h
    simp only [S.typed, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨wa, wb⟩, ta⟩, tb⟩, _⟩ := h
    have ha := iha ta; have hb := ihb tb
    rw [wa] at ha; rw [wb] at hb
    simp only [S.val, S.width]
    cases op <;> simp only [WOp.val]
    case add | sub | mul | shl => exact Nat.mod_lt _ w.card_pos
    case div => exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
    case mod => exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
    case and => exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    case or => exact Nat.or_lt_two_pow ha hb
    case xor => exact Nat.xor_lt_two_pow ha hb
    case shr => rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha

/-! ## The folds that the compiler accepts -/

namespace Fold

/-- The source's step on the list of components. -/
def stepV (F : Fold) (s : List Nat) (x : Nat) : List Nat := F.steps.map (·.val s x)

/-- `Nᵢⱼ`. -/
def N (F : Fold) (i j : Nat) : Nat := (F.nil.getD i []).getD j 0

/-- The join on lists of components: `s` before the chunk, `r` the chunk from the zero state, `L` its length. -/
def joinV (F : Fold) (s r : List Nat) (L : Nat) : List Nat :=
  match F.red? with
  | some (o, _) => [(o.eval (UInt64.ofNat (s.getD 0 0)) (UInt64.ofNat (r.getD 0 0))).toNat]
  | none => (List.range F.dim).map fun i => (s.getD i 0 + r.getD i 0 + L * sg F.dim (fun j => F.N i j * s.getD j 0)) % F.m

theorem getD_map_range {α} (f : Nat → α) (z : α) {i d : Nat} (h : i < d) : ((List.range d).map f).getD i z = f i := by
  simp [List.getD_eq_getElem?_getD, h]

/-- What the joining law of a matrix needs. -/
structure Mat (F : Fold) : Prop where
  m32 : F.m ≤ 2 ^ 32
  rows : F.rows.isSome = true
  square : F.square0 = true

/-- What `Fold.ok` gives, as propositions. -/
structure Ok (F : Fold) : Prop where
  dim1 : 1 ≤ F.dim
  dim3 : F.dim ≤ 3
  seeds : F.seeds.length = F.dim
  widths : F.widths.length = F.dim
  m2 : 2 ≤ F.m
  radix : F.m ≤ 2 ^ F.radix
  seedLt : ∀ s ∈ F.seeds, s < F.m
  typed : ∀ e ∈ F.steps, e.typed F.widths true = true
  finish : F.finish.typed F.widths false = true
  reduced : ∀ e ∈ F.steps, e.bound F.top < F.m
  mat : F.red? = none → F.Mat
  stepW : ∀ i < F.dim, (F.steps.getD i .byte).width F.widths = F.widths.getD i .w8
  mW : ∀ w ∈ F.widths, F.m ≤ w.card

theorem mem_zip_fst {α β} : ∀ {l : List α} {l' : List β}, l.length = l'.length → ∀ a ∈ l, ∃ b, (a, b) ∈ l.zip l'
  | [], _, _, _, h => by simp at h
  | a :: l, b :: l', hl, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨b, by simp⟩
    · obtain ⟨c, hc⟩ := mem_zip_fst (l' := l') (by simpa using hl) x h
      exact ⟨c, by simp [hc]⟩

theorem ok_iff {F : Fold} (h : F.ok = true) : F.Ok := by
  simp only [ok, shapeOk, reduced, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, g⟩, s⟩, w⟩, z⟩, i⟩, j⟩, k⟩ := h
  refine ⟨a, b, d, c, e, g, s, fun e he => ?_, i, j, fun hn => ?_, fun i hi => ?_, w⟩
  · obtain ⟨w, hw⟩ := mem_zip_fst (l := F.steps) (l' := F.widths) (by rw [c]; rfl) e he
    exact (z _ hw).2
  · simp only [hn, Option.isSome_none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at k
    exact ⟨k.1.1, k.1.2, k.2⟩
  · have h1 : i < F.steps.length := hi
    have h2 : i < F.widths.length := by omega
    have := (z (F.steps[i], F.widths[i]) (by rw [List.mem_iff_getElem]; exact ⟨i, by rw [List.length_zip]; omega, by simp⟩)).1
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this

variable {F : Fold}

theorem Below.small {d x : Nat} {s : List Nat} (h : Below d F.m s) (hx : x ≤ 255) : Small F.top s x :=
  ⟨fun i => by have := h.lt i; unfold top; omega, hx⟩

theorem mapM_getD {α β} (f : α → Option β) : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    r.length = l.length ∧ ∀ i, (h : i < l.length) → ∃ b, f l[i] = some b ∧ r[i]? = some b
  | [], r, h => by simp at h; subst h; exact ⟨rfl, fun i h => by simp at h⟩
  | a :: l, r, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_getD f hbs
    refine ⟨by simp [h1], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨b, hb, rfl⟩
    | succ i => simpa using h2 i (by simpa using hi)

/-- The derived matrix: its rows have the right length, and they describe the step. -/
theorem Ok.rows_eq (h : F.Ok) (hn : F.red? = none) : ∃ A, F.rows = some A ∧ ∀ i, (hi : i < F.dim) →
    (A.getD i []).length = F.dim ∧ ∀ {s x}, Below F.dim F.m s → x ≤ 255 →
      (F.steps[i]'hi).val s x % F.m = (lin (A.getD i []) s + (F.steps[i]'hi).val (List.replicate F.dim 0) x) % F.m := by
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (h.mat hn).rows
  refine ⟨A, hA, fun i hi => ?_⟩
  obtain ⟨_, h2⟩ := mapM_getD _ hA
  obtain ⟨b, hb, hr⟩ := h2 i hi
  have e : A.getD i [] = b := by simp [List.getD_eq_getElem?_getD, hr]
  rw [e]
  have t := h.typed _ (List.getElem_mem hi)
  constructor
  · exact (S.row_sound (d := F.dim) (m := F.m) (s := List.replicate F.dim 0) (x := 0) (by simp)
      (Below.small (below_zero (by have := h.m2; omega)) (by omega)) _ t hb).1
  · intro s x hs hx
    exact (S.row_sound (d := F.dim) hs.len (Below.small hs hx) _ t hb).2

/-- `s + N s = A s`. -/
theorem N_row {A : List (List Nat)} (hA : F.rows = some A) (hm : 0 < F.m) {i : Nat} (hi : i < F.dim)
    (hl : (A.getD i []).length = F.dim) {s : List Nat} (hs : s.length = F.dim) :
    (s.getD i 0 + sg F.dim (fun j => F.N i j * s.getD j 0)) % F.m = lin (A.getD i []) s % F.m := by
  have n : ∀ j < F.dim, F.N i j = if i = j then ((A.getD i []).getD j 0 + (F.m - 1)) % F.m else (A.getD i []).getD j 0 := by
    intro j hj
    simp only [N, nil, hA, Option.getD_some]
    rw [getD_map_range _ _ hi, getD_map_range _ _ hj]; rfl
  rw [lin_eq_sg hl hs]
  have pick : ∀ d (g : Nat → Nat), sg d (fun j => if i = j then g j else 0) = if i < d then g i else 0 := by
    intro d g
    induction d with
    | zero => rfl
    | succ d ih => rw [sg_succ, ih]; by_cases h1 : i = d
                   · subst h1; simp
                   · by_cases h2 : i < d
                     · simp [h1, h2, show i < d + 1 by omega]
                     · simp [h1, h2, show ¬ i < d + 1 by omega]
  have e : s.getD i 0 = sg F.dim (fun j => if i = j then s.getD j 0 else 0) := by rw [pick, ite_eq_left hi]
  rw [e, ← sg_add]
  apply sg_congr
  intro j hj
  rw [n j hj]
  by_cases h1 : i = j
  · subst h1
    simp only [↓reduceIte]
    rw [mod_add_congr rfl (mod_mul_congr (Nat.mod_mod _ _) rfl)]
    have : s.getD i 0 + ((A.getD i []).getD i 0 + (F.m - 1)) * s.getD i 0 = (A.getD i []).getD i 0 * s.getD i 0 + s.getD i 0 * F.m := by
      obtain ⟨k, hk⟩ : ∃ k, F.m = k + 1 := ⟨F.m - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]; grind
    rw [this, Nat.add_mul_mod_self_right]
  · simp [h1]

theorem Ok.below_step (h : F.Ok) {s : List Nat} {x : Nat} (hs : Below F.dim F.m s) (hx : x ≤ 255) : Below F.dim F.m (F.stepV s x) := by
  refine ⟨by simp [stepV, dim], fun i => ?_⟩
  simp only [stepV, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hi : F.steps[i]? with
  | none => have := h.m2; simp; omega
  | some e =>
    have := List.mem_of_getElem? hi
    exact Nat.lt_of_le_of_lt (S.val_le (Below.small hs hx) e (h.typed e this)) (h.reduced e this)

theorem Ok.affine (h : F.Ok) (hn : F.red? = none) : Affine F.dim F.m F.N (fun x : Nat => x ≤ 255) F.stepV
    (fun x i => (F.steps.getD i .byte).val (List.replicate F.dim 0) x) := by
  obtain ⟨A, hA, hr⟩ := h.rows_eq hn
  have hm : 0 < F.m := by have := h.m2; omega
  refine ⟨h.below_step, fun {s x i} hs hx hi => ?_⟩
  · have hi' : i < F.steps.length := hi
    have e1 : (F.stepV s x).getD i 0 = (F.steps[i]'hi').val s x := by simp [stepV, List.getD_eq_getElem?_getD, hi']
    have e2 : F.steps.getD i .byte = F.steps[i]'hi' := by simp [List.getD_eq_getElem?_getD, hi']
    rw [e1, e2]; refine ((hr i hi).2 hs hx).trans ?_
    exact mod_add_congr (N_row hA hm hi (hr i hi).1 hs.len).symm rfl

theorem Ok.N_square (h : F.Ok) (hn : F.red? = none) : ∀ i < F.dim, ∀ j < F.dim, sg F.dim (fun k => F.N i k * F.N k j) % F.m = 0 := by
  intro i hi j hj
  have := (h.mat hn).square
  simp only [square0, List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact this i hi j hj

theorem Ok.below_run (h : F.Ok) {s : List Nat} (hs : Below F.dim F.m s) {xs : List Nat} (hx : ∀ x ∈ xs, x ≤ 255) :
    Below F.dim F.m (xs.foldl F.stepV s) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih => exact ih (h.below_step hs (hx x (by simp))) fun y hy => hx y (by simp [hy])

/-! ### Reductions -/

/-- What `red?` says about the fold. -/
theorem red_some {o : Red} {e : S} (h : F.red? = some (o, e)) :
    F.widths = [.w64] ∧ F.m = 2 ^ 64 ∧ e.free = true ∧ ∃ op, WOp.red? op = some o ∧ F.steps = [.bin .w64 op (.comp 0) e] := by
  unfold red? at h
  split at h
  · next hw hs =>
    split at h
    · next c =>
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨o', ho, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact ⟨hw, c.2, c.1, _, ho, hs⟩
    · cases h
  · cases h

theorem red_dim {o : Red} {e : S} (h : F.red? = some (o, e)) : F.dim = 1 := by
  obtain ⟨_, _, _, _, _, hs⟩ := red_some h; simp [dim, hs]

/-- The operation of the words is that of the numbers. -/
theorem red_val {op : WOp} {o : Red} (h : WOp.red? op = some o) (a b : UInt64) :
    (o.eval a b).toNat = op.val .w64 a.toNat b.toNat := by
  cases op <;> simp only [WOp.red?, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact UInt64.toNat_add a b
  · exact UInt64.toNat_or a b
  · exact UInt64.toNat_xor a b

/-- The state of a reduction is one word. -/
theorem red_state {o : Red} {e : S} (h : F.red? = some (o, e)) {s : List Nat} (hs : Below F.dim F.m s) :
    s = [(UInt64.ofNat (s.getD 0 0)).toNat] := by
  have l := hs.len
  have b := hs.lt 0
  rw [red_dim h] at l
  rw [(red_some h).2.1] at b
  match s, l with
  | [a], _ => simp only [List.getD_cons_zero] at *; rw [UInt64.toNat_ofNat_of_lt' b]

/-- A turn joins the term of the byte to the state. -/
theorem red_step (h : F.Ok) {o : Red} {e : S} (hr : F.red? = some (o, e)) (u : UInt64) {x : Nat} (hx : x ≤ 255) :
    F.stepV [u.toNat] x = [(o.eval u (UInt64.ofNat (e.val [0] x))).toNat] := by
  obtain ⟨_, hm, hf, op, ho, hs⟩ := red_some hr
  have t := h.typed _ (by rw [hs]; exact List.mem_singleton.mpr rfl)
  simp only [S.typed, Bool.and_eq_true] at t
  have small : Small F.top [0] x := ⟨fun i => by cases i <;> simp, hx⟩
  have b : e.val [0] x < 2 ^ 64 := by
    have w : e.width F.widths = .w64 := by simpa using t.1.1.1.2
    have := S.val_lt (s := [0]) hx (ws := F.widths) (bo := true) (fun i _ => by
      rw [show ([0] : List Nat).getD i 0 = 0 by cases i <;> simp]; exact W.card_pos _) e t.1.2
    rwa [w] at this
  rw [red_val ho, UInt64.toNat_ofNat_of_lt' b, stepV, hs]
  simp only [List.map_cons, List.map_nil, S.val, List.getD_cons_zero, S.val_free (s := [u.toNat]) (s' := [0]) e hf]

theorem red_fold (h : F.Ok) {o : Red} {e : S} (hr : F.red? = some (o, e)) : ∀ {xs : List Nat} (u : UInt64), (∀ x ∈ xs, x ≤ 255) →
    xs.foldl F.stepV [u.toNat] = [(xs.foldl (fun u x => o.eval u (UInt64.ofNat (e.val [0] x))) u).toNat]
  | [], _, _ => rfl
  | x :: xs, u, hx => by
    rw [List.foldl_cons, red_step h hr u (hx x (by simp))]
    exact red_fold h hr _ fun y hy => hx y (by simp [hy])

theorem red_shift (o : Red) (g : Nat → UInt64) (u : UInt64) : ∀ (xs : List Nat) (v : UInt64),
    xs.foldl (fun u x => o.eval u (g x)) (o.eval u v) = o.eval u (xs.foldl (fun u x => o.eval u (g x)) v)
  | [], _ => rfl
  | x :: xs, v => by rw [List.foldl_cons, List.foldl_cons, Red.assoc]; exact red_shift o g u xs _

/-- The joining law of a reduction. -/
theorem red_law (h : F.Ok) {o : Red} {e : S} (hr : F.red? = some (o, e)) {s : List Nat} (hs : Below F.dim F.m s) {xs : List Nat}
    (hx : ∀ x ∈ xs, x ≤ 255) :
    xs.foldl F.stepV s = F.joinV s (xs.foldl F.stepV (List.replicate F.dim 0)) xs.length := by
  have z : List.replicate F.dim 0 = [(0 : UInt64).toNat] := by rw [red_dim hr]; rfl
  have k := red_shift o (fun x => UInt64.ofNat (e.val [0] x)) (UInt64.ofNat (s.getD 0 0)) xs 0
  rw [Red.zero_right] at k
  simp only [joinV, hr]
  rw [z, red_fold h hr 0 hx, List.getD_cons_zero, UInt64.ofNat_toNat, ← k]
  conv => lhs; rw [red_state hr hs]
  exact red_fold h hr _ hx

theorem below_joinV (hn : F.red? = none) (hm : 0 < F.m) (s r : List Nat) (L : Nat) : Below F.dim F.m (F.joinV s r L) :=
  ⟨by simp [joinV, hn], fun i => by
    simp only [joinV, hn, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (List.range F.dim)[i]? with
    | none => simpa
    | some _ => exact Nat.mod_lt _ hm⟩

/-- **The joining law.** -/
theorem join_law (h : F.ok = true) {s : List Nat} (hs : Below F.dim F.m s) {xs : List Nat} (hx : ∀ x ∈ xs, x ≤ 255) :
    xs.foldl F.stepV s = F.joinV s (xs.foldl F.stepV (List.replicate F.dim 0)) xs.length := by
  have h := ok_iff h
  cases hn : F.red? with
  | some r => exact red_law h hn hs hx
  | none =>
  have hm : 0 < F.m := by have := h.m2; omega
  apply Below.ext (h.below_run hs hx) (below_joinV hn hm ..)
  intro i hi
  have := (h.affine hn).law hm (h.N_square hn) hs xs hx i hi
  rw [Nat.mod_eq_of_lt ((h.below_run hs hx).lt i)] at this
  simp only [this, joinV, hn, getD_map_range _ _ hi]

theorem Ok.seeds_below (h : F.Ok) : Below F.dim F.m F.seeds :=
  ⟨h.seeds, fun i => by
    simp only [List.getD_eq_getElem?_getD]
    cases hi : F.seeds[i]? with
    | none => have := h.m2; simp; omega
    | some e => exact h.seedLt e (List.mem_of_getElem? hi)⟩

/-- Chunks of any lengths, folded from the zero state and joined in order, give the fold of the whole. -/
theorem chunks_law (h : F.ok = true) : ∀ (cs : List (List Nat)) {s : List Nat}, Below F.dim F.m s → (∀ c ∈ cs, ∀ x ∈ c, x ≤ 255) →
    cs.foldl (fun s c => F.joinV s (c.foldl F.stepV (List.replicate F.dim 0)) c.length) s = cs.flatten.foldl F.stepV s
  | [], _, _, _ => rfl
  | c :: cs, s, hs, hx => by
    have hc := hx c (by simp)
    rw [List.foldl_cons, ← join_law h hs hc, List.flatten_cons, List.foldl_append]
    exact chunks_law h cs ((ok_iff h).below_run hs hc) (fun c hc => hx c (by simp [hc]))

end Fold
end ThreadRules
