/-!
# Safe replacements for the library's loops (`LeanNative/Transform/SafeLoops.lean`)

Lean compiles `for x in xs`, `Array.foldl`, … to `unsafe` functions that read with `uget` and a
proof hole (`lcProof`), and `for i in [a:b]` to a loop with a `Nat` counter. The first kind stays
out of the native code (`docs/ROADMAP_V3.md`, `unsafe_by_policy`), the second kind keeps a test
"is this `Nat` small" in every step, which stops LLVM from counting the steps.

Here each of these functions gets a second definition that is safe: Lean's kernel checks its types,
its termination and the bound of every read. It counts in a `UInt32` when the loop's bound is at most
`limit`, else in a `Nat`. A `@[csimp]` theorem states that both definitions are equal, for every
monad and without any monad law, so also the order of the body's effects is the same. Lean's
compiler replaces a function on the strength of such a theorem only.

`build-exe` imports this file into the program it compiles (`Driver/BuildExe.lean`). Nothing in
lean-native itself imports it, except the axiom audit.
-/
namespace LeanNative.SafeLoops
universe u v w x y

/-- Largest loop bound the word loops accept. Longer loops keep a `Nat` counter or a list. -/
abbrev limit : Nat := 2147483647

theorem succ_toNat {i stop : UInt32} (lt : i.toNat < stop.toNat) :
    (i + 1).toNat = i.toNat + 1 := by
  have := stop.toNat_lt
  rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt]
  omega

theorem ofNat_toNat {n : Nat} (h : n ≤ limit) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by simp only [limit] at h; omega)

/-- Run `f` on `i, i+1, …, stop-1` until it answers `done`. `p` is what the body's proofs may use
    about the counter; it leaves no trace in the code. -/
@[specialize] def upto {β : Type v} {m : Type v → Type w} [Monad m] (stop : UInt32) (p : Nat → Prop)
    (hp : ∀ n, p n → p (n+1)) (f : (i : UInt32) → i.toNat < stop.toNat → p i.toNat → β → m (ForInStep β))
    (i : UInt32) (hi : p i.toNat) (b : β) : m β :=
  if lt : i.toNat < stop.toNat then do
    match ← f i lt hi b with
    | .done b => pure b
    | .yield b => upto stop p hp f (i+1) (succ_toNat lt ▸ hp _ hi) b
  else pure b
termination_by stop.toNat - i.toNat
decreasing_by rw [succ_toNat lt]; omega

/-- `upto` with a `Nat` counter, for the bounds `upto` does not take. -/
@[specialize] def uptoNat {β : Type v} {m : Type v → Type w} [Monad m] (stop : Nat)
    (f : (i : Nat) → i < stop → β → m (ForInStep β)) (i : Nat) (b : β) : m β :=
  if lt : i < stop then do
    match ← f i lt b with
    | .done b => pure b
    | .yield b => uptoNat stop f (i+1) b
  else pure b
termination_by stop - i

/-- `upto` for a body that never stops early. -/
@[specialize] def foldUpto {β : Type v} {m : Type v → Type w} [Monad m] (stop : UInt32)
    (f : (i : UInt32) → i.toNat < stop.toNat → β → m β) (i : UInt32) (b : β) : m β :=
  if lt : i.toNat < stop.toNat then do
    foldUpto stop f (i+1) (← f i lt b)
  else pure b
termination_by stop.toNat - i.toNat
decreasing_by rw [succ_toNat lt]; omega

/-- `foldUpto` with a `Nat` counter. -/
@[specialize] def foldUptoNat {β : Type v} {m : Type v → Type w} [Monad m] (stop : Nat)
    (f : (i : Nat) → i < stop → β → m β) (i : Nat) (b : β) : m β :=
  if lt : i < stop then do
    foldUptoNat stop f (i+1) (← f i lt b)
  else pure b
termination_by stop - i

/-- The word loop and the `Nat` loop agree when their bodies do. -/
theorem foldUpto_eq {β : Type v} {m : Type v → Type w} [Monad m] (stop : UInt32) (n : Nat)
    (hn : stop.toNat = n)
    (f : (i : UInt32) → i.toNat < stop.toNat → β → m β) (g : (i : Nat) → i < n → β → m β)
    (hfg : ∀ i h b, f i h b = g i.toNat (hn ▸ h) b) (i : UInt32) (b : β) :
    foldUpto stop f i b = foldUptoNat n g i.toNat b := by
  subst hn
  rw [foldUpto, foldUptoNat]
  split
  · rename_i lt
    rw [hfg i lt b]
    congr 1; funext b
    rw [foldUpto_eq stop _ rfl f g hfg (i+1) b, succ_toNat lt]
  · rfl
termination_by stop.toNat - i.toNat
decreasing_by rw [succ_toNat (by assumption)]; omega

theorem uptoNat_eq_list {γ : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (stop : Nat)
    (f : (i : Nat) → i < stop → β → m (ForInStep β)) :
    ∀ (l : List γ) (g : (a : γ) → a ∈ l → β → m (ForInStep β)) (i : Nat) (b : β)
      (_ : l.length = stop - i)
      (_ : ∀ (j : Nat) (hj : j < stop) (_ : i ≤ j) (hl : j - i < l.length) (b : β),
        f j hj b = g l[j - i] (List.getElem_mem hl) b),
      uptoNat stop f i b = forIn' l b g
  | [], g, i, b, hlen, _ => by
    simp only [List.length_nil] at hlen
    rw [uptoNat, dite_eq_right (by omega)]
    simp
  | a :: l, g, i, b, hlen, hstep => by
    simp only [List.length_cons] at hlen
    have lt : i < stop := by omega
    rw [uptoNat, dite_eq_left lt, List.forIn'_cons]
    have h0 := hstep i lt (Nat.le_refl _) (by simp) b
    simp only [Nat.sub_self, List.getElem_cons_zero] at h0
    rw [h0]
    congr 1
    funext s
    cases s with
    | done b => rfl
    | yield b =>
      apply uptoNat_eq_list stop f l _ (i+1) b (by omega)
      intro j hj hij hl b
      rw [hstep j hj (by omega) (by simp only [List.length_cons]; omega) b]
      have e : (a :: l)[j - i]'(by simp only [List.length_cons]; omega) = l[j - (i+1)] := by
        rw [List.getElem_cons, dite_eq_right (by omega)]
        congr 1
      congr 1

/-- `upto` visits a list `l` when step `i + k` acts as the list body on `l[k]`. No monad law is used. -/
theorem upto_eq_list {γ : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (stop : UInt32)
    (p : Nat → Prop) (hp : ∀ n, p n → p (n+1))
    (f : (i : UInt32) → i.toNat < stop.toNat → p i.toNat → β → m (ForInStep β)) :
    ∀ (l : List γ) (g : (a : γ) → a ∈ l → β → m (ForInStep β)) (i : UInt32)
      (hi : p i.toNat) (b : β) (_ : l.length = stop.toNat - i.toNat)
      (_ : ∀ (j : UInt32) (hj : j.toNat < stop.toNat) (hpj : p j.toNat) (_ : i.toNat ≤ j.toNat)
        (hl : j.toNat - i.toNat < l.length) (b : β),
        f j hj hpj b = g l[j.toNat - i.toNat] (List.getElem_mem hl) b),
      upto stop p hp f i hi b = forIn' l b g
  | [], g, i, hi, b, hlen, _ => by
    simp only [List.length_nil] at hlen
    rw [upto, dite_eq_right (by omega)]
    simp
  | a :: l, g, i, hi, b, hlen, hstep => by
    simp only [List.length_cons] at hlen
    have lt : i.toNat < stop.toNat := by omega
    have hs := succ_toNat lt
    rw [upto, dite_eq_left lt, List.forIn'_cons]
    have h0 := hstep i lt hi (Nat.le_refl _) (by simp) b
    simp only [Nat.sub_self, List.getElem_cons_zero] at h0
    rw [h0]
    congr 1
    funext s
    cases s with
    | done b => rfl
    | yield b =>
      apply upto_eq_list stop p hp f l _ (i+1) _ b (by omega)
      intro j hj hpj hij hl b
      have := hstep j hj hpj (by omega) (by simp only [List.length_cons]; omega) b
      rw [this]
      have e : (a :: l)[j.toNat - i.toNat]'(by simp only [List.length_cons]; omega)
          = l[j.toNat - (i+1).toNat] := by
        rw [List.getElem_cons, dite_eq_right (by omega)]
        congr 1; omega
      congr 1

/-! ### Ranges -/
open Std.Legacy in
@[inline] def rangeForIn' {β : Type v} {m : Type v → Type w} [Monad m] (r : Range) (init : β)
    (f : (i : Nat) → i ∈ r → β → m (ForInStep β)) : m β :=
  if h : r.step = 1 ∧ r.stop ≤ limit then
    if hs : r.start < r.stop then
      upto (UInt32.ofNat r.stop) (r.start ≤ ·) (fun _ h => Nat.le_succ_of_le h)
        (fun i lt lo b => f i.toNat
          ⟨lo, by rw [ofNat_toNat h.2] at lt; exact lt, by rw [h.1]; exact Nat.mod_one _⟩ b)
        (UInt32.ofNat r.start)
        (by rw [ofNat_toNat (Nat.le_trans (Nat.le_of_lt hs) h.2)]; exact Nat.le_refl _) init
    else pure init
  else Range.forIn' r init f

@[inline, implicit_reducible] def instRange {m : Type v → Type w} [Monad m] :
    ForIn' m Std.Legacy.Range Nat inferInstance := ⟨rangeForIn'⟩

open Std.Legacy in
theorem rangeForIn'_eq {β : Type v} {m : Type v → Type w} [Monad m] (r : Range) (init : β)
    (f : (i : Nat) → i ∈ r → β → m (ForInStep β)) : Range.forIn' r init f = rangeForIn' r init f := by
  unfold rangeForIn'
  split
  · rename_i h
    have e : Range.forIn' r init f = forIn' r init f := rfl
    rw [e, Range.forIn'_eq_forIn'_range']
    have hsz : r.size = r.stop - r.start := by simp [Range.size, h.1]
    split
    · rename_i hs
      have e1 := ofNat_toNat h.2
      have e2 := ofNat_toNat (n := r.start) (by omega)
      symm
      apply upto_eq_list
      · rw [List.length_range', hsz, e1, e2]
      · intro j hj hpj hij hl b
        have : (List.range' r.start r.size r.step)[j.toNat - (UInt32.ofNat r.start).toNat] = j.toNat := by
          simp only [List.getElem_range', e2, h.1]; omega
        congr 1
        exact this.symm
    · have : r.size = 0 := by omega
      simp only [this, List.range'_zero, List.forIn'_nil]
  · rfl

@[csimp] theorem range_eq :
    @Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad = @instRange := by
  funext m _
  unfold instRange Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad
  congr 1
  funext β r init f
  exact rangeForIn'_eq r init f

/-! ### Arrays -/
@[inline] def arrForIn' {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (as : Array α)
    (b : β) (f : (a : α) → a ∈ as → β → m (ForInStep β)) : m β :=
  if h : as.size ≤ limit then
    upto (UInt32.ofNat as.size) (fun _ => True) (fun _ _ => trivial) (fun i lt _ b =>
      have hi : i.toUSize.toNat < as.size := by
        rw [UInt32.toNat_toUSize]; rw [ofNat_toNat h] at lt; exact lt
      f (as.uget i.toUSize hi) (Array.getElem_mem hi) b) 0 trivial b
  else uptoNat as.size (fun i lt b => f as[i] (Array.getElem_mem lt) b) 0 b

@[inline, implicit_reducible] def instArr {α : Type u} {m : Type v → Type w} [Monad m] :
    ForIn' m (Array α) α inferInstance := ⟨arrForIn'⟩

theorem arrForIn'_eq {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (as : Array α)
    (b : β) (f : (a : α) → a ∈ as → β → m (ForInStep β)) : forIn' as b f = arrForIn' as b f := by
  unfold arrForIn'
  have e : forIn' as b f = forIn' as.toList b (fun a h => f a (Array.mem_toList_iff.1 h)) := by
    simp
  split
  · rename_i h
    rw [e]; symm
    apply upto_eq_list
    · simp [ofNat_toNat h]
    · intro j hj _ _ hl b
      simp [Array.uget]
  · rw [e]; symm
    apply uptoNat_eq_list
    · simp
    · intro j hj _ hl b
      simp

@[csimp] theorem arr_eq :
    @Array.instForIn'InferInstanceMembershipOfMonad = @instArr := by
  funext α m _
  unfold instArr Array.instForIn'InferInstanceMembershipOfMonad
  congr 1
  funext β as b f
  exact arrForIn'_eq as b f

theorem foldUptoNat_done {β : Type v} {m : Type v → Type w} [Monad m] (stop : Nat)
    (f : (i : Nat) → i < stop → β → m β) (i : Nat) (h : ¬ i < stop) (b : β) :
    foldUptoNat stop f i b = pure b := by
  rw [foldUptoNat, dite_eq_right h]

/-- Fold over `as[start]`, …, `as[e-1]`. -/
@[inline] def arrFoldTo {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : β → α → m β)
    (init : β) (as : Array α) (start e : Nat) (he : e ≤ as.size) : m β :=
  if hs : e ≤ limit then
    foldUpto (UInt32.ofNat e) (fun i lt b =>
      f b (as.uget i.toUSize (by
        rw [UInt32.toNat_toUSize]; rw [ofNat_toNat hs] at lt; omega))) (UInt32.ofNat start) init
  else foldUptoNat e (fun i lt b => f b as[i]) start init

@[inline] def arrFoldlM {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : β → α → m β)
    (init : β) (as : Array α) (start : Nat := 0) (stop : Nat := as.size) : m β :=
  if start < stop ∧ start < as.size then
    -- one loop for both cases of `stop`
    arrFoldTo f init as start (if stop ≤ as.size then stop else as.size) (by split <;> omega)
  else pure init

theorem arr_loop_eq {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : β → α → m β)
    (as : Array α) (stop : Nat) (h : stop ≤ as.size) :
    ∀ (i j : Nat) (_ : i = stop - j) (b : β), Array.foldlM.loop f as stop h i j b =
      foldUptoNat stop (fun i lt b => f b as[i]) j b
  | 0, j, hij, b => by
    rw [Array.foldlM.loop, foldUptoNat, dite_eq_right (by omega), dite_eq_right (by omega)]
  | i+1, j, hij, b => by
    have lt : j < stop := by omega
    rw [Array.foldlM.loop, foldUptoNat, dite_eq_left lt, dite_eq_left lt]
    dsimp only
    congr 1; funext b
    exact arr_loop_eq f as stop h i (j+1) (by omega) b

theorem arrFoldTo_eq {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : β → α → m β)
    (init : β) (as : Array α) (start e e' : Nat) (he : e ≤ as.size) (he' : e' ≤ as.size)
    (hee : e = e') (hlt : start < e) :
    foldUptoNat e (fun i lt b => f b as[i]) start init = arrFoldTo f init as start e' he' := by
  subst hee
  unfold arrFoldTo
  split
  · rename_i hs
    rw [foldUpto_eq _ e (ofNat_toNat hs) _ (fun i lt b => f b as[i])]
    · rw [ofNat_toNat (by omega)]
    · intro i h b
      simp [Array.uget]
  · rfl

theorem arrFoldlM_eq' {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : β → α → m β)
    (init : β) (as : Array α) (start stop : Nat) :
    Array.foldlM f init as start stop = arrFoldlM f init as start stop := by
  unfold Array.foldlM arrFoldlM
  dsimp only
  by_cases h1 : stop ≤ as.size
  · rw [dite_eq_left h1, arr_loop_eq f as stop h1 _ _ rfl]
    split
    · exact arrFoldTo_eq f init as start _ _ h1 _ rfl (by omega)
    · exact foldUptoNat_done _ _ _ (by omega) _
  · rw [dite_eq_right h1, arr_loop_eq f as as.size _ _ _ rfl]
    split
    · exact arrFoldTo_eq f init as start _ _ (Nat.le_refl _) _ rfl (by omega)
    · exact foldUptoNat_done _ _ _ (by omega) _

@[csimp] theorem arrFoldlM_eq : @Array.foldlM = @arrFoldlM := by
  funext α β m _ f init as start stop
  exact arrFoldlM_eq' f init as start stop

/-- `Array.foldl` is `arrFoldlM` without effects, as in the library. -/
@[inline] def foldArray {α : Type u} {β : Type v} (f : β → α → β) (init : β) (as : Array α)
    (start : Nat := 0) (stop : Nat := as.size) : β :=
  Id.run (arrFoldlM (m := Id) (fun b a => pure (f b a)) init as start stop)

@[csimp] theorem foldArray_eq : @Array.foldl = @foldArray := by
  funext α β f init as start stop
  exact arrFoldlM_eq' (m := Id) (fun b a => pure (f b a)) init as start stop

/-! ### `ByteArray` -/
@[inline] def bytesForIn {β : Type v} {m : Type v → Type w} [Monad m] (as : ByteArray)
    (b : β) (f : UInt8 → β → m (ForInStep β)) : m β :=
  if h : as.size ≤ limit then
    upto (UInt32.ofNat as.size) (fun _ => True) (fun _ _ => trivial) (fun i lt _ b =>
      f (as.uget i.toUSize (by
        rw [UInt32.toNat_toUSize]; rw [ofNat_toNat h] at lt; exact lt)) b) 0 trivial b
  else uptoNat as.size (fun i _ b => f as[i] b) 0 b

@[inline, implicit_reducible] def instBytes {m : Type v → Type w} [Monad m] :
    ForIn m ByteArray UInt8 := ⟨bytesForIn⟩

theorem bytes_forIn_loop {β : Type v} {m : Type v → Type w} [Monad m] (as : ByteArray)
    (f : UInt8 → β → m (ForInStep β)) : ∀ (i : Nat) (h : i ≤ as.size) (b : β),
    ByteArray.forIn.loop as f i h b = uptoNat as.size (fun i _ b => f as[i] b) (as.size - i) b
  | 0, h, b => by rw [ByteArray.forIn.loop, uptoNat, dite_eq_right (by omega)]
  | i+1, h, b => by
    rw [ByteArray.forIn.loop, uptoNat, dite_eq_left (by omega)]
    have e : as.size - 1 - i = as.size - (i+1) := by omega
    have e2 : as.size - (i+1) + 1 = as.size - i := by omega
    simp only [e, e2, bytes_forIn_loop as f i (by omega)]
    rfl

/-- The word loop and the `Nat` loop agree when their bodies do. -/
theorem upto_eq {β : Type v} {m : Type v → Type w} [Monad m] (stop : UInt32) (n : Nat)
    (hn : stop.toNat = n) (p : Nat → Prop) (hp : ∀ n, p n → p (n+1))
    (f : (i : UInt32) → i.toNat < stop.toNat → p i.toNat → β → m (ForInStep β))
    (g : (i : Nat) → i < n → β → m (ForInStep β))
    (hfg : ∀ i h q b, f i h q b = g i.toNat (hn ▸ h) b) (i : UInt32) (hi : p i.toNat) (b : β) :
    upto stop p hp f i hi b = uptoNat n g i.toNat b := by
  subst hn
  rw [upto, uptoNat]
  split
  · rename_i lt
    rw [hfg i lt hi b]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b =>
      dsimp only
      rw [upto_eq stop _ rfl p hp f g hfg (i+1) _ b, succ_toNat lt]
  · rfl
termination_by stop.toNat - i.toNat
decreasing_by rw [succ_toNat (by assumption)]; omega

theorem bytesForIn_eq {β : Type v} {m : Type v → Type w} [Monad m] (as : ByteArray)
    (b : β) (f : UInt8 → β → m (ForInStep β)) : ByteArray.forIn as b f = bytesForIn as b f := by
  unfold ByteArray.forIn bytesForIn
  rw [bytes_forIn_loop, Nat.sub_self]
  split
  · rename_i h
    rw [upto_eq _ as.size (ofNat_toNat h) _ _ _ (fun i _ b => f as[i] b)]
    · rfl
    · intro i h q b
      simp [ByteArray.uget]; rfl
  · rfl

@[csimp] theorem bytes_eq : @ByteArray.instForInUInt8OfMonad = @instBytes := by
  funext m _
  unfold instBytes ByteArray.instForInUInt8OfMonad
  congr 1
  funext β as b f
  exact bytesForIn_eq as b f

/-- Fold over `as[start]`, …, `as[e-1]`. -/
@[inline] def bytesFoldTo {β : Type v} {m : Type v → Type w} [Monad m] (f : β → UInt8 → m β)
    (init : β) (as : ByteArray) (start e : Nat) (he : e ≤ as.size) : m β :=
  if hs : e ≤ limit then
    foldUpto (UInt32.ofNat e) (fun i lt b =>
      f b (as.uget i.toUSize (by
        rw [UInt32.toNat_toUSize]; rw [ofNat_toNat hs] at lt; omega))) (UInt32.ofNat start) init
  else foldUptoNat e (fun i lt b => f b as[i]) start init

@[inline] def bytesFoldlM {β : Type v} {m : Type v → Type w} [Monad m] (f : β → UInt8 → m β)
    (init : β) (as : ByteArray) (start : Nat := 0) (stop : Nat := as.size) : m β :=
  if start < stop ∧ start < as.size then
    -- one loop for both cases of `stop`
    bytesFoldTo f init as start (if stop ≤ as.size then stop else as.size) (by split <;> omega)
  else pure init

theorem bytes_loop_eq {β : Type v} {m : Type v → Type w} [Monad m] (f : β → UInt8 → m β)
    (as : ByteArray) (stop : Nat) (h : stop ≤ as.size) :
    ∀ (i j : Nat) (_ : i = stop - j) (b : β), ByteArray.foldlM.loop f as stop h i j b =
      foldUptoNat stop (fun i lt b => f b as[i]) j b
  | 0, j, hij, b => by
    rw [ByteArray.foldlM.loop, foldUptoNat, dite_eq_right (by omega), dite_eq_right (by omega)]
  | i+1, j, hij, b => by
    have lt : j < stop := by omega
    rw [ByteArray.foldlM.loop, foldUptoNat, dite_eq_left lt, dite_eq_left lt]
    dsimp only
    congr 1; funext b
    exact bytes_loop_eq f as stop h i (j+1) (by omega) b

theorem bytesFoldTo_eq {β : Type v} {m : Type v → Type w} [Monad m] (f : β → UInt8 → m β)
    (init : β) (as : ByteArray) (start e e' : Nat) (he : e ≤ as.size) (he' : e' ≤ as.size)
    (hee : e = e') (hlt : start < e) :
    foldUptoNat e (fun i lt b => f b as[i]) start init = bytesFoldTo f init as start e' he' := by
  subst hee
  unfold bytesFoldTo
  split
  · rename_i hs
    rw [foldUpto_eq _ e (ofNat_toNat hs) _ (fun i lt b => f b as[i])]
    · rw [ofNat_toNat (by omega)]
    · intro i h b
      simp [ByteArray.uget]; rfl
  · rfl

theorem bytesFoldlM_eq' {β : Type v} {m : Type v → Type w} [Monad m] (f : β → UInt8 → m β)
    (init : β) (as : ByteArray) (start stop : Nat) :
    ByteArray.foldlM f init as start stop = bytesFoldlM f init as start stop := by
  unfold ByteArray.foldlM bytesFoldlM
  dsimp only
  by_cases h1 : stop ≤ as.size
  · rw [dite_eq_left h1, bytes_loop_eq f as stop h1 _ _ rfl]
    split
    · exact bytesFoldTo_eq f init as start _ _ h1 _ rfl (by omega)
    · exact foldUptoNat_done _ _ _ (by omega) _
  · rw [dite_eq_right h1, bytes_loop_eq f as as.size _ _ _ rfl]
    split
    · exact bytesFoldTo_eq f init as start _ _ (Nat.le_refl _) _ rfl (by omega)
    · exact foldUptoNat_done _ _ _ (by omega) _

@[csimp] theorem bytesFoldlM_eq : @ByteArray.foldlM = @bytesFoldlM := by
  funext β m _ f init as start stop
  exact bytesFoldlM_eq' f init as start stop

/-- `ByteArray.foldl` is `bytesFoldlM` without effects, as in the library. -/
@[inline] def foldBytes {β : Type v} (f : β → UInt8 → β) (init : β) (as : ByteArray)
    (start : Nat := 0) (stop : Nat := as.size) : β :=
  Id.run (bytesFoldlM (m := Id) (fun b a => pure (f b a)) init as start stop)

@[csimp] theorem foldBytes_eq : @ByteArray.foldl = @foldBytes := by
  funext β f init as start stop
  exact bytesFoldlM_eq' (m := Id) (fun b a => pure (f b a)) init as start stop

/-! ### `Nat.fold` -/
@[inline] def natFold {α : Type u} (n : Nat) (f : (i : Nat) → i < n → α → α) (init : α) : α :=
  if h : n ≤ limit then
    Id.run (foldUpto (m := Id) (UInt32.ofNat n)
      (fun i lt b => pure (f i.toNat (by rw [ofNat_toNat h] at lt; exact lt) b)) 0 init)
  else Id.run (foldUptoNat (m := Id) n (fun i lt b => pure (f i lt b)) 0 init)

/-- The last step of a `Nat` loop can be split off. -/
theorem foldUptoNat_last {α : Type u} (n : Nat) (f : (i : Nat) → i < n + 1 → α → α) (i : Nat)
    (h : i ≤ n) (a : α) :
    foldUptoNat (m := Id) (n+1) (fun i lt b => pure (f i lt b)) i a =
      f n (Nat.lt_succ_self n)
        (foldUptoNat (m := Id) n (fun i lt b => pure (f i (Nat.lt_succ_of_lt lt) b)) i a) := by
  rw [foldUptoNat, dite_eq_left (by omega)]
  by_cases lt : i < n
  · have := foldUptoNat_last n f (i+1) lt (f i (by omega) a)
    refine Eq.trans this ?_
    congr 1
    conv => rhs; rw [foldUptoNat, dite_eq_left lt]
    rfl
  · have : i = n := by omega
    subst this
    refine Eq.trans (foldUptoNat_done _ _ _ (by omega) _) ?_
    rw [foldUptoNat_done _ _ _ (by omega)]
    rfl
termination_by n - i

theorem fold_eq_nat {α : Type u} : ∀ (n : Nat) (f : (i : Nat) → i < n → α → α) (init : α),
    Nat.fold n f init = foldUptoNat (m := Id) n (fun i lt b => pure (f i lt b)) 0 init
  | 0, f, init => by rw [foldUptoNat_done _ _ _ (by omega)]; rfl
  | n+1, f, init => by
    rw [foldUptoNat_last n f 0 (Nat.zero_le _), Nat.fold_succ, fold_eq_nat n]

@[csimp] theorem natFold_eq : @Nat.fold = @natFold := by
  funext α n f init
  unfold natFold
  rw [fold_eq_nat]
  split
  · rename_i h
    rw [foldUpto_eq _ n (ofNat_toNat h) _ (fun i lt b => pure (f i lt b))]
    · rfl
    · intros; rfl
  · rfl

/-! ### Folds whose library version already contains an `unsafe` loop -/
@[inline] def filterArray {α : Type u} (p : α → Bool) (as : Array α) (start : Nat := 0)
    (stop : Nat := as.size) : Array α :=
  foldArray (fun acc a => if p a then acc.push a else acc) #[] as start stop

@[csimp] theorem filter_eq : @Array.filter = @filterArray := by
  funext α p as start stop
  unfold Array.filter filterArray
  rw [foldArray_eq]

@[inline] def arrFilterMapM {α : Type u} {m : Type v → Type w} {β : Type v} [Monad m]
    (f : α → m (Option β)) (as : Array α) (start : Nat := 0) (stop : Nat := as.size) : m (Array β) :=
  arrFoldlM (fun bs a => do
    match (← f a) with
    | some b => pure (bs.push b)
    | none   => pure bs) #[] as start stop

@[csimp] theorem filterMapM_eq : @Array.filterMapM = @arrFilterMapM := by
  funext α m β _ f as start stop
  unfold Array.filterMapM arrFilterMapM
  rw [arrFoldlM_eq]
  rfl

@[inline] def filterMapArray {α : Type u} {β : Type v} (f : α → Option β) (as : Array α)
    (start : Nat := 0) (stop : Nat := as.size) : Array β :=
  Id.run (arrFilterMapM (m := Id) (fun a => pure (f a)) as start stop)

@[csimp] theorem filterMap_eq : @Array.filterMap = @filterMapArray := by
  funext α β f as start stop
  unfold Array.filterMap filterMapArray
  rw [filterMapM_eq]

/-! ### Right folds -/
theorem pred_toNat {i : UInt32} (h : 0 < i.toNat) : (i - 1).toNat = i.toNat - 1 := by
  have := i.toNat_lt
  rw [UInt32.toNat_sub, show (1 : UInt32).toNat = 1 from rfl]
  omega

/-- Run `f` on `i-1, …, stop`. -/
@[specialize] def foldDown {β : Type v} {m : Type v → Type w} [Monad m] (stop start : UInt32)
    (f : (i : UInt32) → i.toNat < start.toNat → β → m β) (i : UInt32) (hi : i.toNat ≤ start.toNat)
    (b : β) : m β :=
  if lt : stop.toNat < i.toNat then do
    foldDown stop start f (i-1) (by rw [pred_toNat (by omega)]; omega)
      (← f (i-1) (by rw [pred_toNat (by omega)]; omega) b)
  else pure b
termination_by i.toNat
decreasing_by rw [pred_toNat (by omega)]; omega

/-- `foldDown` with a `Nat` counter. -/
@[specialize] def foldDownNat {β : Type v} {m : Type v → Type w} [Monad m] (stop start : Nat)
    (f : (i : Nat) → i < start → β → m β) (i : Nat) (hi : i ≤ start) (b : β) : m β :=
  if lt : stop < i then do
    foldDownNat stop start f (i-1) (by omega) (← f (i-1) (by omega) b)
  else pure b
termination_by i

theorem foldDown_eq {β : Type v} {m : Type v → Type w} [Monad m] (stop start : UInt32) (t s : Nat)
    (ht : stop.toNat = t) (hs : start.toNat = s)
    (f : (i : UInt32) → i.toNat < start.toNat → β → m β) (g : (i : Nat) → i < s → β → m β)
    (hfg : ∀ i h b, f i h b = g i.toNat (hs ▸ h) b) (i : UInt32) (hi : i.toNat ≤ start.toNat) (b : β) :
    foldDown stop start f i hi b = foldDownNat t s g i.toNat (hs ▸ hi) b := by
  subst ht hs
  rw [foldDown, foldDownNat]
  split
  · rename_i lt
    have e := pred_toNat (i := i) (by omega)
    rw [hfg]
    simp only [e]
    congr 1; funext b
    rw [foldDown_eq stop start _ _ rfl rfl f g hfg (i-1) _ b]
    simp only [e]
  · rfl
termination_by i.toNat
decreasing_by rw [pred_toNat (by omega)]; omega

theorem foldrM_loop_eq {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : α → β → m β)
    (as : Array α) (stop s : Nat) (hs : s ≤ as.size) :
    ∀ (i : Nat) (hi : i ≤ s) (_ : stop ≤ i) (b : β),
      Array.foldrM.fold f as stop i (Nat.le_trans hi hs) b =
        foldDownNat stop s (fun i lt b => f as[i] b) i hi b
  | 0, hi, hst, b => by
    rw [Array.foldrM.fold, foldDownNat, dite_eq_right (by omega)]; simp
  | i+1, hi, hst, b => by
    rw [Array.foldrM.fold, foldDownNat]
    by_cases e : i + 1 = stop
    · simp [e]
    · rw [dite_eq_left (by omega)]
      simp only [beq_iff_eq, e, ↓reduceIte]
      congr 1; funext b
      exact foldrM_loop_eq f as stop s hs i (by omega) (by omega) b

/-- Fold over `as[e-1]`, …, `as[stop]`. -/
@[inline] def arrFoldrTo {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : α → β → m β)
    (init : β) (as : Array α) (e stop : Nat) (he : e ≤ as.size) : m β :=
  if hs : e ≤ limit ∧ stop ≤ limit then
    foldDown (UInt32.ofNat stop) (UInt32.ofNat e) (fun i lt b =>
      f (as.uget i.toUSize (by
        rw [UInt32.toNat_toUSize]; rw [ofNat_toNat hs.1] at lt; omega)) b)
      (UInt32.ofNat e) (Nat.le_refl _) init
  else foldDownNat stop e (fun i lt b => f as[i] b) e (Nat.le_refl _) init

@[inline] def arrFoldrM {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : α → β → m β)
    (init : β) (as : Array α) (start : Nat := as.size) (stop : Nat := 0) : m β :=
  if stop < start ∧ stop < as.size then
    arrFoldrTo f init as (if start ≤ as.size then start else as.size) stop (by split <;> omega)
  else pure init

theorem arrFoldrTo_eq {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : α → β → m β)
    (init : β) (as : Array α) (e e' stop : Nat) (he : e ≤ as.size) (he' : e' ≤ as.size) (hee : e = e') :
    foldDownNat stop e (fun i lt b => f as[i] b) e (Nat.le_refl _) init =
      arrFoldrTo f init as e' stop he' := by
  subst hee
  unfold arrFoldrTo
  split
  · rename_i hs
    rw [foldDown_eq _ _ stop e (ofNat_toNat hs.2) (ofNat_toNat hs.1) _ (fun i lt b => f as[i] b)]
    · simp only [ofNat_toNat hs.1]
    · intro i h b
      simp [Array.uget]
  · rfl

theorem arrFoldrM_eq' {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : α → β → m β)
    (init : β) (as : Array α) (start stop : Nat) :
    Array.foldrM f init as start stop = arrFoldrM f init as start stop := by
  unfold Array.foldrM arrFoldrM
  by_cases h1 : start ≤ as.size
  · rw [dite_eq_left h1]
    by_cases h2 : stop < start
    · rw [ite_eq_left h2, ite_eq_left (by omega), foldrM_loop_eq f as stop start h1 start (Nat.le_refl _) (by omega)]
      exact arrFoldrTo_eq f init as _ _ _ h1 _ (by rw [ite_eq_left h1])
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · rw [dite_eq_right h1]
    by_cases h2 : stop < as.size
    · rw [ite_eq_left h2, ite_eq_left (by omega),
        foldrM_loop_eq f as stop as.size (Nat.le_refl _) as.size (Nat.le_refl _) (by omega)]
      exact arrFoldrTo_eq f init as _ _ _ (Nat.le_refl _) _ (by rw [ite_eq_right h1])
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

@[csimp] theorem arrFoldrM_eq : @Array.foldrM = @arrFoldrM := by
  funext α β m _ f init as start stop
  exact arrFoldrM_eq' f init as start stop

@[inline] def foldrArray {α : Type u} {β : Type v} (f : α → β → β) (init : β) (as : Array α)
    (start : Nat := as.size) (stop : Nat := 0) : β :=
  Id.run (arrFoldrM (m := Id) (fun a b => pure (f a b)) init as start stop)

@[csimp] theorem foldrArray_eq : @Array.foldr = @foldrArray := by
  funext α β f init as start stop
  exact arrFoldrM_eq' (m := Id) (fun a b => pure (f a b)) init as start stop

@[inline] def countArray {α : Type u} (p : α → Bool) (as : Array α) : Nat :=
  foldrArray (fun a acc => bif p a then acc + 1 else acc) 0 as

@[csimp] theorem countP_eq : @Array.countP = @countArray := by
  funext α p as
  unfold Array.countP countArray
  rw [foldrArray_eq]

/-! ### Searches -/
/-- Ask `p` about `i, i+1, …, stop-1` until it says yes. -/
@[specialize] def anyUpto {m : Type → Type w} [Monad m] (stop : UInt32)
    (p : (i : UInt32) → i.toNat < stop.toNat → m Bool) (i : UInt32) : m Bool :=
  if lt : i.toNat < stop.toNat then do
    if (← p i lt) then pure true else anyUpto stop p (i+1)
  else pure false
termination_by stop.toNat - i.toNat
decreasing_by rw [succ_toNat lt]; omega

/-- `anyUpto` with a `Nat` counter. -/
@[specialize] def anyUptoNat {m : Type → Type w} [Monad m] (stop : Nat)
    (p : (i : Nat) → i < stop → m Bool) (i : Nat) : m Bool :=
  if lt : i < stop then do
    if (← p i lt) then pure true else anyUptoNat stop p (i+1)
  else pure false
termination_by stop - i

theorem anyUpto_eq {m : Type → Type w} [Monad m] (stop : UInt32) (n : Nat) (hn : stop.toNat = n)
    (p : (i : UInt32) → i.toNat < stop.toNat → m Bool) (q : (i : Nat) → i < n → m Bool)
    (hpq : ∀ i h, p i h = q i.toNat (hn ▸ h)) (i : UInt32) :
    anyUpto stop p i = anyUptoNat n q i.toNat := by
  subst hn
  rw [anyUpto, anyUptoNat]
  split
  · rename_i lt
    rw [hpq i lt]
    congr 1; funext b
    rw [anyUpto_eq stop _ rfl p q hpq (i+1), succ_toNat lt]
  · rfl
termination_by stop.toNat - i.toNat
decreasing_by rw [succ_toNat (by assumption)]; omega

theorem any_loop_eq {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool) (as : Array α)
    (stop : Nat) (h : stop ≤ as.size) (j : Nat) :
    Array.anyM.loop p as stop h j = anyUptoNat stop (fun i lt => p as[i]) j := by
  rw [Array.anyM.loop, anyUptoNat]
  split
  · dsimp only
    congr 1; funext b
    rw [any_loop_eq p as stop h (j+1)]
  · rfl
termination_by stop - j

/-- Search `as[start]`, …, `as[e-1]`. -/
@[inline] def arrAnyTo {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool) (as : Array α)
    (start e : Nat) (he : e ≤ as.size) : m Bool :=
  if hs : e ≤ limit then
    anyUpto (UInt32.ofNat e) (fun i lt =>
      p (as.uget i.toUSize (by
        rw [UInt32.toNat_toUSize]; rw [ofNat_toNat hs] at lt; omega))) (UInt32.ofNat start)
  else anyUptoNat e (fun i lt => p as[i]) start

@[inline] def arrAnyM {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool) (as : Array α)
    (start : Nat := 0) (stop : Nat := as.size) : m Bool :=
  if start < stop ∧ start < as.size then
    arrAnyTo p as start (if stop ≤ as.size then stop else as.size) (by split <;> omega)
  else pure false

theorem arrAnyTo_eq {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool) (as : Array α)
    (start e e' : Nat) (he : e ≤ as.size) (he' : e' ≤ as.size) (hee : e = e') (hlt : start < e) :
    anyUptoNat e (fun i lt => p as[i]) start = arrAnyTo p as start e' he' := by
  subst hee
  unfold arrAnyTo
  split
  · rename_i hs
    rw [anyUpto_eq _ e (ofNat_toNat hs) _ (fun i lt => p as[i])]
    · rw [ofNat_toNat (by omega)]
    · intro i h
      simp [Array.uget]
  · rfl

theorem anyUptoNat_done {m : Type → Type w} [Monad m] (stop : Nat)
    (p : (i : Nat) → i < stop → m Bool) (i : Nat) (h : ¬ i < stop) :
    anyUptoNat stop p i = pure false := by
  rw [anyUptoNat, dite_eq_right h]

theorem arrAnyM_eq' {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool) (as : Array α)
    (start stop : Nat) : Array.anyM p as start stop = arrAnyM p as start stop := by
  unfold Array.anyM arrAnyM
  dsimp only
  by_cases h1 : stop ≤ as.size
  · rw [dite_eq_left h1, any_loop_eq p as stop h1]
    split
    · exact arrAnyTo_eq p as start _ _ h1 _ rfl (by omega)
    · exact anyUptoNat_done _ _ _ (by omega)
  · rw [dite_eq_right h1, any_loop_eq p as as.size]
    split
    · exact arrAnyTo_eq p as start _ _ (Nat.le_refl _) _ rfl (by omega)
    · exact anyUptoNat_done _ _ _ (by omega)

@[csimp] theorem arrAnyM_eq : @Array.anyM = @arrAnyM := by
  funext α m _ p as start stop
  exact arrAnyM_eq' p as start stop

@[inline] def anyArray {α : Type u} (as : Array α) (p : α → Bool) (start : Nat := 0)
    (stop : Nat := as.size) : Bool :=
  Id.run (arrAnyM (m := Id) (fun a => pure (p a)) as start stop)

@[csimp] theorem anyArray_eq : @Array.any = @anyArray := by
  funext α as p start stop
  exact arrAnyM_eq' (m := Id) (fun a => pure (p a)) as start stop

@[inline] def arrAllM {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool) (as : Array α)
    (start : Nat := 0) (stop : Nat := as.size) : m Bool :=
  return !(← arrAnyM (fun v => return !(← p v)) as start stop)

@[csimp] theorem arrAllM_eq : @Array.allM = @arrAllM := by
  funext α m _ p as start stop
  unfold Array.allM arrAllM
  rw [arrAnyM_eq]

@[inline] def allArray {α : Type u} (as : Array α) (p : α → Bool) (start : Nat := 0)
    (stop : Nat := as.size) : Bool :=
  Id.run (arrAllM (m := Id) (fun a => pure (p a)) as start stop)

@[csimp] theorem allArray_eq : @Array.all = @allArray := by
  funext α as p start stop
  unfold Array.all allArray
  rw [arrAllM_eq]

/-! ### `FloatArray` -/
@[inline] def floatsForIn {β : Type v} {m : Type v → Type w} [Monad m] (as : FloatArray)
    (b : β) (f : Float → β → m (ForInStep β)) : m β :=
  if h : as.size ≤ limit then
    upto (UInt32.ofNat as.size) (fun _ => True) (fun _ _ => trivial) (fun i lt _ b =>
      f (as.uget i.toUSize (by
        rw [UInt32.toNat_toUSize]; rw [ofNat_toNat h] at lt; exact lt)) b) 0 trivial b
  else uptoNat as.size (fun i _ b => f as[i] b) 0 b

@[inline, implicit_reducible] def instFloats {m : Type v → Type w} [Monad m] :
    ForIn m FloatArray Float := ⟨floatsForIn⟩

/-- The library's loop is private, so this speaks of any `L` that takes the same steps. -/
theorem floats_forIn_loop {β : Type v} {m : Type v → Type w} [Monad m] (as : FloatArray)
    (f : Float → β → m (ForInStep β)) (L : (i : Nat) → i ≤ as.size → β → m β)
    (h0 : ∀ h b, L 0 h b = pure b)
    (h1 : ∀ i (h : i + 1 ≤ as.size) b, L (i+1) h b = (do
      match ← f (as[as.size - 1 - i]'(by omega)) b with
      | .done b => pure b
      | .yield b => L i (Nat.le_of_succ_le h) b)) : ∀ (i : Nat) (h : i ≤ as.size) (b : β),
    L i h b = uptoNat as.size (fun i _ b => f as[i] b) (as.size - i) b
  | 0, h, b => by rw [h0, uptoNat, dite_eq_right (by omega)]
  | i+1, h, b => by
    rw [h1, uptoNat, dite_eq_left (by omega)]
    have e : as.size - 1 - i = as.size - (i+1) := by omega
    have e2 : as.size - (i+1) + 1 = as.size - i := by omega
    simp only [e, e2, floats_forIn_loop as f L h0 h1 i (by omega)]

theorem floatsForIn_eq {β : Type v} {m : Type v → Type w} [Monad m] (as : FloatArray)
    (b : β) (f : Float → β → m (ForInStep β)) : FloatArray.forIn as b f = floatsForIn as b f := by
  unfold FloatArray.forIn floatsForIn
  refine (floats_forIn_loop as f _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ _ b).trans ?_
  rw [Nat.sub_self]
  split
  · rename_i h
    rw [upto_eq _ as.size (ofNat_toNat h) _ _ _ (fun i _ b => f as[i] b)]
    · rfl
    · intro i h q b
      simp [FloatArray.uget]; rfl
  · rfl

@[csimp] theorem floats_eq : @FloatArray.instForInFloatOfMonad = @instFloats := by
  funext m _
  unfold instFloats FloatArray.instForInFloatOfMonad
  congr 1
  funext β as b f
  exact floatsForIn_eq as b f

/-- Fold over `as[start]`, …, `as[e-1]`. -/
@[inline] def floatsFoldTo {β : Type v} {m : Type v → Type w} [Monad m] (f : β → Float → m β)
    (init : β) (as : FloatArray) (start e : Nat) (he : e ≤ as.size) : m β :=
  if hs : e ≤ limit then
    foldUpto (UInt32.ofNat e) (fun i lt b =>
      f b (as.uget i.toUSize (by
        rw [UInt32.toNat_toUSize]; rw [ofNat_toNat hs] at lt; omega))) (UInt32.ofNat start) init
  else foldUptoNat e (fun i lt b => f b as[i]) start init

@[inline] def floatsFoldlM {β : Type v} {m : Type v → Type w} [Monad m] (f : β → Float → m β)
    (init : β) (as : FloatArray) (start : Nat := 0) (stop : Nat := as.size) : m β :=
  if start < stop ∧ start < as.size then
    -- one loop for both cases of `stop`
    floatsFoldTo f init as start (if stop ≤ as.size then stop else as.size) (by split <;> omega)
  else pure init

theorem floats_loop_eq {β : Type v} {m : Type v → Type w} [Monad m] (f : β → Float → m β)
    (as : FloatArray) (stop : Nat) (h : stop ≤ as.size) (L : Nat → Nat → β → m β)
    (h0 : ∀ j b, L 0 j b = if _ : j < stop then pure b else pure b)
    (h1 : ∀ i j b, L (i+1) j b = if lt : j < stop then (do
      L i (j+1) (← f b (as[j]'(Nat.lt_of_lt_of_le lt h)))) else pure b) :
    ∀ (i j : Nat) (_ : i = stop - j) (b : β), L i j b =
      foldUptoNat stop (fun i lt b => f b as[i]) j b
  | 0, j, hij, b => by
    rw [h0, foldUptoNat, dite_eq_right (by omega), dite_eq_right (by omega)]
  | i+1, j, hij, b => by
    have lt : j < stop := by omega
    rw [h1, foldUptoNat, dite_eq_left lt, dite_eq_left lt]
    congr 1; funext b
    exact floats_loop_eq f as stop h L h0 h1 i (j+1) (by omega) b

theorem floatsFoldTo_eq {β : Type v} {m : Type v → Type w} [Monad m] (f : β → Float → m β)
    (init : β) (as : FloatArray) (start e e' : Nat) (he : e ≤ as.size) (he' : e' ≤ as.size)
    (hee : e = e') (hlt : start < e) :
    foldUptoNat e (fun i lt b => f b as[i]) start init = floatsFoldTo f init as start e' he' := by
  subst hee
  unfold floatsFoldTo
  split
  · rename_i hs
    rw [foldUpto_eq _ e (ofNat_toNat hs) _ (fun i lt b => f b as[i])]
    · rw [ofNat_toNat (by omega)]
    · intro i h b
      simp [FloatArray.uget]; rfl
  · rfl

theorem floatsFoldlM_eq' {β : Type v} {m : Type v → Type w} [Monad m] (f : β → Float → m β)
    (init : β) (as : FloatArray) (start stop : Nat) :
    FloatArray.foldlM f init as start stop = floatsFoldlM f init as start stop := by
  unfold FloatArray.foldlM floatsFoldlM
  dsimp only
  by_cases h1 : stop ≤ as.size
  · rw [dite_eq_left h1]
    refine (floats_loop_eq f as stop h1 _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ _ rfl _).trans ?_
    split
    · exact floatsFoldTo_eq f init as start _ _ h1 _ rfl (by omega)
    · exact foldUptoNat_done _ _ _ (by omega) _
  · rw [dite_eq_right h1]
    refine (floats_loop_eq f as as.size (Nat.le_refl _) _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ _ rfl _).trans ?_
    split
    · exact floatsFoldTo_eq f init as start _ _ (Nat.le_refl _) _ rfl (by omega)
    · exact foldUptoNat_done _ _ _ (by omega) _

@[csimp] theorem floatsFoldlM_eq : @FloatArray.foldlM = @floatsFoldlM := by
  funext β m _ f init as start stop
  exact floatsFoldlM_eq' f init as start stop

/-- `FloatArray.foldl` is `floatsFoldlM` without effects, as in the library. -/
@[inline] def foldFloats {β : Type v} (f : β → Float → β) (init : β) (as : FloatArray)
    (start : Nat := 0) (stop : Nat := as.size) : β :=
  Id.run (floatsFoldlM (m := Id) (fun b a => pure (f b a)) init as start stop)

@[csimp] theorem foldFloats_eq : @FloatArray.foldl = @foldFloats := by
  funext β f init as start stop
  exact floatsFoldlM_eq' (m := Id) (fun b a => pure (f b a)) init as start stop

/-! ### Fusion
Two loops where the second reads only what the first produced are one loop. The driver rewrites a
definition with these equations (`Driver/FuseLoops.lean`); the kernel checks each result. -/
theorem fuse_foldl_map {α : Type u} {β : Type v} {γ : Type w} (f : α → β) (g : γ → β → γ) (init : γ)
    (xs : Array α) : (xs.map f).foldl g init = xs.foldl (fun b a => g b (f a)) init :=
  Array.foldl_map

theorem fuse_foldl_filter {α : Type u} {γ : Type w} (p : α → Bool) (g : γ → α → γ) (init : γ)
    (xs : Array α) :
    (xs.filter p).foldl g init = xs.foldl (fun b a => if p a then g b a else b) init :=
  Array.foldl_filter

theorem fuse_foldl_filterMap {α : Type u} {β : Type v} {γ : Type w} (f : α → Option β)
    (g : γ → β → γ) (init : γ) (xs : Array α) : (xs.filterMap f).foldl g init =
      xs.foldl (fun b a => match f a with | some x => g b x | none => b) init := by
  rw [Array.foldl_filterMap]; congr

theorem fuse_map_map {α : Type u} {β : Type v} {γ : Type w} (f : α → β) (g : β → γ) (xs : Array α) :
    (xs.map f).map g = xs.map (fun a => g (f a)) := by simp [Function.comp_def]

theorem fuse_list_foldl_map {α : Type u} {β : Type v} {γ : Type w} (f : α → β) (g : γ → β → γ)
    (init : γ) (xs : List α) : (xs.map f).foldl g init = xs.foldl (fun b a => g b (f a)) init :=
  List.foldl_map

theorem fuse_list_foldl_filter {α : Type u} {γ : Type w} (p : α → Bool) (g : γ → α → γ) (init : γ)
    (xs : List α) :
    (xs.filter p).foldl g init = xs.foldl (fun b a => if p a then g b a else b) init :=
  List.foldl_filter

theorem fuse_list_foldl_range {γ : Type w} (g : γ → Nat → γ) (init : γ) (n : Nat) :
    (List.range n).foldl g init = n.fold (fun i _ b => g b i) init := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp

theorem fuse_foldl_range {γ : Type w} (g : γ → Nat → γ) (init : γ) (n : Nat) :
    (Array.range n).foldl g init = n.fold (fun i _ b => g b i) init := by
  rw [← fuse_list_foldl_range, ← Array.foldl_toList]; simp

theorem foldl_eq_fold {α : Type u} {γ : Type w} (g : γ → α → γ) (init : γ) (xs : Array α) (n : Nat)
    (h : n = xs.size) : xs.foldl g init = n.fold (fun i lt b => g b (xs[i]'(h ▸ lt))) init := by
  subst h
  rw [fold_eq_nat]
  show Array.foldlM (m := Id) (fun b a => pure (g b a)) init xs 0 xs.size = _
  unfold Array.foldlM
  rw [dite_eq_left (Nat.le_refl _)]
  exact arr_loop_eq _ xs xs.size (Nat.le_refl _) _ _ rfl _

theorem fuse_foldl_zip {α : Type u} {β : Type v} {γ : Type w} (g : γ → α × β → γ) (init : γ)
    (xs : Array α) (ys : Array β) : (xs.zip ys).foldl g init =
      (min xs.size ys.size).fold (fun i h b =>
        g b (xs[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)),
          ys[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)))) init := by
  rw [foldl_eq_fold g init (xs.zip ys) (min xs.size ys.size) (by simp)]
  congr; funext i h b; simp

/-! A `for` over what one or more stages keep of an array, a range or pairs. -/
/-- Run `g` on every `some` among `sel i`, `sel (i+1)`, …, `sel (stop-1)`. A `none` is skipped without
    a step of the monad, so the equations below hold in every monad, lawful or not. -/
@[specialize] def someUpto {γ : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (stop : UInt32)
    (sel : (i : UInt32) → i.toNat < stop.toNat → Option γ) (g : γ → β → m (ForInStep β))
    (i : UInt32) (b : β) : m β :=
  if lt : i.toNat < stop.toNat then
    have : stop.toNat - (i + 1).toNat < stop.toNat - i.toNat := by rw [succ_toNat lt]; omega
    match sel i lt with
    | none => someUpto stop sel g (i + 1) b
    | some a => do
      match ← g a b with
      | .done b => pure b
      | .yield b => someUpto stop sel g (i + 1) b
  else pure b
termination_by stop.toNat - i.toNat

/-- `someUpto` with a `Nat` counter. -/
@[specialize] def someUptoNat {γ : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (stop : Nat)
    (sel : (i : Nat) → i < stop → Option γ) (g : γ → β → m (ForInStep β)) (i : Nat) (b : β) : m β :=
  if lt : i < stop then
    match sel i lt with
    | none => someUptoNat stop sel g (i + 1) b
    | some a => do
      match ← g a b with
      | .done b => pure b
      | .yield b => someUptoNat stop sel g (i + 1) b
  else pure b
termination_by stop - i

/-- `for x in …` over the `some`s among `sel 0`, …, `sel (n-1)`. -/
@[inline] def forSome {γ : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (n : Nat)
    (sel : (i : Nat) → i < n → Option γ) (b : β) (g : γ → β → m (ForInStep β)) : m β :=
  if h : n ≤ limit then
    someUpto (UInt32.ofNat n) (fun i lt => sel i.toNat (by rw [ofNat_toNat h] at lt; exact lt)) g 0 b
  else someUptoNat n sel g 0 b

theorem someUpto_eq {γ : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (stop : UInt32) (n : Nat)
    (hn : stop.toNat = n) (sel : (i : Nat) → i < n → Option γ) (g : γ → β → m (ForInStep β)) :
    ∀ (k : Nat) (i : UInt32) (j : Nat) (b : β), i.toNat = j → n - j = k →
      someUpto stop (fun i lt => sel i.toNat (hn ▸ lt)) g i b = someUptoNat n sel g j b := by
  subst hn
  intro k
  induction k with
  | zero =>
    intro i j b hi hk; subst hi
    rw [someUpto, someUptoNat, dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ k ih =>
    intro i j b hi hk; subst hi
    have lt : i.toNat < stop.toNat := by omega
    rw [someUpto, someUptoNat, dite_eq_left lt, dite_eq_left lt]
    have next (b : β) := ih (i + 1) (i.toNat + 1) b (succ_toNat lt) (by omega)
    simp only [next]

theorem someUptoNat_eq_list {γ : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (stop : Nat)
    (sel : (i : Nat) → i < stop → Option γ) (g : γ → β → m (ForInStep β)) :
    ∀ (l : List (Option γ)) (i : Nat) (b : β), i + l.length = stop →
      (∀ j (hj : j < l.length) (h : i + j < stop), l[j] = sel (i + j) h) →
      someUptoNat stop sel g i b = forIn (l.filterMap id) b g := by
  intro l
  induction l with
  | nil =>
    intro i b h _
    rw [someUptoNat, dite_eq_right (by simp at h; omega)]; rfl
  | cons a l ih =>
    intro i b h hs
    have lt : i < stop := by simp at h; omega
    have next (b : β) := ih (i + 1) b (by simp at h; omega) (fun j hj h' => by
      have := hs (j + 1) (by simpa using hj) (by omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]; congr 1; omega)
    have h0 : a = sel i lt := hs 0 (by simp) lt
    rw [someUptoNat, dite_eq_left lt, ← h0]
    cases a with
    | none => simp [next]
    | some a =>
      rw [show (some a :: l).filterMap id = a :: l.filterMap id from rfl, List.forIn_cons]
      simp only [next]; rfl

/-- A `for` over an array whose list is the `some`s of `sel`. -/
theorem forSome_eq {γ : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (n : Nat)
    (sel : (i : Nat) → i < n → Option γ) (b : β) (g : γ → β → m (ForInStep β)) (as : Array γ)
    (l : List (Option γ)) (hl : l.length = n) (hs : ∀ j (hj : j < l.length), l[j] = sel j (hl ▸ hj))
    (h : as.toList = l.filterMap id) : forIn as b g = forSome n sel b g := by
  have e : forSome n sel b g = someUptoNat n sel g 0 b := by
    unfold forSome
    split
    · rename_i hn
      exact someUpto_eq _ n (ofNat_toNat hn) sel g _ 0 0 b rfl rfl
    · rfl
  rw [e, someUptoNat_eq_list n sel g l 0 b (by omega) (fun j hj h => by simpa using hs j hj), ← h]
  simp

theorem filterMap_congr {α : Type u} {β : Type v} {f g : α → Option β} (h : ∀ a, f a = g a)
    (xs : Array α) : xs.filterMap f = xs.filterMap g := by rw [funext h]

theorem filter_eq_filterMap {α : Type u} (f : α → Bool) (xs : Array α) :
    xs.filter f = xs.filterMap fun a => if f a then some a else none :=
  (Array.filterMap_eq_filter (as := xs) (w := rfl)).symm.trans
    (filterMap_congr (fun a => by cases h : f a <;> simp [Option.guard, h]) xs)

theorem fuse_forIn_filterMap {α : Type u} {γ : Type x} {β : Type v} {m : Type v → Type w} [Monad m]
    (f : α → Option γ) (g : γ → β → m (ForInStep β)) (init : β) (xs : Array α) :
    forIn (xs.filterMap f) init g = forSome xs.size (fun i h => f xs[i]) init g :=
  forSome_eq _ _ _ _ _ (xs.toList.map f) (by simp) (by simp) (by simp [List.filterMap_map])

theorem fuse_forIn_filter {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : α → Bool)
    (g : α → β → m (ForInStep β)) (init : β) (xs : Array α) : forIn (xs.filter f) init g =
      forSome xs.size (fun i h => let a := xs[i]; if f a then some a else none) init g :=
  forSome_eq _ _ _ _ _ (xs.toList.map fun a => if f a then some a else none) (by simp) (by simp)
    (by rw [filter_eq_filterMap]; simp [List.filterMap_map])

theorem fuse_forIn_map {α : Type u} {γ : Type x} {β : Type v} {m : Type v → Type w} [Monad m]
    (f : α → γ) (g : γ → β → m (ForInStep β)) (init : β) (xs : Array α) :
    forIn (xs.map f) init g = forIn xs init fun a b => g (f a) b := by
  have h (l : List α) : ∀ b : β, forIn (l.map f) b g = forIn l b fun a b => g (f a) b := by
    induction l with
    | nil => intro b; rfl
    | cons a l ih => intro b; simp only [List.map_cons, List.forIn_cons, ih]
  rw [← Array.forIn_toList, ← Array.forIn_toList, Array.toList_map, h]

theorem fuse_forIn_range {β : Type v} {m : Type v → Type w} [Monad m] (g : Nat → β → m (ForInStep β))
    (init : β) (n : Nat) :
    forIn (Array.range n) init g = forSome n (fun i _ => some i) init g :=
  forSome_eq _ _ _ _ _ ((List.range n).map some) (by simp) (by simp)
    (by simp [List.filterMap_map])

theorem fuse_forIn_zip {α : Type u} {γ : Type x} {β : Type v} {m : Type v → Type w} [Monad m]
    (g : α × γ → β → m (ForInStep β)) (init : β) (xs : Array α) (ys : Array γ) :
    forIn (xs.zip ys) init g = forSome (min xs.size ys.size) (fun i h =>
      some (xs[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)),
        ys[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)))) init g :=
  forSome_eq _ _ _ _ _ ((xs.zip ys).toList.map some) (by simp) (by simp)
    (by simp [List.filterMap_map])

/-- A `for` over what `f` keeps of the numbers below `n`. -/
theorem fuse_forIn_filterMap_range {γ : Type x} {β : Type v} {m : Type v → Type w} [Monad m]
    (f : Nat → Option γ) (g : γ → β → m (ForInStep β)) (init : β) (n : Nat) :
    forIn ((Array.range n).filterMap f) init g = forSome n (fun i _ => f i) init g :=
  forSome_eq _ _ _ _ _ ((List.range n).map f) (by simp) (by simp) (by simp [List.filterMap_map])

theorem fuse_forIn_filterMap_zip {α : Type u} {δ : Type y} {γ : Type x} {β : Type v}
    {m : Type v → Type w} [Monad m] (f : α × δ → Option γ) (g : γ → β → m (ForInStep β)) (init : β)
    (xs : Array α) (ys : Array δ) :
    forIn ((xs.zip ys).filterMap f) init g = forSome (min xs.size ys.size) (fun i h =>
      f (xs[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)),
        ys[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)))) init g :=
  forSome_eq _ _ _ _ _ ((xs.zip ys).toList.map f) (by simp) (by simp) (by simp [List.filterMap_map])

theorem fuse_forIn_filter_range {β : Type v} {m : Type v → Type w} [Monad m]
    (f : Nat → Bool) (g : Nat → β → m (ForInStep β)) (init : β) (n : Nat) :
    forIn ((Array.range n).filter f) init g =
      forSome n (fun i _ => if f i then some i else none) init g := by
  rw [filter_eq_filterMap, fuse_forIn_filterMap_range]

theorem fuse_forIn_filter_zip {α : Type u} {δ : Type y} {β : Type v} {m : Type v → Type w} [Monad m]
    (f : α × δ → Bool) (g : α × δ → β → m (ForInStep β)) (init : β) (xs : Array α) (ys : Array δ) :
    forIn ((xs.zip ys).filter f) init g = forSome (min xs.size ys.size) (fun i h =>
      let a := (xs[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)),
        ys[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)))
      if f a then some a else none) init g := by
  rw [filter_eq_filterMap, fuse_forIn_filterMap_zip]

/-! Two stages that make an array are one stage. -/
theorem fuse_filterMap_filterMap {α : Type u} {β : Type v} {γ : Type w} (f : α → Option β)
    (g : β → Option γ) (xs : Array α) : (xs.filterMap f).filterMap g =
      xs.filterMap fun a => match f a with | some b => g b | none => none := by
  rw [Array.filterMap_filterMap]; congr; funext a; cases f a <;> rfl

theorem fuse_filterMap_map {α : Type u} {β : Type v} {γ : Type w} (f : α → β) (g : β → Option γ)
    (xs : Array α) : (xs.map f).filterMap g = xs.filterMap fun a => g (f a) := by
  rw [Array.filterMap_map]; rfl

theorem fuse_filterMap_filter {α : Type u} {β : Type v} (f : α → Bool) (g : α → Option β)
    (xs : Array α) : (xs.filter f).filterMap g = xs.filterMap fun a => if f a then g a else none := by
  rw [filter_eq_filterMap, fuse_filterMap_filterMap]; congr; funext a; cases f a <;> rfl

theorem fuse_filter_map {α : Type u} {β : Type v} (f : α → β) (g : β → Bool) (xs : Array α) :
    (xs.map f).filter g = xs.filterMap fun a => let b := f a; if g b then some b else none := by
  rw [filter_eq_filterMap, fuse_filterMap_map]

theorem fuse_filter_filter {α : Type u} (f g : α → Bool) (xs : Array α) :
    (xs.filter f).filter g = xs.filter fun a => if f a then g a else false := by
  rw [Array.filter_filter]; congr; funext a; cases f a <;> simp

theorem fuse_filter_filterMap {α : Type u} {β : Type v} (f : α → Option β) (g : β → Bool)
    (xs : Array α) : (xs.filterMap f).filter g =
      xs.filterMap fun a => match f a with | some b => if g b then some b else none | none => none := by
  rw [filter_eq_filterMap, fuse_filterMap_filterMap]

theorem map_eq_filterMap {α : Type u} {β : Type v} (g : α → β) (xs : Array α) :
    xs.map g = xs.filterMap fun a => some (g a) :=
  (Array.filterMap_eq_map (as := xs) (w := rfl)).symm.trans (filterMap_congr (fun _ => rfl) xs)

theorem fuse_map_filter {α : Type u} {β : Type v} (f : α → Bool) (g : α → β) (xs : Array α) :
    (xs.filter f).map g = xs.filterMap fun a => if f a then some (g a) else none := by
  rw [map_eq_filterMap, fuse_filterMap_filter]

theorem fuse_map_filterMap {α : Type u} {β : Type v} {γ : Type w} (f : α → Option β) (g : β → γ)
    (xs : Array α) : (xs.filterMap f).map g =
      xs.filterMap fun a => match f a with | some b => some (g b) | none => none := by
  rw [map_eq_filterMap, fuse_filterMap_filterMap]

/-! Arrays made from a range or from pairs. -/
theorem filterMap_eq_foldl {α : Type u} {β : Type v} (g : α → Option β) (xs : Array α) (c : Nat) :
    xs.filterMap g = xs.foldl (fun bs a => match g a with | some b => bs.push b | none => bs)
      (Array.emptyWithCapacity c) := by
  have h (l : List α) : ∀ bs : Array β, (l.foldl (fun bs a => match g a with
      | some b => bs.push b | none => bs) bs).toList = bs.toList ++ l.filterMap g := by
    induction l with
    | nil => simp
    | cons a l ih => intro bs; rw [List.foldl_cons, ih]; cases h : g a <;> simp [h]
  apply Array.toList_inj.1
  rw [← Array.foldl_toList, h, Array.toList_filterMap]; simp

theorem map_eq_foldl {α : Type u} {β : Type v} (g : α → β) (xs : Array α) (c : Nat) :
    xs.map g = xs.foldl (fun bs a => bs.push (g a)) (Array.emptyWithCapacity c) := by
  rw [map_eq_filterMap, filterMap_eq_foldl _ _ c]

theorem fuse_filterMap_range {α : Type u} (g : Nat → Option α) (n : Nat) : (Array.range n).filterMap g =
    n.fold (fun i _ bs => match g i with | some b => bs.push b | none => bs) #[] := by
  rw [filterMap_eq_foldl _ _ 0, fuse_foldl_range]; rfl

theorem fuse_filter_range (g : Nat → Bool) (n : Nat) : (Array.range n).filter g =
    n.fold (fun i _ bs => if g i then bs.push i else bs) #[] := by
  rw [filter_eq_filterMap, fuse_filterMap_range]; congr 1; funext i _ bs; cases g i <;> rfl

theorem fuse_map_range {α : Type u} (g : Nat → α) (n : Nat) : (Array.range n).map g =
    n.fold (fun i _ bs => bs.push (g i)) (Array.emptyWithCapacity n) := by
  rw [map_eq_foldl _ _ n, fuse_foldl_range]

theorem fuse_filterMap_zip {α : Type u} {β : Type v} {γ : Type w} (g : α × β → Option γ)
    (xs : Array α) (ys : Array β) : (xs.zip ys).filterMap g =
      (min xs.size ys.size).fold (fun i h bs => match g (xs[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)),
          ys[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))) with | some b => bs.push b | none => bs) #[] := by
  rw [filterMap_eq_foldl _ _ 0, fuse_foldl_zip]; rfl

theorem fuse_filter_zip {α : Type u} {β : Type v} (g : α × β → Bool)
    (xs : Array α) (ys : Array β) : (xs.zip ys).filter g =
      (min xs.size ys.size).fold (fun i h bs =>
        let a := (xs[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)),
          ys[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)))
        if g a then bs.push a else bs) #[] := by
  rw [filter_eq_filterMap, fuse_filterMap_zip]; congr 1; funext i _ bs
  cases h : g (xs[i], ys[i]) <;> simp [h]

theorem fuse_map_zip {α : Type u} {β : Type v} {γ : Type w} (g : α × β → γ)
    (xs : Array α) (ys : Array β) : (xs.zip ys).map g =
      (min xs.size ys.size).fold (fun i h bs => bs.push (g (xs[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)),
          ys[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)))))
        (Array.emptyWithCapacity (min xs.size ys.size)) := by
  rw [map_eq_foldl _ _ _, fuse_foldl_zip]

/-! `zipIdx`: the elements with their places. Over an array the place is the counter of the loop. Over
a list the loop counts, in a state that `SplitState` takes apart. -/
theorem fuse_foldl_zipIdx {α : Type u} {γ : Type w} (g : γ → α × Nat → γ) (init : γ)
    (xs : Array α) (k : Nat) : (xs.zipIdx k).foldl g init =
      xs.size.fold (fun i h b => g b (xs[i], k + i)) init := by
  rw [foldl_eq_fold g init (xs.zipIdx k) xs.size (by simp)]
  simp

theorem fuse_forIn_zipIdx {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (g : α × Nat → β → m (ForInStep β)) (init : β) (xs : Array α) (k : Nat) :
    forIn (xs.zipIdx k) init g = forSome xs.size (fun i h => some (xs[i], k + i)) init g :=
  forSome_eq _ _ _ _ _ ((xs.zipIdx k).toList.map some) (by simp) (by simp)
    (by simp [List.filterMap_map])

theorem fuse_forIn_filterMap_zipIdx {α : Type u} {γ : Type x} {β : Type v} {m : Type v → Type w}
    [Monad m] (f : α × Nat → Option γ) (g : γ → β → m (ForInStep β)) (init : β) (xs : Array α) (k : Nat) :
    forIn ((xs.zipIdx k).filterMap f) init g = forSome xs.size (fun i h => f (xs[i], k + i)) init g :=
  forSome_eq _ _ _ _ _ ((xs.zipIdx k).toList.map f) (by simp) (by simp) (by simp [List.filterMap_map])

theorem fuse_forIn_filter_zipIdx {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (f : α × Nat → Bool) (g : α × Nat → β → m (ForInStep β)) (init : β) (xs : Array α) (k : Nat) :
    forIn ((xs.zipIdx k).filter f) init g = forSome xs.size (fun i h =>
      let a := (xs[i], k + i)
      if f a then some a else none) init g := by
  rw [filter_eq_filterMap, fuse_forIn_filterMap_zipIdx]

theorem fuse_filterMap_zipIdx {α : Type u} {γ : Type w} (g : α × Nat → Option γ) (xs : Array α)
    (k : Nat) : (xs.zipIdx k).filterMap g =
      xs.size.fold (fun i h bs => match g (xs[i], k + i) with | some b => bs.push b | none => bs) #[] := by
  rw [filterMap_eq_foldl _ _ 0, fuse_foldl_zipIdx]; rfl

theorem fuse_filter_zipIdx {α : Type u} (g : α × Nat → Bool) (xs : Array α) (k : Nat) :
    (xs.zipIdx k).filter g = xs.size.fold (fun i h bs =>
      let a := (xs[i], k + i)
      if g a then bs.push a else bs) #[] := by
  rw [filter_eq_filterMap, fuse_filterMap_zipIdx]; congr 1; funext i _ bs
  cases h : g (xs[i], k + i) <;> simp [h]

theorem fuse_map_zipIdx {α : Type u} {γ : Type w} (g : α × Nat → γ) (xs : Array α) (k : Nat) :
    (xs.zipIdx k).map g = xs.size.fold (fun i h bs => bs.push (g (xs[i], k + i)))
      (Array.emptyWithCapacity xs.size) := by
  rw [map_eq_foldl _ _ _, fuse_foldl_zipIdx]

theorem fuse_list_foldl_zipIdx {α : Type u} {γ : Type w} (g : γ → α × Nat → γ) (init : γ)
    (xs : List α) (k : Nat) : (xs.zipIdx k).foldl g init =
      (xs.foldl (fun (s : γ × Nat) a => (g s.1 (a, s.2), s.2 + 1)) (init, k)).1 := by
  induction xs generalizing init k with
  | nil => rfl
  | cons a l ih => simp [List.zipIdx_cons, ih]

theorem fuse_list_forIn_zipIdx {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] [LawfulMonad m]
    (g : α × Nat → β → m (ForInStep β)) (init : β) (xs : List α) (k : Nat) :
    forIn (xs.zipIdx k) init g = (do
      let s ← forIn xs (init, k) fun a (s : β × Nat) => do
        match ← g (a, s.2) s.1 with
        | .done b => pure (.done (b, s.2))
        | .yield b => pure (.yield (b, s.2 + 1))
      pure s.1) := by
  induction xs generalizing init k with
  | nil => simp
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.forIn_cons, bind_assoc]
    congr 1; funext r
    cases r <;> simp [ih]

/-! Counting and searching. -/
theorem fuse_size_map {α : Type u} {β : Type v} (f : α → β) (xs : Array α) :
    (xs.map f).size = xs.size := Array.size_map

theorem fuse_countP_map {α : Type u} {β : Type v} (f : α → β) (g : β → Bool) (xs : Array α) :
    (xs.map f).countP g = xs.countP fun a => g (f a) := by rw [Array.countP_map]; rfl

theorem fuse_countP_filter {α : Type u} (f g : α → Bool) (xs : Array α) :
    (xs.filter f).countP g = xs.countP fun a => if f a then g a else false := by
  rw [Array.countP_filter]; congr; funext a; cases f a <;> simp

theorem countP_eq_foldl {α : Type u} (g : α → Bool) (xs : Array α) :
    xs.countP g = xs.foldl (fun c a => if g a then c + 1 else c) 0 := by
  have h (l : List α) : ∀ c, l.foldl (fun c a => if g a then c + 1 else c) c = c + l.countP g := by
    induction l with
    | nil => simp
    | cons a l ih => intro c; rw [List.foldl_cons, ih, List.countP_cons]; split <;> omega
  rw [← Array.foldl_toList, h, Nat.zero_add, Array.countP_toList]

/-- `countP` runs from the last element to the first, so the count of a filter is a `foldl`. -/
theorem fuse_size_filter {α : Type u} (f : α → Bool) (xs : Array α) :
    (xs.filter f).size = xs.foldl (fun c a => if f a then c + 1 else c) 0 := by
  rw [← countP_eq_foldl, Array.countP_eq_size_filter]

theorem fuse_size_filterMap {α : Type u} {β : Type v} (f : α → Option β) (xs : Array α) :
    (xs.filterMap f).size = xs.foldl (fun c a => if (f a).isSome then c + 1 else c) 0 := by
  rw [← countP_eq_foldl, Array.size_filterMap_eq_countP]

theorem fuse_countP_range (g : Nat → Bool) (n : Nat) : (Array.range n).countP g =
    n.fold (fun i _ c => if g i then c + 1 else c) 0 := by
  rw [countP_eq_foldl, fuse_foldl_range]

theorem fuse_countP_zip {α : Type u} {β : Type v} (g : α × β → Bool) (xs : Array α) (ys : Array β) :
    (xs.zip ys).countP g = (min xs.size ys.size).fold (fun i h c =>
      if g (xs[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)),
        ys[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))) then c + 1 else c) 0 := by
  rw [countP_eq_foldl, fuse_foldl_zip]

theorem fuse_any_map {α : Type u} {β : Type v} (f : α → β) (g : β → Bool) (xs : Array α) :
    (xs.map f).any g = xs.any fun a => g (f a) := by rw [Array.any_map]; rfl

theorem fuse_any_filter {α : Type u} (f g : α → Bool) (xs : Array α) :
    (xs.filter f).any g = xs.any fun a => if f a then g a else false := by
  rw [Array.any_filter]; congr; funext a; cases f a <;> simp

theorem fuse_all_map {α : Type u} {β : Type v} (f : α → β) (g : β → Bool) (xs : Array α) :
    (xs.map f).all g = xs.all fun a => g (f a) := by rw [Array.all_map]; rfl

theorem fuse_all_filter {α : Type u} (f g : α → Bool) (xs : Array α) :
    (xs.filter f).all g = xs.all fun a => if f a then g a else true := by
  rw [Array.all_filter]; congr; funext a; cases f a <;> simp

theorem fuse_foldr_map {α : Type u} {β : Type v} {γ : Type w} (f : α → β) (g : β → γ → γ) (init : γ)
    (xs : Array α) : (xs.map f).foldr g init = xs.foldr (fun a c => g (f a) c) init := by
  rw [Array.foldr_map]

theorem fuse_foldr_filter {α : Type u} {γ : Type w} (f : α → Bool) (g : α → γ → γ) (init : γ)
    (xs : Array α) : (xs.filter f).foldr g init = xs.foldr (fun a c => if f a then g a c else c) init := by
  rw [Array.foldr_filter]

theorem fuse_sum_map {α : Type u} {β : Type v} [Add β] [Zero β] (f : α → β) (xs : Array α) :
    (xs.map f).sum = xs.foldr (fun a c => f a + c) 0 := by
  unfold Array.sum; rw [fuse_foldr_map]

theorem fuse_sum_filter {α : Type u} [Add α] [Zero α] (f : α → Bool) (xs : Array α) :
    (xs.filter f).sum = xs.foldr (fun a c => if f a then a + c else c) 0 := by
  unfold Array.sum; rw [fuse_foldr_filter]

theorem fuse_foldlM_map {α : Type u} {β : Type x} {γ : Type v} {m : Type v → Type w} [Monad m]
    (f : α → β) (g : γ → β → m γ) (init : γ) (xs : Array α) :
    (xs.map f).foldlM g init = xs.foldlM (fun c a => g c (f a)) init := by
  rw [Array.size_map]; exact Array.foldlM_map (w := rfl)

theorem fuse_list_forIn_map {α : Type u} {γ : Type x} {β : Type v} {m : Type v → Type w} [Monad m]
    (f : α → γ) (g : γ → β → m (ForInStep β)) (init : β) (xs : List α) :
    forIn (xs.map f) init g = forIn xs init fun a b => g (f a) b := by
  induction xs generalizing init with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.forIn_cons, ih]

/-! ### Loop states of several values

A `for` with two or more variables keeps them in a pair (or a pair of pairs), which costs an object in
each step, and a box for each machine word. `apart2` to `apart8` keep the parts as separate arguments.
`mk` puts a state together and `el` takes one apart; `law` holds by `rfl` for every structure. The body
runs with the same states in the same order, in every monad, so nothing else can change. -/
/-- What `upto` still needs once its start value is known. -/
abbrev Run (β : Type v) (m : Type v → Type w) := (stop : UInt32) → (p : Nat → Prop) →
  (∀ n, p n → p (n+1)) → ((i : UInt32) → i.toNat < stop.toNat → p i.toNat → β → m (ForInStep β)) →
  (i : UInt32) → p i.toNat → m β

/-- `run` does what `upto` does from `b`. -/
def Runs {β : Type v} {m : Type v → Type w} [Monad m] (run : Run β m) (b : β) : Prop :=
  ∀ stop p hp f i hi, run stop p hp f i hi = upto stop p hp f i hi b

/-- `upto` whose state is 2 values. -/
@[specialize] def apart2 {A1 A2 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → β) (el : β → (A1 → A2 → m β) → m β) (stop : UInt32) (p : Nat → Prop)
    (hp : ∀ n, p n → p (n+1)) (f : (i : UInt32) → i.toNat < stop.toNat → p i.toNat →
      A1 → A2 → m (ForInStep β))
    (i : UInt32) (hi : p i.toNat) (a1 : A1) (a2 : A2) : m β :=
  if lt : i.toNat < stop.toNat then
    have : stop.toNat - (i + 1).toNat < stop.toNat - i.toNat := by rw [succ_toNat lt]; omega
    do
      match ← f i lt hi a1 a2 with
      | .done b => pure b
      | .yield b => el b fun a1 a2 => apart2 mk el stop p hp f (i+1) (succ_toNat lt ▸ hp _ hi) a1 a2
  else pure (mk a1 a2)
termination_by stop.toNat - i.toNat

theorem split2 {A1 A2 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → β) (el : β → (A1 → A2 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 => g (mk a1 a2)) = g b) (a1 : A1) (a2 : A2) :
    Runs (fun stop p hp f i hi => apart2 mk el stop p hp
      (fun i lt hi a1 a2 => f i lt hi (mk a1 a2)) i hi a1 a2) (mk a1 a2) := by
  intro stop p hp f i hi
  show apart2 mk el stop p hp (fun i lt hi a1 a2 => f i lt hi (mk a1 a2)) i hi a1 a2 = _
  generalize hk : stop.toNat - i.toNat = n
  induction n generalizing i a1 a2 with
  | zero => rw [apart2, upto, dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ n ih =>
    have lt : i.toNat < stop.toNat := by omega
    rw [apart2, upto, dite_eq_left lt, dite_eq_left lt]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b =>
      simp only [fun a1 a2 => ih a1 a2 (i+1) (succ_toNat lt ▸ hp _ hi) (by rw [succ_toNat lt]; omega)]
      exact law _ b

/-- `upto` whose state is 3 values. -/
@[specialize] def apart3 {A1 A2 A3 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → β) (el : β → (A1 → A2 → A3 → m β) → m β) (stop : UInt32) (p : Nat → Prop)
    (hp : ∀ n, p n → p (n+1)) (f : (i : UInt32) → i.toNat < stop.toNat → p i.toNat →
      A1 → A2 → A3 → m (ForInStep β))
    (i : UInt32) (hi : p i.toNat) (a1 : A1) (a2 : A2) (a3 : A3) : m β :=
  if lt : i.toNat < stop.toNat then
    have : stop.toNat - (i + 1).toNat < stop.toNat - i.toNat := by rw [succ_toNat lt]; omega
    do
      match ← f i lt hi a1 a2 a3 with
      | .done b => pure b
      | .yield b => el b fun a1 a2 a3 => apart3 mk el stop p hp f (i+1) (succ_toNat lt ▸ hp _ hi) a1 a2 a3
  else pure (mk a1 a2 a3)
termination_by stop.toNat - i.toNat

theorem split3 {A1 A2 A3 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → β) (el : β → (A1 → A2 → A3 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 => g (mk a1 a2 a3)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) :
    Runs (fun stop p hp f i hi => apart3 mk el stop p hp
      (fun i lt hi a1 a2 a3 => f i lt hi (mk a1 a2 a3)) i hi a1 a2 a3) (mk a1 a2 a3) := by
  intro stop p hp f i hi
  show apart3 mk el stop p hp (fun i lt hi a1 a2 a3 => f i lt hi (mk a1 a2 a3)) i hi a1 a2 a3 = _
  generalize hk : stop.toNat - i.toNat = n
  induction n generalizing i a1 a2 a3 with
  | zero => rw [apart3, upto, dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ n ih =>
    have lt : i.toNat < stop.toNat := by omega
    rw [apart3, upto, dite_eq_left lt, dite_eq_left lt]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b =>
      simp only [fun a1 a2 a3 => ih a1 a2 a3 (i+1) (succ_toNat lt ▸ hp _ hi) (by rw [succ_toNat lt]; omega)]
      exact law _ b

/-- `upto` whose state is 4 values. -/
@[specialize] def apart4 {A1 A2 A3 A4 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → β) (el : β → (A1 → A2 → A3 → A4 → m β) → m β) (stop : UInt32) (p : Nat → Prop)
    (hp : ∀ n, p n → p (n+1)) (f : (i : UInt32) → i.toNat < stop.toNat → p i.toNat →
      A1 → A2 → A3 → A4 → m (ForInStep β))
    (i : UInt32) (hi : p i.toNat) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) : m β :=
  if lt : i.toNat < stop.toNat then
    have : stop.toNat - (i + 1).toNat < stop.toNat - i.toNat := by rw [succ_toNat lt]; omega
    do
      match ← f i lt hi a1 a2 a3 a4 with
      | .done b => pure b
      | .yield b => el b fun a1 a2 a3 a4 => apart4 mk el stop p hp f (i+1) (succ_toNat lt ▸ hp _ hi) a1 a2 a3 a4
  else pure (mk a1 a2 a3 a4)
termination_by stop.toNat - i.toNat

theorem split4 {A1 A2 A3 A4 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → β) (el : β → (A1 → A2 → A3 → A4 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 => g (mk a1 a2 a3 a4)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) :
    Runs (fun stop p hp f i hi => apart4 mk el stop p hp
      (fun i lt hi a1 a2 a3 a4 => f i lt hi (mk a1 a2 a3 a4)) i hi a1 a2 a3 a4) (mk a1 a2 a3 a4) := by
  intro stop p hp f i hi
  show apart4 mk el stop p hp (fun i lt hi a1 a2 a3 a4 => f i lt hi (mk a1 a2 a3 a4)) i hi a1 a2 a3 a4 = _
  generalize hk : stop.toNat - i.toNat = n
  induction n generalizing i a1 a2 a3 a4 with
  | zero => rw [apart4, upto, dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ n ih =>
    have lt : i.toNat < stop.toNat := by omega
    rw [apart4, upto, dite_eq_left lt, dite_eq_left lt]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b =>
      simp only [fun a1 a2 a3 a4 => ih a1 a2 a3 a4 (i+1) (succ_toNat lt ▸ hp _ hi) (by rw [succ_toNat lt]; omega)]
      exact law _ b

/-- `upto` whose state is 5 values. -/
@[specialize] def apart5 {A1 A2 A3 A4 A5 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → m β) → m β) (stop : UInt32) (p : Nat → Prop)
    (hp : ∀ n, p n → p (n+1)) (f : (i : UInt32) → i.toNat < stop.toNat → p i.toNat →
      A1 → A2 → A3 → A4 → A5 → m (ForInStep β))
    (i : UInt32) (hi : p i.toNat) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) : m β :=
  if lt : i.toNat < stop.toNat then
    have : stop.toNat - (i + 1).toNat < stop.toNat - i.toNat := by rw [succ_toNat lt]; omega
    do
      match ← f i lt hi a1 a2 a3 a4 a5 with
      | .done b => pure b
      | .yield b => el b fun a1 a2 a3 a4 a5 => apart5 mk el stop p hp f (i+1) (succ_toNat lt ▸ hp _ hi) a1 a2 a3 a4 a5
  else pure (mk a1 a2 a3 a4 a5)
termination_by stop.toNat - i.toNat

theorem split5 {A1 A2 A3 A4 A5 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 => g (mk a1 a2 a3 a4 a5)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) :
    Runs (fun stop p hp f i hi => apart5 mk el stop p hp
      (fun i lt hi a1 a2 a3 a4 a5 => f i lt hi (mk a1 a2 a3 a4 a5)) i hi a1 a2 a3 a4 a5) (mk a1 a2 a3 a4 a5) := by
  intro stop p hp f i hi
  show apart5 mk el stop p hp (fun i lt hi a1 a2 a3 a4 a5 => f i lt hi (mk a1 a2 a3 a4 a5)) i hi a1 a2 a3 a4 a5 = _
  generalize hk : stop.toNat - i.toNat = n
  induction n generalizing i a1 a2 a3 a4 a5 with
  | zero => rw [apart5, upto, dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ n ih =>
    have lt : i.toNat < stop.toNat := by omega
    rw [apart5, upto, dite_eq_left lt, dite_eq_left lt]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b =>
      simp only [fun a1 a2 a3 a4 a5 => ih a1 a2 a3 a4 a5 (i+1) (succ_toNat lt ▸ hp _ hi) (by rw [succ_toNat lt]; omega)]
      exact law _ b

/-- `upto` whose state is 6 values. -/
@[specialize] def apart6 {A1 A2 A3 A4 A5 A6 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → m β) → m β) (stop : UInt32) (p : Nat → Prop)
    (hp : ∀ n, p n → p (n+1)) (f : (i : UInt32) → i.toNat < stop.toNat → p i.toNat →
      A1 → A2 → A3 → A4 → A5 → A6 → m (ForInStep β))
    (i : UInt32) (hi : p i.toNat) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) : m β :=
  if lt : i.toNat < stop.toNat then
    have : stop.toNat - (i + 1).toNat < stop.toNat - i.toNat := by rw [succ_toNat lt]; omega
    do
      match ← f i lt hi a1 a2 a3 a4 a5 a6 with
      | .done b => pure b
      | .yield b => el b fun a1 a2 a3 a4 a5 a6 => apart6 mk el stop p hp f (i+1) (succ_toNat lt ▸ hp _ hi) a1 a2 a3 a4 a5 a6
  else pure (mk a1 a2 a3 a4 a5 a6)
termination_by stop.toNat - i.toNat

theorem split6 {A1 A2 A3 A4 A5 A6 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 a6 => g (mk a1 a2 a3 a4 a5 a6)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) :
    Runs (fun stop p hp f i hi => apart6 mk el stop p hp
      (fun i lt hi a1 a2 a3 a4 a5 a6 => f i lt hi (mk a1 a2 a3 a4 a5 a6)) i hi a1 a2 a3 a4 a5 a6) (mk a1 a2 a3 a4 a5 a6) := by
  intro stop p hp f i hi
  show apart6 mk el stop p hp (fun i lt hi a1 a2 a3 a4 a5 a6 => f i lt hi (mk a1 a2 a3 a4 a5 a6)) i hi a1 a2 a3 a4 a5 a6 = _
  generalize hk : stop.toNat - i.toNat = n
  induction n generalizing i a1 a2 a3 a4 a5 a6 with
  | zero => rw [apart6, upto, dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ n ih =>
    have lt : i.toNat < stop.toNat := by omega
    rw [apart6, upto, dite_eq_left lt, dite_eq_left lt]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b =>
      simp only [fun a1 a2 a3 a4 a5 a6 => ih a1 a2 a3 a4 a5 a6 (i+1) (succ_toNat lt ▸ hp _ hi) (by rw [succ_toNat lt]; omega)]
      exact law _ b

/-- `upto` whose state is 7 values. -/
@[specialize] def apart7 {A1 A2 A3 A4 A5 A6 A7 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → m β) → m β) (stop : UInt32) (p : Nat → Prop)
    (hp : ∀ n, p n → p (n+1)) (f : (i : UInt32) → i.toNat < stop.toNat → p i.toNat →
      A1 → A2 → A3 → A4 → A5 → A6 → A7 → m (ForInStep β))
    (i : UInt32) (hi : p i.toNat) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) : m β :=
  if lt : i.toNat < stop.toNat then
    have : stop.toNat - (i + 1).toNat < stop.toNat - i.toNat := by rw [succ_toNat lt]; omega
    do
      match ← f i lt hi a1 a2 a3 a4 a5 a6 a7 with
      | .done b => pure b
      | .yield b => el b fun a1 a2 a3 a4 a5 a6 a7 => apart7 mk el stop p hp f (i+1) (succ_toNat lt ▸ hp _ hi) a1 a2 a3 a4 a5 a6 a7
  else pure (mk a1 a2 a3 a4 a5 a6 a7)
termination_by stop.toNat - i.toNat

theorem split7 {A1 A2 A3 A4 A5 A6 A7 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 a6 a7 => g (mk a1 a2 a3 a4 a5 a6 a7)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) :
    Runs (fun stop p hp f i hi => apart7 mk el stop p hp
      (fun i lt hi a1 a2 a3 a4 a5 a6 a7 => f i lt hi (mk a1 a2 a3 a4 a5 a6 a7)) i hi a1 a2 a3 a4 a5 a6 a7) (mk a1 a2 a3 a4 a5 a6 a7) := by
  intro stop p hp f i hi
  show apart7 mk el stop p hp (fun i lt hi a1 a2 a3 a4 a5 a6 a7 => f i lt hi (mk a1 a2 a3 a4 a5 a6 a7)) i hi a1 a2 a3 a4 a5 a6 a7 = _
  generalize hk : stop.toNat - i.toNat = n
  induction n generalizing i a1 a2 a3 a4 a5 a6 a7 with
  | zero => rw [apart7, upto, dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ n ih =>
    have lt : i.toNat < stop.toNat := by omega
    rw [apart7, upto, dite_eq_left lt, dite_eq_left lt]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b =>
      simp only [fun a1 a2 a3 a4 a5 a6 a7 => ih a1 a2 a3 a4 a5 a6 a7 (i+1) (succ_toNat lt ▸ hp _ hi) (by rw [succ_toNat lt]; omega)]
      exact law _ b

/-- `upto` whose state is 8 values. -/
@[specialize] def apart8 {A1 A2 A3 A4 A5 A6 A7 A8 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → m β) → m β) (stop : UInt32) (p : Nat → Prop)
    (hp : ∀ n, p n → p (n+1)) (f : (i : UInt32) → i.toNat < stop.toNat → p i.toNat →
      A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → m (ForInStep β))
    (i : UInt32) (hi : p i.toNat) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) (a8 : A8) : m β :=
  if lt : i.toNat < stop.toNat then
    have : stop.toNat - (i + 1).toNat < stop.toNat - i.toNat := by rw [succ_toNat lt]; omega
    do
      match ← f i lt hi a1 a2 a3 a4 a5 a6 a7 a8 with
      | .done b => pure b
      | .yield b => el b fun a1 a2 a3 a4 a5 a6 a7 a8 => apart8 mk el stop p hp f (i+1) (succ_toNat lt ▸ hp _ hi) a1 a2 a3 a4 a5 a6 a7 a8
  else pure (mk a1 a2 a3 a4 a5 a6 a7 a8)
termination_by stop.toNat - i.toNat

theorem split8 {A1 A2 A3 A4 A5 A6 A7 A8 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 a6 a7 a8 => g (mk a1 a2 a3 a4 a5 a6 a7 a8)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) (a8 : A8) :
    Runs (fun stop p hp f i hi => apart8 mk el stop p hp
      (fun i lt hi a1 a2 a3 a4 a5 a6 a7 a8 => f i lt hi (mk a1 a2 a3 a4 a5 a6 a7 a8)) i hi a1 a2 a3 a4 a5 a6 a7 a8) (mk a1 a2 a3 a4 a5 a6 a7 a8) := by
  intro stop p hp f i hi
  show apart8 mk el stop p hp (fun i lt hi a1 a2 a3 a4 a5 a6 a7 a8 => f i lt hi (mk a1 a2 a3 a4 a5 a6 a7 a8)) i hi a1 a2 a3 a4 a5 a6 a7 a8 = _
  generalize hk : stop.toNat - i.toNat = n
  induction n generalizing i a1 a2 a3 a4 a5 a6 a7 a8 with
  | zero => rw [apart8, upto, dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ n ih =>
    have lt : i.toNat < stop.toNat := by omega
    rw [apart8, upto, dite_eq_left lt, dite_eq_left lt]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b =>
      simp only [fun a1 a2 a3 a4 a5 a6 a7 a8 => ih a1 a2 a3 a4 a5 a6 a7 a8 (i+1) (succ_toNat lt ▸ hp _ hi) (by rw [succ_toNat lt]; omega)]
      exact law _ b

/-! The library's loops with `run` in the place of `upto`. -/
@[inline] def arrRun {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (as : Array α)
    (b : β) (f : (a : α) → a ∈ as → β → m (ForInStep β)) (run : Run β m) : m β :=
  if h : as.size ≤ limit then
    run (UInt32.ofNat as.size) (fun _ => True) (fun _ _ => trivial) (fun i lt _ b =>
      have hi : i.toUSize.toNat < as.size := by
        rw [UInt32.toNat_toUSize]; rw [ofNat_toNat h] at lt; exact lt
      f (as.uget i.toUSize hi) (Array.getElem_mem hi) b) 0 trivial
  else uptoNat as.size (fun i lt b => f as[i] (Array.getElem_mem lt) b) 0 b

theorem split_array' {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (xs : Array α)
    (init : β) (g : (a : α) → a ∈ xs → β → m (ForInStep β)) (run : Run β m) (h : Runs run init) :
    forIn' xs init g = arrRun xs init g run := by
  rw [arrForIn'_eq]; unfold arrForIn' arrRun
  split
  · exact (h ..).symm
  · rfl

theorem split_array {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (xs : Array α)
    (init : β) (g : α → β → m (ForInStep β)) (run : Run β m) (h : Runs run init) :
    forIn xs init g = arrRun xs init (fun a _ b => g a b) run :=
  split_array' xs init (fun a _ b => g a b) run h

@[inline] def bytesRun {β : Type v} {m : Type v → Type w} [Monad m] (as : ByteArray)
    (b : β) (f : UInt8 → β → m (ForInStep β)) (run : Run β m) : m β :=
  if h : as.size ≤ limit then
    run (UInt32.ofNat as.size) (fun _ => True) (fun _ _ => trivial) (fun i lt _ b =>
      f (as.uget i.toUSize (by
        rw [UInt32.toNat_toUSize]; rw [ofNat_toNat h] at lt; exact lt)) b) 0 trivial
  else uptoNat as.size (fun i _ b => f as[i] b) 0 b

theorem split_bytes {β : Type v} {m : Type v → Type w} [Monad m] (xs : ByteArray)
    (init : β) (g : UInt8 → β → m (ForInStep β)) (run : Run β m) (h : Runs run init) :
    forIn xs init g = bytesRun xs init g run := by
  refine (bytesForIn_eq xs init g).trans ?_
  unfold bytesForIn bytesRun
  split
  · exact (h ..).symm
  · rfl

@[inline] def floatsRun {β : Type v} {m : Type v → Type w} [Monad m] (as : FloatArray)
    (b : β) (f : Float → β → m (ForInStep β)) (run : Run β m) : m β :=
  if h : as.size ≤ limit then
    run (UInt32.ofNat as.size) (fun _ => True) (fun _ _ => trivial) (fun i lt _ b =>
      f (as.uget i.toUSize (by
        rw [UInt32.toNat_toUSize]; rw [ofNat_toNat h] at lt; exact lt)) b) 0 trivial
  else uptoNat as.size (fun i _ b => f as[i] b) 0 b

theorem split_floats {β : Type v} {m : Type v → Type w} [Monad m] (xs : FloatArray)
    (init : β) (g : Float → β → m (ForInStep β)) (run : Run β m) (h : Runs run init) :
    forIn xs init g = floatsRun xs init g run := by
  refine (floatsForIn_eq xs init g).trans ?_
  unfold floatsForIn floatsRun
  split
  · exact (h ..).symm
  · rfl

open Std.Legacy in
@[inline] def rangeRun {β : Type v} {m : Type v → Type w} [Monad m] (r : Range) (init : β)
    (f : (i : Nat) → i ∈ r → β → m (ForInStep β)) (run : Run β m) : m β :=
  if h : r.step = 1 ∧ r.stop ≤ limit then
    if hs : r.start < r.stop then
      run (UInt32.ofNat r.stop) (r.start ≤ ·) (fun _ h => Nat.le_succ_of_le h)
        (fun i lt lo b => f i.toNat
          ⟨lo, by rw [ofNat_toNat h.2] at lt; exact lt, by rw [h.1]; exact Nat.mod_one _⟩ b)
        (UInt32.ofNat r.start)
        (by rw [ofNat_toNat (Nat.le_trans (Nat.le_of_lt hs) h.2)]; exact Nat.le_refl _)
    else pure init
  else Range.forIn' r init f

theorem split_range' {β : Type v} {m : Type v → Type w} [Monad m] (xs : Std.Legacy.Range) (init : β)
    (g : (i : Nat) → i ∈ xs → β → m (ForInStep β)) (run : Run β m) (h : Runs run init) :
    forIn' xs init g = rangeRun xs init g run := by
  refine (rangeForIn'_eq xs init g).trans ?_
  unfold rangeForIn' rangeRun
  split
  · split
    · exact (h ..).symm
    · rfl
  · rfl

theorem split_range {β : Type v} {m : Type v → Type w} [Monad m] (xs : Std.Legacy.Range) (init : β)
    (g : Nat → β → m (ForInStep β)) (run : Run β m) (h : Runs run init) :
    forIn xs init g = rangeRun xs init (fun i _ b => g i b) run :=
  split_range' xs init (fun i _ b => g i b) run h

theorem split_foldl {α : Type u} {β : Type v} (xs : Array α) (init : β) (g : β → α → β)
    (run : Run β Id) (h : Runs run init) :
    xs.foldl g init = Id.run (arrRun xs init (fun a _ b => pure (.yield (g b a))) run) := by
  rw [← split_array xs init (fun a b => pure (.yield (g b a))) run h]
  simp

theorem fold_eq_upto {β : Type v} (n : Nat) (g : (i : Nat) → i < n → β → β) : ∀ (k i : Nat) (b : β),
    n - i = k → foldUptoNat (m := Id) n (fun i lt b => pure (g i lt b)) i b =
      uptoNat (m := Id) n (fun i lt b => pure (.yield (g i lt b))) i b
  | 0, i, b, h => by rw [foldUptoNat, uptoNat, dite_eq_right (by omega), dite_eq_right (by omega)]
  | k+1, i, b, h => by
    rw [foldUptoNat, uptoNat, dite_eq_left (by omega), dite_eq_left (by omega)]
    exact fold_eq_upto n g k (i+1) _ (by omega)

@[inline] def countRun {β : Type v} (n : Nat) (init : β) (g : (i : Nat) → i < n → β → β)
    (run : Run β Id) : β :=
  if h : n ≤ limit then
    Id.run (run (UInt32.ofNat n) (fun _ => True) (fun _ _ => trivial)
      (fun i lt _ b => pure (.yield (g i.toNat (by rw [ofNat_toNat h] at lt; exact lt) b))) 0 trivial)
  else Id.run (foldUptoNat (m := Id) n (fun i lt b => pure (g i lt b)) 0 init)

theorem split_fold {β : Type v} (n : Nat) (init : β) (g : (i : Nat) → i < n → β → β)
    (run : Run β Id) (h : Runs run init) : n.fold g init = countRun n init g run := by
  rw [fold_eq_nat]; unfold countRun
  split
  · rename_i hn
    rw [h, fold_eq_upto n g _ 0 init rfl,
      upto_eq _ n (ofNat_toNat hn) _ _ _ (fun i lt b => pure (.yield (g i lt b))) (fun _ _ _ _ => rfl)]
    rfl
  · rfl

/-- `forSome` with `run` in the place of its word loop. A `none` is one empty step here, so this needs
    a lawful monad. -/
@[inline] def someRun {γ : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (n : Nat)
    (sel : (i : Nat) → i < n → Option γ) (b : β) (g : γ → β → m (ForInStep β)) (run : Run β m) : m β :=
  if h : n ≤ limit then
    run (UInt32.ofNat n) (fun _ => True) (fun _ _ => trivial) (fun i lt _ b =>
      match sel i.toNat (by rw [ofNat_toNat h] at lt; exact lt) with
      | none => pure (.yield b)
      | some a => g a b) 0 trivial
  else someUptoNat n sel g 0 b

theorem someUpto_eq_upto {γ : Type u} {β : Type v} {m : Type v → Type w} [Monad m] [LawfulMonad m]
    (stop : UInt32) (sel : (i : UInt32) → i.toNat < stop.toNat → Option γ)
    (g : γ → β → m (ForInStep β)) : ∀ (n : Nat) (i : UInt32) (b : β), stop.toNat - i.toNat = n →
      someUpto stop sel g i b = upto stop (fun _ => True) (fun _ _ => trivial) (fun i lt _ b =>
        match sel i lt with
        | none => pure (.yield b)
        | some a => g a b) i trivial b
  | 0, i, b, h => by rw [someUpto, upto, dite_eq_right (by omega), dite_eq_right (by omega)]
  | n+1, i, b, h => by
    have lt : i.toNat < stop.toNat := by omega
    have next (b : β) := someUpto_eq_upto stop sel g n (i+1) b (by rw [succ_toNat lt]; omega)
    rw [someUpto, upto, dite_eq_left lt, dite_eq_left lt]
    cases sel i lt with
    | none => simp only [next, pure_bind]
    | some a => simp only [next]

theorem split_some {γ : Type u} {β : Type v} {m : Type v → Type w} [Monad m] [LawfulMonad m] (xs : Nat)
    (sel : (i : Nat) → i < xs → Option γ) (init : β) (g : γ → β → m (ForInStep β)) (run : Run β m)
    (h : Runs run init) : forSome xs sel init g = someRun xs sel init g run := by
  unfold forSome someRun
  split
  · rw [h, someUpto_eq_upto _ _ _ _ _ _ rfl]
  · rfl

/-- `IO` obeys the monad laws. The library has no such instance; it is visible in this namespace only,
    so programs do not see it. -/
theorem lawful_est {ε σ : Type} : LawfulMonad (EST ε σ) := LawfulMonad.mk' _
  (id_map := fun x => by funext s; show (match x s with | .ok a s => EST.Out.ok (id a) s | .error e s => EST.Out.error e s) = _; cases x s <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    funext s
    show (match (match x s with | .ok a s => f a s | .error e s => .error e s) with
      | .ok a s => g a s | .error e s => .error e s) = (match x s with
      | .ok a s => (match f a s with | .ok a s => g a s | .error e s => .error e s) | .error e s => .error e s)
    cases x s <;> rfl)

theorem lawful_st {σ : Type} : LawfulMonad (ST σ) := LawfulMonad.mk' _
  (id_map := fun x => by funext s; show (match x s with | .mk a s => ST.Out.mk (id a) s) = _; cases x s; rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    funext s
    show (match (match x s with | .mk a s => f a s) with | .mk a s => g a s) =
      (match x s with | .mk a s => (match f a s with | .mk a s => g a s))
    cases x s; rfl)

scoped instance {ε : Type} : LawfulMonad (EIO ε) := lawful_est
scoped instance : LawfulMonad BaseIO := lawful_st

/-! ### Loops over a list with a state of several values

The same as above with the list in the place of the counter. `listApart2` … leave it to the compiler
whether the loop owns the list, so that a body may write into the elements of a list that nothing else
holds, or use its nodes again. `listRead2` … only read the list: the compiler would else take it apart
node by node just to make the final state in the last one. -/
/-- What a loop over a list still needs once its start value is known. -/
abbrev ListRun (α : Type u) (β : Type v) (m : Type v → Type w) :=
  (α → β → m (ForInStep β)) → List α → m β

/-- `run` does what `for` does from `b`. -/
def RunsList {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (run : ListRun α β m) (b : β) : Prop :=
  ∀ g l, run g l = forIn l b g

/-- `for` over a list whose state is 2 values. -/
@[specialize] def listApart2 {α : Type x} {A1 A2 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → β) (el : β → (A1 → A2 → m β) → m β)
    (f : α → A1 → A2 → m (ForInStep β)) : List α → A1 → A2 → m β
  | [], a1, a2 => pure (mk a1 a2)
  | a :: l, a1, a2 => do
    match ← f a a1 a2 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 => listApart2 mk el f l a1 a2

theorem splitList2 {α : Type x} {A1 A2 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → β) (el : β → (A1 → A2 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 => g (mk a1 a2)) = g b) (a1 : A1) (a2 : A2) :
    RunsList (fun g l => listApart2 mk el (fun (a : α) a1 a2 => g a (mk a1 a2)) l a1 a2) (mk a1 a2) := by
  intro g l
  show listApart2 mk el (fun a a1 a2 => g a (mk a1 a2)) l a1 a2 = _
  induction l generalizing a1 a2 with
  | nil => rfl
  | cons a l ih =>
    rw [listApart2, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 2 values, and which only reads the list. -/
@[specialize] def listRead2 {α : Type x} {A1 A2 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → β) (el : β → (A1 → A2 → m β) → m β)
    (f : α → A1 → A2 → m (ForInStep β)) : (@& List α) → A1 → A2 → m β
  | [], a1, a2 => pure (mk a1 a2)
  | a :: l, a1, a2 => do
    match ← f a a1 a2 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 => listRead2 mk el f l a1 a2

theorem readList2 {α : Type x} {A1 A2 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → β) (el : β → (A1 → A2 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 => g (mk a1 a2)) = g b) (a1 : A1) (a2 : A2) :
    RunsList (fun g l => listRead2 mk el (fun (a : α) a1 a2 => g a (mk a1 a2)) l a1 a2) (mk a1 a2) := by
  intro g l
  show listRead2 mk el (fun a a1 a2 => g a (mk a1 a2)) l a1 a2 = _
  induction l generalizing a1 a2 with
  | nil => rfl
  | cons a l ih =>
    rw [listRead2, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 3 values. -/
@[specialize] def listApart3 {α : Type x} {A1 A2 A3 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → β) (el : β → (A1 → A2 → A3 → m β) → m β)
    (f : α → A1 → A2 → A3 → m (ForInStep β)) : List α → A1 → A2 → A3 → m β
  | [], a1, a2, a3 => pure (mk a1 a2 a3)
  | a :: l, a1, a2, a3 => do
    match ← f a a1 a2 a3 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 => listApart3 mk el f l a1 a2 a3

theorem splitList3 {α : Type x} {A1 A2 A3 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → β) (el : β → (A1 → A2 → A3 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 => g (mk a1 a2 a3)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) :
    RunsList (fun g l => listApart3 mk el (fun (a : α) a1 a2 a3 => g a (mk a1 a2 a3)) l a1 a2 a3) (mk a1 a2 a3) := by
  intro g l
  show listApart3 mk el (fun a a1 a2 a3 => g a (mk a1 a2 a3)) l a1 a2 a3 = _
  induction l generalizing a1 a2 a3 with
  | nil => rfl
  | cons a l ih =>
    rw [listApart3, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 3 values, and which only reads the list. -/
@[specialize] def listRead3 {α : Type x} {A1 A2 A3 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → β) (el : β → (A1 → A2 → A3 → m β) → m β)
    (f : α → A1 → A2 → A3 → m (ForInStep β)) : (@& List α) → A1 → A2 → A3 → m β
  | [], a1, a2, a3 => pure (mk a1 a2 a3)
  | a :: l, a1, a2, a3 => do
    match ← f a a1 a2 a3 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 => listRead3 mk el f l a1 a2 a3

theorem readList3 {α : Type x} {A1 A2 A3 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → β) (el : β → (A1 → A2 → A3 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 => g (mk a1 a2 a3)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) :
    RunsList (fun g l => listRead3 mk el (fun (a : α) a1 a2 a3 => g a (mk a1 a2 a3)) l a1 a2 a3) (mk a1 a2 a3) := by
  intro g l
  show listRead3 mk el (fun a a1 a2 a3 => g a (mk a1 a2 a3)) l a1 a2 a3 = _
  induction l generalizing a1 a2 a3 with
  | nil => rfl
  | cons a l ih =>
    rw [listRead3, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 4 values. -/
@[specialize] def listApart4 {α : Type x} {A1 A2 A3 A4 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → β) (el : β → (A1 → A2 → A3 → A4 → m β) → m β)
    (f : α → A1 → A2 → A3 → A4 → m (ForInStep β)) : List α → A1 → A2 → A3 → A4 → m β
  | [], a1, a2, a3, a4 => pure (mk a1 a2 a3 a4)
  | a :: l, a1, a2, a3, a4 => do
    match ← f a a1 a2 a3 a4 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 a4 => listApart4 mk el f l a1 a2 a3 a4

theorem splitList4 {α : Type x} {A1 A2 A3 A4 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → β) (el : β → (A1 → A2 → A3 → A4 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 => g (mk a1 a2 a3 a4)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) :
    RunsList (fun g l => listApart4 mk el (fun (a : α) a1 a2 a3 a4 => g a (mk a1 a2 a3 a4)) l a1 a2 a3 a4) (mk a1 a2 a3 a4) := by
  intro g l
  show listApart4 mk el (fun a a1 a2 a3 a4 => g a (mk a1 a2 a3 a4)) l a1 a2 a3 a4 = _
  induction l generalizing a1 a2 a3 a4 with
  | nil => rfl
  | cons a l ih =>
    rw [listApart4, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 4 values, and which only reads the list. -/
@[specialize] def listRead4 {α : Type x} {A1 A2 A3 A4 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → β) (el : β → (A1 → A2 → A3 → A4 → m β) → m β)
    (f : α → A1 → A2 → A3 → A4 → m (ForInStep β)) : (@& List α) → A1 → A2 → A3 → A4 → m β
  | [], a1, a2, a3, a4 => pure (mk a1 a2 a3 a4)
  | a :: l, a1, a2, a3, a4 => do
    match ← f a a1 a2 a3 a4 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 a4 => listRead4 mk el f l a1 a2 a3 a4

theorem readList4 {α : Type x} {A1 A2 A3 A4 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → β) (el : β → (A1 → A2 → A3 → A4 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 => g (mk a1 a2 a3 a4)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) :
    RunsList (fun g l => listRead4 mk el (fun (a : α) a1 a2 a3 a4 => g a (mk a1 a2 a3 a4)) l a1 a2 a3 a4) (mk a1 a2 a3 a4) := by
  intro g l
  show listRead4 mk el (fun a a1 a2 a3 a4 => g a (mk a1 a2 a3 a4)) l a1 a2 a3 a4 = _
  induction l generalizing a1 a2 a3 a4 with
  | nil => rfl
  | cons a l ih =>
    rw [listRead4, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 5 values. -/
@[specialize] def listApart5 {α : Type x} {A1 A2 A3 A4 A5 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → m β) → m β)
    (f : α → A1 → A2 → A3 → A4 → A5 → m (ForInStep β)) : List α → A1 → A2 → A3 → A4 → A5 → m β
  | [], a1, a2, a3, a4, a5 => pure (mk a1 a2 a3 a4 a5)
  | a :: l, a1, a2, a3, a4, a5 => do
    match ← f a a1 a2 a3 a4 a5 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 a4 a5 => listApart5 mk el f l a1 a2 a3 a4 a5

theorem splitList5 {α : Type x} {A1 A2 A3 A4 A5 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 => g (mk a1 a2 a3 a4 a5)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) :
    RunsList (fun g l => listApart5 mk el (fun (a : α) a1 a2 a3 a4 a5 => g a (mk a1 a2 a3 a4 a5)) l a1 a2 a3 a4 a5) (mk a1 a2 a3 a4 a5) := by
  intro g l
  show listApart5 mk el (fun a a1 a2 a3 a4 a5 => g a (mk a1 a2 a3 a4 a5)) l a1 a2 a3 a4 a5 = _
  induction l generalizing a1 a2 a3 a4 a5 with
  | nil => rfl
  | cons a l ih =>
    rw [listApart5, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 5 values, and which only reads the list. -/
@[specialize] def listRead5 {α : Type x} {A1 A2 A3 A4 A5 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → m β) → m β)
    (f : α → A1 → A2 → A3 → A4 → A5 → m (ForInStep β)) : (@& List α) → A1 → A2 → A3 → A4 → A5 → m β
  | [], a1, a2, a3, a4, a5 => pure (mk a1 a2 a3 a4 a5)
  | a :: l, a1, a2, a3, a4, a5 => do
    match ← f a a1 a2 a3 a4 a5 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 a4 a5 => listRead5 mk el f l a1 a2 a3 a4 a5

theorem readList5 {α : Type x} {A1 A2 A3 A4 A5 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 => g (mk a1 a2 a3 a4 a5)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) :
    RunsList (fun g l => listRead5 mk el (fun (a : α) a1 a2 a3 a4 a5 => g a (mk a1 a2 a3 a4 a5)) l a1 a2 a3 a4 a5) (mk a1 a2 a3 a4 a5) := by
  intro g l
  show listRead5 mk el (fun a a1 a2 a3 a4 a5 => g a (mk a1 a2 a3 a4 a5)) l a1 a2 a3 a4 a5 = _
  induction l generalizing a1 a2 a3 a4 a5 with
  | nil => rfl
  | cons a l ih =>
    rw [listRead5, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 6 values. -/
@[specialize] def listApart6 {α : Type x} {A1 A2 A3 A4 A5 A6 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → m β) → m β)
    (f : α → A1 → A2 → A3 → A4 → A5 → A6 → m (ForInStep β)) : List α → A1 → A2 → A3 → A4 → A5 → A6 → m β
  | [], a1, a2, a3, a4, a5, a6 => pure (mk a1 a2 a3 a4 a5 a6)
  | a :: l, a1, a2, a3, a4, a5, a6 => do
    match ← f a a1 a2 a3 a4 a5 a6 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 a4 a5 a6 => listApart6 mk el f l a1 a2 a3 a4 a5 a6

theorem splitList6 {α : Type x} {A1 A2 A3 A4 A5 A6 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 a6 => g (mk a1 a2 a3 a4 a5 a6)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) :
    RunsList (fun g l => listApart6 mk el (fun (a : α) a1 a2 a3 a4 a5 a6 => g a (mk a1 a2 a3 a4 a5 a6)) l a1 a2 a3 a4 a5 a6) (mk a1 a2 a3 a4 a5 a6) := by
  intro g l
  show listApart6 mk el (fun a a1 a2 a3 a4 a5 a6 => g a (mk a1 a2 a3 a4 a5 a6)) l a1 a2 a3 a4 a5 a6 = _
  induction l generalizing a1 a2 a3 a4 a5 a6 with
  | nil => rfl
  | cons a l ih =>
    rw [listApart6, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 6 values, and which only reads the list. -/
@[specialize] def listRead6 {α : Type x} {A1 A2 A3 A4 A5 A6 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → m β) → m β)
    (f : α → A1 → A2 → A3 → A4 → A5 → A6 → m (ForInStep β)) : (@& List α) → A1 → A2 → A3 → A4 → A5 → A6 → m β
  | [], a1, a2, a3, a4, a5, a6 => pure (mk a1 a2 a3 a4 a5 a6)
  | a :: l, a1, a2, a3, a4, a5, a6 => do
    match ← f a a1 a2 a3 a4 a5 a6 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 a4 a5 a6 => listRead6 mk el f l a1 a2 a3 a4 a5 a6

theorem readList6 {α : Type x} {A1 A2 A3 A4 A5 A6 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 a6 => g (mk a1 a2 a3 a4 a5 a6)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) :
    RunsList (fun g l => listRead6 mk el (fun (a : α) a1 a2 a3 a4 a5 a6 => g a (mk a1 a2 a3 a4 a5 a6)) l a1 a2 a3 a4 a5 a6) (mk a1 a2 a3 a4 a5 a6) := by
  intro g l
  show listRead6 mk el (fun a a1 a2 a3 a4 a5 a6 => g a (mk a1 a2 a3 a4 a5 a6)) l a1 a2 a3 a4 a5 a6 = _
  induction l generalizing a1 a2 a3 a4 a5 a6 with
  | nil => rfl
  | cons a l ih =>
    rw [listRead6, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 7 values. -/
@[specialize] def listApart7 {α : Type x} {A1 A2 A3 A4 A5 A6 A7 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → m β) → m β)
    (f : α → A1 → A2 → A3 → A4 → A5 → A6 → A7 → m (ForInStep β)) : List α → A1 → A2 → A3 → A4 → A5 → A6 → A7 → m β
  | [], a1, a2, a3, a4, a5, a6, a7 => pure (mk a1 a2 a3 a4 a5 a6 a7)
  | a :: l, a1, a2, a3, a4, a5, a6, a7 => do
    match ← f a a1 a2 a3 a4 a5 a6 a7 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 a4 a5 a6 a7 => listApart7 mk el f l a1 a2 a3 a4 a5 a6 a7

theorem splitList7 {α : Type x} {A1 A2 A3 A4 A5 A6 A7 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 a6 a7 => g (mk a1 a2 a3 a4 a5 a6 a7)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) :
    RunsList (fun g l => listApart7 mk el (fun (a : α) a1 a2 a3 a4 a5 a6 a7 => g a (mk a1 a2 a3 a4 a5 a6 a7)) l a1 a2 a3 a4 a5 a6 a7) (mk a1 a2 a3 a4 a5 a6 a7) := by
  intro g l
  show listApart7 mk el (fun a a1 a2 a3 a4 a5 a6 a7 => g a (mk a1 a2 a3 a4 a5 a6 a7)) l a1 a2 a3 a4 a5 a6 a7 = _
  induction l generalizing a1 a2 a3 a4 a5 a6 a7 with
  | nil => rfl
  | cons a l ih =>
    rw [listApart7, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 7 values, and which only reads the list. -/
@[specialize] def listRead7 {α : Type x} {A1 A2 A3 A4 A5 A6 A7 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → m β) → m β)
    (f : α → A1 → A2 → A3 → A4 → A5 → A6 → A7 → m (ForInStep β)) : (@& List α) → A1 → A2 → A3 → A4 → A5 → A6 → A7 → m β
  | [], a1, a2, a3, a4, a5, a6, a7 => pure (mk a1 a2 a3 a4 a5 a6 a7)
  | a :: l, a1, a2, a3, a4, a5, a6, a7 => do
    match ← f a a1 a2 a3 a4 a5 a6 a7 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 a4 a5 a6 a7 => listRead7 mk el f l a1 a2 a3 a4 a5 a6 a7

theorem readList7 {α : Type x} {A1 A2 A3 A4 A5 A6 A7 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 a6 a7 => g (mk a1 a2 a3 a4 a5 a6 a7)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) :
    RunsList (fun g l => listRead7 mk el (fun (a : α) a1 a2 a3 a4 a5 a6 a7 => g a (mk a1 a2 a3 a4 a5 a6 a7)) l a1 a2 a3 a4 a5 a6 a7) (mk a1 a2 a3 a4 a5 a6 a7) := by
  intro g l
  show listRead7 mk el (fun a a1 a2 a3 a4 a5 a6 a7 => g a (mk a1 a2 a3 a4 a5 a6 a7)) l a1 a2 a3 a4 a5 a6 a7 = _
  induction l generalizing a1 a2 a3 a4 a5 a6 a7 with
  | nil => rfl
  | cons a l ih =>
    rw [listRead7, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 8 values. -/
@[specialize] def listApart8 {α : Type x} {A1 A2 A3 A4 A5 A6 A7 A8 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → m β) → m β)
    (f : α → A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → m (ForInStep β)) : List α → A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → m β
  | [], a1, a2, a3, a4, a5, a6, a7, a8 => pure (mk a1 a2 a3 a4 a5 a6 a7 a8)
  | a :: l, a1, a2, a3, a4, a5, a6, a7, a8 => do
    match ← f a a1 a2 a3 a4 a5 a6 a7 a8 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 a4 a5 a6 a7 a8 => listApart8 mk el f l a1 a2 a3 a4 a5 a6 a7 a8

theorem splitList8 {α : Type x} {A1 A2 A3 A4 A5 A6 A7 A8 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 a6 a7 a8 => g (mk a1 a2 a3 a4 a5 a6 a7 a8)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) (a8 : A8) :
    RunsList (fun g l => listApart8 mk el (fun (a : α) a1 a2 a3 a4 a5 a6 a7 a8 => g a (mk a1 a2 a3 a4 a5 a6 a7 a8)) l a1 a2 a3 a4 a5 a6 a7 a8) (mk a1 a2 a3 a4 a5 a6 a7 a8) := by
  intro g l
  show listApart8 mk el (fun a a1 a2 a3 a4 a5 a6 a7 a8 => g a (mk a1 a2 a3 a4 a5 a6 a7 a8)) l a1 a2 a3 a4 a5 a6 a7 a8 = _
  induction l generalizing a1 a2 a3 a4 a5 a6 a7 a8 with
  | nil => rfl
  | cons a l ih =>
    rw [listApart8, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

/-- `for` over a list whose state is 8 values, and which only reads the list. -/
@[specialize] def listRead8 {α : Type x} {A1 A2 A3 A4 A5 A6 A7 A8 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → m β) → m β)
    (f : α → A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → m (ForInStep β)) : (@& List α) → A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → m β
  | [], a1, a2, a3, a4, a5, a6, a7, a8 => pure (mk a1 a2 a3 a4 a5 a6 a7 a8)
  | a :: l, a1, a2, a3, a4, a5, a6, a7, a8 => do
    match ← f a a1 a2 a3 a4 a5 a6 a7 a8 with
    | .done b => pure b
    | .yield b => el b fun a1 a2 a3 a4 a5 a6 a7 a8 => listRead8 mk el f l a1 a2 a3 a4 a5 a6 a7 a8

theorem readList8 {α : Type x} {A1 A2 A3 A4 A5 A6 A7 A8 : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (mk : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → β) (el : β → (A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → m β) → m β)
    (law : ∀ (g : β → m β) (b : β), el b (fun a1 a2 a3 a4 a5 a6 a7 a8 => g (mk a1 a2 a3 a4 a5 a6 a7 a8)) = g b) (a1 : A1) (a2 : A2) (a3 : A3) (a4 : A4) (a5 : A5) (a6 : A6) (a7 : A7) (a8 : A8) :
    RunsList (fun g l => listRead8 mk el (fun (a : α) a1 a2 a3 a4 a5 a6 a7 a8 => g a (mk a1 a2 a3 a4 a5 a6 a7 a8)) l a1 a2 a3 a4 a5 a6 a7 a8) (mk a1 a2 a3 a4 a5 a6 a7 a8) := by
  intro g l
  show listRead8 mk el (fun a a1 a2 a3 a4 a5 a6 a7 a8 => g a (mk a1 a2 a3 a4 a5 a6 a7 a8)) l a1 a2 a3 a4 a5 a6 a7 a8 = _
  induction l generalizing a1 a2 a3 a4 a5 a6 a7 a8 with
  | nil => rfl
  | cons a l ih =>
    rw [listRead8, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done b => rfl
    | yield b => simp only [ih]; exact law (fun b => forIn l b g) b

@[inline] def listRun {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (as : List α)
    (f : α → β → m (ForInStep β)) (run : ListRun α β m) : m β := run f as

theorem split_list {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (xs : List α)
    (init : β) (g : α → β → m (ForInStep β)) (run : ListRun α β m) (h : RunsList run init) :
    forIn xs init g = listRun xs g run := (h g xs).symm

theorem split_list_foldl {α : Type u} {β : Type v} (xs : List α) (init : β) (g : β → α → β)
    (run : ListRun α β Id) (h : RunsList run init) :
    xs.foldl g init = Id.run (listRun xs (fun a b => pure (.yield (g b a))) run) := by
  rw [← split_list xs init (fun a b => pure (.yield (g b a))) run h]
  simp

end LeanNative.SafeLoops
