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
universe u v w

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

end LeanNative.SafeLoops
