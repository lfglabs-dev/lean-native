import Plans.ByteComputes

/-!
# The loops that people write over a `ByteArray`

`xs.foldl f a`, `for b in xs do …`, a loop over the indices, and a function that calls itself with the next index: each is a left fold over the list of the
bytes. `is_fold` then reduces `BFold.Is` to three facts about one byte: the first state, one step, and the result.
-/

namespace Entry

open X86Lower LeanNative.Backend.TargetIR LeanNative.Loop

variable {γ β : Type} {m : Nat} [Word β m] {w : IntWidth}

/-! ## Loops as folds over a list -/

theorem foldl_loop (f : γ → UInt8 → γ) (xs : ByteArray) (stop : Nat) (h : stop ≤ xs.size) : ∀ (i j : Nat) (a : γ), i = stop - j →
    Id.run (ByteArray.foldlM.loop (m := Id) (fun a b => pure (f a b)) xs stop h i j a) = ((xs.data.toList.take stop).drop j).foldl f a
  | 0, j, a, e => by
    rw [ByteArray.foldlM.loop, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
    split <;> rfl
  | i + 1, j, a, e => by
    have hj : j < stop := by omega
    have hs : stop ≤ xs.data.toList.length := h
    rw [ByteArray.foldlM.loop, dite_eq_left hj, List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.foldl_cons, List.getElem_take]
    exact foldl_loop f xs stop h i (j + 1) _ (by omega)

/-- **`xs.foldl f a start stop`** is the fold over that part of the bytes. -/
theorem foldl_part (f : γ → UInt8 → γ) (a : γ) (xs : ByteArray) (start stop : Nat) :
    xs.foldl f a start stop = ((xs.data.toList.take stop).drop start).foldl f a := by
  unfold ByteArray.foldl ByteArray.foldlM
  dsimp only
  split
  · rename_i h; exact foldl_loop f xs stop h _ _ _ rfl
  · rename_i h
    have hs : xs.data.toList.length = xs.size := rfl
    rw [show xs.data.toList.take stop = xs.data.toList.take xs.size by rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]]
    exact foldl_loop f xs xs.size (Nat.le_refl _) _ _ _ rfl

/-- **`xs.foldl f a`.** -/
theorem foldl_bytes (f : γ → UInt8 → γ) (a : γ) (xs : ByteArray) : xs.foldl f a = xs.data.toList.foldl f a := by
  rw [foldl_part, List.drop_zero, show xs.size = xs.data.toList.length from rfl, List.take_length]

theorem forIn_loop (f : UInt8 → γ → γ) (xs : ByteArray) : ∀ (i : Nat) (h : i ≤ xs.size) (a : γ),
    Id.run (ByteArray.forIn.loop (m := Id) xs (fun b a => pure (ForInStep.yield (f b a))) i h a) =
      (xs.data.toList.drop (xs.size - i)).foldl (fun a b => f b a) a
  | 0, h, a => by
    rw [ByteArray.forIn.loop, Nat.sub_zero, show xs.size = xs.data.toList.length from rfl, List.drop_length]; rfl
  | i + 1, h, a => by
    have hs : xs.data.toList.length = xs.size := rfl
    rw [ByteArray.forIn.loop, List.drop_eq_getElem_cons (by omega), List.foldl_cons, show xs.size - (i + 1) + 1 = xs.size - i by omega]
    have e : xs.size - 1 - i = xs.size - (i + 1) := by omega
    have g : xs[xs.size - 1 - i]'(by omega) = xs.data.toList[xs.size - (i + 1)]'(by omega) := by
      show xs.data[xs.size - 1 - i]'(by show _ < xs.size; omega) = _
      rw [Array.getElem_toList]; congr 1
    show Id.run (ByteArray.forIn.loop xs _ i _ (f (xs[xs.size - 1 - i]'(by omega)) a)) = _
    rw [g]
    exact forIn_loop f xs i _ _

/-- **`for b in xs do a := f b a`.** -/
theorem forIn_bytes (f : UInt8 → γ → γ) (a : γ) (xs : ByteArray) :
    Id.run (forIn xs a fun b a => pure (ForInStep.yield (f b a))) = xs.data.toList.foldl (fun a b => f b a) a := by
  have := forIn_loop f xs xs.size (Nat.le_refl _) a
  rwa [Nat.sub_self, List.drop_zero] at this

/-- **A loop over the indices**: a function that calls itself with the next index, from `i` on. -/
theorem index_bytes (f : γ → UInt8 → γ) (xs : ByteArray) (go : Nat → γ → γ)
    (eq : ∀ i a, go i a = if h : i < xs.size then go (i + 1) (f a xs[i]) else a) : ∀ (n i : Nat) (a : γ), i + n = xs.size →
      go i a = (xs.data.toList.drop i).foldl f a
  | 0, i, a, e => by
    have hs : xs.data.toList.length = xs.size := rfl
    rw [eq, dite_eq_right (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, a, e => by
    have hs : xs.data.toList.length = xs.size := rfl
    rw [eq, dite_eq_left (show i < xs.size by omega), index_bytes f xs go eq n (i + 1) _ (by omega), List.drop_eq_getElem_cons (show i < xs.data.toList.length by omega), List.foldl_cons]
    rfl

/-- **`for i in [0:xs.size] do a := f a xs[i]!`**, with any way to read byte `i` that gives `xs[i]` below the size. -/
theorem range_bytes (f : γ → UInt8 → γ) (a : γ) (xs : ByteArray) (read : Nat → UInt8) (eq : ∀ i (h : i < xs.size), read i = xs[i]) :
    Id.run (forIn [0:xs.size] a fun i a => pure (ForInStep.yield (f a (read i)))) = xs.data.toList.foldl f a := by
  have l : xs.data.toList = (List.range xs.size).map read := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range]; rfl
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, eq i h1]; rfl
  rw [l, List.foldl_map, List.range_eq_range', Std.Legacy.Range.forIn_eq_forIn_range']
  show Id.run (forIn (List.range' 0 ((xs.size - 0 + 1 - 1) / 1) 1) a _) = _
  rw [show (xs.size - 0 + 1 - 1) / 1 = xs.size by omega]
  exact List.idRun_forIn_yield_eq_foldl _ _ _

/-! ## The simulation -/

/-- **A fold over the bytes is the loop `F`** if the states stay in the relation `R`. `R` says how the state words hold the state of the program. -/
theorem is_fold {F : BFold w} {f : ByteArray → β} (R : γ → BFold.State w → Prop) {a : γ} {next : γ → UInt8 → γ} {out : γ → β}
    (loop : ∀ xs, f xs = out (xs.data.toList.foldl next a)) (first : R a F.start)
    (step : ∀ s σ b, R s σ → R (next s b) (F.next σ b.toBitVec))
    (last : ∀ s σ, R s σ → (F.out.den σ 0).setWidth 64 = (Word.bits (out s)).setWidth 64) : F.Is f := by
  intro xs _
  rw [loop, BFold.den, bytesIn]
  refine last _ _ ?_
  generalize F.start = σ at first
  generalize a = s at first
  induction xs.data.toList generalizing s σ with
  | nil => exact first
  | cons b l ih => exact ih _ _ (step _ _ b first)

/-- One word of state: the program state is state word 0. -/
def One [Word γ w.bits] (s : γ) (σ : BFold.State w) : Prop := σ 0 = Word.bits s

/-- **One word of state**, which is also the result up to `out`. -/
theorem is_fold_one [Word γ w.bits] {t o : BTerm w.bits .word} {i : Nat} {f : ByteArray → β} {a : γ} {next : γ → UInt8 → γ} {out : γ → β}
    (loop : ∀ xs, f xs = out (xs.data.toList.foldl next a)) (first : BitVec.ofNat w.bits i = Word.bits a)
    (step : ∀ (s : γ) (b : UInt8) (σ : BFold.State w), σ 0 = Word.bits s → t.den σ b.toBitVec = Word.bits (next s b))
    (last : ∀ (s : γ) (σ : BFold.State w), σ 0 = Word.bits s → (o.den σ 0).setWidth 64 = (Word.bits (out s)).setWidth 64) :
    (⟨[i], [(0, t)], o⟩ : BFold w).Is f :=
  is_fold One loop first (fun s σ b h => by show BFold.put σ 0 _ 0 = _; exact (ite_eq_left rfl).trans (step s b σ h)) last

/-! ## Tables -/

/-- Entry `i` of a table of `UInt32`, as the term has it. -/
theorem entry32 (T : Array UInt32) (i : Nat) : (T[i]!).toBitVec = entryOf 32 (T.toList.map UInt32.toNat) i := by
  unfold entryOf
  rw [getElem!_def, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  cases T[i]? with
  | none => rfl
  | some x => exact (BitVec.eq_of_toNat_eq (by simp) : x.toBitVec = BitVec.ofNat _ x.toNat)

/-- Entry `i` of a table of `UInt64`. -/
theorem entry64 (T : Array UInt64) (i : Nat) : (T[i]!).toBitVec = entryOf 64 (T.toList.map UInt64.toNat) i := by
  unfold entryOf
  rw [getElem!_def, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  cases T[i]? with
  | none => rfl
  | some x => exact (BitVec.eq_of_toNat_eq (by simp) : x.toBitVec = BitVec.ofNat _ x.toNat)

/-! ## The bytes as a list that the kernel reduces fast -/

/-- The `size` bytes of the number `bytes`, by recursion. -/
def digits : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | n + 1, b => BitVec.ofNat 8 b :: digits n (b >>> 8)

theorem digits_get : ∀ (n b i : Nat) (h : i < (digits n b).length), (digits n b)[i] = BitVec.ofNat 8 (b >>> (8 * i))
  | n + 1, b, 0, _ => by simp [digits]
  | n + 1, b, i + 1, h => by
    simp only [digits, List.getElem_cons_succ]
    rw [digits_get, ← Nat.shiftRight_add, show 8 + 8 * i = 8 * (i + 1) by omega]

theorem length_digits : ∀ n b, (digits n b).length = n
  | 0, _ => rfl
  | n + 1, b => congrArg (· + 1) (length_digits n (b >>> 8))

theorem bits_digits (size bytes : Nat) : Installed.bits (bytesOf size bytes) = digits size bytes := by
  apply List.ext_getElem
  · rw [length_digits, Installed.bits, List.length_map, Array.length_toList]; exact size_bytesOf _ _
  · intro i h1 h2
    rw [digits_get]
    simp [Installed.bits, bytesOf]
    rfl

/-- `computes_word` with the bytes in this form. -/
theorem computes_digits {name : String} {F : BFold w} {fast : Option K} {f : ByteArray → β} (is : F.Is f) (right : ∀ k, fast = some k → Right F k)
    {g g' : Found} {size bytes : Nat} (hc : check (bytePlan name F fast) g g' (digits size bytes) = true) (fits : m ≤ 64 := by decide) :
    ComputesWord size bytes 3 f :=
  computes_word is right (by rw [bits_digits]; exact hc) fits

/-- `computes_word` for what the search finds: the equation is for the kernel. -/
theorem computes_found {name : String} {F : BFold w} {fast : Option K} {f : ByteArray → β} (is : F.Is f) (right : ∀ k, fast = some k → Right F k)
    {size bytes : Nat} (hc : (compile (bytePlan name F fast)).map (·.bytes) = some (digits size bytes)) (fits : m ≤ 64 := by decide) :
    ComputesWord size bytes 3 f := by
  obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp hc
  exact computes_digits is right (e ▸ compile_check hb) fits

theorem no_fast {F : BFold w} (k : K) (h : none = some k) : Right F k := nomatch h

end Entry
