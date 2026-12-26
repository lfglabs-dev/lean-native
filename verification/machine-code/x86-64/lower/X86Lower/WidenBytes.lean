import LeanNative.Roadmap.Loop.Static

/-!
# Words written twice

The vector step for the last rounds of a loop stores some words again. That changes nothing.
-/

namespace X86Lower.Wide

open LeanNative.Loop

theorem setB_data (b : ByteArray) (i : Nat) (u : UInt8) : (setB b i u).data = b.data.setIfInBounds i u := by
  unfold setB
  split
  · rename_i h
    exact (Array.setIfInBounds_def ..).trans (dite_eq_left h) |>.symm
  · rename_i h
    exact (Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt h)).symm

theorem setB_same (b : ByteArray) (i : Nat) (u v : UInt8) : setB (setB b i u) i v = setB b i v :=
  ByteArray.ext (by simp only [setB_data, Array.setIfInBounds_setIfInBounds])

theorem setB_swap (b : ByteArray) {i j : Nat} (h : i ≠ j) (u v : UInt8) : setB (setB b i u) j v = setB (setB b j v) i u :=
  ByteArray.ext (by simp only [setB_data]; exact Array.setIfInBounds_comm _ _ h)

theorem writeLE_setB (n : Nat) : ∀ (b : ByteArray) {i o : Nat} (_ : i < o) (u : UInt8) (v : Nat),
    writeLE (setB b i u) o n v = setB (writeLE b o n v) i u := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b i o h u v
    rw [writeLE, writeLE, setB_swap _ (Nat.ne_of_lt h), ih _ (by omega)]

theorem writeWords_setB (n : Nat) : ∀ (vs : List Nat) (b : ByteArray) {i o : Nat} (_ : i < o) (u : UInt8),
    writeWords (setB b i u) o n vs = setB (writeWords b o n vs) i u
  | [], _, _, _, _, _ => rfl
  | v :: vs, b, i, o, h, u => by
    rw [writeWords, writeWords, writeLE_setB n b h, writeWords_setB n vs _ (by omega)]

theorem writeLE_twice (n : Nat) : ∀ (b : ByteArray) (o v : Nat), writeLE (writeLE b o n v) o n v = writeLE b o n v := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b o v
    rw [writeLE, writeLE, ← writeLE_setB n _ (Nat.lt_succ_self o), setB_same, ih]

theorem writeLE_words (n q : Nat) (vs : List Nat) : ∀ (b : ByteArray) {o r : Nat} (_ : o + n ≤ r) (v : Nat),
    writeLE (writeWords b r q vs) o n v = writeWords (writeLE b o n v) r q vs := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b o r h v
    rw [writeLE, writeLE, ← writeWords_setB q vs b (by omega), ih _ (by omega)]

theorem writeWords_twice (n : Nat) : ∀ (vs : List Nat) (b : ByteArray) (o : Nat),
    writeWords (writeWords b o n vs) o n vs = writeWords b o n vs
  | [], _, _ => rfl
  | v :: vs, b, o => by
    rw [writeWords, writeWords, writeLE_words n n vs _ (Nat.le_refl _), writeLE_twice, writeWords_twice n vs]

theorem writeWords_append (n : Nat) : ∀ (us vs : List Nat) (b : ByteArray) (o : Nat),
    writeWords b o n (us ++ vs) = writeWords (writeWords b o n us) (o + n * us.length) n vs
  | [], _, _, _ => rfl
  | u :: us, vs, b, o => by
    rw [List.cons_append, writeWords, writeWords_append n us, writeWords, List.length_cons, Nat.mul_succ,
      show o + n + n * us.length = o + (n * us.length + n) by omega]

/-- Words `us` and then `vs` lie there already; `vs` again and `ws` behind it. -/
theorem writeWords_again (n : Nat) (us vs ws : List Nat) (b : ByteArray) (o : Nat) :
    writeWords (writeWords b o n (us ++ vs)) (o + n * us.length) n (vs ++ ws) = writeWords b o n (us ++ vs ++ ws) := by
  rw [writeWords_append n us vs, writeWords_append n vs ws, writeWords_twice, writeWords_append n (us ++ vs) ws,
    writeWords_append n us vs, List.length_append, Nat.mul_add, Nat.add_assoc]

end X86Lower.Wide
