import Image.Proof
import Image.Spec

/-!
# The reader of the checker agrees with the format

`Image/Elf.lean` and `Image/Spec.lean` read numbers, sections, symbols and names in the same way, for a file whose header the
checker accepts.
-/

namespace Image

open Spec

/-! ## Bytes and numbers -/

theorem byteAt_eq {f : ByteArray} {i : Nat} : byteAt f i = f.data[i]? := by
  unfold byteAt
  split
  · rename_i h
    exact (Array.getElem?_eq_getElem h).symm
  · rename_i h
    exact (Array.getElem?_eq_none (Nat.le_of_not_lt h)).symm

theorem data_eq {f : ByteArray} {i : Nat} {x : UInt8} : f.data[i]? = some x ↔ i < f.size ∧ f.get! i = x := by
  constructor
  · intro h
    refine ⟨?_, get_of_byteAt (byteAt_eq.trans h)⟩
    exact (Array.getElem?_eq_some_iff.1 h).1
  · rintro ⟨h, rfl⟩
    have e : f.data[i]? = some (f.data[i]'h) := Array.getElem?_eq_getElem h
    rw [e, get_of_byteAt (byteAt_eq.trans e)]

/-- The number that `num` computes. -/
def val (f : ByteArray) (n o : Nat) : Nat := (List.range n).foldr (fun i a => a * 256 + (f.get! (o + i)).toNat) 0

theorem val_succ (f : ByteArray) (n o : Nat) : val f (n + 1) o = val f n (o + 1) * 256 + (f.get! o).toNat := by
  unfold val
  rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Nat.add_zero]
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

theorem Num_iff {f : ByteArray} : ∀ {n o x : Nat}, Num f n o x ↔ (n = 0 ∨ o + n ≤ f.size) ∧ x = val f n o
  | 0, o, x => by simp [Num, val]
  | n + 1, o, x => by
    simp only [Num, Num_iff (n := n), data_eq, val_succ]
    constructor
    · rintro ⟨b, y, ⟨h, rfl⟩, ⟨h', rfl⟩, rfl⟩
      exact ⟨.inr (by omega), by omega⟩
    · rintro ⟨h, rfl⟩
      exact ⟨_, _, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩, by omega⟩

theorem num_iff {f : ByteArray} {n o x : Nat} (hn : 0 < n) : num f n o = .ok x ↔ Num f n o x := by
  rw [Num_iff]
  unfold num
  split <;> rename_i h
  · constructor
    · intro e; cases e; exact ⟨.inr h, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  · constructor
    · intro e; cases e
    · intro e; omega

theorem Num_eq {f : ByteArray} {n o x y : Nat} (h : Num f n o x) (h' : Num f n o y) : x = y :=
  (Num_iff.1 h).2.trans (Num_iff.1 h').2.symm

/-- A number of 8 bytes is two of 4. -/
theorem Num_halves {f : ByteArray} {o x : Nat} (h : Num f 8 o x) :
    Num f 4 o (x % 2 ^ 32) ∧ Num f 4 (o + 4) (x / 2 ^ 32) := by
  simp only [Num] at h ⊢
  obtain ⟨b0, _, h0, ⟨b1, _, h1, ⟨b2, _, h2, ⟨b3, _, h3, ⟨b4, _, h4, ⟨b5, _, h5, ⟨b6, _, h6, ⟨b7, _, h7, rfl, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  refine ⟨⟨b0, _, h0, ⟨b1, _, h1, ⟨b2, _, h2, ⟨b3, _, h3, rfl, rfl⟩, rfl⟩, rfl⟩, ?_⟩,
    ⟨b4, _, h4, ⟨b5, _, h5, ⟨b6, _, h6, ⟨b7, _, h7, rfl, rfl⟩, rfl⟩, rfl⟩, ?_⟩⟩ <;> omega

/-! ## Tables -/

theorem mapM_get {α β : Type} {g : α → Read β} : ∀ {l : List α} {l' : List β}, l.mapM g = .ok l' →
    l'.length = l.length ∧ ∀ (i : Nat) (x : α), l[i]? = some x → ∃ y, l'[i]? = some y ∧ g x = .ok y
  | [], _, h => by cases h; simp
  | x :: l, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok.1 h
    obtain ⟨ys, hys, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨h1, h2⟩ := mapM_get hys
    refine ⟨by simp [h1], fun i z hi => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ⊢; subst hi; exact ⟨y, rfl, hy⟩
    | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact h2 i z hi

theorem table_get {α : Type} {n size o : Nat} {g : Nat → Read α} {l : List α} (h : table n size o g = .ok l) :
    l.length = n ∧ ∀ i < n, ∃ y, l[i]? = some y ∧ g (o + i * size) = .ok y := by
  obtain ⟨h1, h2⟩ := mapM_get h
  exact ⟨by simpa using h1, fun i hi => h2 i i (by simp [hi])⟩

/-! ## Sections -/

def Sec.spec (s : Sec) : Spec.Section := ⟨s.type, s.flags, s.off, s.size, s.link, s.info, s.entry⟩

theorem section_iff {f : ByteArray} {h : Header} (hh : header f = .ok h) {i : Nat} {s : Spec.Section} :
    IsSection f i s ↔ ∃ q, h.secs[i]? = some q ∧ q.spec = s := by
  unfold header at hh
  simp only [need_iff, bind_ok] at hh
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 
    _, _, _, _, _, _, _, _, shnum, hnum, _, _, _, _, width, hwidth, _, hw, _, hcount, _, _, _, _, _, _, start, hstart, secs, hsecs, hr⟩ := hh
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw hcount
  subst hw
  obtain ⟨hl, hg⟩ := table_get hsecs
  rw [num_iff (by decide)] at hnum hwidth hstart
  have get : ∀ (i : Nat) (q : Sec), secs[i]? = some q → section' f (start + i * 64) = .ok q := by
    intro i q hq
    have hi := (List.getElem?_eq_some_iff.1 hq).1
    obtain ⟨y, hy, h⟩ := hg i (by omega)
    rw [hq] at hy; cases hy; exact h
  have fields : ∀ {o q}, section' f o = .ok q → Num f 4 (o + 4) q.type ∧ Num f 8 (o + 8) q.flags ∧ Num f 8 (o + 24) q.off ∧
      Num f 8 (o + 32) q.size ∧ Num f 4 (o + 40) q.link ∧ Num f 4 (o + 44) q.info ∧ Num f 8 (o + 56) q.entry := by
    intro o q h
    unfold section' at h
    simp only [bind_ok] at h
    obtain ⟨_, _, _, a, _, b, _, _, _, c, _, d, _, e, _, g, _, i, h⟩ := h
    cases h
    simp only [num_iff (show 0 < 4 by decide), num_iff (show 0 < 8 by decide)] at a b c d e g i
    exact ⟨a, b, c, d, e, g, i⟩
  constructor
  · rintro ⟨st, w, n, h1, h2, h3, h4, a, b, c, d, e, g, k⟩
    cases Num_eq h1 hstart
    cases Num_eq h2 hwidth
    have hn : n = shnum := by
      rcases h3 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Num_eq h hnum
      · have := Num_eq h hnum; omega
    subst hn
    obtain ⟨q, hq, hs⟩ := hg i h4
    obtain ⟨a', b', c', d', e', g', k'⟩ := fields hs
    refine ⟨q, hq, ?_⟩
    cases s
    simp only [Sec.spec, Spec.Section.mk.injEq]
    exact ⟨Num_eq a' a, Num_eq b' b, Num_eq c' c, Num_eq d' d, Num_eq e' e, Num_eq g' g, Num_eq k' k⟩
  · rintro ⟨q, hq, rfl⟩
    have hi : i < secs.length := (List.getElem?_eq_some_iff.1 hq).1
    exact ⟨start, 64, shnum, hstart, hwidth, .inl ⟨hnum, by omega⟩, by omega, fields (get i q hq)⟩

/-! ## Names -/

theorem sameBytes_iff {f code : ByteArray} {o : Nat} :
    sameBytes f o code = true ↔ ∀ i x, code.data[i]? = some x → f.data[o + i]? = some x := by
  unfold sameBytes
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, byteAt_eq]
  constructor
  · intro h i x hx
    rw [h i (Array.getElem?_eq_some_iff.1 hx).1, hx]
  · intro h i hi
    have : code.data[i]? = some (code.data[i]'hi) := Array.getElem?_eq_getElem hi
    rw [h i _ this, this]

theorem push_get {s : ByteArray} {b : UInt8} {i : Nat} {x : UInt8} :
    (s.push b).data[i]? = some x ↔ s.data[i]? = some x ∨ i = s.size ∧ x = b := by
  show (s.data.push b)[i]? = some x ↔ _
  have hs : s.size = s.data.size := rfl
  rw [Array.getElem?_push, hs]
  split
  · rename_i h; subst h; simp [eq_comm]
  · rename_i h; exact ⟨.inl, (·.resolve_right fun e => h e.1)⟩

theorem named_of_Str {f name : ByteArray} {s : Sym} (h : Str f s.name name) : named f name s = true := by
  refine sameBytes_iff.2 fun i x hx => ?_
  rcases push_get.1 hx with h' | ⟨rfl, rfl⟩
  · exact (h.1 i x h').2
  · exact h.2

theorem Str_of_named {f name : ByteArray} {s : Sym} (h : named f name s = true) (hz : ∀ (i : Nat) (x : UInt8), name.data[i]? = some x → x ≠ 0) :
    Str f s.name name :=
  ⟨fun i x hx => ⟨hz i x hx, sameBytes_iff.1 h i x (push_get.2 (.inl hx))⟩, sameBytes_iff.1 h _ 0 (push_get.2 (.inr ⟨rfl, rfl⟩))⟩

theorem cstringFrom_eq {f : ByteArray} : ∀ (l : List UInt8) (n o : Nat), l.length < n →
    (∀ (i : Nat) (x : UInt8), l[i]? = some x → x ≠ 0 ∧ f.data[o + i]? = some x) → f.data[o + l.length]? = some 0 → cstringFrom f n o = l
  | [], n + 1, o, _, _, h => by
    simp only [List.length_nil, Nat.add_zero, data_eq] at h
    simp [cstringFrom, h.2]
  | a :: l, n + 1, o, hn, h1, h2 => by
    simp only [List.length_cons] at hn h2
    obtain ⟨ha, hb⟩ := h1 0 a rfl
    have hb := (data_eq.1 hb).2
    simp only [Nat.add_zero] at hb
    rw [cstringFrom, hb, ite_eq_right ha, cstringFrom_eq l n (o + 1) (by omega) (fun i x hx => ?_) (by rw [← h2]; congr 1; omega)]
    obtain ⟨p, q⟩ := h1 (i + 1) x hx
    exact ⟨p, by rw [← q]; congr 1; omega⟩

theorem cstring_eq {f s : ByteArray} {o : Nat} (h : Str f o s) : cstring f o = s := by
  unfold cstring
  have hz := (data_eq.1 h.2).1
  have hs : s.size = s.data.toList.length := rfl
  rw [cstringFrom_eq s.data.toList (f.size - o) o (by omega) (fun i x hx => h.1 i x (by simpa using hx)) h.2]

theorem cstring_ne {f : ByteArray} {o i : Nat} {x : UInt8} (h : (cstring f o).data[i]? = some x) : x ≠ 0 := by
  have all : ∀ n o, ∀ x ∈ cstringFrom f n o, x ≠ 0 := by
    intro n
    induction n with
    | zero => simp [cstringFrom]
    | succ n ih =>
      intro o x hx
      rw [cstringFrom] at hx
      split at hx
      · simp at hx
      · rename_i hne
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hne
        · exact ih _ x hx
  refine all (f.size - o) o x (List.mem_of_getElem? (i := i) ?_)
  simpa [cstring] using h

/-! ## Symbols -/

/-- The symbol `q` as the checker reads it is `y`. -/
structure Sym.Is (f : ByteArray) (q : Sym) (y : Symbol) : Prop where
  name : Str f q.name y.name
  info : q.info = y.info
  sec : q.sec = y.shndx
  value : q.value = y.value
  size : q.size = y.size

theorem symbol_iff {f : ByteArray} {h : Header} (hh : header f = .ok h) {l : Nat} {t : Sec} (ht : h.secs[l]? = some t)
    (h2 : t.type = 2 ∨ t.type = 11) {cs : List Sym} (hc : symbols f h.secs t = .ok cs) {j : Nat} {y : Symbol} :
    IsSymbol f l j y ↔ ∃ q, cs[j]? = some q ∧ q.Is f y := by
  unfold symbols at hc
  simp only [need_iff, bind_ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨_, ⟨he, hs⟩, _, hin, hc⟩ := hc
  split at hc
  case h_2 => simp at hc
  rename_i str hstr
  simp only [need_iff, bind_ok] at hc
  obtain ⟨_, _, hc⟩ := hc
  obtain ⟨hl, hg⟩ := table_get hc
  simp only [need_iff, bind_ok, num_iff (show 0 < 1 by decide), num_iff (show 0 < 2 by decide), num_iff (show 0 < 4 by decide),
    num_iff (show 0 < 8 by decide)] at hg
  have back : ∀ (j : Nat) (q : Sym), cs[j]? = some q → j < t.size / 24 ∧ ∃ n, Num f 4 (t.off + j * 24) n ∧ q.name = str.off + n ∧
      Num f 1 (t.off + j * 24 + 4) q.info ∧ Num f 2 (t.off + j * 24 + 6) q.sec ∧ Num f 8 (t.off + j * 24 + 8) q.value ∧
      Num f 8 (t.off + j * 24 + 16) q.size := by
    intro j q hq
    have hj := (List.getElem?_eq_some_iff.1 hq).1
    obtain ⟨q', hq', n, hn, _, _, _, a, _, b, _, c, _, d, e⟩ := hg j (by omega)
    rw [hq] at hq'; cases hq'; cases e
    exact ⟨by omega, n, hn, rfl, a, b, c, d⟩
  constructor
  · rintro ⟨t', str', n, ht', _, hj, hstr', hn, hname, a, b, c, d⟩
    obtain ⟨_, e, rfl⟩ := (section_iff hh).1 ht'
    rw [ht] at e; cases e
    obtain ⟨_, e, rfl⟩ := (section_iff hh).1 hstr'
    have e : some str = some _ := hstr.symm.trans e
    cases e
    simp only [Sec.spec, he] at hj hn hname a b c d
    obtain ⟨q, hq, _⟩ := hg j (by omega)
    obtain ⟨_, n', hn', e, a', b', c', d'⟩ := back j q hq
    cases Num_eq hn hn'
    exact ⟨q, hq, by rw [e]; exact hname, Num_eq a' a, Num_eq b' b, Num_eq c' c, Num_eq d' d⟩
  · rintro ⟨q, hq, hy⟩
    obtain ⟨hj, n, hn, e, a, b, c, d⟩ := back j q hq
    refine ⟨t.spec, str.spec, n, (section_iff hh).2 ⟨t, ht, rfl⟩, h2, ?_, (section_iff hh).2 ⟨str, hstr, rfl⟩, ?_⟩ <;>
      simp only [Sec.spec, he]
    · omega
    · exact ⟨hn, e ▸ hy.name, hy.info ▸ a, hy.sec ▸ b, hy.value ▸ c, hy.size ▸ d⟩

/-- The table that `symtab` reads is the only section of type `SHT_SYMTAB`. -/
theorem symtab_only {f : ByteArray} {secs : List Sec} {cs : List Sym} (h : symtab f secs = .ok cs) :
    ∃ (l : Nat) (t : Sec), secs[l]? = some t ∧ t.type = 2 ∧ symbols f secs t = .ok cs ∧ ∀ q ∈ secs, q.type = 2 → q = t := by
  unfold symtab at h
  split at h
  case h_2 => cases h
  rename_i t ht
  have hm : t ∈ secs.filter (·.type = 2) := by rw [ht]; simp
  simp only [List.mem_filter, decide_eq_true_eq] at hm
  obtain ⟨l, hl⟩ := List.getElem?_of_mem hm.1
  refine ⟨l, t, hl, hm.2, h, fun q hq h2 => ?_⟩
  have : q ∈ secs.filter (·.type = 2) := List.mem_filter.2 ⟨hq, by simpa using h2⟩
  rw [ht] at this
  simpa using this

theorem function_ok {f : ByteArray} {syms : List Sym} {name : ByteArray} {s : Sym} (h : function f syms name = .ok s) :
    syms.filter (named f name) = [s] ∧ s.func = true := by
  unfold function at h
  split at h
  · simp only [need_iff, bind_ok] at h
    obtain ⟨_, h1, h⟩ := h
    cases h
    rename_i h2
    exact ⟨h2, h1⟩
  · cases h
  · cases h

end Image
