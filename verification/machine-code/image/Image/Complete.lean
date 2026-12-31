import Image.Format

/-!
# No use is left out

Which relocations count, and what "the kernel" is, says `Image/Spec.lean`, a reading of the format that does not know `uses`.

`uses_complete`: in an object that `uses` accepts, every relocation, in a table with addends or without, whose symbol can
stand for the kernel is one of the reported uses, and it is a direct call in a loaded section of code.
`kernel_undefined`: no symbol of such an object with a name of the kernel is defined there. So no local symbol, no symbol of a
section with an addend and no weak symbol of the object is the kernel, and the object that defines the kernel is no such object.
`check_complete`, `calls_allowed`, `kernel_named_once`: the same for the whole check, with the final file.
-/

namespace Image

open Spec

/-- What `uses` has checked, before it looks into the sections. -/
theorem uses_ok {m : Machine} {name c : ByteArray} {us : List Caller} (h : uses m name c = .ok us) :
    ∃ hc cs found, header c = .ok hc ∧ symtab c hc.secs = .ok cs ∧
      (∀ s ∈ cs, named c name s = true → s.info = 0x10 ∧ s.sec = 0) ∧ (∀ s ∈ cs, detour c name s = false) ∧
      hc.secs.mapM (usesIn m name c hc.secs cs) = .ok found ∧ us = found.flatten := by
  unfold uses at h
  simp only [need_iff, bind_ok] at h
  obtain ⟨hc, hh, _, _, cs, hcs, _, h1, _, h2, _, _, found, hf, h⟩ := h
  cases h
  refine ⟨hc, cs, found, hh, hcs, fun s hs hn => ?_, fun s hs => ?_, hf, rfl⟩
  · simpa using List.all_eq_true.1 h1 s (List.mem_filter.2 ⟨hs, hn⟩)
  · simpa using List.all_eq_true.1 h2 s hs

theorem usesIn_type {m : Machine} {name c : ByteArray} {secs : List Sec} {cs : List Sym} {s : Sec} {l : List Caller}
    (h : usesIn m name c secs cs s = .ok l) : s.type ∈ objectSecs := by
  unfold usesIn at h
  rw [need_ok] at h
  simpa using h.1

theorem usesIn_mem {m : Machine} {name c : ByteArray} {secs : List Sec} {cs : List Sym} {s : Sec} {l : List Caller}
    (h : usesIn m name c secs cs s = .ok l) {u : Caller} (hu : u ∈ l) :
    ∃ t rs r i, useAt m c cs s t rs r i = .ok u := by
  unfold usesIn at h
  simp only [need_iff, bind_ok] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h; simp at hu
  simp only [need_iff, bind_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  case h_2 => simp at h
  simp only [need_iff, bind_ok] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  split at h
  · cases h; simp at hu
  simp only [need_iff, bind_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  obtain ⟨_, _, h⟩ := (mapM_ok h).2 u hu
  exact ⟨_, _, _, _, h⟩

/-- In an accepted object every table of symbols is the one that `uses` reads. -/
theorem symbol_read {m : Machine} {name c : ByteArray} {hc : Header} {cs : List Sym} {found : List (List Caller)}
    (hh : header c = .ok hc) (hcs : symtab c hc.secs = .ok cs)
    (hf : hc.secs.mapM (usesIn m name c hc.secs cs) = .ok found) {l j : Nat} {y : Symbol} (hy : IsSymbol c l j y) :
    ∃ q, cs[j]? = some q ∧ q.Is c y := by
  obtain ⟨t, _, _, ht, h2, _⟩ := id hy
  obtain ⟨q, hq, rfl⟩ := (section_iff hh).1 ht
  obtain ⟨_, _, hr⟩ := (mapM_get hf).2 l q hq
  have : q.type = 2 := by
    refine h2.resolve_right fun (h : q.type = 11) => ?_
    have := usesIn_type hr
    rw [h] at this
    exact absurd this (by decide)
  obtain ⟨_, t, _, _, hs, only⟩ := symtab_only hcs
  cases only q (List.mem_of_getElem? hq) this
  exact (symbol_iff hh hq (.inl this) hs).1 hy

/-- `detour` and `named` find every name that can stand for `name`. -/
theorem names_found {c name : ByteArray} {q : Sym} {y : Symbol} (hy : q.Is c y) (hn : Names name y.name) :
    (named c name q || detour c name q) = true := by
  simp only [detour, Bool.or_eq_true]
  rcases hn with h | ⟨v, h⟩ | h
  · exact .inl (named_of_Str (h ▸ hy.name))
  · refine .inr (.inl (sameBytes_iff.2 fun i x hx => (hy.name.1 i x ?_).2))
    rw [h, ByteArray.data_append, Array.getElem?_append_left (Array.getElem?_eq_some_iff.1 hx).1, hx]
  · exact .inr (.inr (named_of_Str (h ▸ hy.name)))

/-- A symbol whose name can stand for the kernel has the name of the kernel, and is not defined in the object. -/
theorem symbol_plain {c name : ByteArray} {cs : List Sym} (h1 : ∀ s ∈ cs, named c name s = true → s.info = 0x10 ∧ s.sec = 0)
    (h2 : ∀ s ∈ cs, detour c name s = false) {j : Nat} {q : Sym} {y : Symbol} (hq : cs[j]? = some q) (hy : q.Is c y)
    (hn : Names name y.name) : y.name = name ∧ y.info = 0x10 ∧ y.shndx = 0 ∧ named c name q = true := by
  have hm := List.mem_of_getElem? hq
  have hd := h2 q hm
  have hf := names_found hy hn
  rw [hd, Bool.or_false] at hf
  obtain ⟨a, b⟩ := h1 q hm hf
  refine ⟨?_, hy.info ▸ a, hy.sec ▸ b, hf⟩
  simp only [detour, Bool.or_eq_false_iff] at hd
  rcases hn with h | ⟨v, h⟩ | h
  · exact h
  · refine absurd (sameBytes_iff.2 fun i x hx => (hy.name.1 i x ?_).2) (Bool.eq_false_iff.1 hd.1)
    rw [h, ByteArray.data_append, Array.getElem?_append_left (Array.getElem?_eq_some_iff.1 hx).1, hx]
  · exact absurd (named_of_Str (h ▸ hy.name)) (Bool.eq_false_iff.1 hd.2)

/-- **The object does not define the kernel.** A symbol of an accepted object that can stand for the kernel, in any table of
symbols and whatever its binding, has the name of the kernel itself, is global, and is not defined in the object. -/
theorem kernel_undefined {m : Machine} {name c : ByteArray} {us : List Caller} (h : uses m name c = .ok us) {l j : Nat}
    {y : Symbol} (hy : IsSymbol c l j y) (hn : Names name y.name) : y.name = name ∧ y.info = 0x10 ∧ y.shndx = 0 := by
  obtain ⟨hc, cs, _, hh, hcs, h1, h2, hf, _⟩ := uses_ok h
  obtain ⟨q, hq, hy⟩ := symbol_read hh hcs hf hy
  obtain ⟨a, b, c, _⟩ := symbol_plain h1 h2 hq hy hn
  exact ⟨a, b, c⟩

/-- The use `u` of the object `c` is its relocation `r`, entry `k` of section `i`. -/
structure Caller.Is (m : Machine) (c : ByteArray) (i k : Nat) (r : Spec.Reloc) (u : Caller) : Prop where
  /-- The relocation changes section `r.target`, which is loaded and is code, at the address field of the branch. -/
  target : ∃ t, IsSection c r.target t ∧ t.alloc ∧ t.exec ∧ u.sec = r.target ∧
    u.place + u.call + m.branchField = t.off + r.off
  /-- It is one of a direct call or jump to the first byte of the kernel, and there is one in the object. -/
  type : r.type ∈ callReloc m
  addend : Addend c i k m.branchAddend
  branch : (branch m fun x => c.get! (u.place + u.call + x)).isSome = true
  inside : u.call + m.branchSize ≤ u.size
  /-- The name of every symbol whose range holds the first byte of the branch is one of the `holders`. -/
  holders : ∀ {l j z n}, IsSymbol c l j z → InSection c l j z r.target → n + m.branchField = r.off → z.value ≤ n →
    n < z.value + z.size → z.name ∈ u.holders
  /-- So is the calling function. -/
  named : u.name ∈ u.holders

theorem useAt_ok {m : Machine} {c : ByteArray} {cs : List Sym} {s t : Sec} {rs : List Image.Reloc} {r : Image.Reloc} {i : Nat}
    {u : Caller} (h : useAt m c cs s t rs r i = .ok u) :
    t.flags.testBit 2 = true ∧ r.type ∈ callReloc m ∧ num c 8 (s.off + 24 * i + 16) = .ok m.branchAddend ∧
      m.branchField ≤ r.off ∧ u.sec = s.info ∧ u.place + u.call + m.branchField = t.off + r.off ∧
      (branch m fun x => c.get! (u.place + u.call + x)).isSome = true ∧ u.call + m.branchSize ≤ u.size ∧
      (∀ q ∈ cs, q.sec = s.info → q.value ≤ r.off - m.branchField → r.off - m.branchField < q.value + q.size →
        cstring c q.name ∈ u.holders) ∧ u.name ∈ u.holders := by
  unfold useAt at h
  simp only [need_iff, bind_ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, ⟨h1, h2⟩, a, ha, _, rfl, _, ⟨h3, _⟩, _, h4, h⟩ := h
  split at h
  case h_2 => simp at h
  rename_i g hg
  simp only [need_iff, bind_ok] at h
  obtain ⟨_, _, h⟩ := h
  cases h
  have hm := List.mem_of_find?_eq_some hg
  have hg := List.find?_some hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨_, g1⟩, g2⟩, g3⟩ := hg
  have pos : 0 < m.branchSize := by cases m <;> decide
  have e : t.off + g.value + (r.off - m.branchField - g.value) = t.off + (r.off - m.branchField) := by omega
  refine ⟨h1, by simpa using h2, ha, h3, rfl, ?_, ?_, ?_, fun q hq p1 p2 p3 => ?_, ?_⟩
  · dsimp only; omega
  · dsimp only; rw [e]; exact h4
  · dsimp only; omega
  · exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, by simp [p1, p2, p3]⟩, rfl⟩
  · exact List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hm, by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨g1, g2⟩, by omega⟩⟩, rfl⟩

/-- **The uses are complete.** `r` is any relocation of the object `c`: an entry of any section of type `SHT_RELA` or `SHT_REL`,
with the symbol that it names in the table of its own `sh_link`. If this symbol can stand for the kernel, then the relocation
is one of the uses that `uses` reports, and a direct call in a loaded section. (So a use in a section that is not loaded is
refused too.) -/
theorem uses_complete {m : Machine} {name c : ByteArray} {us : List Caller} (h : uses m name c = .ok us) {i k : Nat}
    {r : Spec.Reloc} (hr : IsReloc c i k r) {y : Symbol} (hy : IsSymbol c r.table r.sym y) (hn : Names name y.name) :
    ∃ u ∈ us, u.Is m c i k r := by
  obtain ⟨hc, cs, found, hh, hcs, h1, h2, hf, rfl⟩ := uses_ok h
  obtain ⟨q, hq, hqy⟩ := symbol_read hh hcs hf hy
  obtain ⟨_, _, _, hnq⟩ := symbol_plain h1 h2 hq hqy hn
  obtain ⟨_, info, hs, ht, hk, htarget, _, hoff, hinfo, htype, hsym⟩ := hr
  obtain ⟨s, hsi, rfl⟩ := (section_iff hh).1 hs
  obtain ⟨l, hl, hu⟩ := (mapM_get hf).2 i s hsi
  have ht : s.type = 4 := by
    refine ht.resolve_right fun (h : s.type = 9) => ?_
    have := usesIn_type hu
    rw [h] at this
    exact absurd this (by decide)
  unfold usesIn at hu
  simp only [need_iff, bind_ok, ht, ne_eq, not_true_eq_false, ite_false, decide_eq_true_eq] at hu
  obtain ⟨_, _, _, _, _, he, hu⟩ := hu
  split at hu
  case h_2 => simp at hu
  rename_i t hti
  simp only [need_iff, bind_ok] at hu
  obtain ⟨_, _, rs, hrs, _, _, hu⟩ := hu
  simp only [Sec.spec] at hk htarget hoff hinfo
  rw [he] at hk hoff hinfo
  obtain ⟨g, hg, hgo, hgt, hgs⟩ : ∃ g, rs[k]? = some g ∧ g.off = r.off ∧ g.type = r.type ∧ g.sym = r.sym := by
    unfold relocs at hrs
    simp only [need_iff, bind_ok] at hrs
    obtain ⟨_, _, _, _, hrs⟩ := hrs
    obtain ⟨g, hg, hg'⟩ := (table_get hrs).2 k (by omega)
    simp only [bind_ok, num_iff (show 0 < 4 by decide), num_iff (show 0 < 8 by decide)] at hg'
    obtain ⟨_, a, _, b, _, d, e⟩ := hg'
    cases e
    obtain ⟨lo, hi⟩ := Num_halves hinfo
    exact ⟨_, hg, Num_eq a hoff, (Num_eq b lo).trans htype, (Num_eq d hi).trans hsym⟩
  have mem : (g, k) ∈ rs.zipIdx.filter fun (r, _) => (cs[r.sym]?).any (named c name) :=
    List.mem_filter.2 ⟨List.mk_mem_zipIdx_iff_getElem?.2 hg, by simp [hgs, hq, hnq]⟩
  split at hu
  · rename_i e
    rw [List.isEmpty_iff.1 e] at mem
    simp at mem
  simp only [need_iff, bind_ok] at hu
  obtain ⟨_, halloc, _, _, hu⟩ := hu
  obtain ⟨u, hul, hu⟩ := (mapM_ok hu).1 _ mem
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := useAt_ok hu
  refine ⟨u, List.mem_flatten.2 ⟨l, List.mem_of_getElem? hl, hul⟩, ?_, hgt ▸ p2, ?_, p7, p8, ?_, p10⟩
  · exact ⟨t.spec, htarget ▸ (section_iff hh).2 ⟨t, hti, rfl⟩, halloc, p1, htarget ▸ p5, hgo ▸ p6⟩
  · refine ⟨s.spec, hs, ht, ?_⟩
    simp only [Sec.spec, he, Nat.mul_comm k]
    exact (num_iff (by decide)).1 p3
  · intro l' j z n hz hin hn a b
    obtain ⟨q, hq, hqz⟩ := symbol_read hh hcs hf hz
    have : z.shndx = r.target := by
      rcases hin with ⟨h, _⟩ | ⟨_, i', x, hx, h18, _⟩
      · exact h
      · obtain ⟨w, hw, rfl⟩ := (section_iff hh).1 hx
        obtain ⟨_, _, hr⟩ := (mapM_get hf).2 i' w hw
        have h18 : w.type = 18 := h18
        have := usesIn_type hr
        rw [h18] at this
        exact absurd this (by decide)
    rw [← cstring_eq hqz.name]
    have hn' : g.off - m.branchField = n := by omega
    exact p9 q (List.mem_of_getElem? hq) (by rw [hqz.sec, this, htarget]) (by rw [hn', hqz.value]; exact a)
      (by rw [hn', hqz.value, hqz.size]; exact b)

/-! ## The whole check -/

theorem forM_ok {α : Type} {g : α → Read Unit} : ∀ {l : List α} {u : Unit}, l.forM g = .ok u → ∀ x ∈ l, g x = .ok ()
  | [], _, _, _, h => by simp at h
  | x :: l, _, h, y, hy => by
    rw [List.forM_eq_forM, List.forM_cons, bind_ok] at h
    obtain ⟨_, h1, h2⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1
    · exact forM_ok h2 y hy

/-- **Every use in the objects is checked.** `c` is one of the objects given to `check`, and `r` a relocation there whose symbol
can stand for the kernel. Then it is a direct call, one of the `calls` of the report, `From` holds for it, and every symbol of
the object whose range holds this call has an allowed name. Together with `check_sound`, the call goes to the proved bytes. -/
theorem check_complete {f name code : ByteArray} {allowed callers : List ByteArray} {rep : Report}
    (h : check f name code allowed callers = .ok rep) {c : ByteArray} (hc : c ∈ callers) {i k : Nat} {r : Spec.Reloc}
    (hr : IsReloc c i k r) {y : Symbol} (hy : IsSymbol c r.table r.sym y) (hn : Names name y.name) :
    ∃ u, ∃ q ∈ rep.calls, u.Is rep.view.machine c i k r ∧ From f name allowed rep.view c u q ∧
      ∀ {l j z n}, IsSymbol c l j z → InSection c l j z r.target → n + rep.view.machine.branchField = r.off → z.value ≤ n →
        n < z.value + z.size → z.name ∈ allowed := by
  obtain ⟨us, hu, all⟩ := (callers_sound h).1 c hc
  obtain ⟨u, hm, is⟩ := uses_complete hu hr hy hn
  obtain ⟨q, hq, from'⟩ := all u hm
  exact ⟨u, q, hq, is, from', fun a b c d e => from'.allowed _ (is.holders a b c d e)⟩

/-- Entry `k` of section `i` of object number `a` is the relocation `r`, and its symbol can stand for the kernel `name`. -/
def IsUse (name : ByteArray) (callers : List ByteArray) (a i k : Nat) (r : Spec.Reloc) : Prop :=
  ∃ c y, callers[a]? = some c ∧ IsReloc c i k r ∧ IsSymbol c r.table r.sym y ∧ Names name y.name

open Classical in
/-- **Each calling function has a copy of its own.** The report gives each use of the kernel in the objects a call, as in
`check_complete`: `site` is the branch, and the function around it takes `size` bytes from `start` in the final file. Two uses in the same
section of the same object are as far from each other in the final file as in the object. The functions of all other uses do not overlap there.
So two functions of the objects are never taken for one, and two uses with the same site are at the same place of the same object. `start` is where the final file has the name of the function: that the linker put the code of the
object there is not proved. -/
theorem uses_apart {f name code : ByteArray} {allowed callers : List ByteArray} {rep : Report}
    (h : check f name code allowed callers = .ok rep) : ∃ site start size : Nat → Nat → Nat → Spec.Reloc → Nat,
      (∀ {a i k : Nat} {r : Spec.Reloc}, IsUse name callers a i k r → ∃ c u, ∃ q ∈ rep.calls, callers[a]? = some c ∧
        q.site = site a i k r ∧ site a i k r = start a i k r + u.call ∧ size a i k r = u.size ∧
        u.Is rep.view.machine c i k r ∧ From f name allowed rep.view c u q) ∧
      (∀ {a a' i i' k k' : Nat} {r r' : Spec.Reloc}, IsUse name callers a i k r → IsUse name callers a' i' k' r' →
        if a = a' ∧ r.target = r'.target then site a i k r + r'.off = site a' i' k' r' + r.off
        else start a i k r + size a i k r ≤ start a' i' k' r' ∨ start a' i' k' r' + size a' i' k' r' ≤ start a i k r) ∧
      ∀ {a a' i i' k k' : Nat} {r r' : Spec.Reloc}, IsUse name callers a i k r → IsUse name callers a' i' k' r' →
        site a i k r = site a' i' k' r' → a = a' ∧ r.target = r'.target ∧ r.off = r'.off := by
  obtain ⟨found, _, e, every, _, own, _⟩ := check_found h
  let Good (a i k : Nat) (r : Spec.Reloc) (x : Call × Origin) : Prop := x ∈ found ∧ ∃ c u, callers[a]? = some c ∧
    u.Is rep.view.machine c i k r ∧ Traced f name allowed rep.view c a u x
  have good : ∀ {a i k r}, IsUse name callers a i k r → ∃ x, Good a i k r x := by
    rintro a i k r ⟨c, y, hc, hr, hy, hn⟩
    obtain ⟨us, hu, all⟩ := every hc
    obtain ⟨u, hm, is⟩ := uses_complete hu hr hy hn
    obtain ⟨x, hx, t⟩ := all u hm
    exact ⟨x, hx, c, u, hc, is, t⟩
  let entry a i k r : Call × Origin := if e : ∃ x, Good a i k r x then e.choose else (⟨0, .empty⟩, ⟨0, 0, 0, 0, 0⟩)
  have spec : ∀ {a i k r}, IsUse name callers a i k r → Good a i k r (entry a i k r) := by
    intro a i k r hu
    simp only [entry, dite_eq_left (good hu)]
    exact (good hu).choose_spec
  have pair : ∀ {a a' i i' k k' : Nat} {r r' : Spec.Reloc}, IsUse name callers a i k r → IsUse name callers a' i' k' r' →
      if a = a' ∧ r.target = r'.target then (entry a i k r).1.site + r'.off = (entry a' i' k' r').1.site + r.off
      else (entry a i k r).2.start + (entry a i k r).2.size ≤ (entry a' i' k' r').2.start ∨
        (entry a' i' k' r').2.start + (entry a' i' k' r').2.size ≤ (entry a i k r).2.start := by
    intro a a' i i' k k' r r' hu hu'
    obtain ⟨hx, c, u, hc, is, t⟩ := spec hu
    obtain ⟨hx', c', u', hc', is', t'⟩ := spec hu'
    have o := own _ hx _ hx'
    obtain ⟨w, hw, _, _, s1, s2⟩ := is.target
    obtain ⟨w', hw', _, _, s1', s2'⟩ := is'.target
    rw [ownCopy, t.object, t'.object, t.sec, t'.sec, s1, s1'] at o
    split at o <;> rename_i same
    · obtain ⟨rfl, ht⟩ := same
      rw [ite_eq_left ⟨rfl, ht⟩]
      obtain rfl := Option.some.inj (hc.symm.trans hc')
      obtain ⟨us, hus, _⟩ := every hc
      obtain ⟨_, _, _, hh, _⟩ := uses_ok hus
      obtain ⟨z, hz, rfl⟩ := (section_iff hh).1 hw
      obtain ⟨z', hz', rfl⟩ := (section_iff hh).1 (ht ▸ hw')
      obtain rfl := Option.some.inj (hz.symm.trans hz')
      rw [t.place, t'.place] at o
      have o := of_decide_eq_true o
      omega
    · rw [ite_eq_right same]
      simpa only [Bool.or_eq_true, decide_eq_true_eq] using o
  refine ⟨fun a i k r => (entry a i k r).1.site, fun a i k r => (entry a i k r).2.start, fun a i k r => (entry a i k r).2.size,
    fun hu => ?_, pair, fun {a a' i i' k k' r r'} hu hu' e => ?_⟩
  · obtain ⟨hx, c, u, hc, is, t⟩ := spec hu
    exact ⟨c, u, _, e ▸ List.mem_map.2 ⟨_, hx, rfl⟩, hc, rfl, t.site, t.size, is, t.source⟩
  · obtain ⟨_, _, u, _, is, t⟩ := spec hu
    obtain ⟨_, _, u', _, is', t'⟩ := spec hu'
    have := is.inside
    have := is'.inside
    have pos : 0 < rep.view.machine.branchSize := by cases rep.view.machine <;> decide
    have s := t.site
    have s' := t'.site
    have z := t.size
    have z' := t'.size
    dsimp only at e
    have p := pair hu hu'
    split at p
    · rename_i same
      exact ⟨same.1, same.2, by omega⟩
    · omega

/-- **The objects define a calling function once.** Two symbols of the objects given to `check` that are defined and whose
names can stand for a calling function, so also `total@@V` for `total`, are the same entry of the symbol table of the same object. This
holds also for an object without a use. -/
theorem caller_defined_once {f name code : ByteArray} {allowed callers : List ByteArray} {rep : Report}
    (h : check f name code allowed callers = .ok rep) {q : Call} (hq : q ∈ rep.calls) {a a' l l' j j' : Nat} {c c' : ByteArray}
    {y y' : Symbol} (hc : callers[a]? = some c) (hy : IsSymbol c l j y) (hd : y.shndx ≠ 0) (hn : Names q.caller y.name)
    (hc' : callers[a']? = some c') (hy' : IsSymbol c' l' j' y') (hd' : y'.shndx ≠ 0) (hn' : Names q.caller y'.name) :
    a = a' ∧ j = j' := by
  obtain ⟨_, tables, _, every, _, _, ht, once⟩ := check_found h
  have mem : ∀ {a l j c y}, callers[a]? = some c → IsSymbol c l j y → y.shndx ≠ 0 → Names q.caller y.name →
      (a, j) ∈ definers callers tables q.caller := by
    intro a l j c y hc hy hd hn
    obtain ⟨us, hu, _⟩ := every hc
    obtain ⟨_, cs, _, hh, hcs, _, _, hf, _⟩ := uses_ok hu
    obtain ⟨s, hs, is⟩ := symbol_read hh hcs hf hy
    obtain ⟨t, hta, ht⟩ := (mapM_get ht).2 a c hc
    obtain ⟨_, hh', ht⟩ := bind_ok.1 ht
    obtain rfl := Except.ok.inj (hh.symm.trans hh')
    obtain rfl := Except.ok.inj (hcs.symm.trans ht)
    refine List.mem_flatMap.2 ⟨((c, cs), a), List.mk_mem_zipIdx_iff_getElem?.2 ?_, List.mem_map.2 ⟨(s, j), List.mem_filter.2
      ⟨List.mk_mem_zipIdx_iff_getElem?.2 hs, ?_⟩, rfl⟩⟩
    · exact List.getElem?_zip_eq_some.2 ⟨hc, hta⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨is.sec ▸ hd, names_found is hn⟩
  have := once q hq _ (mem hc hy hd hn) _ (mem hc' hy' hd' hn')
  exact ⟨congrArg (·.1) this, congrArg (·.2) this⟩

/-- **The calls and their functions.** Every reported call lies in a function of the final file with an allowed name, the one in
the report, and no other symbol of the table that the checker reads (`SHT_SYMTAB`) has this name. -/
theorem calls_allowed {f name code : ByteArray} {allowed callers : List ByteArray} {rep : Report}
    (h : check f name code allowed callers = .ok rep) {q : Call} (hq : q ∈ rep.calls) :
    q.caller ∈ allowed ∧ ∃ l j y, IsSymbol f l j y ∧ y.name = q.caller ∧ (y.info = 0x02 ∨ y.info = 0x12) ∧ y.value ≤ q.site ∧
      q.site + rep.view.machine.branchSize ≤ y.value + y.size ∧ ∀ j' y', IsSymbol f l j' y' → y'.name = q.caller → y' = y := by
  obtain ⟨c, hc, u, hu⟩ := (callers_sound h).2 q hq
  obtain ⟨us, hus, hm⟩ := hu.use
  obtain ⟨a, hsite, _, hd, syms, s, hh, hs, hfun, ha, hz⟩ := hu.copied
  obtain ⟨_, cs, found, _, _, _, _, hf, rfl⟩ := uses_ok hus
  -- what `uses` says about `u`
  obtain ⟨l, hl, hul⟩ := List.mem_flatten.1 hm
  obtain ⟨sec, _, hin⟩ := (mapM_ok hf).2 l hl
  obtain ⟨_, _, _, _, hu'⟩ := usesIn_mem hin hul
  obtain ⟨_, _, _, _, _, _, _, hsize, _, hnamed⟩ := useAt_ok hu'
  have hz0 : ∀ (i : Nat) (x : UInt8), u.name.data[i]? = some x → x ≠ 0 := by
    unfold useAt at hu'
    simp only [need_iff, bind_ok] at hu'
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hu'⟩ := hu'
    split at hu'
    case h_2 => simp at hu'
    simp only [need_iff, bind_ok] at hu'
    obtain ⟨_, _, h⟩ := hu'
    cases h
    exact fun i x hx => cstring_ne hx
  -- the symbol in the final file
  obtain ⟨hfil, hfn⟩ := function_ok hfun
  have hms : s ∈ syms.filter (named f u.name) := by rw [hfil]; simp
  obtain ⟨hms, hsn⟩ := List.mem_filter.1 hms
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hms
  obtain ⟨l, t, hlt, h2, hsym, _⟩ := symtab_only hs
  have iff := fun j y => symbol_iff (j := j) (y := y) hh hlt (.inl h2) hsym
  refine ⟨hu.caller ▸ hu.allowed _ hnamed, l, j, ⟨u.name, s.info, s.sec, s.value, s.size⟩,
    (iff _ _).2 ⟨s, hj, Str_of_named hsn hz0, rfl, rfl, rfl, rfl⟩, hu.caller.symm, ?_, ?_, ?_, fun j' y' hy' hn => ?_⟩
  · simp only [Sym.func, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfn
    exact hfn.1.1
  · dsimp only; omega
  · dsimp only; omega
  · obtain ⟨s', hj', is⟩ := (iff _ _).1 hy'
    have : s' ∈ syms.filter (named f u.name) :=
      List.mem_filter.2 ⟨List.mem_of_getElem? hj', named_of_Str (hu.caller ▸ hn ▸ is.name)⟩
    rw [hfil, List.mem_singleton] at this
    subst this
    cases y'
    simp only [Symbol.mk.injEq]
    exact ⟨hn.trans hu.caller, is.info.symm, is.sec.symm, is.value.symm, is.size.symm⟩

/-- **The kernel has one name.** A symbol of the final file, in `SHT_SYMTAB` or `SHT_DYNSYM`, that names an address inside the
kernel is the symbol of the kernel, or undefined, or of a section, a file or a thread-local variable (`STT_SECTION`, `STT_FILE`,
`STT_TLS`), or on AArch64 a local mark that starts with `$`. -/
theorem kernel_named_once {f name code : ByteArray} {allowed callers : List ByteArray} {rep : Report}
    (h : check f name code allowed callers = .ok rep) {l j : Nat} {y : Symbol} (hy : IsSymbol f l j y)
    (h1 : rep.addr ≤ y.value) (h2 : y.value < rep.addr + code.size) :
    y.name = name ∨ y.shndx = 0 ∨ y.info % 16 ∈ [3, 4, 6] ∨
      rep.view.machine = .aarch64 ∧ y.info = 0 ∧ y.size = 0 ∧ y.name.data[0]? = some 0x24 := by
  unfold check at h
  simp only [need_iff, bind_ok] at h
  obtain ⟨_, hz0, v, _, hd, hh, syms, hs, k, hk, _, hz, _, hdyn, _, _, _, _, _, _, _, _, _, hone, _, _, _, _, _, _, _, _, _, _, _, _, hr⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  simp only [decide_eq_true_eq] at hz
  -- a symbol that the checker reads and does not refuse
  have one : ∀ (q : Sym), q.Is f y → (named f name q || !names f v.machine k.value code.size q) = true →
      y.name = name ∨ y.shndx = 0 ∨ y.info % 16 ∈ [3, 4, 6] ∨
        v.machine = .aarch64 ∧ y.info = 0 ∧ y.size = 0 ∧ y.name.data[0]? = some 0x24 := by
    intro q is hq
    simp only [names, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_false_iff_not, Decidable.not_not, ne_eq] at hq
    rcases hq with hq | (((hq | hq) | hq) | hq) | hq
    · refine .inl ((cstring_eq is.name).symm.trans (cstring_eq (Str_of_named hq fun i x hx => ?_)))
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 hx
      simpa using Array.all_eq_true.1 hz0 i hi
    · exact .inr (.inl (is.sec ▸ hq))
    · exact .inr (.inr (.inl (is.info ▸ by simpa using hq)))
    · exact absurd (is.value ▸ h1) hq
    · exact absurd (is.value ▸ h2) hq
    · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hq
      refine .inr (.inr (.inr ⟨a, is.info ▸ b, is.size ▸ c, ?_⟩))
      have d0 : f.data[q.name]? = some 0x24 := byteAt_eq ▸ d
      by_cases e : y.name.size = 0
      · have := is.name.2
        rw [e, Nat.add_zero, d0] at this
        exact absurd (Option.some.inj this) (by decide)
      · have hx := Array.getElem?_eq_getElem (xs := y.name.data) (i := 0) (Nat.pos_of_ne_zero e)
        have := (is.name.1 0 _ hx).2
        rw [Nat.add_zero, d0] at this
        rw [hx, this]
  obtain ⟨t, _, _, ht, h11, _⟩ := id hy
  obtain ⟨t, htl, rfl⟩ := (section_iff hh).1 ht
  obtain ⟨_, t', _, _, hsym, only⟩ := symtab_only hs
  rcases h11 with (h11 : t.type = 2) | (h11 : t.type = 11)
  · cases only t (List.mem_of_getElem? htl) h11
    obtain ⟨q, hq, is⟩ := (symbol_iff hh htl (.inl h11) hsym).1 hy
    exact one q is (List.all_eq_true.1 hone q (List.mem_of_getElem? hq))
  · have := forM_ok hdyn t (List.mem_of_getElem? htl)
    unfold notDynamic at this
    simp only [h11, ite_true, need_iff, bind_ok] at this
    obtain ⟨cs, hcs, hall⟩ := this
    obtain ⟨q, hq, is⟩ := (symbol_iff hh htl (.inr h11) hcs).1 hy
    have := List.all_eq_true.1 hall q (List.mem_of_getElem? hq)
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, hz] at this
    exact one q is (by simp [this.2])

end Image
