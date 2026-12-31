import Image.Check

/-!
# What acceptance means

`check_sound`: in every memory that the loader may make from an accepted file, the proved bytes lie at the address of the
kernel, readable, executable and not writable, no other address shows the same physical bytes, and every call in the
callers' objects is a branch to that address.
`callers_sound`: the functions around these calls are the ones in the objects, except for the instructions with a relocation.
`loaded_exists`: such a memory exists for every accepted file, page size and load address.
-/

namespace Image

theorem need_ok {α : Type} {c : Bool} {e : String} {k : Unit → Read α} {r : α} :
    (need c e >>= k) = .ok r ↔ c = true ∧ k () = .ok r := by
  cases c <;> simp [need, bind, Except.bind]

theorem bind_ok {α β : Type} {x : Read α} {k : α → Read β} {r : β} :
    (x >>= k) = .ok r ↔ ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x <;> simp [bind, Except.bind]

theorem need_iff {c : Bool} {e : String} {u : Unit} : need c e = .ok u ↔ c = true := by
  cases c <;> simp [need]

/-! ## Pages -/

theorem down_mono {P A : Nat} (h : P ∣ A) (x : Nat) : down A x ≤ down P x := by
  obtain ⟨c, rfl⟩ := h
  unfold down
  rw [Nat.mul_comm P c, ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_comm c P, ← Nat.div_div_eq_div_mul]
  exact Nat.div_mul_le_self ..

theorem up_mono {P A : Nat} (h : P ∣ A) (hA : 0 < A) (x : Nat) : up P x ≤ up A x := by
  have hP := Nat.pos_of_dvd_of_pos h hA
  have hx : x ≤ up A x := by
    have h1 := Nat.div_add_mod (x + (A - 1)) A
    have h2 := Nat.mod_lt (x + (A - 1)) hA
    unfold up
    rw [Nat.mul_comm] at h1
    omega
  obtain ⟨c, hc⟩ : P ∣ up A x := Nat.dvd_trans h (Nat.dvd_mul_left ..)
  rw [hc] at hx ⊢
  unfold up
  rw [Nat.mul_comm P c]
  apply Nat.mul_le_mul_right
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hP, Nat.succ_mul, Nat.mul_comm c P]
  omega

theorem apart_sound {P A v n a len x : Nat} (h : P ∣ A) (hA : 0 < A) (hs : apart A v n a len = true) (h1 : a ≤ x)
    (h2 : x < a + len) : ¬ OnPage P v n x := by
  have := down_mono h v
  have := up_mono h hA (v + n)
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at hs
  unfold OnPage
  omega

theorem dvd_pageGcd {P : Nat} : ∀ {l : List Seg}, (∀ s ∈ l, P ∣ s.align) → P ∣ l.foldr (fun s g => Nat.gcd s.align g) 0
  | [], _ => Nat.dvd_zero _
  | s :: l, h => Nat.dvd_gcd (h s (by simp)) (dvd_pageGcd fun t ht => h t (by simp [ht]))

/-! ## Ranges -/

/-- The `n` bytes at address `a` of the file are in memory, readable, executable and not writable. -/
structure Present (f : ByteArray) (m : Memory) (o a n : Nat) : Prop where
  fits : a + n ≤ 2 ^ 64
  bytes : ∀ i < n, byteAt f (o + i) = some (m.byte (a + i))
  perms : ∀ i < n, m.r (a + i) = true ∧ m.w (a + i) = false ∧ m.x (a + i) = true
  alone : ∀ i < n, ∀ c, m.phys c = m.phys (a + i) → c = a + i

theorem quiet_sound {P : Nat} {f : ByteArray} {v : View} {b : Nat} {m : Memory} (hl : Loaded P f v b m) {a n o : Nat}
    (h : quiet v a n = .ok o) : Present f m o (b + a) n := by
  unfold quiet at h
  dsimp only at h
  rw [need_ok] at h
  obtain ⟨h0, h⟩ := h
  split at h
  case h_2 => simp at h
  rename_i i hi
  split at h
  case h_2 => simp at h
  rename_i s hs
  simp only [need_ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h h0
  obtain ⟨⟨h1, h2⟩, hm, hr, hw, hx, hal, hfile, hre, hwr, ho⟩ := h
  have ho : s.off + (a - s.vaddr) = o := by simpa [pure, Except.pure] using ho
  have hP : P ∣ pageGcd v := dvd_pageGcd hl.aligned
  have hq : ∀ k < n, Quiet P v i s (a + k) := fun k hk =>
    { seg := hs
      inside := by omega
      readonly := hw
      alone := by
        intro j t hj ht
        have hlt : j < v.loads.length := (List.getElem?_eq_some_iff.1 ht).1
        rcases hal j hlt with h | h
        · exact absurd h hj
        · rw [ht] at h
          exact apart_sound hP h0.1 (by simpa using h) (by omega) (by omega)
      relro := fun q hq => apart_sound hP h0.1 (hre q hq) (by omega) (by omega)
      writes := fun q hq => by have := hwr q hq; omega }
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_, fun k hk c hc => ?_⟩
  · have := hl.fits s (List.mem_of_getElem? hs)
    omega
  · have := hl.bytes i s _ (hq k hk)
    rw [← ho, Nat.add_assoc b, ← this]
    congr 1
    omega
  · have := hl.perms i s _ (hq k hk)
    rw [Nat.add_assoc b, this.1, this.2.1, this.2.2]
    exact ⟨hr, hw, hx⟩
  · rw [Nat.add_assoc b] at hc ⊢
    obtain h | ⟨t, ht, c', rfl, hs1, hs2⟩ := hl.shared i s _ c (hq k hk) hc
    · exact h
    obtain ⟨j, ht⟩ := List.getElem?_of_mem ht
    by_cases e : j = i
    · rw [e, hs, Option.some.injEq] at ht
      subst ht; omega
    · rcases hfile j (List.getElem?_eq_some_iff.1 ht).1 with h | h
      · exact absurd h e
      · rw [ht] at h
        exact absurd hs1 (apart_sound hP h0.1 (by simpa using h) (by omega) (by omega))

theorem quiet_pos {v : View} {a n o : Nat} (h : quiet v a n = .ok o) : 0 < n := by
  unfold quiet at h
  dsimp only at h
  rw [need_ok, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h.1.2

theorem get_of_byteAt {f : ByteArray} {i : Nat} {x : UInt8} (h : byteAt f i = some x) : f.get! i = x := by
  unfold byteAt at h
  split at h
  · rename_i hi
    have : f[i] = x := by simpa using h
    rw [← this]
    simp only [ByteArray.get!, ByteArray.getElem_eq_getElem_data]
    exact getElem!_pos ..
  · simp at h

theorem branch_congr {m : Machine} {g g' : Nat → UInt8} (h : ∀ i < m.branchSize, g i = g' i) :
    branch m g = branch m g' := by
  cases m <;> simp only [Machine.branchSize] at h <;>
    simp only [branch, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4, Nat.zero_add, Nat.reduceAdd,
      Nat.reduceLT]

theorem base_mod {P : Nat} {f : ByteArray} {v : View} {b : Nat} {m : Memory} (hl : Loaded P f v b m) : b % 16 = 0 := by
  obtain ⟨k, hk, rfl⟩ := hl.page
  obtain ⟨c, hc⟩ := hl.base
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have : 2 ^ (12 + j) = 16 * (256 * 2 ^ j) := by rw [Nat.pow_add]; omega
  rw [this, Nat.mul_assoc] at hc
  omega

/-- At address `site` lies a direct call or jump to `target`, readable, executable and not writable. -/
structure Reaches (k : Machine) (m : Memory) (site target : Nat) : Prop where
  aligned : site % k.branchAlign = 0
  fits : site + k.branchSize ≤ 2 ^ 64
  branch : branch k (fun i => m.byte (site + i)) = some ((target : Int) - site)
  perms : ∀ i < k.branchSize, m.r (site + i) = true ∧ m.w (site + i) = false ∧ m.x (site + i) = true

theorem goodSite_sound {P : Nat} {f : ByteArray} {v : View} {b : Nat} {m : Memory} (hl : Loaded P f v b m)
    {target site : Nat} (h : goodSite f v target site = true) : Reaches v.machine m (b + site) (b + target) := by
  unfold goodSite at h
  split at h
  case h_2 => simp at h
  rename_i o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hp := quiet_sound hl ho
  refine ⟨?_, hp.fits, ?_, hp.perms⟩
  · have := base_mod hl
    cases hk : v.machine <;> rw [hk] at h <;> simp only [Machine.branchAlign] at h ⊢ <;> omega
  rw [← branch_congr fun i hi => get_of_byteAt (hp.bytes i hi), h.2]
  congr 1
  omega

/-! ## The checker -/

/-- The kernel is in memory at address `a` of the running program, and the calls at `sites` reach it. -/
structure Installed (k : Machine) (code : ByteArray) (m : Memory) (a : Nat) (sites : List Nat) : Prop where
  aligned : a % 16 = 0
  fits : a + code.size ≤ 2 ^ 64
  bytes : ∀ i (h : i < code.size), m.byte (a + i) = code[i]
  perms : ∀ i < code.size, m.r (a + i) = true ∧ m.w (a + i) = false ∧ m.x (a + i) = true
  /-- No other address shows these physical bytes: a store to another address does not reach them. -/
  alone : ∀ i < code.size, ∀ c, m.phys c = m.phys (a + i) → c = a + i
  calls : ∀ s ∈ sites, Reaches k m s a

theorem check_ok {f name code : ByteArray} {allowed callers : List ByteArray} {r : Report}
    (h : check f name code allowed callers = .ok r) :
    view f = .ok r.view ∧ r.addr % 16 = 0 ∧ (∃ o, quiet r.view r.addr code.size = .ok o ∧ sameBytes f o code = true) ∧
      r.sites ≠ [] ∧ ∀ s ∈ r.sites, goodSite f r.view r.addr s = true := by
  unfold check at h
  simp only [need_iff, bind_ok] at h
  obtain ⟨_, _, v, hv, _, _, _, _, k, _, _, _, _, _, _, ha, o, ho, _, hb, _, _, _, _, l, _, _, hn, _, hs, _, _, _, _, _, _, hr⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  refine ⟨hv, by simpa using ha, ⟨o, ho, hb⟩, by simpa [Report.sites] using hn, fun s h => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
  exact List.all_eq_true.1 hs q hq

/-- **The checker is right.** If `check` accepts the bytes of a linked file, then in every memory that the loader may make
from it (`Loaded`), at every load address `b`, the proved bytes lie at the address of the kernel, readable, executable and
not writable, no other address shows the same physical bytes, and every call that the checker followed is a branch to this address. The linker is not trusted. -/
theorem check_sound {f name code : ByteArray} {allowed callers : List ByteArray} {r : Report}
    (h : check f name code allowed callers = .ok r) :
    view f = .ok r.view ∧ r.sites ≠ [] ∧ ∀ {P b : Nat} {m : Memory}, Loaded P f r.view b m →
      Installed r.view.machine code m (b + r.addr) (r.sites.map (b + ·)) := by
  obtain ⟨hv, ha, ⟨o, ho, hb⟩, hn, hs⟩ := check_ok h
  refine ⟨hv, hn, fun {P b m} hl => ?_⟩
  have hp := quiet_sound hl ho
  refine ⟨?_, hp.fits, fun i hi => ?_, hp.perms, hp.alone, ?_⟩
  · have := base_mod hl; omega
  · have h1 := hp.bytes i hi
    have h2 := List.all_eq_true.1 hb i (List.mem_range.2 hi)
    rw [decide_eq_true_eq, h1] at h2
    simpa [byteAt, hi] using h2
  · intro t ht
    obtain ⟨s, hs', rfl⟩ := List.mem_map.1 ht
    exact goodSite_sound hl (hs s hs')

/-! ## The calling functions -/

theorem choose_sound {k : Machine} {o n : Nat → UInt8} (rs : List Rel) : ∀ {ps}, choose k o n rs = .ok ps → ∀ q ∈ ps,
    q.2.fits n = true ∧ (q.2.bytes = [] ∨ ∃ r ∈ rs, ∃ next, ∃ form ∈ rewrites k o r next, form.patch = q.2) := by
  fun_induction choose k o n rs with
  | case1 => intro ps h; cases h; simp
  | case2 r p hpair hp =>
    intro ps h q hq
    cases h
    have hf := List.find?_some hp
    have hm := List.mem_of_find?_eq_some hp
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨hf, .inr ⟨r, by simp, _, p, hm, rfl⟩⟩
  | case3 r p hpair r' rs hp ih =>
    intro ps h q hq
    obtain ⟨l, hl, h⟩ := bind_ok.1 h
    cases h
    have hf := List.find?_some hp
    have hm := List.mem_of_find?_eq_some hp
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact ⟨hf, .inr ⟨r, by simp, _, p, hm, rfl⟩⟩
    · exact ⟨by simp [Patch.fits], .inl rfl⟩
    · obtain ⟨h1, h2⟩ := ih hl q hq
      exact ⟨h1, h2.imp_right fun ⟨x, hx, h⟩ => ⟨x, by simp [hx], h⟩⟩
  | case4 r rs p hp hpair ih =>
    intro ps h q hq
    obtain ⟨l, hl, h⟩ := bind_ok.1 h
    cases h
    have hf := List.find?_some hp
    have hm := List.mem_of_find?_eq_some hp
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨hf, .inr ⟨r, by simp, _, p, hm, rfl⟩⟩
    · obtain ⟨h1, h2⟩ := ih hl q hq
      exact ⟨h1, h2.imp_right fun ⟨x, hx, h⟩ => ⟨x, by simp [hx], h⟩⟩
  | case5 => intro ps h; cases h

theorem walk_sound {same : Nat → Bool} {n : Nat} : ∀ {ps : List Patch} {i : Nat}, walk same n i ps = true →
    i ≤ n ∧ (∀ p ∈ ps, p.stop ≤ n) ∧ ∀ j, i ≤ j → j < n → (∀ p ∈ ps, j < p.start ∨ p.stop ≤ j) → same j = true
  | [], i, h => by
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    refine ⟨h.1, by simp, fun j h1 h2 _ => ?_⟩
    have := h.2 (j - i) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  | p :: ps, i, h => by
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨g1, g2, g3⟩ := walk_sound h3
    have hs : p.start ≤ p.stop := Nat.le_add_right ..
    refine ⟨by omega, by simpa using ⟨g1, g2⟩, fun j hi hn hp => ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp] at hp
    rcases hp.1 with h | h
    · have := h2 (j - i) (by omega)
      rwa [Nat.add_sub_cancel' hi] at this
    · exact g3 j h hn hp.2

theorem fits_congr {p : Patch} {g g' : Nat → UInt8} (h : ∀ i < p.stop, g i = g' i) : p.fits g = p.fits g' := by
  unfold Patch.fits
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun ⟨x, i⟩ => forall_congr' fun hx => ?_
  have := (List.mem_zipIdx hx).2.1
  simp only [Nat.zero_add] at this
  simp only [h (p.start + i) (by unfold Patch.stop; omega)]

theorem shortened_congr {g g' : Nat → UInt8} {n : Nat} (h : ∀ i < n, g i = g' i) : shortened g n = shortened g' n := by
  unfold shortened
  have : (List.range (min n 14)).map (fun j => (g (n - 1 - j)).toNat) =
      (List.range (min n 14)).map fun j => (g' (n - 1 - j)).toNat :=
    List.map_congr_left fun j hj => by rw [h _ (by have := List.mem_range.1 hj; omega)]
  rw [this]

theorem isCall_congr {k : Machine} {g g' : Nat → UInt8} (h : ∀ i < k.branchSize, g i = g' i) : isCall k g = isCall k g' := by
  cases k <;> simp only [Machine.branchSize] at h <;> simp only [isCall, h 0 (by omega), h 3 (by omega)]

/-- The calling function `u` of the object `c` lies at address `a`, as the compiler wrote it, except for the instructions
with a relocation: these have one of the forms in `rewrites`. -/
structure Copied (k : Machine) (u : Caller) (c : ByteArray) (m : Memory) (a : Nat) : Prop where
  fits : a + u.size ≤ 2 ^ 64
  inside : u.call + k.branchSize ≤ u.size
  bytes : ∃ ps : List Patch,
    (∀ p ∈ ps, p.stop ≤ u.size ∧ p.fits (fun i => m.byte (a + i)) = true ∧
      ∃ r ∈ u.rels, ∃ next, ∃ form ∈ rewrites k (u.byte c) r next, form.patch = p) ∧
    ∀ i < u.size, (∀ p ∈ ps, i < p.start ∨ p.stop ≤ i) → m.byte (a + i) = u.byte c i
  perms : ∀ i < u.size, m.r (a + i) = true ∧ m.w (a + i) = false ∧ m.x (a + i) = true
  alone : ∀ i < u.size, ∀ x, m.phys x = m.phys (a + i) → x = a + i
  /-- The branch to the kernel is a call if it is one in the object, and a jump if it is one there. -/
  kind : isCall k (fun i => m.byte (a + (u.call + i))) = isCall k fun i => u.byte c (u.call + i)
  /-- No operand size prefix shortens this branch. -/
  long : k = .x86_64 → shortened (fun i => m.byte (a + i)) u.call = false

theorem callerAt_sound {f c : ByteArray} {v : View} {syms : List Sym} {u : Caller} {a : Nat}
    (h : callerAt f v syms c u = .ok a) {P b : Nat} {m : Memory} (hl : Loaded P f v b m) :
    Copied v.machine u c m (b + a) := by
  unfold callerAt sameFunction at h
  simp only [bind_ok, need_iff] at h
  obtain ⟨s, _, _, hsize, o, ho, _, ⟨_, hin, ps, hc, _, _, _, hw, _, hk, hx⟩, h⟩ := h
  cases h
  have hq := quiet_sound hl ho
  have hg : ∀ i < u.size, f.get! (o + i) = m.byte (b + s.value + i) := fun i hi => get_of_byteAt (hq.bytes i hi)
  obtain ⟨_, w1, w2⟩ := walk_sound hw
  have hin : u.call + v.machine.branchSize ≤ u.size := by simpa using hin
  refine ⟨hq.fits, hin, ⟨(ps.map (·.2)).filter (·.bytes ≠ []), fun p hp => ?_, fun i hi hp => ?_⟩, hq.perms, hq.alone, ?_, ?_⟩
  · simp only [List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨hp, hne⟩ := hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2⟩ := choose_sound _ hc q hq'
    have hs := w1 _ hp
    refine ⟨hs, ?_, h2.resolve_left (by simpa using hne)⟩
    rw [← fits_congr fun i hi => hg i (by omega)]
    exact h1
  · rw [← hg i hi]
    refine of_decide_eq_true (w2 i (Nat.zero_le _) hi fun p hq' => ?_)
    by_cases e : p.bytes = []
    · simp only [Patch.stop, e, List.length_nil]; omega
    · exact hp p (List.mem_filter.2 ⟨hq', by simpa using e⟩)
  · rw [← isCall_congr fun i hi => hg (u.call + i) (by omega)]
    exact of_decide_eq_true hk
  · intro hm
    rw [← shortened_congr fun i hi => hg i (by omega)]
    simp only [hm, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hx
    exact (hx.resolve_left (by simp)).1

theorem mapM_ok {α β : Type} {g : α → Read β} : ∀ {l : List α} {l' : List β}, l.mapM g = .ok l' →
    (∀ x ∈ l, ∃ y ∈ l', g x = .ok y) ∧ ∀ y ∈ l', ∃ x ∈ l, g x = .ok y
  | [], _, h => by cases h; simp
  | x :: l, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok.1 h
    obtain ⟨ys, hys, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨h1, h2⟩ := mapM_ok hys
    simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    exact ⟨⟨.inl hy, fun x hx => .inr (h1 x hx)⟩, .inl hy, fun y hy => .inr (h2 y hy)⟩

/-- `q` is the call `u`, which `uses` finds in the object `c`: the function around it is `Copied`, it is the only symbol of its
name in the final file, and every symbol of the object whose range holds the call is `allowed`. -/
structure From (f name : ByteArray) (allowed : List ByteArray) (v : View) (c : ByteArray) (u : Caller) (q : Call) : Prop where
  use : ∃ us, uses v.machine name c = .ok us ∧ u ∈ us
  copied : ∃ a, q.site = a + u.call ∧ (∀ {P b : Nat} {m : Memory}, Loaded P f v b m → Copied v.machine u c m (b + a)) ∧
    ∃ h syms s, header f = .ok h ∧ symtab f h.secs = .ok syms ∧ function f syms u.name = .ok s ∧ s.value = a ∧
      s.size = u.size
  caller : q.caller = u.name
  allowed : ∀ n ∈ u.holders, n ∈ allowed

theorem from_ok {f name : ByteArray} {allowed : List ByteArray} {v : View} {hd : Header} {syms : List Sym} {c : ByteArray} {u : Caller}
    {q : Call} (hh : header f = .ok hd) (hs : symtab f hd.secs = .ok syms) (use : ∃ us, uses v.machine name c = .ok us ∧ u ∈ us)
    (hw : u.holders.all allowed.contains = true)
    {a : Nat} (ha : callerAt f v syms c u = .ok a) (hq : q = { site := a + u.call, caller := u.name }) :
    From f name allowed v c u q := by
  subst hq
  refine ⟨use, ⟨a, rfl, fun hl => callerAt_sound ha hl, hd, syms, ?_⟩, rfl, by simpa using hw⟩
  unfold callerAt at ha
  simp only [need_iff, bind_ok] at ha
  obtain ⟨s, hs', _, hz, _, _, _, _, ha⟩ := ha
  cases ha
  exact ⟨s, hh, hs, hs', rfl, by simpa using hz⟩

/-- The entry `x` of the checker is the use `u` of the object `c`, number `a`. -/
structure Traced (f name : ByteArray) (allowed : List ByteArray) (v : View) (c : ByteArray) (a : Nat) (u : Caller)
    (x : Call × Origin) : Prop where
  object : x.2.object = a
  sec : x.2.sec = u.sec
  place : x.2.place = u.place + u.call
  site : x.1.site = x.2.start + u.call
  size : x.2.size = u.size
  source : From f name allowed v c u x.1

theorem callSites_ok {f name : ByteArray} {allowed : List ByteArray} {v : View} {hd : Header} {syms : List Sym} {c : ByteArray}
    {a : Nat} {l : List (Call × Origin)} (hh : header f = .ok hd) (hs : symtab f hd.secs = .ok syms)
    (h : callSites f v syms name allowed c a = .ok l) : ∃ us, uses v.machine name c = .ok us ∧
      (∀ u ∈ us, ∃ x ∈ l, Traced f name allowed v c a u x) ∧ ∀ x ∈ l, ∃ u, Traced f name allowed v c a u x := by
  unfold callSites at h
  obtain ⟨us, hu, h⟩ := bind_ok.1 h
  obtain ⟨h1, h2⟩ := mapM_ok h
  simp only [need_iff, bind_ok] at h1 h2
  refine ⟨us, hu, fun u hu' => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, _, hw, s, ha, h⟩ := h1 u hu'
    cases h
    exact ⟨_, hx, rfl, rfl, rfl, rfl, rfl, from_ok hh hs ⟨us, hu, hu'⟩ hw ha rfl⟩
  · obtain ⟨u, hu', _, hw, s, ha, h⟩ := h2 x hx
    cases h
    exact ⟨u, rfl, rfl, rfl, rfl, rfl, from_ok hh hs ⟨us, hu, hu'⟩ hw ha rfl⟩

/-- What `check` has found and compared about the calls. -/
theorem check_found {f name code : ByteArray} {allowed callers : List ByteArray} {r : Report}
    (h : check f name code allowed callers = .ok r) : ∃ (found : List (Call × Origin)) (tables : List (List Sym)),
      r.calls = found.map (·.1) ∧
      (∀ {a : Nat} {c : ByteArray}, callers[a]? = some c → ∃ us, uses r.view.machine name c = .ok us ∧
        ∀ u ∈ us, ∃ x ∈ found, Traced f name allowed r.view c a u x) ∧
      (∀ x ∈ found, ∃ (a : Nat) (c : ByteArray), callers[a]? = some c ∧ ∃ u, Traced f name allowed r.view c a u x) ∧
      (∀ x ∈ found, ∀ y ∈ found, ownCopy x y = true) ∧
      (callers.mapM fun c => do symtab c (← header c).secs) = .ok tables ∧
      ∀ q ∈ r.calls, ∀ x ∈ definers callers tables q.caller, ∀ y ∈ definers callers tables q.caller, x = y := by
  unfold check at h
  simp only [need_iff, bind_ok] at h
  obtain ⟨_, _, v, _, hd, hhd, syms, hsyms, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, l, hl, _, _, _, _, _, own, tables, ht,
    _, once, hr⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  obtain ⟨h1, h2⟩ := mapM_ok hl
  refine ⟨l.flatten, tables, rfl, fun {a c} hc => ?_, fun x hx => ?_, fun x hx y hy => ?_, ?_, fun q hq x hx y hy => ?_⟩
  · obtain ⟨l', hl', h⟩ := h1 (c, a) (List.mk_mem_zipIdx_iff_getElem?.2 hc)
    obtain ⟨us, hu, h, _⟩ := callSites_ok hhd hsyms h
    exact ⟨us, hu, fun u hu' => let ⟨x, hx, t⟩ := h u hu'; ⟨x, List.mem_flatten.2 ⟨l', hl', hx⟩, t⟩⟩
  · obtain ⟨l', hl', hx⟩ := List.mem_flatten.1 hx
    obtain ⟨⟨c, a⟩, hc, h⟩ := h2 l' hl'
    obtain ⟨_, _, _, h⟩ := callSites_ok hhd hsyms h
    exact ⟨a, c, List.mk_mem_zipIdx_iff_getElem?.1 hc, h x hx⟩
  · exact List.all_eq_true.1 (List.all_eq_true.1 own x hx) y hy
  · simpa only [bind_ok] using ht
  · exact eq_of_beq (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 once q hq) x hx) y hy)

/-- **The callers are the compiled ones.** If `check` accepts, every use of the kernel that `uses` finds in the objects is one
of the `calls`, every one of the `calls` comes from such a use, and in every memory that the loader may make the whole
calling function is the one of the object, as `Copied` says. -/
theorem callers_sound {f name code : ByteArray} {allowed callers : List ByteArray} {r : Report}
    (h : check f name code allowed callers = .ok r) :
    (∀ c ∈ callers, ∃ us, uses r.view.machine name c = .ok us ∧
        ∀ u ∈ us, ∃ q ∈ r.calls, From f name allowed r.view c u q) ∧
      ∀ q ∈ r.calls, ∃ c ∈ callers, ∃ u, From f name allowed r.view c u q := by
  obtain ⟨found, _, e, h1, h2, _⟩ := check_found h
  rw [e]
  refine ⟨fun c hc => ?_, fun q hq => ?_⟩
  · obtain ⟨a, hc⟩ := List.getElem?_of_mem hc
    obtain ⟨us, hu, all⟩ := h1 hc
    exact ⟨us, hu, fun u hm => let ⟨x, hx, t⟩ := all u hm; ⟨x.1, List.mem_map.2 ⟨x, hx, rfl⟩, t.source⟩⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨_, c, hc, u, t⟩ := h2 x hx
    exact ⟨c, List.mem_of_getElem? hc, u, t.source⟩

/-! ## The definition of the loader can be met -/

theorem view_loads {f : ByteArray} {v : View} (h : view f = .ok v) : ∀ s ∈ v.loads, goodLoad v.machine f s = true := by
  unfold view at h
  simp only [need_iff, bind_ok] at h
  obtain ⟨_, _, _, _, _, _, _, hl, _, _, h⟩ := h
  split at h
  case h_2 => simp at h
  simp only [bind_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact List.all_eq_true.1 hl

open Classical in
/-- For every file that `view` accepts, every page size that the file is made for and every load address that fits, some
memory satisfies `Loaded`: the definition is not empty. -/
theorem loaded_exists {f : ByteArray} {v : View} (h : view f = .ok v) {P b : Nat} (page : ∃ k, 12 ≤ k ∧ P = 2 ^ k)
    (aligned : ∀ s ∈ v.loads, P ∣ s.align) (base : P ∣ b) (fixed : v.fixed = true → b = 0)
    (fits : ∀ s ∈ v.loads, b + s.vaddr + s.memsz ≤ 2 ^ 64) : ∃ m, Loaded P f v b m := by
  have hP : 0 < P := by obtain ⟨k, _, rfl⟩ := page; exact Nat.two_pow_pos k
  have good : ∀ i s a, Quiet P v i s a → s.off + (a - s.vaddr) < f.size ∧ OnPage P s.vaddr s.memsz a := by
    intro i s a q
    have hg := view_loads h s (List.mem_of_getElem? q.seg)
    simp only [goodLoad, Bool.and_eq_true, decide_eq_true_eq] at hg
    have := q.inside
    refine ⟨by omega, Nat.le_trans (Nat.div_mul_le_self ..) this.1, ?_⟩
    have h1 := Nat.div_add_mod (s.vaddr + s.memsz + (P - 1)) P
    have h2 := Nat.mod_lt (s.vaddr + s.memsz + (P - 1)) hP
    unfold up
    rw [Nat.mul_comm] at h1
    omega
  have one : ∀ i s j t a, Quiet P v i s a → Quiet P v j t a → s = t := by
    intro i s j t a q q'
    by_cases e : j = i
    · subst e; exact Option.some.inj (q.seg.symm.trans q'.seg)
    · exact absurd (good j t a q').2 (q.alone j t e q'.seg)
  let seg (x : Nat) : Option Seg := if e : ∃ s, ∃ i, Quiet P v i s (x - b) then some e.choose else none
  have hseg : ∀ i s a, Quiet P v i s a → seg (b + a) = some s := by
    intro i s a q
    have e : ∃ s, ∃ i, Quiet P v i s (b + a - b) := ⟨s, i, by simpa using q⟩
    simp only [seg, dite_eq_left e]
    obtain ⟨j, q'⟩ := e.choose_spec
    exact congrArg some (one j _ i s a (by simpa using q') q)
  refine ⟨⟨fun x => ((seg x).bind fun s => byteAt f (s.off + (x - b - s.vaddr))).getD 0, fun x => (seg x).any Seg.r,
    fun x => (seg x).any Seg.w, fun x => (seg x).any Seg.x, id⟩,
    page, aligned, base, fixed, fits, ?_, ?_, fun _ _ _ _ _ h => .inl h⟩
  · intro i s a q
    have := (good i s a q).1
    simp [hseg i s a q, byteAt, this]
  · intro i s a q
    simp [hseg i s a q]

end Image
