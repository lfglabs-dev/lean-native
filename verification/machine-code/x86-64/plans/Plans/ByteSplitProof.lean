import Plans.ByteSplit

/-!
# The kernel in blocks is right

`split_right`: for every loop `F` and every byte array, the kernel that `splitK` gives computes the same as `F`, and reads no byte outside.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

variable {w : IntWidth} {n : Nat} {h : Hom} {b : ByteArray} {inp : Nat → ByteArray} {σ : BFold.State w} {t : BTerm w.bits .word} {F : BFold w}

/-! ## The state of the loop over blocks -/

/-- The loop byte by byte on one state word is `runFrom`. -/
theorem after_run (hs : F.step = [(0, t)]) (hh : homOf t = some h) (b : ByteArray) : ∀ k,
    F.after b k = BFold.put F.start 0 (runFrom h (t.den zeroSt) b (F.start 0) 0 k)
  | 0 => by
    funext j
    show F.start j = if j = 0 then F.start 0 else F.start j
    split
    · rename_i e; rw [e]
    · rfl
  | k + 1 => by
    rw [BFold.after_succ, after_run hs hh b k, BFold.next, hs]
    funext j
    show (if j = 0 then t.den _ (byteAt b k) else if j = 0 then _ else F.start j) = if j = 0 then _ else F.start j
    split
    · rw [(homOf_den hh).2, runFrom, Nat.zero_add]; rfl
    · rfl

/-- `V` is in vector variable 1, the constants are in theirs, and the end of the blocks is in variable 2. -/
structure InBlocks (w : IntWidth) (n : Nat) (b : ByteArray) (σ : BFold.State w) (q : Nat) (ds : List Nat) (V : Nat → BitVec w.bits) (s : St) : Prop where
  holds : HoldsSt w b σ s
  stop : s.vars.get (.i64, 2) = BitVec.ofNat 64 q
  consts : Hoisted n w ds s.vars
  lanes : Lanes (n := n) s.vars (.var 1) V

variable {q : Nat} {ds : List Nat} {V V' : Nat → BitVec w.bits} {s : St}

/-- A vector variable below the constants changes, but not number 1. -/
theorem InBlocks.scratch (i : InBlocks w n b σ q ds V s) {j : Nat} (hj : j < first) (h1 : j ≠ 1) (a : (Ty.vec n w).Val) :
    InBlocks w n b σ q ds V (s.setVar (.vec n w, j) a) :=
  ⟨i.holds.vec a, (get_setVar_ne _ _ fun e => Ty.noConfusion (congrArg Prod.fst e)).trans i.stop,
    fun m v hv => (get_setVar_ne _ _ fun e => by have : first + m = j := congrArg Prod.snd e; omega).trans (i.consts m v hv),
    (get_setVar_ne _ _ fun e => h1 (congrArg Prod.snd e).symm).trans i.lanes⟩

theorem InBlocks.counter (i : InBlocks w n b σ q ds V s) (a : BitVec 64) : InBlocks w n b σ q ds V (s.setVar (.i64, 1) a) :=
  ⟨i.holds.other (ty := .i64) a (by decide) (by decide), (get_setVar_ne _ _ (by decide)).trans i.stop,
    fun m v hv => (get_setVar_ne _ _ fun e => Ty.noConfusion (congrArg Prod.fst e)).trans (i.consts m v hv),
    (get_setVar_ne _ _ fun e => Ty.noConfusion (congrArg Prod.fst e)).trans i.lanes⟩

/-- New lanes. -/
theorem InBlocks.set (hh : HoldsSt w b σ s) (h2 : s.vars.get (.i64, 2) = BitVec.ofNat 64 q) (hd : Hoisted n w ds s.vars) {e : VExp n w}
    (he : Lanes s.vars e V') : InBlocks w n b σ q ds V' ((Stmt.vset n w 1 e).exec inp s) :=
  ⟨hh.vec _, (get_setVar_ne _ _ fun e => Ty.noConfusion (congrArg Prod.fst e)).trans h2,
    fun m v hv => (get_setVar_ne _ _ fun e => by have : 4 + m = 1 := congrArg Prod.snd e; omega).trans (hd m v hv),
    (get_setVar s (.vec n w, 1) (e.eval s.vars)).trans he⟩

theorem load_lanes {off : Exp .i64} {o : Nat} (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) (ho : off.eval s.vars = BitVec.ofNat 64 o)
    (hs : o + n * w.byteSize ≤ b.size) (hl : laneOk n w = true) (hk : s.ok = true) :
    ∃ a, (Stmt.vload n w 0 (.inp 0) off).exec inp s = s.setVar (.vec n w, 0) a ∧ Loaded n w b o (s.setVar (.vec n w, 0) a).vars := by
  refine ⟨Vector.ofFn fun i : Fin n => wordAt w.bits b (o + i * w.byteSize) w.byteSize, ?_, get_setVar _ _ _⟩
  have : s.need (decide ((off.eval s.vars).toNat + n * w.byteSize ≤ b.size) && laneOk n w) = s := by
    rw [at_ ho (by omega), decide_eq_true hs, hl]
    cases s; simp only [St.need, Bool.and_true]
  show (s.need (decide ((off.eval s.vars).toNat + n * w.byteSize ≤ (inp 0).size) && laneOk n w)).setVar (.vec n w, 0)
    (Vector.ofFn fun i : Fin n => BitVec.ofNat w.bits (readLE (inp 0) ((off.eval s.vars).toNat + i * w.byteSize) w.byteSize)) = _
  rw [h0, this, at_ ho (by omega)]; rfl

/-! ## Halves -/

theorem halves_run {l : Nat} (hl : w.byteSize = 2 ^ l) (ok : h.ok w.bits = true) : ∀ (e : Nat) (V : Nat → BitVec w.bits) (s : St), 2 ^ e ≤ n →
    InBlocks w n b σ q ds V s → ∃ V', InBlocks w n b σ q ds V' ((halves n w ds h l e).exec inp s) ∧
      V' 0 = inLanes h w.byteSize V (2 ^ e)
  | 0, V, s, _, i => ⟨V, i, by
      show _ = h.join (h.pow _ 0) (V 0)
      rw [pow_zero, zero_join]⟩
  | e + 1, V, s, hn, i => by
    have pos := Nat.two_pow_pos e
    rw [Nat.pow_succ] at hn
    have turn : Lanes s.vars (.shuffle ((List.range n).map fun i => (i + 2 ^ e) % n) (.var (n := n) 1) (.var 1) : VExp n w) fun i => V ((i + 2 ^ e) % n) :=
      shuffle_lanes i.lanes i.lanes fun j hj => by
        have m : ((List.range n).map fun i => (i + 2 ^ e) % n).getD j 0 = (j + 2 ^ e) % n := by simp [hj]
        have := Nat.mod_lt (j + 2 ^ e) (show 0 < n by omega)
        rw [m, Nat.mod_eq_of_lt (show (j + 2 ^ e) % n < 2 * n by omega), ite_eq_left this]
    have i2 := i.scratch (j := 2) (by decide) (by decide) ((VExp.shuffle ((List.range n).map fun i => (i + 2 ^ e) % n) (.var (n := n) 1) (.var 1) : VExp n w).eval s.vars)
    have l2 : Lanes (s.setVar (.vec n w, 2) ((VExp.shuffle ((List.range n).map fun i => (i + 2 ^ e) % n) (.var (n := n) 1) (.var 1) : VExp n w).eval s.vars)).vars
        (.var 2 : VExp n w) fun i => V ((i + 2 ^ e) % n) := (get_setVar _ _ _).trans turn
    have i3 := InBlocks.set (inp := inp) i2.holds i2.stop i2.consts (joinV_lanes (h := h) (homV_lanes i2.consts i2.lanes (ok_pow2 ok (l + e))) l2)
    obtain ⟨V', i4, e4⟩ := halves_run hl ok e _ _ (by omega) i3
    refine ⟨V', i4, e4.trans ?_⟩
    rw [Nat.pow_succ, Nat.mul_two, inLanes_half]
    refine inLanes_congr _ fun j hj => ?_
    rw [act_pow2 ok, Nat.pow_add, ← hl, Nat.mod_eq_of_lt (by omega), Nat.add_comm j]

/-! ## All blocks -/

/-- The lanes stand for the first `k` blocks. -/
def SplitAt (F : BFold w) (t : BTerm w.bits .word) (h : Hom) (b : ByteArray) (p : Part n w) (k : Nat) (V : Nat → BitVec w.bits) : Prop :=
  p.owed h (inLanes h w.byteSize V n) = runFrom h (t.den zeroSt) b (F.start 0) 0 (k * 64)

theorem owed_lanes {p : Part n w} {f : Nat → BitVec w.bits} {o : Nat} {g : BitVec 8 → BitVec w.bits}
    (hf : ∀ i, p.owed h (f i) = runFrom h g b 0 (o + i * w.byteSize) w.byteSize) :
    ∀ m, p.owed h (inLanes h w.byteSize f m) = runFrom h g b 0 o (m * w.byteSize)
  | m => by
    rw [← inLanes_run, ← inLanes_congr (f := fun i => p.owed h (f i)) m fun i _ => hf i]
    unfold Part.owed
    split
    · rw [← inLanes_pow]
    · rfl

theorem splitAt_next {p : Part n w} (hn : n * w.byteSize = 64) {k : Nat} (v : SplitAt F t h b p k V) {f : Nat → BitVec w.bits}
    (hf : ∀ i, p.owed h (f i) = runFrom h (t.den zeroSt) b 0 (k * 64 + i * w.byteSize) w.byteSize) :
    SplitAt F t h b p (k + 1) fun i => h.join (h.pow 64 (V i)) (f i) := by
  unfold SplitAt at *
  rw [inLanes_join, inLanes_pow, owed_join, owed_pow, v, owed_lanes hf, hn, Nat.succ_mul, runFrom_add, Nat.zero_add,
    runFrom_split (runFrom h _ b (F.start 0) 0 (k * 64))]

theorem splitAt_first {p : Part n w} {l : Nat} (hl : w.byteSize = 2 ^ l) (hn : n * w.byteSize = 64) (ok : h.ok w.bits = true) {f : Nat → BitVec w.bits}
    (hf : ∀ i, p.owed h (f i) = runFrom h (t.den zeroSt) b 0 (0 + i * w.byteSize) w.byteSize) :
    SplitAt F t h b p 1 fun i => h.join (f i) (if i = 0 then BitVec.ofNat w.bits (seed p h l (F.start 0)) else 0) := by
  unfold SplitAt
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hn; exact nomatch hn
  have s : p.owed h (BitVec.ofNat w.bits (seed p h l (F.start 0))) = h.pow w.byteSize (F.start 0) := by
    unfold Part.owed seed
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    split
    · rfl
    · rw [act_pow2 ok, hl]
  rw [inLanes_join, owed_join, owed_lanes hf, hn, join_comm, Nat.one_mul, runFrom_split (F.start 0)]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [inLanes_first, owed_pow, s, ← pow_add]
  congr 1
  rw [Nat.succ_mul, Nat.mul_comm] at hn; omega

theorem blocks_run {p : Part n w} {l e : Nat} (hp : partOf n w t h = some p) (hs : F.step = [(0, t)]) (hh : homOf t = some h)
    (hl : w.byteSize = 2 ^ l) (hne : n = 2 ^ e) (hn : n * w.byteSize = 64) (lo : laneOk n w = true) (h8 : 8 * w.byteSize ≤ w.bits)
    (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {m : Nat} (hm : (m + 1) * 64 ≤ b.size) (hH : HoldsSt w b (F.after b 0) s)
    (h2 : s.vars.get (.i64, 2) = BitVec.ofNat 64 ((m + 1) * 64)) :
    HoldsSt w b (F.after b ((m + 1) * 64)) ((blocks p h l e (F.start 0)).exec inp s) ∧
      ((blocks p h l e (F.start 0)).exec inp s).vars.get (.i64, 2) = BitVec.ofNat 64 ((m + 1) * 64) := by
  have ok := (homOf_den hh).1
  have bpos : 0 < w.byteSize := hl ▸ Nat.two_pow_pos l
  have npos : 0 < n := hne ▸ Nat.two_pow_pos e
  -- the first block
  obtain ⟨a, ea, la⟩ := load_lanes (n := n) (w := w) (off := c64 0) (o := 0) h0 hb rfl (by omega) lo hH.ok
  have hH1 : HoldsSt w b (F.after b 0) (s.setVar (.vec n w, 0) a) := hH.vec a
  have h21 : (s.setVar (.vec n w, 0) a).vars.get (.i64, 2) = BitVec.ofNat 64 ((m + 1) * 64) :=
    (get_setVar_ne _ _ fun e => Ty.noConfusion (congrArg Prod.fst e)).trans h2
  obtain ⟨c1, -, c3, c4⟩ := hoist_exec (inp := inp) (n := n) (w := w) p.hoisted first (s.setVar (.vec n w, 0) a)
  have hH2 : HoldsSt w b (F.after b 0) ((hoist n w first p.hoisted).exec inp (s.setVar (.vec n w, 0) a)) :=
    ⟨c1.trans hH1.ok, (c3 _ fun _ e => Ty.noConfusion (congrArg Prod.fst e)).trans hH1.size,
      fun j => (c3 _ fun _ e => Ty.noConfusion (congrArg Prod.fst e)).trans (hH1.st j)⟩
  have h22 := (c3 (.i64, 2) fun _ e => Ty.noConfusion (congrArg Prod.fst e)).trans h21
  have la2 : Loaded n w b 0 ((hoist n w first p.hoisted).exec inp (s.setVar (.vec n w, 0) a)).vars :=
    (c3 (.vec n w, 0) fun j e => by have : 0 = 4 + j := congrArg Prod.snd e; omega).trans la
  obtain ⟨f, lf, hf⟩ := partOf_lanes hp ok h8 bpos c4 la2
  have sd : Lanes ((hoist n w first p.hoisted).exec inp (s.setVar (.vec n w, 0) a)).vars
      (.shuffle ((List.range n).map (· + (n - 1))) (num n w (seed p h l (F.start 0))) (num n w 0) : VExp n w)
      fun i => if i = 0 then BitVec.ofNat w.bits (seed p h l (F.start 0)) else 0 :=
    shuffle_lanes (num_lanes _) (num_lanes _) fun j hj => by
      have g : ((List.range n).map (· + (n - 1))).getD j 0 = j + (n - 1) := by simp [hj]
      rw [g, Nat.mod_eq_of_lt (by omega)]
      by_cases c : j = 0
      · rw [ite_eq_left c, ite_eq_left (by omega)]
      · rw [ite_eq_right c, ite_eq_right (by omega)]; rfl
  have i1 := InBlocks.set (inp := inp) hH2 h22 c4 (joinV_lanes (h := h) lf sd)
  have v1 := splitAt_first (F := F) hl hn ok hf
  -- the others
  generalize hs1 : (Stmt.vset n w 1 (joinV h p.part (.shuffle ((List.range n).map (· + (n - 1))) (num n w (seed p h l (F.start 0))) (num n w 0)))).exec
    inp ((hoist n w first p.hoisted).exec inp (s.setVar (.vec n w, 0) a)) = s1 at i1
  let body : Stmt := .seq (.vload n w 0 (.inp 0) (v64 1)) (.vset n w 1 (joinV h (homV p.hoisted (.var 1) (h.pow2 w.bits 6)) p.part))
  have loopI := loop_inv (f := fun i t => body.exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 64)
    (fun k s => ∃ V, InBlocks w n b (F.after b 0) ((m + 1) * 64) p.hoisted V s ∧ SplitAt F t h b p k V) m 64 s1 1 ⟨_, i1, v1⟩ fun j s hj ⟨V, i, v⟩ => by
      have ic := i.counter (BitVec.ofNat 64 (64 + j * 64))
      obtain ⟨a, ea, la⟩ := load_lanes (n := n) (w := w) (off := v64 1) (o := (1 + j) * 64) h0 hb ((get_setVar s (.i64, 1) _).trans (by congr 1; omega)) (by omega) lo
        ic.holds.ok
      have il := ic.scratch (j := 0) (by decide) (by decide) a
      obtain ⟨f, lf, hf⟩ := partOf_lanes hp ok h8 bpos il.consts la
      refine ⟨_, ?_, splitAt_next hn v hf⟩
      show InBlocks w n b _ _ _ _ ((Stmt.vset n w 1 _).exec inp ((Stmt.vload n w 0 (.inp 0) (v64 1)).exec inp _))
      rw [ea]
      refine InBlocks.set il.holds il.stop il.consts (Lanes.congr (joinV_lanes (homV_lanes il.consts il.lanes (ok_pow2 ok 6)) lf) fun j _ => ?_)
      rw [act_pow2 ok]
  obtain ⟨V, iv, vv⟩ := loopI
  have iw := iv.counter (s1.vars.get (.i64, 1))
  rw [← for_exec_le (inp := inp) (x := 1) (lo := c64 64) (hi := v64 2) (step := c64 64) (body := body) (l := 64) (n := m) (d := 64) rfl
    (i1.stop.trans (by congr 1; omega)) rfl (by omega) (by omega) (by omega) i1.holds.ok] at iw
  -- one lane
  obtain ⟨V', ix, ex⟩ := halves_run (inp := inp) hl ok e V _ (Nat.le_of_eq hne.symm) iw
  have last : Lanes ((halves n w p.hoisted h l e).exec inp ((Stmt.for_ 1 (c64 64) (v64 2) (c64 64) body).exec inp s1)).vars
      (if p.late then homV p.hoisted (.var 1) (h.pow2 w.bits l) else .var 1 : VExp n w) fun i => p.owed h (V' i) := by
    unfold Part.owed
    split
    · exact Lanes.congr (homV_lanes ix.consts ix.lanes (ok_pow2 ok l)) fun i _ => by rw [act_pow2 ok, hl]
    · exact ix.lanes
  have val : p.owed h (V' 0) = runFrom h (t.den zeroSt) b (F.start 0) 0 ((m + 1) * 64) := by
    rw [ex, ← hne, vv, Nat.add_comm]
  have run : (blocks p h l e (F.start 0)).exec inp s = ((halves n w p.hoisted h l e).exec inp ((Stmt.for_ 1 (c64 64) (v64 2) (c64 64) body).exec inp s1)).setVar
      (.int w, stateVar 0) (((if p.late then homV p.hoisted (.var 1) (h.pow2 w.bits l) else .var 1 : VExp n w).eval
        ((halves n w p.hoisted h l e).exec inp ((Stmt.for_ 1 (c64 64) (v64 2) (c64 64) body).exec inp s1)).vars).toArray.getD 0 0) := by
    rw [← hs1, ← ea]; rfl
  rw [run, show VExp.eval _ _ = _ from last, show (Vector.ofFn fun i : Fin n => p.owed h (V' i)).toArray.getD 0 0 = p.owed h (V' 0) by
    rw [Array.getD_eq_getD_getElem?]; simp [npos], val]
  refine ⟨?_, (get_setVar_ne _ _ fun e => by have : 2 = stateVar 0 := congrArg Prod.snd e; exact absurd this (by decide)).trans ix.stop⟩
  have := ix.holds.put 0 (runFrom h (t.den zeroSt) b (F.start 0) 0 ((m + 1) * 64))
  rwa [show BFold.put (F.after b 0) 0 _ = F.after b ((m + 1) * 64) from (after_run hs hh b _).symm] at this

/-! ## The kernel -/

theorem end_of_blocks (hb : b.size < 2 ^ 64) : (BitVec.ofNat 64 b.size >>> 6) <<< 6 = BitVec.ofNat 64 (b.size / 64 * 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The branch on whether there is a block. -/
theorem skip_or {A B : Stmt} {P : St → Prop} {m : Nat} (h2 : s.vars.get (.i64, 2) = BitVec.ofNat 64 m) (hm : m < 2 ^ 64)
    (z : m = 0 → P (A.exec inp s)) (nz : m ≠ 0 → P (B.exec inp s)) : P ((Stmt.ite (.cmp .eq (v64 2) (c64 0)) A B).exec inp s) := by
  have all : ∀ v : BitVec 64, v = BitVec.ofNat 64 m → P (if truth (BitVec.ofBool (v == BitVec.ofNat 64 0)) then A.exec inp s else B.exec inp s) := by
    intro v hv
    by_cases c : m = 0
    · rw [hv, c]; exact z c
    · have ne : (v == BitVec.ofNat 64 0) = false := beq_eq_false_iff_ne.2 fun e => by
        have := congrArg BitVec.toNat (hv.symm.trans e)
        rw [small hm, small (by omega)] at this; exact c this
      rw [ne]; exact nz c
  exact all _ h2

/-- **The kernel in blocks computes the fold**, for every loop it exists for. -/
theorem split_right {name : String} {k : K} (e : splitK name F = some k) : Right F k := by
  unfold splitK at e
  split at e
  case h_2 => exact nomatch e
  rename_i t hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨h, hh, p, hp, e⟩ := e
  split at e
  case isFalse => exact nomatch e
  rename_i z
  cases e
  simp only [sizesOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at z
  obtain ⟨⟨⟨hl, h6⟩, lo⟩, h8⟩ := z
  generalize (laneLog w).1 = l at *
  generalize (laneLog w).2 = e at *
  refine ⟨rfl, rfl, fun b hb => ?_⟩
  have hn : 2 ^ e * w.byteSize = 64 := by rw [hl, ← Nat.pow_add, Nat.add_comm, h6]
  let inp := inputBuf [.bytes b]
  let s0 := (initAll w 0 F.init).exec inp (begin1 b)
  have i0 : HoldsSt w b (F.after b 0) s0 := init_run b
  let s1 := s0.setVar (.i64, 2) ((Exp.bin .shl (lshr (v64 0) 6) (c64 6)).eval s0.vars)
  have i1 : HoldsSt w b (F.after b 0) s1 := i0.other (ty := .i64) _ (by decide) (by decide)
  have h2 : s1.vars.get (.i64, 2) = BitVec.ofNat 64 (b.size / 64 * 64) := by
    refine (get_setVar _ _ _).trans ?_
    show (s0.vars.get (.i64, 0) >>> 6) <<< 6 = _
    have all : ∀ v : BitVec 64, v = BitVec.ofNat 64 b.size → (v >>> 6) <<< 6 = BitVec.ofNat 64 (b.size / 64 * 64) := fun v hv => hv ▸ end_of_blocks hb
    exact all _ i0.size
  have mid := skip_or (A := Stmt.skip) (B := blocks p h l e (F.start 0)) (inp := inp)
    (P := fun s => HoldsSt w b (F.after b (b.size / 64 * 64)) s ∧ s.vars.get (.i64, 2) = BitVec.ofNat 64 (b.size / 64 * 64)) h2 (by omega)
    (fun c => ⟨c ▸ i1, h2⟩) fun c => by
      obtain ⟨m, c'⟩ : ∃ m, b.size / 64 = m + 1 := ⟨b.size / 64 - 1, by omega⟩
      rw [c'] at h2 ⊢
      exact blocks_run (b := b) (inp := inp) (F := F) hp hs hh hl rfl hn lo h8 rfl hb (have := Nat.div_mul_le_self b.size 64; c' ▸ this) i1 h2
  have := rest_run (F := F) (b := b) (inp := inp) rfl hb (k := b.size / 64 * 64) (by omega) mid.1 (lo := v64 2) mid.2
  exact out_run rfl rfl this.1 this.2

end Entry
