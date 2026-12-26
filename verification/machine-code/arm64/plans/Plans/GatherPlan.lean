import Plans.Keep
import Plans.WordRounds
import Entry.FilterProof
import Rules.Boxes

/-!
# The plan for every sum, minimum, maximum, and fold of bits over an array

`mixPlan` takes a `Shape` that nobody has to trust: `Shape.fits` tests that the parts are the body again, on the slots. For a body that has no
vector form it takes `Words`, all of which are right.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

/-! ## The test of a shape -/

def Mix.isJoin : Mix → Bool
  | .add => false
  | .join _ => true

/-- The shape does what `t` says, for the start `i`. A sum has no late shift: it could lose the upper bit. -/
def Shape.fits (op : Mix) (sh : Shape) (t : Term 64 .word) (i : Nat) : Bool :=
  sh.e ≤ 3 && sh.cs.length ≤ 16 && op.den (BitVec.ofNat 64 i) (settle sh.late (BitVec.ofNat 64 op.unit)) == BitVec.ofNat 64 i &&
    if sh.late then op.isJoin && t = .x && sh.steps.isEmpty && sh.outer = .x else sh.outer.after (joinedSteps sh.steps) = t.onSlot

theorem Mix.shifted {op : Mix} (h : op.isJoin = true) (x y : BitVec 64) : op.den x y >>> 1 = op.den (x >>> 1) (y >>> 1) := by
  cases op with
  | add => cases h
  | join op =>
    have e : (x >>> 1).ult (y >>> 1) = true → x.ult y = true := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    have e' : ¬ (x >>> 1).ult (y >>> 1) = true → x.ult y = true → x >>> 1 = y >>> 1 := fun h1 h2 => by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at *; omega
    cases op with
    | xor => exact BitVec.ushiftRight_xor_distrib ..
    | and => exact BitVec.ushiftRight_and_distrib ..
    | or => exact BitVec.ushiftRight_or_distrib ..
    | min | max => simp only [Mix.den, Join.den]; grind

theorem Shape.fits_right {op : Mix} {sh : Shape} {t : Term 64 .word} {i : Nat} (h : sh.fits op t i = true) : sh.Right op t.den i := by
  unfold Shape.fits at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  split at h4
  · rename_i l
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h4
    obtain ⟨⟨⟨j, rfl⟩, e1⟩, e2⟩ := h4
    refine ⟨h1, h2, fun x y => ?_, h3, fun x _ => ?_⟩
    · rw [l]; exact Mix.shifted j x y
    · rw [l, Shape.word, e1, e2]; rfl
  · rename_i l
    rw [decide_eq_true_eq] at h4
    have l : sh.late = false := by simpa using l
    refine ⟨h1, h2, fun x y => by rw [l]; rfl, h3, fun x hx => ?_⟩
    rw [l]
    show sh.outer.den (chain sh.steps x) = _
    rw [chain_eq, ← Term.after_den, h4]; exact t.onSlot_den hx

/-! ## The plan and its rule -/

/-- The kernel for the term `t` on the elements: with the vectors of a shape, or one word after the other. -/
def gatherKernel (name : String) (op : Mix) (t : Term 64 .word) (i : Nat) : Shape ⊕ Words → Option K
  | .inl sh => if sh.fits op t i then (sh.round op).map fun a => gatherRounds name op sh a (t.flat (v64 4)) i else none
  | .inr w => some (wordsK name op w t i)

theorem gatherKernel_run {name : String} {op : Mix} {i : Nat} {t : Term 64 .word} {way : Shape ⊕ Words} {k : K}
    (h : gatherKernel name op t i way = some k) :
    k.params = [.bytes] ∧ k.out = .word .i64 (v64 3) ∧ ∀ {b : ByteArray}, b.size < 2 ^ 64 → k.inBounds [.bytes b] = true ∧
      (Slots b → k.denote [.bytes b] = .word .i64 (gathered op t.den i b (b.size / 8))) := by
  cases way with
  | inr w => cases h; exact ⟨rfl, rfl, words_run⟩
  | inl sh =>
    have h : (if sh.fits op t i then (sh.round op).map fun a => gatherRounds name op sh a (t.flat (v64 4)) i else none) = some k := h
    split at h
    · rename_i f
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨rfl, rfl, rounds_run ha (Shape.fits_right f) fun env => Term.flat_eval env (v64 4) t⟩
    · cases h

/-- The plan with the kernel for `t`, and perhaps a version for CPUs with SVE: the vectors of a shape for another term. -/
def gatherPlan (name : String) (op : Mix) (t : Term 64 .word) (i : Nat) (way : Shape ⊕ Words) (sve : Option (Term 64 .word × Shape)) : Option Plan :=
  (gatherKernel name op t i way).bind fun base => match sve with
    | none => some { name, guard := [], base }
    | some (u, sh) => (gatherKernel name op u i (.inl sh)).map fun k => { name, guard := [], base, sve := some k }

/-- What the code is for: if the slots hold numbers as Lean stores them, x0 is the fold with one of the terms that `T` allows. The two
versions may have different terms, whose results agree in the bits that count (`gathered_mixed`). -/
def gatherTask (op : Mix) (T : Term 64 .word → Prop) (i : Nat) : Task where
  params := [.bytes]
  guard := []
  into := false
  size _ := 0
  post xs _ v _ := ∀ b, xs = [.bytes b] → Slots b → ∃ t, T t ∧ v = gathered op t.den i b (b.size / 8)

variable {name : String} {op : Mix} {i : Nat} {T : Term 64 .word → Prop}

theorem gather_kernel {t : Term 64 .word} {way : Shape ⊕ Words} {k : K} (hk : gatherKernel name op t i way = some k) (ht : T t)
    {f : ArmLower.Found} {is : ArmLower.Arm} (h : Keep.body k f = some is) : Kernel (gatherTask op T i) is := by
  obtain ⟨e1, e2, e3⟩ := gatherKernel_run hk
  rw [Keep.body_word e2] at h
  have run : Kernel (K.task k []) is := body_kernel h fun ty _ => by
    rw [e1] at ty
    obtain ⟨b, rfl, hb⟩ := typed_bytes ty
    exact (e3 hb).1
  intro rd wr cpu prog done xs s ty hg hv ha _
  refine (run (prog := prog) (done := done) (xs := xs) (t := s) (by show Typed k.params xs; rw [e1]; exact ty) hg hv
    (by show LeanNative.Loop.Mach.Args _ _ _ _ _ k.params _; rw [e1]; exact ha)
    (by show LeanNative.Loop.Mach.Span _ _ (k.outSize xs).toNat; simp only [K.outSize, e2]; exact fun j hj => absurd hj (Nat.not_lt_zero j))).mono fun s' q => ?_
  rintro b rfl hs
  obtain ⟨_, e, hb⟩ := typed_bytes ty
  cases e
  have q : LeanNative.Loop.Mach.Result _ _ _ (k.denote [.bytes b]) := q
  rw [(e3 hb).2 hs] at q
  exact ⟨t, ht, q⟩

theorem accepts_task {S S' : Task} (h1 : S.params = S'.params) (h2 : S.guard = S'.guard) (h3 : S.into = S'.into) {b : ArmLower.Arm}
    {s : Option ArmLower.Arm} {bytes : List (BitVec 8)} (h : accepts S b s bytes = true) : accepts S' b s bytes = true := by
  obtain ⟨⟩ := S; obtain ⟨⟩ := S'; cases h1; cases h2; cases h3; exact h

/-- **Accepted bytes fit the task**, with or without a version for SVE. -/
theorem gather_fits {t : Term 64 .word} {way : Shape ⊕ Words} {sve : Option (Term 64 .word × Shape)} {p : Plan}
    (hp : gatherPlan name op t i way sve = some p) (ht : T t) (hu : ∀ u sh, sve = some (u, sh) → T u)
    {f k : ArmLower.Found} {bytes : List (BitVec 8)} (h : Keep.check p f k bytes = true) : Fits (gatherTask op T i) bytes := by
  obtain ⟨B, hB, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨e1, e2, -⟩ := gatherKernel_run hB
  have same : ∀ b s, accepts p.task b s bytes = true → accepts (gatherTask op T i) b s bytes = true := fun _ _ => by
    have e : p.base = B ∧ p.guard = [] := by
      split at hp
      · cases hp; exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hp; exact ⟨rfl, rfl⟩
    exact accepts_task (by simp only [Plan.task, K.task, e.1, e1, gatherTask]) (by simp only [Plan.task, K.task, e.2, gatherTask])
      (by simp only [Plan.task, K.task, e.1, e2, gatherTask])
  unfold Keep.check at h
  split at h
  case h_2 => cases h
  rename_i bs sv hb
  split at hp
  · cases hp
    simp only [Keep.bodies, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨_, h1, hb⟩ := hb
    cases hb
    exact ⟨_, none, gather_kernel hB ht h1, nofun, same _ _ h⟩
  · rename_i u sh e
    obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hp
    simp only [Keep.bodies, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨_, h1, _, h2, hb⟩ := hb
    cases hb
    exact ⟨_, some _, gather_kernel hB ht h1, fun is j => Option.some.inj j ▸ gather_kernel hV (hu u sh rfl) h2, same _ _ h⟩

/-! ## On the elements of a Lean array -/

/-- The body for elements of `n` bits and results of `m` bits. With vectors products have a mask if the upper bits do not matter: a lane has
the lower half of a product only. Without them quotients stay as they are, for `Term.quick`. -/
def gatherTerm {m : Nat} (n : Nat) (op : Mix) (g : Term m .word) (vectors : Bool) : Term 64 .word :=
  let exact := op != .add
  if vectors then (foldTerm n (g.simp.widen 64 exact)).noShl.adds.lowMul (exact || decide (32 < m)) else foldTerm n (g.widen 64 exact)

/-- The body that `gatherTerm` starts from. -/
def startTerm {m : Nat} (g : Term m .word) (vectors : Bool) : Term m .word := if vectors then g.simp else g

/-- What a loop of a program starts from. -/
def Mix.start (op : Mix) (m i : Nat) : Nat := if op = .add then i else i % 2 ^ m

/-- The function of a program that the loop is for. -/
def mixed {α β : Type} {n m : Nat} [Word α n] [Word β m] (op : Mix) (g : Term m .word) (i : Nat) (xs : Array α) : β :=
  match op with
  | .add => total g i xs
  | .join op => joined op g i xs

section
variable {α β : Type} {n m : Nat} [Word α n] [Word β m]

theorem gatherTerm_low (hm : m ≤ 64) (g : Term m .word) (v : Bool) (x : BitVec 64) :
    ((gatherTerm n .add g v).den x).setWidth m = ((foldTerm n ((startTerm g v).widen 64 false)).den x).setWidth m := by
  cases v with
  | false => rfl
  | true =>
    by_cases h : 32 < m
    · have : gatherTerm n .add g true = (foldTerm n (g.simp.widen 64 false)).noShl.adds.lowMul true := by simp [gatherTerm, h]
      rw [this]
      have l : _ = _ := Term.lowMul_den x true (foldTerm n (g.simp.widen 64 false)).noShl.adds
      rw [l, Term.adds_den, Term.noShl_den]
      rfl
    · have : gatherTerm n .add g true = (foldTerm n (g.simp.widen 64 false)).noShl.adds.lowMul false := by simp [gatherTerm, h]
      rw [this]
      have l : BitVec.setWidth 32 _ = BitVec.setWidth 32 _ := Term.lowMul_den x false (foldTerm n (g.simp.widen 64 false)).noShl.adds
      rw [Term.adds_den, Term.noShl_den] at l
      have := congrArg (BitVec.setWidth m) l
      rwa [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega)] at this

theorem gatherTerm_exact (op : Join) (g : Term m .word) (v : Bool) :
    (gatherTerm n (.join op) g v).den = (foldTerm n ((startTerm g v).widen 64 true)).den := by
  funext x
  cases v with
  | false => rfl
  | true =>
    have : gatherTerm n (.join op) g true = (foldTerm n (g.simp.widen 64 true)).noShl.adds.lowMul true := by
      have e : (Mix.join op != .add) = true := rfl
      simp only [gatherTerm, e, Bool.true_or, ite_true]
    rw [this]
    have l : _ = _ := Term.lowMul_den x true (foldTerm n (g.simp.widen 64 true)).noShl.adds
    rw [l, Term.adds_den, Term.noShl_den]
    rfl

theorem gathered_low (hm : m ≤ 64) {f g : BitVec 64 → BitVec 64} (h : ∀ x, (f x).setWidth m = (g x).setWidth m) (i : Nat) (b : ByteArray)
    (k : Nat) : (gathered .add f i b k).setWidth m = (summed g b k + BitVec.ofNat 64 i).setWidth m := by
  induction k with
  | zero => exact congrArg (BitVec.setWidth m) (BitVec.zero_add _).symm
  | succ k ih =>
    rw [gathered_succ, summed, List.range_succ, List.foldl_append]
    show (gathered .add f i b k + f _).setWidth m = (summed g b k + g _ + _).setWidth m
    rw [BitVec.setWidth_add _ _ hm, ih, h, ← BitVec.setWidth_add _ _ hm]
    congr 1; ac_rfl

/-- **The low bits of the kernel's word are the result.** -/
theorem gathered_mixed (op : Mix) (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) (g : Term m .word) (i : Nat) (v : Bool)
    (xs : Array α) : (gathered op (gatherTerm n op g v).den (op.start m i) (boxed xs) xs.size).setWidth m = Word.bits (mixed op g i xs : β) := by
  have same : ∀ x, (startTerm g v).den x = g.den x := fun x => by cases v with
    | false => rfl
    | true => exact Term.simp_den ..
  cases op with
  | add =>
    refine (gathered_low hm (gatherTerm_low hm g v) i _ _).trans ((summed_total (β := β) hn nm hm h0 (startTerm g v) i xs).trans ?_)
    show Word.bits (total (startTerm g v) i xs : β) = Word.bits (total g i xs : β)
    simp only [total, same]
  | join op =>
    have e : gathered (.join op) (gatherTerm n (.join op) g v).den ((Mix.join op).start m i) (boxed xs) xs.size =
        met op (foldTerm n ((startTerm g v).widen 64 true)).den (i % 2 ^ m) (boxed xs) xs.size := by
      rw [gatherTerm_exact, show (Mix.join op).start m i = i % 2 ^ m from ite_eq_right nofun]; rfl
    rw [e, met_joined (β := β) op hn nm hm h0 (startTerm g v) i xs]
    refine ((again hm).trans (BitVec.setWidth_eq _)).trans ?_
    show Word.bits (joined op (startTerm g v) i xs : β) = Word.bits (joined op g i xs : β)
    simp only [joined, same]

/-- The slots of a Lean array hold what `Slots` says. -/
theorem slots_boxed (hn : n ≤ 32) (xs : Array α) : Slots (boxed xs) := fun j hj => by
  have hj : j < xs.size := by rw [size_boxed] at hj; omega
  refine ⟨(Word.bits xs[j]).toNat, Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hn), ?_⟩
  rw [boxedAt, read_boxed hn xs hj]; rfl

end

/-- The plan for `total g i` or `joined op g i` with elements of `n` bits and a result of `m` bits, and with `sve` a version for CPUs with SVE.
There is none for sizes that `gathered_mixed` does not cover: a result with fewer bits than the elements would come from their low bits only. -/
def mixPlan {m : Nat} (name : String) (n : Nat) (op : Mix) (g : Term m .word) (i : Nat) (way : Shape ⊕ Words) (sve : Option Shape := none) :
    Option Plan :=
  if n ≤ 32 ∧ n ≤ m ∧ m ≤ 64 ∧ 0 < m then
    gatherPlan name op (gatherTerm n op g way.isLeft) (op.start m i) way (sve.map fun sh => (gatherTerm n op g true, sh))
  else none

/-- The task of `mixPlan`. -/
def mixTask {m : Nat} (n : Nat) (op : Mix) (g : Term m .word) (i : Nat) : Task :=
  gatherTask op (fun t => ∃ v, t = gatherTerm n op g v) (op.start m i)

theorem mixPlan_sizes {m : Nat} {name : String} {n : Nat} {op : Mix} {g : Term m .word} {i : Nat} {way : Shape ⊕ Words} {sve : Option Shape}
    {p : Plan} (hp : mixPlan name n op g i way sve = some p) : n ≤ 32 ∧ n ≤ m ∧ m ≤ 64 ∧ 0 < m := by
  unfold mixPlan at hp
  split at hp
  · assumption
  · cases hp

theorem mix_fits {m : Nat} {name : String} {n : Nat} {op : Mix} {g : Term m .word} {i : Nat} {way : Shape ⊕ Words} {sve : Option Shape}
    {p : Plan} (hp : mixPlan name n op g i way sve = some p) {f k : ArmLower.Found} {bytes : List (BitVec 8)}
    (h : Keep.check p f k bytes = true) : Fits (mixTask n op g i) bytes := by
  unfold mixPlan at hp
  split at hp
  · refine gather_fits hp ⟨_, rfl⟩ (fun u sh e => ?_) h
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
    cases e; exact ⟨true, rfl⟩
  · cases hp

end Entry
