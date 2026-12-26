import Plans.Gather
import Plans.Slots

/-!
# A fold with several blocks in a round

A round loads `2^e` pairs of slots, does the same with each, joins them, and joins the result to the one so far: one test of the loop
and one step of the chain through the rounds for all of them. `Shape` says how the body is cut: `steps` are done one after the other, each
with a place for its result, and `outer` may use the last result several times. The proof is one for all operations, bodies and shapes.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

/-- `late`: the slots are joined as they are, and the shift by one bit that makes a number of a slot comes after the loop. -/
structure Shape where
  e : Nat
  steps : List (Term 64 .word)
  outer : Term 64 .word
  late : Bool
  cs : List Nat
  deriving Repr, DecidableEq

def settle (late : Bool) (x : BitVec 64) : BitVec 64 := if late then x >>> 1 else x

def chain : List (Term 64 .word) → BitVec 64 → BitVec 64
  | [], x => x
  | p :: ps, x => chain ps (p.den x)

/-- The word that a round makes of a slot. -/
def Shape.word (sh : Shape) (x : BitVec 64) : BitVec 64 := sh.outer.den (chain sh.steps x)

/-- A minimum and a maximum use their operands twice. -/
def Mix.twice : Mix → Bool
  | .join .min | .join .max => true
  | _ => false

/-! ## The kernel

64-bit variables: 0 size in bytes, 1 the position in bytes and later the number of the element, 3 the result so far, 10 end of the rounds in
bytes, 5 and 6 the two lanes. Vectors: 2 the result so far, from `first` on at most 16 constants, from 20 on the blocks. -/

def blockOff : Nat → Exp .i64
  | 0 => v64 1
  | j + 1 => v64 1 + c64 (16 * (j + 1))

def stepOn (cs : List Nat) (x : Nat) : List (Term 64 .word) → Option Stmt
  | [] => some .skip
  | p :: ps => (p.vexp 2 cs (w := .i64) (.var x)).bind fun r => (stepOn cs x ps).map fun t => .seq (.vset 2 .i64 x r) t

def loadUp (cs : List Nat) (ps : List (Term 64 .word)) : Nat → Option Stmt
  | 0 => some .skip
  | j + 1 => (loadUp cs ps j).bind fun a => (stepOn cs (20 + j) ps).map fun t =>
    .seq a (.seq (.vload 2 .i64 (20 + j) (.inp 0) (blockOff j)) t)

/-- The blocks 0 to `j`, joined in one expression. -/
def tree (op : Mix) (cs : List Nat) (outer : Term 64 .word) : Nat → Option Pair
  | 0 => outer.vexp 2 cs (w := .i64) (.var 20)
  | j + 1 => (tree op cs outer j).bind fun a => (outer.vexp 2 cs (w := .i64) (.var (20 + (j + 1)))).map fun r => op.vexp a r

/-- The same, joined one after the other in the place of block 0. -/
def joins (op : Mix) : Nat → Stmt
  | 0 => .skip
  | j + 1 => .seq (joins op j) (.vset 2 .i64 20 (op.vexp (.var 20) (.var (20 + (j + 1)))))

def joinUp (op : Mix) (cs : List Nat) (outer : Term 64 .word) (j : Nat) : Option Stmt :=
  if op.twice then if outer = .x then some (.seq (joins op j) (.vset 2 .i64 2 (op.vexp (.var 20) (.var 2)))) else none
  else (tree op cs outer j).map fun r => .vset 2 .i64 2 (op.vexp r (.var 2))

def Shape.round (op : Mix) (sh : Shape) : Option Stmt :=
  (loadUp sh.cs sh.steps (2 ^ sh.e)).bind fun a => (joinUp op sh.cs sh.outer (2 ^ sh.e - 1)).map fun c => .seq a c

def settleExp (late : Bool) (x : Exp .i64) : Exp .i64 := if late then lshr x 1 else x

def gatherRounds (name : String) (op : Mix) (sh : Shape) (round : Stmt) (e : Exp .i64) (i : Nat) : K where
  name := name
  params := [.bytes]
  body := block [
    set 3 (c64 i),
    set 10 (.bin .shl (lshr (.bin .shl (v64 0) (c64 1)) (5 + sh.e)) (c64 (4 + sh.e))),
    hoist 2 .i64 first sh.cs,
    .vset 2 .i64 2 (.splat (.lit (BitVec.ofNat 64 op.unit))),
    .for_ 1 (c64 0) (v64 10) (c64 (16 * 2 ^ sh.e)) round,
    .lane 2 .i64 5 (.var 2) 0,
    .lane 2 .i64 6 (.var 2) 1,
    set 5 (settleExp sh.late (op.exp (v64 5) (v64 6))),
    set 3 (op.exp (v64 3) (v64 5)),
    .for_ 1 (lshr (v64 10) 3) (lshr (v64 0) 3) (c64 1) (oneGather op e)]
  out := .word .i64 (v64 3)

/-- The number of rounds. Of more than 2^63 bytes the rounds leave some to the last loop, so that the position never wraps around. -/
def Shape.count (sh : Shape) (b : ByteArray) : Nat := b.size % 2 ^ 63 / 2 ^ (4 + sh.e)

/-! ## What a round does -/

/-- `t` differs from `s` only in the variables of `w`. -/
structure Only (w : Var → Prop) (s t : St) : Prop where
  ok : s.ok = true → t.ok = true
  same : ∀ u, ¬ w u → t.vars.get u = s.vars.get u

variable {w w' : Var → Prop} {s t u : St} {inp : Nat → ByteArray} {b : ByteArray} {op : Mix} {cs : List Nat}

theorem Only.refl : Only w s s := ⟨id, fun _ _ => rfl⟩
theorem Only.trans (h : Only w s t) (k : Only w t u) : Only w s u := ⟨k.ok ∘ h.ok, fun v hv => (k.same v hv).trans (h.same v hv)⟩
theorem Only.mono (h : Only w s t) (k : ∀ v, w v → w' v) : Only w' s t := ⟨h.ok, fun v hv => h.same v fun e => hv (k v e)⟩
theorem Only.set (v : Var) (a : v.1.Val) (h : w v) : Only w s (s.setVar v a) := ⟨id, fun _ hu => get_setVar_ne _ _ fun e => hu (e ▸ h)⟩

theorem Hoisted.only (h : Hoisted 2 .i64 cs s.vars) (k : Only w s t) (hw : ∀ j, j < cs.length → ¬ w (.vec 2 .i64, first + j)) :
    Hoisted 2 .i64 cs t.vars := fun j u hu =>
  (k.same _ (hw j (List.getElem?_eq_some_iff.1 hu).1)).trans (h j u hu)

abbrev vec (x : Nat) : Var := (.vec 2 .i64, x)

theorem vec_ne {x y : Nat} (h : x ≠ y) : vec x ≠ vec y := fun e => h (congrArg Prod.snd e)

theorem stepOn_exec {x : Nat} (hx : ∀ j, j < cs.length → x ≠ first + j) : ∀ {ps : List (Term 64 .word)} {a : Stmt} {s : St}
    {f : Fin 2 → BitVec 64}, stepOn cs x ps = some a → Hoisted 2 .i64 cs s.vars → s.vars.get (vec x) = Vector.ofFn f →
    Only (· = vec x) s (a.exec inp s) ∧ (a.exec inp s).vars.get (vec x) = Vector.ofFn fun l => chain ps (f l)
  | [], a, s, f, h, _, hv => by cases h; exact ⟨.refl, hv⟩
  | p :: ps, a, s, f, h, hc, hv => by
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    have e : r.eval s.vars = Vector.ofFn fun l => p.den (f l) := p.vexp_eval hc (e := .var x) hv hr
    have o : Only (· = vec x) s ((Stmt.vset 2 .i64 x r).exec inp s) := .set _ _ rfl
    obtain ⟨h1, h2⟩ := stepOn_exec hx (s := (Stmt.vset 2 .i64 x r).exec inp s) (f := fun l => p.den (f l)) ha
      (hc.only o fun j hj => (vec_ne (hx j hj)).symm) ((get_setVar _ _ _).trans e)
    exact ⟨o.trans h1, h2⟩

theorem blockOff_eval {j o : Nat} (h : s.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * o)) :
    (blockOff j).eval s.vars = BitVec.ofNat 64 (8 * (o + 2 * j)) := by
  cases j with
  | zero => exact h
  | succ j =>
    show s.vars.get (.i64, 1) + BitVec.ofNat 64 (16 * (j + 1)) = _
    rw [h, ← BitVec.ofNat_add]; congr 1; omega

/-- What the round makes of the block with number `j`, from slot `o` on. -/
def blockWords (f : BitVec 64 → BitVec 64) (b : ByteArray) (o j : Nat) : Vector (BitVec 64) 2 :=
  Vector.ofFn fun l : Fin 2 => f (boxedAt b (o + 2 * j + l))

def IsBlock (n : Nat) (v : Var) : Prop := ∃ j, j < n ∧ v = vec (20 + j)

theorem not_block {n x : Nat} (h : x < 20) : ¬ IsBlock n (vec x) := fun ⟨j, _, e⟩ => vec_ne (by omega) e
theorem not_block_word {n x : Nat} : ¬ IsBlock n (.i64, x) := fun ⟨_, _, e⟩ => Ty.noConfusion (congrArg Prod.fst e)
theorem not_block_after {n j : Nat} (h : n ≤ j) : ¬ IsBlock n (vec (20 + j)) := fun ⟨k, hk, e⟩ => vec_ne (x := 20 + j) (by omega) e

theorem loadUp_exec (h0 : inp 0 = b) (hl : cs.length ≤ 16) {ps : List (Term 64 .word)} {o : Nat} (hb : b.size < 2 ^ 64) : ∀ {n : Nat} {a : Stmt},
    loadUp cs ps n = some a → 8 * o + 16 * n ≤ b.size → s.ok = true → Hoisted 2 .i64 cs s.vars →
    s.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * o) →
    Only (IsBlock n) s (a.exec inp s) ∧ ∀ j, j < n → (a.exec inp s).vars.get (vec (20 + j)) = blockWords (chain ps) b o j
  | 0, a, h, _, _, _, _ => by cases h; exact ⟨.refl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, a, h, hn, ok, hc, h1 => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨o1, v1⟩ := loadUp_exec h0 hl hb ha (by omega) ok hc h1
    let s1 := a.exec inp s
    have x2 : (Stmt.vload 2 .i64 (20 + n) (.inp 0) (blockOff n)).exec inp s1 = s1.setVar (vec (20 + n)) (lanes2 b (o + 2 * n)) :=
      vloadTwo_exec h0 (blockOff_eval ((o1.same _ not_block_word).trans h1)) (by omega) (by omega) (o1.ok ok)
    have o2 : Only (· = vec (20 + n)) s1 (s1.setVar (vec (20 + n)) (lanes2 b (o + 2 * n))) := .set _ _ rfl
    have hc1 := hc.only o1 fun j hj => not_block (by unfold first; omega)
    have ne : ∀ j, j < cs.length → 20 + n ≠ first + j := fun j hj => by unfold first; omega
    obtain ⟨o3, v3⟩ := stepOn_exec (inp := inp) ne hk (hc1.only o2 fun j hj => (vec_ne (ne j hj)).symm) (get_setVar _ _ _)
    have x : (Stmt.seq a (.seq (.vload 2 .i64 (20 + n) (.inp 0) (blockOff n)) c)).exec inp s =
        c.exec inp (s1.setVar (vec (20 + n)) (lanes2 b (o + 2 * n))) := congrArg (c.exec inp) x2
    rw [x]
    refine ⟨(o1.mono fun v ⟨j, hj, e⟩ => ⟨j, by omega, e⟩).trans ((o2.trans o3).mono fun v e => ⟨n, by omega, e⟩), fun j hj => ?_⟩
    by_cases e : j = n
    · subst e; exact v3
    · exact ((o2.trans o3).same _ (vec_ne (by omega))).trans (v1 j (by omega))

/-- The blocks 0 to `j` joined. -/
def joinedUp (op : Mix) (v : Nat → Vector (BitVec 64) 2) : Nat → Vector (BitVec 64) 2
  | 0 => v 0
  | j + 1 => Vector.zipWith op.den (joinedUp op v j) (v (j + 1))

theorem tree_eval {outer : Term 64 .word} {f : BitVec 64 → BitVec 64} {o : Nat} (hc : Hoisted 2 .i64 cs s.vars) : ∀ {n : Nat} {r : Pair},
    tree op cs outer n = some r → (∀ j, j ≤ n → s.vars.get (vec (20 + j)) = blockWords f b o j) →
    r.eval s.vars = joinedUp op (blockWords (fun x => outer.den (f x)) b o) n
  | 0, r, h, hv => outer.vexp_eval hc (e := .var 20) (hv 0 (Nat.le_refl _)) h
  | n + 1, r, h, hv => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [op.vexp_eval, tree_eval hc ha fun j hj => hv j (by omega)]
    exact congrArg (Vector.zipWith op.den _) (outer.vexp_eval hc (e := .var (20 + (n + 1)))
      (f := fun l => f (boxedAt b (o + 2 * (n + 1) + l))) (hv (n + 1) (Nat.le_refl _)) hr)

theorem joins_exec {v : Nat → Vector (BitVec 64) 2} : ∀ {n : Nat}, (∀ j, j ≤ n → s.vars.get (vec (20 + j)) = v j) →
    Only (· = vec 20) s ((joins op n).exec inp s) ∧ ((joins op n).exec inp s).vars.get (vec 20) = joinedUp op v n
  | 0, hv => ⟨.refl, hv 0 (Nat.le_refl _)⟩
  | n + 1, hv => by
    obtain ⟨h1, h2⟩ := joins_exec (n := n) fun j hj => hv j (by omega)
    refine ⟨h1.trans (.set _ _ rfl), (get_setVar _ _ _).trans ((op.vexp_eval _ _ _).trans ?_)⟩
    exact congr (congrArg (Vector.zipWith op.den) h2) ((h1.same _ (vec_ne (by omega))).trans (hv _ (Nat.le_refl _)))

/-- What a round may change. -/
def IsRound (n : Nat) (v : Var) : Prop := v = vec 2 ∨ IsBlock n v

theorem not_round_word {n x : Nat} : ¬ IsRound n (.i64, x) := fun h =>
  h.elim (fun e => Ty.noConfusion (congrArg Prod.fst e)) not_block_word
theorem not_round_const {n j : Nat} (h : j < 16) : ¬ IsRound n (vec (first + j)) := fun e =>
  e.elim (vec_ne (by unfold first; omega)) (not_block (by unfold first; omega))

theorem joinUp_exec {outer : Term 64 .word} {f : BitVec 64 → BitVec 64} {o n : Nat} {a : Stmt} (h : joinUp op cs outer n = some a)
    (hc : Hoisted 2 .i64 cs s.vars) (hv : ∀ j, j ≤ n → s.vars.get (vec (20 + j)) = blockWords f b o j) :
    Only (IsRound (n + 1)) s (a.exec inp s) ∧ (a.exec inp s).vars.get (vec 2) =
      Vector.zipWith op.den (joinedUp op (blockWords (fun x => outer.den (f x)) b o) n) (s.vars.get (vec 2)) := by
  unfold joinUp at h
  split at h
  · split at h
    · rename_i e
      cases h; subst e
      obtain ⟨h1, h2⟩ := joins_exec (inp := inp) (op := op) hv
      refine ⟨(h1.mono fun v e => .inr ⟨0, by omega, e⟩).trans (.set _ _ (.inl rfl)), (get_setVar _ _ _).trans ((op.vexp_eval _ _ _).trans ?_)⟩
      exact congr (congrArg (Vector.zipWith op.den) h2) (h1.same _ (vec_ne (by decide)))
    · cases h
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨.set _ _ (.inl rfl), (get_setVar _ _ _).trans ((op.vexp_eval _ _ _).trans ?_)⟩
    exact congrArg (Vector.zipWith op.den · _) (tree_eval hc hr hv)

theorem round_exec {sh : Shape} {a : Stmt} (h : sh.round op = some a) (h0 : inp 0 = b) (hl : sh.cs.length ≤ 16) (hb : b.size < 2 ^ 64) {o : Nat}
    (hn : 8 * o + 16 * 2 ^ sh.e ≤ b.size) (ok : s.ok = true) (hc : Hoisted 2 .i64 sh.cs s.vars)
    (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * o)) :
    Only (IsRound (2 ^ sh.e)) s (a.exec inp s) ∧ (a.exec inp s).vars.get (vec 2) =
      Vector.zipWith op.den (joinedUp op (blockWords sh.word b o) (2 ^ sh.e - 1)) (s.vars.get (vec 2)) := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  have pos : 0 < 2 ^ sh.e := Nat.two_pow_pos _
  obtain ⟨o1, v1⟩ := loadUp_exec h0 hl hb ha hn ok hc h1
  have hc1 := hc.only o1 fun j hj => not_block (by unfold first; omega)
  obtain ⟨o2, v2⟩ := joinUp_exec (inp := inp) hk hc1 fun j hj => v1 j (by omega)
  rw [show 2 ^ sh.e - 1 + 1 = 2 ^ sh.e by omega] at o2
  refine ⟨(o1.mono fun v e => .inr e).trans o2, v2.trans ?_⟩
  rw [o1.same (vec 2) (not_block (by decide))]; rfl

/-! ## What the rounds compute -/

def Slots (b : ByteArray) : Prop := ∀ j, j < b.size / 8 → IsSlot (boxedAt b j)

/-- The shape does what the body says. -/
structure Shape.Right (op : Mix) (sh : Shape) (g : BitVec 64 → BitVec 64) (i : Nat) : Prop where
  small : sh.e ≤ 3
  few : sh.cs.length ≤ 16
  join : ∀ x y, settle sh.late (op.den x y) = op.den (settle sh.late x) (settle sh.late y)
  start : op.den (BitVec.ofNat 64 i) (settle sh.late (BitVec.ofNat 64 op.unit)) = BitVec.ofNat 64 i
  body : ∀ x, IsSlot x → settle sh.late (sh.word x) = g (x >>> 1)

variable {sh : Shape} {g : BitVec 64 → BitVec 64} {i : Nat}

theorem gathered_two (o : Nat) : gathered op g i b (o + 2) =
    op.den (gathered op g i b o) (op.den (g (boxedAt b o >>> 1)) (g (boxedAt b (o + 1) >>> 1))) := by
  rw [show o + 2 = o + 1 + 1 by omega, gathered_succ, gathered_succ, op.assoc]

theorem settle_block (hr : sh.Right op g i) (hs : Slots b) {o j : Nat} (h : o + 2 * j + 2 ≤ b.size / 8) :
    settle sh.late (across op (blockWords sh.word b o j)) =
      op.den (g (boxedAt b (o + 2 * j) >>> 1)) (g (boxedAt b (o + 2 * j + 1) >>> 1)) := by
  rw [across, hr.join]
  simp only [blockWords, Vector.getElem_ofFn]
  exact congr (congrArg op.den (hr.body _ (hs _ (by omega)))) (hr.body _ (hs _ (by omega)))

theorem gathered_up (hr : sh.Right op g i) (hs : Slots b) {o : Nat} : ∀ {n : Nat}, o + 2 * (n + 1) ≤ b.size / 8 →
    op.den (gathered op g i b o) (settle sh.late (across op (joinedUp op (blockWords sh.word b o) n))) = gathered op g i b (o + 2 * (n + 1))
  | 0, h => by rw [gathered_two, joinedUp, settle_block hr hs (by omega)]; rfl
  | n + 1, h => by
    rw [joinedUp, across_zip, hr.join, ← op.assoc, gathered_up hr hs (by omega), settle_block hr hs (by omega),
      show o + 2 * (n + 1 + 1) = o + 2 * (n + 1) + 2 by omega, gathered_two]

/-- After `k` rounds. The result so far is right if the slots are as Lean writes them; the run is in bounds for any bytes. -/
structure Rounds (op : Mix) (sh : Shape) (g : BitVec 64 → BitVec 64) (i : Nat) (b : ByteArray) (k : Nat) (s : St) : Prop where
  ok : s.ok = true
  v0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size
  v3 : s.vars.get (.i64, 3) = BitVec.ofNat 64 i
  v10 : s.vars.get (.i64, 10) = BitVec.ofNat 64 (sh.count b * 2 ^ (4 + sh.e))
  consts : Hoisted 2 .i64 sh.cs s.vars
  sofar : Slots b → op.den (BitVec.ofNat 64 i) (settle sh.late (across op (s.vars.get (vec 2)))) = gathered op g i b (2 ^ (1 + sh.e) * k)

theorem Rounds.pos {k : Nat} (h : Rounds op sh g i b k s) (a : BitVec 64) : Rounds op sh g i b k (s.setVar (.i64, 1) a) where
  ok := h.ok
  v0 := (get_setVar_ne _ _ (by decide)).trans h.v0
  v3 := (get_setVar_ne _ _ (by decide)).trans h.v3
  v10 := (get_setVar_ne _ _ (by decide)).trans h.v10
  consts := fun j u hu => (get_setVar_ne _ _ fun e => Ty.noConfusion (congrArg Prod.fst e)).trans (h.consts j u hu)
  sofar := fun hs => by rw [get_setVar_ne _ _ (by decide)]; exact h.sofar hs

theorem round_inv {a : Stmt} (h : sh.round op = some a) (hr : sh.Right op g i) (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {k : Nat}
    (hk : k < sh.count b) (hi : Rounds op sh g i b k s)
    (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 (k * (16 * 2 ^ sh.e))) : Rounds op sh g i b (k + 1) (a.exec inp s) := by
  have p4 : 2 ^ (4 + sh.e) = 16 * 2 ^ sh.e := Nat.pow_add ..
  have p1 : 2 ^ (1 + sh.e) = 2 * 2 ^ sh.e := Nat.pow_add ..
  have pos : 0 < 2 ^ sh.e := Nat.two_pow_pos _
  have m1 : (k + 1) * (16 * 2 ^ sh.e) ≤ b.size := by
    rw [← p4]; exact Nat.le_trans ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).1 hk) (Nat.mod_le ..)
  have m2 : (k + 1) * (16 * 2 ^ sh.e) = 8 * (2 * 2 ^ sh.e * k) + 16 * 2 ^ sh.e := by
    rw [Nat.succ_mul, Nat.mul_comm k, show 16 * 2 ^ sh.e = 8 * (2 * 2 ^ sh.e) by omega, Nat.mul_assoc 8]
  have m3 : k * (16 * 2 ^ sh.e) = 8 * (2 * 2 ^ sh.e * k) := by rw [Nat.succ_mul] at m2; omega
  rw [m3] at h1
  obtain ⟨o1, v2⟩ := round_exec h h0 hr.few hb (o := 2 * 2 ^ sh.e * k) (by omega) hi.ok hi.consts h1
  refine ⟨o1.ok hi.ok, (o1.same _ not_round_word).trans hi.v0, (o1.same _ not_round_word).trans hi.v3, (o1.same _ not_round_word).trans hi.v10,
    hi.consts.only o1 fun j hj => not_round_const (by have := hr.few; omega), fun hs => ?_⟩
  have old := hi.sofar hs
  have up := gathered_up hr hs (o := 2 * 2 ^ sh.e * k) (n := 2 ^ sh.e - 1) (by omega)
  rw [show 2 ^ sh.e - 1 + 1 = 2 ^ sh.e by omega] at up
  rw [p1] at old ⊢
  rw [v2, across_zip, hr.join, Nat.mul_succ, ← up, ← old, op.assoc]
  exact congrArg (op.den _) (op.comm _ _)

theorem rounds_exec {a : Stmt} (h : sh.round op = some a) (hr : sh.Right op g i) (h0 : inp 0 = b) (hb : b.size < 2 ^ 64)
    (hi : Rounds op sh g i b 0 s) : Rounds op sh g i b (sh.count b)
      ((Stmt.for_ 1 (c64 0) (v64 10) (c64 (16 * 2 ^ sh.e)) a).exec inp s) := by
  have p4 : 2 ^ (4 + sh.e) = 16 * 2 ^ sh.e := Nat.pow_add ..
  have le : sh.count b * 2 ^ (4 + sh.e) ≤ b.size % 2 ^ 63 := Nat.div_mul_le_self ..
  have most : 2 ^ sh.e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hr.small
  have pos : 0 < 2 ^ sh.e := Nat.two_pow_pos _
  have hlt : b.size % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  rw [for_exec (hi := v64 10) (l := 0) (n := sh.count b) (d := 16 * 2 ^ sh.e) rfl
    (hi.v10.trans (by rw [p4, Nat.zero_add])) rfl (by omega) (by rw [p4] at le; omega) hi.ok]
  have := loop_inv (f := fun j t => a.exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 j))) (d := 16 * 2 ^ sh.e)
    (Rounds op sh g i b) (sh.count b) 0 s 0 hi fun j u hj hu =>
      round_inv h hr h0 hb (by omega) (hu.pos _) ((get_setVar _ _ _).trans (by simp only [Nat.zero_add]))
  rw [Nat.zero_add] at this
  exact this.pos _

/-! ## The whole kernel -/

theorem settle_eval (late : Bool) (x : Exp .i64) (env : Env) : (settleExp late x).eval env = settle late (x.eval env) := by
  cases late <;> rfl

/-- The loop over the last elements is in bounds, whatever the result so far is. -/
theorem tail_ok {e : Exp .i64} (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {lo : Exp .i64} {k : Nat} (hk : k ≤ b.size / 8)
    (hlo : lo.eval s.vars = BitVec.ofNat 64 k) (ok : s.ok = true) (v0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size) :
    ((Stmt.for_ 1 lo (lshr (v64 0) 3) (c64 1) (oneGather op e)).exec inp s).ok = true := by
  rw [for_exec (l := k) (n := b.size / 8 - k) (d := 1) hlo ((count8 hb v0).trans (by congr 1; omega)) rfl (by omega) (by omega) ok]
  exact loop_inv (f := fun i t => (oneGather op e).exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 1) (fun _ t => t.ok = true)
    (b.size / 8 - k) k s k ok fun j t hj ht =>
      load64_ok (x := 2) (s := t.setVar (.i64, 1) (BitVec.ofNat 64 (k + j * 1))) h0
        (offset (k := k + j) ((get_setVar _ _ _).trans (by congr 1; omega))) (by omega) hb ht

theorem end_eval {n : Nat} (hn : n < 2 ^ 64) (h : sh.e ≤ 3) (h0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 n) :
    (Exp.bin .shl (lshr (.bin .shl (v64 0) (c64 1)) (5 + sh.e)) (c64 (4 + sh.e))).eval s.vars =
      BitVec.ofNat 64 (n % 2 ^ 63 / 2 ^ (4 + sh.e) * 2 ^ (4 + sh.e)) := by
  generalize sh.e = k at h
  match k, h with
  | 0, _ =>
    show (((show BitVec 64 from s.vars.get (.i64, 0)) <<< 1) >>> 5) <<< 4 = _
    rw [h0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  | 1, _ =>
    show (((show BitVec 64 from s.vars.get (.i64, 0)) <<< 1) >>> 6) <<< 5 = _
    rw [h0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  | 2, _ =>
    show (((show BitVec 64 from s.vars.get (.i64, 0)) <<< 1) >>> 7) <<< 6 = _
    rw [h0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  | 3, _ =>
    show (((show BitVec 64 from s.vars.get (.i64, 0)) <<< 1) >>> 8) <<< 7 = _
    rw [h0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega

theorem lane_at (v : Vector (BitVec 64) 2) (j : Nat) (hj : j < 2) : v.toArray.getD j 0 = v[j] := by
  rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem hj]; rfl

/-- The bounds hold whatever the slots are: then the result is some word, and `gather_words` is used for a body that does not matter. -/
theorem rounds_run {name : String} {a : Stmt} {e : Exp .i64} (h : sh.round op = some a) (hr : sh.Right op g i)
    (he : ∀ env : Env, e.eval env = g (env.get (.i64, 4))) (hb : b.size < 2 ^ 64) :
    (gatherRounds name op sh a e i).inBounds [.bytes b] = true ∧
      (Slots b → (gatherRounds name op sh a e i).denote [.bytes b] = .word .i64 (gathered op g i b (b.size / 8))) := by
  let inp := inputBuf [.bytes b]
  let s0 : St := { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩] }
  let s1 := (set 3 (c64 i)).exec inp s0
  let s2 := (set 10 (.bin .shl (lshr (.bin .shl (v64 0) (c64 1)) (5 + sh.e)) (c64 (4 + sh.e)))).exec inp s1
  have g10 : s2.vars.get (.i64, 10) = BitVec.ofNat 64 (sh.count b * 2 ^ (4 + sh.e)) :=
    (get_setVar _ _ _).trans (end_eval (s := s1) hb hr.small rfl)
  obtain ⟨h1, _, h3, h4⟩ := hoist_exec (inp := inp) (n := 2) (w := .i64) sh.cs first s2
  let s3 := (hoist 2 .i64 first sh.cs).exec inp s2
  have old : ∀ j, s3.vars.get (.i64, j) = s2.vars.get (.i64, j) := fun j => h3 _ fun _ e => Ty.noConfusion (congrArg Prod.fst e)
  let s4 := (Stmt.vset 2 .i64 2 (.splat (.lit (BitVec.ofNat 64 op.unit)))).exec inp s3
  have b4 : Rounds op sh g i b 0 s4 := by
    refine ⟨h1, ?_, ?_, ?_, fun j u hu => ?_, fun _ => ?_⟩
    · exact (get_setVar_ne _ _ (by decide)).trans (old 0)
    · exact (get_setVar_ne _ _ (by decide)).trans (old 3)
    · exact (get_setVar_ne _ _ (by decide)).trans ((old 10).trans g10)
    · exact (get_setVar_ne _ _ (vec_ne (by unfold first; omega))).trans (h4 j u hu)
    · have g2 : s4.vars.get (vec 2) = Vector.ofFn fun _ => BitVec.ofNat 64 op.unit := (get_setVar _ _ _).trans (splat_eval _ _)
      have u2 : across op (Vector.ofFn fun _ => BitVec.ofNat 64 op.unit) = BitVec.ofNat 64 op.unit := by
        simp only [across, Vector.getElem_ofFn]; exact op.unit_right _
      rw [g2, u2]; exact hr.start
  let s5 := (Stmt.for_ 1 (c64 0) (v64 10) (c64 (16 * 2 ^ sh.e)) a).exec inp s4
  have b5 : Rounds op sh g i b (sh.count b) s5 := rounds_exec h hr rfl hb b4
  let v := s5.vars.get (vec 2)
  let s6 := (Stmt.lane 2 .i64 5 (.var 2) 0).exec inp s5
  let s7 := (Stmt.lane 2 .i64 6 (.var 2) 1).exec inp s6
  have g5 : s7.vars.get (.i64, 5) = v[0] := (get_setVar_ne _ _ (by decide)).trans ((get_setVar _ _ _).trans (lane_at _ 0 (by decide)))
  have g6 : s7.vars.get (.i64, 6) = v[1] := by
    refine (get_setVar _ _ _).trans ((lane_at _ 1 (by decide)).trans ?_)
    exact congrArg (fun v : Vector (BitVec 64) 2 => v[1]) (get_setVar_ne (u := vec 2) s5 _ (by decide))
  have same : ∀ j, j ≠ 5 → j ≠ 6 → s7.vars.get (.i64, j) = s5.vars.get (.i64, j) := fun j h5 h6 =>
    (get_setVar_ne _ _ fun e => h6 (congrArg Prod.snd e)).trans (get_setVar_ne _ _ fun e => h5 (congrArg Prod.snd e))
  let s8 := (set 5 (settleExp sh.late (op.exp (v64 5) (v64 6)))).exec inp s7
  have g58 : s8.vars.get (.i64, 5) = settle sh.late (across op v) := by
    refine (get_setVar _ _ _).trans ((settle_eval _ _ _).trans (congrArg _ ((op.exp_eval _ _ _).trans ?_)))
    exact congr (congrArg op.den g5) g6
  have same8 : ∀ j, j ≠ 5 → j ≠ 6 → s8.vars.get (.i64, j) = s5.vars.get (.i64, j) := fun j h5 h6 =>
    (get_setVar_ne _ _ fun e => h5 (congrArg Prod.snd e)).trans (same j h5 h6)
  let s9 := (set 3 (op.exp (v64 3) (v64 5))).exec inp s8
  have g3 : s9.vars.get (.i64, 3) = op.den (BitVec.ofNat 64 i) (settle sh.late (across op v)) := by
    refine (get_setVar _ _ _).trans ((op.exp_eval _ _ _).trans ?_)
    exact congr (congrArg op.den ((same8 3 (by decide) (by decide)).trans b5.v3)) g58
  have v09 : s9.vars.get (.i64, 0) = BitVec.ofNat 64 b.size :=
    (get_setVar_ne _ _ (by decide)).trans ((same8 0 (by decide) (by decide)).trans b5.v0)
  have p4 : 2 ^ (4 + sh.e) = 8 * 2 ^ (1 + sh.e) := by rw [show 4 + sh.e = 3 + (1 + sh.e) by omega, Nat.pow_add]
  have le : sh.count b * 2 ^ (4 + sh.e) ≤ b.size := Nat.le_trans (Nat.div_mul_le_self ..) (Nat.mod_le ..)
  have m : sh.count b * 2 ^ (4 + sh.e) = 8 * (2 ^ (1 + sh.e) * sh.count b) := by rw [p4, Nat.mul_comm, Nat.mul_assoc]
  have lo : (lshr (v64 10) 3).eval s9.vars = BitVec.ofNat 64 (2 ^ (1 + sh.e) * sh.count b) := by
    show (show BitVec 64 from s9.vars.get (.i64, 10)) >>> 3 = _
    rw [show s9.vars.get (.i64, 10) = _ from (get_setVar_ne _ _ (by decide)).trans ((same8 10 (by decide) (by decide)).trans b5.v10), m]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have le8 : 2 ^ (1 + sh.e) * sh.count b ≤ b.size / 8 := by omega
  let last := (Stmt.for_ 1 (lshr (v64 10) 3) (lshr (v64 0) 3) (c64 1) (oneGather op e)).exec inp s9
  have run : ∀ {r}, last.ok = true ∧ (v64 3).eval last.vars = r → _ := fun {r} =>
    run_word (k := gatherRounds name op sh a e i) (xs := [.bytes b]) (u := last) (r := r) rfl rfl
  refine ⟨(run ⟨?_, rfl⟩).1, fun hs => ?_⟩
  · exact tail_ok rfl hb le8 lo b5.ok v09
  · have t := gather_words (e := e) (b := b) he (inp := inp) rfl hb le8 lo ⟨b5.ok, v09, g3.trans (b5.sofar hs)⟩
    exact (run ⟨t.ok, t.v3⟩).2

end Entry
