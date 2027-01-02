import Plans.ByteLanes
import Plans.ByteComputes

/-!
# An ordered fold in blocks of 64 bytes

`splitK name F` is a second kernel for a loop over bytes with one state word, if `homOf` finds the `φ` of its step. The lanes of a register hold
pieces of the fold; a block sends each lane 64 bytes further and adds its own bytes, and at the end half of the lanes goes onto the other half until
one is left. The bytes behind the last block are for the loop byte by byte. `split_right`: whatever `splitK` gives is right, for every `F`.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

variable {w : IntWidth} {n : Nat} {h : Hom} {env : Env}

/-! ## Expressions -/

def num (n : Nat) (w : IntWidth) (v : Nat) : VExp n w := .splat (.lit (BitVec.ofNat w.bits v))

def onBitV (x : VExp n w) (k c : Nat) : VExp n w :=
  .bin .and_ (.bin .ashr (.bin .shl x (num n w (w.bits - 1 - k))) (num n w (w.bits - 1))) (num n w c)

def colsV (x : VExp n w) : List Nat → Nat → VExp n w
  | [], _ => num n w 0
  | c :: cs, k => .bin .xor (colsV x cs (k + 1)) (onBitV x k c)

/-- `φ` on each lane. -/
def homV (ds : List Nat) (x : VExp n w) : Hom → VExp n w
  | .mul a => .bin .mul x (constant n w ds a)
  | .cols cs => colsV x cs 0

def joinV (h : Hom) (x y : VExp n w) : VExp n w :=
  match h with
  | .mul _ => .bin .add x y
  | .cols _ => .bin .xor x y

/-- The lanes of `x` are `f 0`, `f 1`, and so on. -/
def Lanes (env : Env) (x : VExp n w) (f : Nat → BitVec w.bits) : Prop := x.eval env = Vector.ofFn fun i : Fin n => f i

theorem Lanes.congr {x : VExp n w} {f f' : Nat → BitVec w.bits} (e : Lanes env x f) (h : ∀ i, i < n → f i = f' i) : Lanes env x f' :=
  e.trans (congrArg Vector.ofFn (funext fun i => h i i.isLt))

theorem num_lanes (v : Nat) : Lanes env (num n w v) fun _ => BitVec.ofNat w.bits v := splat_eval _ _

theorem onBitV_lanes {x : VExp n w} {f : Nat → BitVec w.bits} (hx : Lanes env x f) {k : Nat} (c : Nat) (hk : k < w.bits) :
    Lanes env (onBitV x k c) fun i => onBit (f i) k (BitVec.ofNat w.bits c) := by
  refine (vbin_ofFn (vbin_ofFn (vbin_ofFn hx (num_lanes _)) (num_lanes _)) (num_lanes _)).trans (congrArg Vector.ofFn (funext fun i => ?_))
  show _ = onBit (f i) k (BitVec.ofNat w.bits c)
  rw [← bit_mask _ _ hk]
  simp only [VBin.eval]
  rw [dist (by omega), dist (by omega)]

theorem colsV_lanes {x : VExp n w} {f : Nat → BitVec w.bits} (hx : Lanes env x f) : ∀ (cs : List Nat) (k : Nat), k + cs.length ≤ w.bits →
    Lanes env (colsV x cs k) fun i => colsAt (f i) cs k
  | [], _, _ => num_lanes 0
  | c :: cs, k, h => by
    rw [List.length_cons] at h
    exact vbin_ofFn (colsV_lanes hx cs (k + 1) (by omega)) (onBitV_lanes hx c (by omega))

theorem homV_lanes {ds : List Nat} (hd : Hoisted n w ds env) {x : VExp n w} {f : Nat → BitVec w.bits} (hx : Lanes env x f) (ok : h.ok w.bits = true) :
    Lanes env (homV ds x h) fun i => h.act (f i) := by
  cases h with
  | mul a => exact vbin_ofFn hx (constant_eval hd a)
  | cols cs => exact colsV_lanes hx cs 0 (by have := of_decide_eq_true ok; omega)

theorem joinV_lanes {x y : VExp n w} {f g : Nat → BitVec w.bits} (hx : Lanes env x f) (hy : Lanes env y g) :
    Lanes env (joinV h x y) fun i => h.join (f i) (g i) := by
  cases h <;> exact vbin_ofFn hx hy

theorem shuffle_lanes {x y : VExp n w} {f g f' : Nat → BitVec w.bits} (hx : Lanes env x f) (hy : Lanes env y g) {mask : List Nat}
    (e : ∀ i, i < n → f' i = if mask.getD i 0 % (2 * n) < n then f (mask.getD i 0 % (2 * n)) else g (mask.getD i 0 % (2 * n) - n)) :
    Lanes env (.shuffle mask x y : VExp n w) f' := by
  show Vector.ofFn (fun i : Fin n => (x.eval env ++ y.eval env).toArray.getD (maskAt mask n i) 0) = _
  rw [show x.eval env = _ from hx, show y.eval env = _ from hy]
  refine congrArg Vector.ofFn (funext fun i => ?_)
  have pos := i.isLt
  have lt : mask.getD i 0 % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
  rw [e i i.isLt, maskAt, Array.getD_eq_getD_getElem?, Vector.toArray_append]
  generalize mask.getD i 0 % (2 * n) = m at lt ⊢
  split
  · rename_i c
    rw [Array.getElem?_append_left (by simpa using c)]; simp [c]
  · rename_i c
    rw [Array.getElem?_append_right (by simpa using c)]
    have : m - n < n := by omega
    simp [this]

/-! ## What the byte gives -/

/-- The term of a step where the state is 0, as a term over the byte. A table has none. -/
def BTerm.toTerm {n : Nat} : {k : Kind} → BTerm n k → Option (Term n k)
  | _, .st _ => some (.lit 0)
  | _, .byte => some .x
  | _, .lit v => some (.lit v)
  | _, .bin op a b => do return .bin op (← a.toTerm) (← b.toTerm)
  | _, .ite c a b => do return .ite (← c.toTerm) (← a.toTerm) (← b.toTerm)
  | _, .tab _ _ => none
  | _, .bool b => some (.bool b)
  | _, .cmp op a b => do return .cmp op (← a.toTerm) (← b.toTerm)
  | _, .and a b => do return .and (← a.toTerm) (← b.toTerm)
  | _, .or a b => do return .or (← a.toTerm) (← b.toTerm)
  | _, .not a => do return .not (← a.toTerm)

theorem BTerm.toTerm_den {n : Nat} (b : BitVec 8) {k : Kind} (t : BTerm n k) : ∀ u, t.toTerm = some u → u.den (b.setWidth n) = t.den zeroSt b := by
  induction t with
  | st | byte | lit | bool => intro u h; cases h; rfl
  | tab => intro u h; exact nomatch h
  | bin _ _ _ hx hy | cmp _ _ _ hx hy | and _ _ hx hy | or _ _ hx hy =>
    intro u h
    simp only [toTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    simp only [Term.den, BTerm.den, hx p hp, hy q hq]
  | ite _ _ _ hc hx hy =>
    intro u h
    simp only [toTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨r, hr, p, hp, q, hq, rfl⟩ := h
    simp only [Term.den, BTerm.den, hc r hr, hx p hp, hy q hq]
  | not _ hx =>
    intro u h
    simp only [toTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨p, hp, rfl⟩ := h
    simp only [Term.den, BTerm.den, hx p hp]

/-! ## One lane -/

/-- How a lane becomes the fold of its bytes, which are in vector variable 0. If it is `late`, it is that only after as many `φ` as it has bytes. -/
structure Part (n : Nat) (w : IntWidth) where
  late : Bool
  /-- These constants are in registers. -/
  hoisted : List Nat
  part : VExp n w

/-- Byte `j` of each lane. -/
def byteV (ds : List Nat) (j : Nat) : VExp n w := .bin .and_ (if j = 0 then .var 0 else .bin .lshr (.var 0) (num n w (8 * j))) (constant n w ds 255)

/-- The fold of the bytes 0 to `k` of each lane, one after the other. -/
def hornerV (ds : List Nat) (h : Hom) (u : Term w.bits .word) : Nat → Option (VExp n w)
  | 0 => u.vexp n ds (byteV ds 0)
  | k + 1 => do return joinV h (homV ds (← hornerV ds h u k) h) (← u.vexp n ds (byteV ds (k + 1)))

def factors : Hom → List Nat
  | .mul a => [a]
  | .cols _ => []

def partOf (n : Nat) (w : IntWidth) (t : BTerm w.bits .word) (h : Hom) : Option (Part n w) :=
  if lowFirst w.bits h (t.den zeroSt) then some ⟨true, [], .var 0⟩
  else do
    let u := (← t.toTerm).simp
    let ds := (factors (h.pow2 w.bits 6) ++ factors h ++ 255 :: u.lits).eraseDups.take 8
    return ⟨false, ds, ← hornerV ds h u (w.byteSize - 1)⟩

/-- `φ` as often as a lane has bytes, where that is still to do. -/
def Part.owed (p : Part n w) (h : Hom) (x : BitVec w.bits) : BitVec w.bits := if p.late then h.pow w.byteSize x else x

theorem owed_join (p : Part n w) (x y : BitVec w.bits) : p.owed h (h.join x y) = h.join (p.owed h x) (p.owed h y) := by
  unfold Part.owed; split
  · exact pow_join h x y _
  · rfl
theorem owed_pow (p : Part n w) (k : Nat) (x : BitVec w.bits) : p.owed h (h.pow k x) = h.pow k (p.owed h x) := by
  unfold Part.owed; split
  · exact pow_comm h x _ _
  · rfl
theorem owed_zero (p : Part n w) : p.owed h 0 = 0 := by
  unfold Part.owed; split
  · exact pow_zero h _
  · rfl

variable {b : ByteArray} {t : BTerm w.bits .word}

/-- The bytes of the lanes from byte `o` on are in variable 0. -/
def Loaded (n : Nat) (w : IntWidth) (b : ByteArray) (o : Nat) (env : Env) : Prop :=
  Lanes (n := n) (w := w) env (.var 0) fun i => wordAt w.bits b (o + i * w.byteSize) w.byteSize

theorem byteV_lanes {ds : List Nat} (hd : Hoisted n w ds env) {o : Nat} (l : Loaded n w b o env) {j : Nat} (hj : j < w.byteSize)
    (h8 : 8 * w.byteSize ≤ w.bits) : Lanes env (byteV ds j : VExp n w) fun i => (byteAt b (o + i * w.byteSize + j)).setWidth w.bits := by
  have sh : Lanes env (if j = 0 then .var 0 else .bin .lshr (.var 0) (num n w (8 * j)) : VExp n w)
      fun i => wordAt w.bits b (o + i * w.byteSize) w.byteSize >>> (8 * j) := by
    split
    · rename_i e; subst e; exact l.congr fun i _ => by simp
    · refine (vbin_ofFn l (num_lanes _)).trans (congrArg Vector.ofFn (funext fun i => ?_))
      show wordAt w.bits b (o + i * w.byteSize) w.byteSize >>> ((BitVec.ofNat w.bits (8 * j)).toNat % w.bits) = _
      rw [dist (by omega)]
  have all : Lanes env (byteV ds j : VExp n w) fun i => (wordAt w.bits b (o + i * w.byteSize) w.byteSize >>> (8 * j)) &&& BitVec.ofNat w.bits 255 :=
    vbin_ofFn sh (constant_eval hd 255)
  exact all.congr fun i _ => wordAt_byte hj h8

theorem hornerV_lanes {ds : List Nat} (hd : Hoisted n w ds env) {o : Nat} (l : Loaded n w b o env) (ok : h.ok w.bits = true)
    (h8 : 8 * w.byteSize ≤ w.bits) {u : Term w.bits .word} {g : BitVec 8 → BitVec w.bits} (hg : ∀ v : BitVec 8, u.den (v.setWidth w.bits) = g v) :
    ∀ (k : Nat), k < w.byteSize → ∀ r : VExp n w, hornerV ds h u k = some r → Lanes env r fun i => runFrom h g b 0 (o + i * w.byteSize) (k + 1)
  | 0, hk, r, e => by
    refine (Term.vexp_eval hd (byteV_lanes hd l hk h8) u e).trans (congrArg Vector.ofFn (funext fun i => ?_))
    show u.den _ = h.join (h.act 0) (g _)
    rw [act_zero, zero_join, hg]
  | k + 1, hk, r, e => by
    simp only [hornerV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨p, hp, q, hq, rfl⟩ := e
    refine Lanes.congr (joinV_lanes (homV_lanes hd (hornerV_lanes hd l ok h8 hg k (by omega) p hp) ok)
      (g := fun i => u.den ((byteAt b (o + i * w.byteSize + (k + 1))).setWidth w.bits)) (Term.vexp_eval hd (byteV_lanes hd l hk h8) u hq)) fun i _ => ?_
    rw [hg]; rfl

theorem partOf_lanes {p : Part n w} (e : partOf n w t h = some p) (ok : h.ok w.bits = true) (h8 : 8 * w.byteSize ≤ w.bits) (h0 : 0 < w.byteSize)
    (hd : Hoisted n w p.hoisted env) {o : Nat} (l : Loaded n w b o env) :
    ∃ f, Lanes env p.part f ∧ ∀ i, p.owed h (f i) = runFrom h (t.den zeroSt) b 0 (o + i * w.byteSize) w.byteSize := by
  unfold partOf at e
  split at e
  · rename_i low
    cases e
    exact ⟨_, l, fun i => lowFirst_run low _ _ h8⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨u, hu, r, hr, rfl⟩ := e
    refine ⟨_, hornerV_lanes hd l ok h8 (fun v => (Term.simp_den u _).trans (t.toTerm_den v u hu)) _ (by omega) r hr, fun i => ?_⟩
    show runFrom h _ b 0 _ (w.byteSize - 1 + 1) = _
    rw [show w.byteSize - 1 + 1 = w.byteSize by omega]

/-! ## The kernel -/

/-- Half of the lanes onto the other half, `e` times; `l` is the logarithm of the bytes of a lane. -/
def halves (n : Nat) (w : IntWidth) (ds : List Nat) (h : Hom) (l : Nat) : Nat → Stmt
  | 0 => .skip
  | e + 1 => .seq (.vset n w 2 (.shuffle ((List.range n).map fun i => (i + 2 ^ e) % n) (.var (n := n) 1) (.var 1)))
      (.seq (.vset n w 1 (joinV h (homV ds (.var 1) (h.pow2 w.bits (l + e))) (.var 2))) (halves n w ds h l e))

/-- The first state, for lane 0. -/
def seed (p : Part n w) (h : Hom) (l : Nat) (s : BitVec w.bits) : Nat := (if p.late then s else (h.pow2 w.bits l).act s).toNat

/-- Set the lanes up, all blocks, one lane, and that into state word 0. -/
def blocks (p : Part n w) (h : Hom) (l e : Nat) (s : BitVec w.bits) : Stmt :=
  .seq (.vload n w 0 (.inp 0) (c64 0)) <| .seq (hoist n w first p.hoisted) <|
  .seq (.vset n w 1 (joinV h p.part (.shuffle ((List.range n).map (· + (n - 1))) (num n w (seed p h l s)) (num n w 0)))) <|
  .seq (.for_ 1 (c64 64) (v64 2) (c64 64) (.seq (.vload n w 0 (.inp 0) (v64 1))
    (.vset n w 1 (joinV h (homV p.hoisted (.var 1) (h.pow2 w.bits 6)) p.part)))) <|
  .seq (halves n w p.hoisted h l e) (.lane n w (stateVar 0) (if p.late then homV p.hoisted (.var 1) (h.pow2 w.bits l) else .var 1) 0)

def splitBody (F : BFold w) (p : Part n w) (h : Hom) (l e : Nat) : Stmt :=
  .seq (initAll w 0 F.init) <| .seq (.set .i64 2 (.bin .shl (lshr (v64 0) 6) (c64 6))) <|
  .seq (.ite (.cmp .eq (v64 2) (c64 0)) .skip (blocks p h l e (F.start 0))) (byteLoop F (v64 2))

/-- The logarithms of the bytes of a lane and of the lanes of 64 bytes. -/
def laneLog : IntWidth → Nat × Nat
  | .i32 => (2, 4)
  | _ => (3, 3)

/-- The sizes fit, by computation. -/
def sizesOk (w : IntWidth) (l e : Nat) : Bool :=
  w.byteSize == 2 ^ l && l + e == 6 && laneOk (2 ^ e) w && decide (8 * w.byteSize ≤ w.bits)

/-- The kernel in blocks, if there is one. -/
def splitK (name : String) (F : BFold w) : Option K :=
  match F.step with
  | [(0, t)] => do
    let h ← homOf t
    let p ← partOf (2 ^ (laneLog w).2) w t h
    if sizesOk w (laneLog w).1 (laneLog w).2 then
      return { name := name, params := [.bytes], body := splitBody F p h (laneLog w).1 (laneLog w).2, out := foldOut F }
    else none
  | _ => none

end Entry
