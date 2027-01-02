import Plans.ByteTerm
import Plans.Reduce

/-!
# An ordered fold over the bytes of an array, byte by byte

`BFold w` is a loop over bytes: some state words of width `w` with their first values, a list of assignments for each byte, and a term for the
result. `BFold.den` is its meaning as a function of the bytes. `foldBytesK` is the kernel for it, and `bytes_base` its correctness, for every `BFold`
and every byte array. The loop after the blocks of the vector form is the same loop (`tail_run`), so it is proved once.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

/-- A loop over bytes. -/
structure BFold (w : IntWidth) where
  /-- The state words before the first byte; those without an entry are 0. -/
  init : List Nat
  /-- For each byte these assignments, in this order. A later one sees what an earlier one did, so a word can also hold a value that is used
  several times within a step. -/
  step : List (Nat × BTerm w.bits .word)
  /-- The result, from the state behind the last byte. The byte is 0 here. -/
  out : BTerm w.bits .word
  deriving Repr, DecidableEq

namespace BFold

variable {w : IntWidth}

abbrev State (w : IntWidth) := Nat → BitVec w.bits

def start (F : BFold w) : State w := fun i => BitVec.ofNat w.bits (F.init.getD i 0)

def put (σ : State w) (i : Nat) (v : BitVec w.bits) : State w := fun j => if j = i then v else σ j

def assign (σ : State w) (b : BitVec 8) : List (Nat × BTerm w.bits .word) → State w
  | [] => σ
  | (i, t) :: ts => assign (put σ i (t.den σ b)) b ts

/-- The state after one byte more. -/
def next (F : BFold w) (σ : State w) (b : BitVec 8) : State w := assign σ b F.step

/-- What the loop computes from a list of bytes. -/
def den (F : BFold w) (l : List (BitVec 8)) : BitVec w.bits := F.out.den (l.foldl F.next F.start) 0

end BFold

/-- The bytes of an array. -/
def byteAt (b : ByteArray) (i : Nat) : BitVec 8 := (getB b i).toBitVec

/-- The state after the first `k` bytes. -/
def BFold.after {w : IntWidth} (F : BFold w) (b : ByteArray) (k : Nat) : BFold.State w := ((List.range k).map (byteAt b)).foldl F.next F.start

theorem BFold.after_succ {w : IntWidth} (F : BFold w) (b : ByteArray) (k : Nat) : F.after b (k + 1) = F.next (F.after b k) (byteAt b k) := by
  rw [after, List.range_succ, List.map_append, List.foldl_append]; rfl

/-! ## The kernel -/

def assignAll {w : IntWidth} : List (Nat × BTerm w.bits .word) → Stmt
  | [] => .skip
  | (i, t) :: ts => .seq (.set w (stateVar i) (t.exp w)) (assignAll ts)

def initAll (w : IntWidth) : Nat → List Nat → Stmt
  | _, [] => .skip
  | i, v :: vs => .seq (.set w (stateVar i) (.lit (BitVec.ofNat w.bits v))) (initAll w (i + 1) vs)

/-- One byte: load it, extend it, the assignments. -/
def byteStep {w : IntWidth} (F : BFold w) : Stmt :=
  .seq (.load .i8 3 (.inp 0) (v64 1)) (.seq (.set w 3 (.conv false w (.var (w := .i8) 3))) (assignAll F.step))

/-- The bytes from `lo` on. -/
def byteLoop {w : IntWidth} (F : BFold w) (lo : Exp .i64) : Stmt := .seq (.for_ 1 lo (v64 0) (c64 1) (byteStep F)) (.set w 3 (.lit 0))

def foldOut {w : IntWidth} (F : BFold w) : Out := .word .i64 (.conv false .i64 (F.out.exp w))

def foldBytesK {w : IntWidth} (name : String) (F : BFold w) : K where
  name := name
  params := [.bytes]
  body := .seq (initAll w 0 F.init) (byteLoop F (c64 0))
  out := foldOut F

/-! ## What it computes -/

variable {w : IntWidth} {F : BFold w} {b : ByteArray} {inp : Nat → ByteArray} {s t : St} {σ : BFold.State w}

/-- The state words are in their variables, the size is in variable 0, and the run is in bounds. -/
structure HoldsSt (w : IntWidth) (b : ByteArray) (σ : BFold.State w) (s : St) : Prop where
  ok : s.ok = true
  size : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size
  st : ∀ i, s.vars.get (.int w, stateVar i) = σ i

theorem HoldsSt.other (h : HoldsSt w b σ s) {ty : Ty} {i : Nat} (a : ty.Val) (h0 : i ≠ 0) (h4 : i < 4) : HoldsSt w b σ (s.setVar (ty, i) a) :=
  ⟨h.ok, (get_setVar_ne _ _ fun e => h0 (congrArg Prod.snd e).symm).trans h.size,
    fun j => (get_setVar_ne _ _ fun e => by have : stateVar j = i := congrArg Prod.snd e; unfold stateVar at this; omega).trans (h.st j)⟩

theorem HoldsSt.vec (h : HoldsSt w b σ s) {n i : Nat} {w' : IntWidth} (a : (Ty.vec n w').Val) : HoldsSt w b σ (s.setVar (.vec n w', i) a) :=
  ⟨h.ok, (get_setVar_ne _ _ fun e => Ty.noConfusion (congrArg Prod.fst e)).trans h.size,
    fun j => (get_setVar_ne _ _ fun e => Ty.noConfusion (congrArg Prod.fst e)).trans (h.st j)⟩

theorem stateVar_ne {i j : Nat} (h : j ≠ i) : ((Ty.int w, stateVar j) : Var) ≠ (.int w, stateVar i) := fun e => by
  have : stateVar j = stateVar i := congrArg Prod.snd e
  unfold stateVar at this; omega

theorem HoldsSt.put (h : HoldsSt w b σ s) (i : Nat) (v : BitVec w.bits) : HoldsSt w b (BFold.put σ i v) (s.setVar (.int w, stateVar i) v) := by
  refine ⟨h.ok, (get_setVar_ne _ _ fun e => ?_).trans h.size, fun j => ?_⟩
  · have : 0 = stateVar i := congrArg Prod.snd e
    unfold stateVar at this; omega
  · unfold BFold.put
    split
    · rename_i e; subst e; exact get_setVar _ _ _
    · rename_i e; exact (get_setVar_ne _ _ (stateVar_ne e)).trans (h.st j)

theorem assign_exec {x : BitVec 8} : ∀ (ts : List (Nat × BTerm w.bits .word)) (σ : BFold.State w) (s : St), HoldsSt w b σ s →
    s.vars.get (.int w, 3) = x.setWidth w.bits → HoldsSt w b (BFold.assign σ x ts) ((assignAll ts).exec inp s)
  | [], _, _, h, _ => h
  | (i, t) :: ts, σ, s, h, h3 => by
    have e : (t.exp w).eval s.vars = t.den σ x := t.exp_eval ⟨h.st, h3⟩
    show HoldsSt w b _ ((assignAll ts).exec inp (s.setVar (.int w, stateVar i) ((t.exp w).eval s.vars)))
    rw [e]
    refine assign_exec ts _ _ (h.put i _) ((get_setVar_ne _ _ fun e => ?_).trans h3)
    have : 3 = stateVar i := congrArg Prod.snd e
    unfold stateVar at this; omega

theorem init_exec : ∀ (vs : List Nat) (i : Nat) (σ : BFold.State w) (s : St), HoldsSt w b σ s →
    HoldsSt w b (fun j => if i ≤ j ∧ j < i + vs.length then BitVec.ofNat w.bits (vs.getD (j - i) 0) else σ j) ((initAll w i vs).exec inp s)
  | [], i, σ, s, h => by
    have : (fun j => if i ≤ j ∧ j < i + ([] : List Nat).length then BitVec.ofNat w.bits (([] : List Nat).getD (j - i) 0) else σ j) = σ :=
      funext fun j => ite_eq_right (by rw [List.length_nil]; omega)
    rw [this]; exact h
  | v :: vs, i, σ, s, h => by
    have := init_exec vs (i + 1) _ _ (h.put i (BitVec.ofNat w.bits v))
    have e : (fun j => if i + 1 ≤ j ∧ j < i + 1 + vs.length then BitVec.ofNat w.bits (vs.getD (j - (i + 1)) 0) else BFold.put σ i (BitVec.ofNat w.bits v) j) =
        fun j => if i ≤ j ∧ j < i + (v :: vs).length then BitVec.ofNat w.bits ((v :: vs).getD (j - i) 0) else σ j := by
      funext j
      rw [List.length_cons]
      unfold BFold.put
      by_cases e : j = i
      · subst e
        rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]; rfl
      · rw [ite_eq_right (c := j = i) e]
        by_cases c : i + 1 ≤ j ∧ j < i + 1 + vs.length
        · rw [ite_eq_left c, ite_eq_left (by omega), show j - i = j - (i + 1) + 1 by omega]; rfl
        · rw [ite_eq_right c, ite_eq_right (by omega)]
    rw [e] at this
    exact this

/-- A loop from `lo` for `n` rounds, up to the largest end that the language allows. -/
theorem for_exec_le {x : Nat} {lo hi step : Exp .i64} {body : Stmt} {l n d : Nat} (hlo : lo.eval s.vars = BitVec.ofNat 64 l)
    (hhi : hi.eval s.vars = BitVec.ofNat 64 (l + n * d)) (hst : step.eval s.vars = BitVec.ofNat 64 d) (hd : 0 < d)
    (hb : l + n * d + d ≤ 2 ^ 64) (h1 : d < 2 ^ 64) (hk : s.ok = true) :
    (Stmt.for_ x lo hi step body).exec inp s =
      (loop (fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))) d n l s).setVar (.i64, x) (s.vars.get (.i64, x)) := by
  have : s.need (decide (d ≠ 0 ∧ l + n * d + d ≤ 2 ^ 64)) = s := by
    rw [decide_eq_true ⟨by omega, hb⟩]
    cases s; simp only [St.need, Bool.and_true]
  simp only [Stmt.exec, at_ hlo (by omega), at_ hhi (by omega), at_ hst h1, trip_mul hd l n, this]

theorem byte_exec (h0 : inp 0 = b) {i : Nat} (hi : i < b.size) (hb : b.size < 2 ^ 64) (h : HoldsSt w b σ s)
    (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 i) : HoldsSt w b (F.next σ (byteAt b i)) ((byteStep F).exec inp s) := by
  have load : (Stmt.load .i8 3 (.inp 0) (v64 1)).exec inp s = s.setVar (.int .i8, 3) (byteAt b i) := by
    have a : ((v64 1).eval s.vars).toNat = i := at_ h1 (by omega)
    have n : s.need (decide (i + 1 ≤ b.size)) = s := by
      rw [decide_eq_true (by omega)]; cases s; simp only [St.need, Bool.and_true]
    show (s.need (decide (((v64 1).eval s.vars).toNat + 1 ≤ (inp 0).size))).setVar (.int .i8, 3)
      (BitVec.ofNat 8 (readLE (inp 0) ((v64 1).eval s.vars).toNat 1)) = _
    rw [h0, a, n]
    refine congrArg (s.setVar (.int .i8, 3)) (BitVec.eq_of_toNat_eq ?_)
    rw [readLE, readLE, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (getB b i).toBitVec.isLt
  show HoldsSt w b _ ((assignAll F.step).exec inp ((Stmt.set w 3 (.conv false w (.var (w := .i8) 3))).exec inp
    ((Stmt.load .i8 3 (.inp 0) (v64 1)).exec inp s)))
  rw [load]
  refine assign_exec _ _ _ ((h.other (ty := .int .i8) _ (by decide) (by decide)).other (ty := .int w) _ (by decide) (by decide)) ?_
  exact (get_setVar _ _ _).trans (congrArg (BitVec.setWidth w.bits) (get_setVar s (.int .i8, 3) (byteAt b i)))

/-- **The bytes from `k` on.** -/
theorem tail_run (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {k : Nat} (hk : k ≤ b.size) {lo : Exp .i64} (h : HoldsSt w b (F.after b k) s)
    (hlo : lo.eval s.vars = BitVec.ofNat 64 k) :
    HoldsSt w b (F.after b b.size) ((byteLoop F lo).exec inp s) ∧ ((byteLoop F lo).exec inp s).vars.get (.int w, 3) = 0 := by
  refine ⟨?_, get_setVar _ _ _⟩
  show HoldsSt w b _ (((Stmt.for_ 1 lo (v64 0) (c64 1) (byteStep F)).exec inp s).setVar (.int w, 3) 0)
  refine HoldsSt.other (ty := .int w) ?_ _ (by decide) (by decide)
  rw [for_exec_le (hi := v64 0) (l := k) (n := b.size - k) (d := 1) hlo (h.size.trans (by congr 1; omega)) rfl (by omega) (by omega) (by omega) h.ok]
  refine HoldsSt.other (ty := .i64) ?_ _ (by decide) (by decide)
  have := loop_inv (f := fun i t => (byteStep F).exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 1) (fun k t => HoldsSt w b (F.after b k) t)
    (b.size - k) k s k h fun j t hj ht => by
      rw [BFold.after_succ, Nat.mul_one]
      exact byte_exec h0 (by omega) hb (ht.other (ty := .i64) _ (by decide) (by decide)) (get_setVar _ _ _)
  rwa [show k + (b.size - k) = b.size by omega] at this

/-- The bytes in order. -/
def bytesIn (b : ByteArray) : List (BitVec 8) := b.data.toList.map UInt8.toBitVec

theorem bytesIn_range (b : ByteArray) : bytesIn b = (List.range b.size).map (byteAt b) := by
  apply List.ext_getElem
  · rw [bytesIn, List.length_map, List.length_map, List.length_range]; rfl
  · intro i h1 h2
    have hi : i < b.size := by simpa using h2
    simp only [bytesIn, List.getElem_map, List.getElem_range, byteAt, getB, dite_eq_left hi]
    rfl

theorem BFold.den_after (F : BFold w) (b : ByteArray) : F.den (bytesIn b) = F.out.den (F.after b b.size) 0 := by
  rw [den, bytesIn_range]; rfl

/-- The state before the first byte. -/
theorem init_run (b : ByteArray) : HoldsSt w b (F.after b 0) ((initAll w 0 F.init).exec inp (begin1 b)) := by
  have := init_exec (w := w) (b := b) (inp := inp) F.init 0 (fun _ => 0) (begin1 b) ⟨rfl, rfl, fun i => by
    have : ((Ty.i64, 0) : Var) ≠ (.int w, stateVar i) := fun e => by have : 0 = stateVar i := congrArg Prod.snd e; unfold stateVar at this; omega
    exact dite_eq_right this⟩
  have e : (fun j => if 0 ≤ j ∧ j < 0 + F.init.length then BitVec.ofNat w.bits (F.init.getD (j - 0) 0) else 0) = F.after b 0 := by
    funext j
    show _ = BitVec.ofNat w.bits (F.init.getD j 0)
    split
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  rwa [e] at this

theorem zero_ext (n : Nat) : (0 : BitVec 8).setWidth n = 0 := by simp

/-- The result of a run that ends with `byteLoop`. -/
theorem out_run {k : K} (hp : k.params = [.bytes]) (ho : k.out = foldOut F)
    (h : HoldsSt w b (F.after b b.size) (k.body.exec (inputBuf [.bytes b]) (begin1 b)))
    (h3 : (k.body.exec (inputBuf [.bytes b]) (begin1 b)).vars.get (.int w, 3) = 0) :
    k.inBounds [.bytes b] = true ∧ k.denote [.bytes b] = .word .i64 ((F.den (bytesIn b)).setWidth 64) := by
  obtain ⟨name, params, body, out⟩ := k
  cases hp; cases ho
  refine ⟨h.ok, ?_⟩
  show Res.word .i64 (((F.out.exp w).eval (body.exec (inputBuf [.bytes b]) (begin1 b)).vars).setWidth 64) = _
  rw [BFold.den_after, BTerm.exp_eval (σ := F.after b b.size) (b := 0) ⟨h.st, h3.trans (zero_ext _).symm⟩]

/-- **The kernel computes the fold**, for every byte array that a machine can hold. -/
theorem bytes_base {name : String} (F : BFold w) (hb : b.size < 2 ^ 64) :
    (foldBytesK name F).inBounds [.bytes b] = true ∧
      (foldBytesK name F).denote [.bytes b] = .word .i64 ((F.den (bytesIn b)).setWidth 64) := by
  have := tail_run (F := F) (inp := inputBuf [.bytes b]) rfl hb (Nat.zero_le _) (init_run (inp := inputBuf [.bytes b]) b) (lo := c64 0) rfl
  exact out_run rfl rfl this.1 this.2

end Entry
