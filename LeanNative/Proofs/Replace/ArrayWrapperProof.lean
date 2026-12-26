import LeanNative.Transform.Replace.ArrayWrapper
import LeanNative.Semantics.OmniEval

/-!
# The wrapper gives back the array that the function gives

`arrayWrapper_ok`: if the ordinary code computes `f`, and the operations of the runtime and the machine code do what `Contracts` says,
then the wrapper computes `f` too. The reference counts are part of the statement.

`Contracts` is assumed here. Its part about the machine code has the shape of the theorem about the bytes (`multiplesOf3_correct` in
`verification/machine-code/x86-64/entry`), but the heap here is made of cells and the memory there of bytes; that a cell is
the array object in memory is not proved. `contracts_met`: there is a program that does what `Contracts` says.

`wordWrapper_ok` and `wordContracts_met` are the same for a function that gives a word. The cells of an array of smaller words are those of
the `Array UInt32` with the same numbers.
-/

namespace LeanNative.Replace

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-- An array object: `UInt32` elements are tagged immediates. -/
def arrayCell (rc : Nat) (xs : Array UInt32) : HeapObj :=
  { rc, tag := 246, objs := xs.toList.map fun x => .imm x.toNat, scalars := [] }

abbrev sizeWord (n : Nat) : Val := .word .usize (BitVec.ofNat 64 n)

/-- The array fits in the address space. -/
def Fits (xs : Array UInt32) : Prop := 8 * xs.size + 24 < 2 ^ 64

/-- The argument after the call: a function that owns it gives up one reference. -/
def left (owned : Bool) (rc : Nat) (xs : Array UInt32) : Option HeapObj :=
  if owned then if rc = 1 then none else some (arrayCell (rc - 1) xs) else some (arrayCell rc xs)

/-- What a call with the array `xs` at `a` leaves: a live array `ys`, and every other object as it was. The result may be an object
that was there before, as the empty array is. -/
def Gives (owned : Bool) (h : Heap) (a : Addr) (rc : Nat) (xs ys : Array UInt32) (v : Val) (h' : Heap) : Prop :=
  ∃ b n, v = .ptr b ∧ h'.lookup? b = some (arrayCell n ys) ∧ (b ≠ a → h'.lookup? a = left owned rc xs) ∧
    ∀ c, c ≠ a → c ≠ b → h'.lookup? c = h.lookup? c

/-- In the program `P`, every call of `fn` with an array computes `f`. -/
def Computes (P : ProgEnv) (fn : String) (owned : Bool) (f : Array UInt32 → Array UInt32) : Prop :=
  ∀ env jps h a rc xs x dst rest Q, env.lookup? x = some (.ptr a) → h.lookup? a = some (arrayCell rc xs) → Fits xs →
    (∀ v h', Gives owned h a rc xs (f xs) v h' → OmniEval P (env.bind dst v) jps h' rest Q) →
    OmniEval P env jps h (.call dst .obj fn [x] rest) Q

/-- What the wrapper needs from the code that it calls. `Room b n`: the array object at `b` has room for `n` elements; `Cpu z`: the
bits of the word `z` are true of the CPU. The proof uses nothing else about these two. -/
structure Contracts (P : ProgEnv) (w : ArrayWrapper) (f : Array UInt32 → Array UInt32) (Room : Addr → Nat → Prop)
    (Cpu : BitVec 64 → Prop) : Prop where
  outside : ∀ n ∈ [rtSize, rtToNat, rtEmpty, w.cpuWord, w.entry], P.decls.find? (·.name == n) = none
  size : ∀ h a rc xs Q, h.lookup? a = some (arrayCell rc xs) → Q (sizeWord xs.size) h → P.extCall rtSize [.ptr a] h Q
  /-- A `Nat` below 2^63 is no object. -/
  toNat : ∀ h n Q, n < 2 ^ 63 → Q (.imm n) h → P.extCall rtToNat [sizeWord n] h Q
  /-- A new object, at an address where nothing lives. -/
  empty : ∀ h n Q, (∀ b, h.lookup? b = none → Room b n → Q (.ptr b) (h.writeCell b (arrayCell 1 #[]))) →
    P.extCall rtEmpty [.imm n] h Q
  cpuWord : ∀ h Q, (∀ z, Cpu z → Q (.word .usize z) h) → P.extCall w.cpuWord [] h Q
  /-- The machine code does nothing and answers 0, or it makes the second object the array `f xs`. -/
  entry : ∀ h a rc xs b z n Q, h.lookup? a = some (arrayCell rc xs) → h.lookup? b = some (arrayCell 1 #[]) → Fits xs →
    Room b xs.size → Cpu z → Q (.word .usize 0#64) h →
    (∀ r, r ≠ 0#64 → Q (.word .usize r) (h.writeCell b (arrayCell 1 (f xs)))) →
    P.extCall w.entry [.ptr a, sizeWord (8 * xs.size), .ptr b, n, .word .usize z] h Q

/-! ## The heap -/

theorem lookup_write (h : Heap) (b c : Addr) (o : HeapObj) (ho : 1 ≤ o.rc) :
    (h.writeCell b o).lookup? c = if c = b then some o else h.lookup? c := by
  unfold Heap.lookup? Heap.writeCell
  by_cases e : c = b
  · subst e; simp [ho]
  · have : (b == c) = false := by simpa using fun x => e x.symm
    rw [List.find?_cons, this, List.find?_filter, ite_eq_right e]
    show (match List.find? _ h.cells with | some (_, o) => _ | none => _) = _
    congr 2
    funext x
    by_cases hx : x.1 = c <;> simp [hx, e]

theorem lookup_erase (h : Heap) (b c : Addr) : (h.eraseCell b).lookup? c = if c = b then none else h.lookup? c := by
  unfold Heap.lookup? Heap.eraseCell
  rw [List.find?_filter]
  by_cases e : c = b
  · subst e
    rw [List.find?_eq_none.2 fun x _ => by by_cases hx : x.1 = c <;> simp [hx], ite_eq_left rfl]
  · rw [ite_eq_right e]
    congr 2
    funext x
    by_cases hx : x.1 = c <;> simp [hx, e]

theorem dec_imms (fuel : Nat) (h : Heap) : ∀ l : List UInt32, heapRcDecList fuel h (l.map fun x => .imm x.toNat) = some h
  | [] => by rw [List.map_nil, heapRcDecList]
  | x :: l => by
    rw [List.map_cons, heapRcDecList]
    have : heapRcDecAux fuel h (.imm x.toNat) 1 = some h := by simp [heapRcDecAux]
    rw [this]; exact dec_imms fuel h l

/-- One reference to an array less. -/
theorem dec_array {h : Heap} {a : Addr} {rc : Nat} {xs : Array UInt32} (ha : h.lookup? a = some (arrayCell rc xs)) :
    ∃ h', heapRcDec h (.ptr a) 1 = some h' ∧ ∀ c, h'.lookup? c = if c = a then left true rc xs else h.lookup? c := by
  have hrc : 1 ≤ rc := by
    unfold Heap.lookup? at ha; split at ha
    · split at ha
      · cases ha; assumption
      · cases ha
    · cases ha
  have hlen : ∃ n, h.cells.length = n + 1 := by
    cases hc : h.cells with
    | nil => simp [Heap.lookup?, hc] at ha
    | cons _ l => exact ⟨l.length, rfl⟩
  obtain ⟨n, hn⟩ := hlen
  by_cases one : rc = 1
  · subst one
    refine ⟨h.eraseCell a, ?_, fun c => by rw [lookup_erase]; rfl⟩
    rw [heapRcDec, hn, heapRcDecAux, ha]
    · show heapRcDecList n (h.eraseCell a) _ = _
      exact dec_imms ..
    · exact fun e => by cases e
  · refine ⟨h.writeCell a (arrayCell (rc - 1) xs), ?_, fun c => ?_⟩
    · rw [heapRcDec, hn, heapRcDecAux, ha]
      · have h2 : 1 < rc := by omega
        simp [arrayCell, h2]
        omega
      · exact fun e => by cases e
    · rw [lookup_write _ _ _ _ (show 1 ≤ rc - 1 by omega)]
      simp [left, one]

/-! ## The wrapper -/

theorem clamp_usize (z : BitVec 64) : ScalarTy.clamp .usize z = z := BitVec.and_allOnes

theorem times8 (n : Nat) : ScalarTy.clamp .usize (ScalarTy.clamp .usize (BitVec.ofNat 64 n) <<< (3#64 &&& ScalarTy.shiftMask64 .usize)) =
    BitVec.ofNat 64 (8 * n) := by
  rw [clamp_usize, clamp_usize, show 3#64 &&& ScalarTy.shiftMask64 .usize = 3#64 from by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show 2 ^ (3 % 2 ^ 64) = 8 from rfl, BitVec.toNat_ofNat]
  omega

/-- **The wrapper computes what the ordinary code computes.** `f` is any function. -/
theorem arrayWrapper_ok {P : ProgEnv} {w : ArrayWrapper} {f : Array UInt32 → Array UInt32} {Room : Addr → Nat → Prop}
    {Cpu : BitVec 64 → Prop} (here : P.decls.find? (·.name == w.name) = some (arrayWrapper w)) (c : Contracts P w f Room Cpu)
    (ordinary : Computes P w.ordinary w.owned f) : Computes P w.name w.owned f := by
  intro env jps h a rc xs x dst rest Q hx ha fits next
  have ext := fun n hn => c.outside n hn
  simp only [List.forall_mem_cons] at ext
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := ext
  have small : xs.size < 2 ^ 61 := by unfold Fits at fits; omega
  refine .callInternal (argVals := [.ptr a]) (calleeEnv := [(0, .ptr a)]) (Qmid := Gives w.owned h a rc xs (f xs))
    (by simp [hx]) here rfl ?_ next
  refine .callExtern (argVals := [.ptr a]) (Qmid := fun v h' => v = sizeWord xs.size ∧ h = h') rfl e1 (c.size _ _ _ _ _ ha ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .callExtern (argVals := [sizeWord xs.size]) (Qmid := fun v h' => v = .imm xs.size ∧ h = h') rfl e2
    (c.toNat _ _ _ (by omega) ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .callExtern (argVals := [.imm xs.size])
    (Qmid := fun v h' => ∃ b, h.lookup? b = none ∧ Room b xs.size ∧ v = .ptr b ∧ h' = h.writeCell b (arrayCell 1 #[])) rfl e3
    (c.empty _ _ _ fun b hb r => ⟨b, hb, r, rfl, rfl⟩) ?_
  rintro _ _ ⟨b, hb, room, rfl, rfl⟩
  have ab : a ≠ b := fun e => by rw [e, hb] at ha; cases ha
  have hw : ∀ ys k, (h.writeCell b (arrayCell 1 ys)).lookup? k = if k = b then some (arrayCell 1 ys) else h.lookup? k :=
    fun ys k => lookup_write _ _ _ _ (Nat.le_refl 1)
  refine .letLit (.letOp (argVals := [sizeWord xs.size, .word .usize 3#64]) (v := sizeWord (8 * xs.size)) rfl ?_ ?_)
  · exact congrArg (fun z => some (Val.word .usize z)) (times8 _)
  refine .callExtern (argVals := []) (Qmid := fun v h' => ∃ z, Cpu z ∧ v = .word .usize z ∧ h' = h.writeCell b (arrayCell 1 #[])) rfl e4
    (c.cpuWord _ _ fun z hz => ⟨z, hz, rfl, rfl⟩) ?_
  rintro _ _ ⟨z, hz, rfl, rfl⟩
  refine .callExtern (argVals := [.ptr a, sizeWord (8 * xs.size), .ptr b, sizeWord (8 * xs.size), .word .usize z])
    (Qmid := fun v h' => (v = .word .usize 0#64 ∧ h' = h.writeCell b (arrayCell 1 #[])) ∨
      ∃ r, r ≠ 0#64 ∧ v = .word .usize r ∧ h' = (h.writeCell b (arrayCell 1 #[])).writeCell b (arrayCell 1 (f xs))) rfl e5
    (c.entry _ a rc xs b z _ _ (by rw [hw, ite_eq_right ab]; exact ha) (by rw [hw, ite_eq_left rfl]) fits room hz (.inl ⟨rfl, rfl⟩)
      fun r hr => .inr ⟨r, hr, rfl, rfl⟩) ?_
  rintro _ _ (⟨rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩)
  · -- the ordinary code, after the new array is freed
    refine .guardFalse (by rfl) ?_
    obtain ⟨h', d, hd⟩ := dec_array (h := h.writeCell b (arrayCell 1 #[])) (a := b) (rc := 1) (xs := #[])
      (by rw [hw, ite_eq_left rfl])
    have same : ∀ k, h'.lookup? k = h.lookup? k := fun k => by
      rw [hd, hw]; by_cases e : k = b
      · subst e; simp [left, hb]
      · simp [e]
    refine .rcDec (v := .ptr b) rfl d ?_
    refine ordinary _ _ h' a rc xs 0 8 _ _ rfl ((same a).trans ha) fits fun v h'' g => ?_
    obtain ⟨k, n, rfl, hk, ga, gc⟩ := g
    refine .ret rfl ?_ ⟨k, n, rfl, hk, ga, fun j j1 j2 => (gc j j1 j2).trans (same j)⟩
    simp [valWellFormed, Heap.isLive, hk]
  · have hn : ∀ k, ((h.writeCell b (arrayCell 1 #[])).writeCell b (arrayCell 1 (f xs))).lookup? k =
        if k = b then some (arrayCell 1 (f xs)) else h.lookup? k := fun k => by
      rw [lookup_write _ _ _ _ (Nat.le_refl 1), hw]; by_cases e : k = b <;> simp [e]
    refine .guardTrue ?_ ?_
    · show some (ScalarTy.clamp .usize r != 0#64) = some true
      rw [clamp_usize]; simpa using hr
    cases ow : w.owned with
    | false =>
      refine .ret (v := .ptr b) rfl (by simp [valWellFormed, Heap.isLive, hn]) ⟨b, 1, rfl, by rw [hn, ite_eq_left rfl], fun _ => ?_, fun k _ kb => ?_⟩
      · rw [hn, ite_eq_right ab, ha]; rfl
      · rw [hn, ite_eq_right kb]
    | true =>
      obtain ⟨h', d, hd⟩ := dec_array (h := (h.writeCell b (arrayCell 1 #[])).writeCell b (arrayCell 1 (f xs))) (a := a) (rc := rc)
        (xs := xs) (by rw [hn, ite_eq_right ab]; exact ha)
      have live : h'.lookup? b = some (arrayCell 1 (f xs)) := by rw [hd, ite_eq_right ab.symm, hn, ite_eq_left rfl]
      refine .rcDec (v := .ptr a) rfl d (.ret (v := .ptr b) rfl (by simp [valWellFormed, Heap.isLive, live]) ⟨b, 1, rfl, live,
        fun _ => by rw [hd, ite_eq_left rfl], fun k ka kb => ?_⟩)
      rw [hd, ite_eq_right ka, hn, ite_eq_right kb]

/-! ## The contracts can be met -/

/-- A number above every address in the list. -/
def above : List (Addr × HeapObj) → Nat
  | [] => 0
  | x :: l => x.1 + 1 + above l

theorem lt_above : ∀ (l : List (Addr × HeapObj)), ∀ x ∈ l, x.1 < above l
  | y :: l, x, h => by
    rw [above]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (lt_above l x h) (Nat.le_add_left _ _)

def unused (h : Heap) : Addr := above h.cells

theorem unused_free (h : Heap) : h.lookup? (unused h) = none := by
  rw [Heap.lookup?, unused, List.find?_eq_none.2 fun x hx => by simpa using Nat.ne_of_lt (lt_above _ x hx)]

/-- Externs that do exactly what `Contracts` says and nothing else. -/
def ideal (w : ArrayWrapper) (f : Array UInt32 → Array UInt32) (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) :
    Prop :=
  (fn = rtSize ∧ ∃ a rc xs, args = [.ptr a] ∧ h.lookup? a = some (arrayCell rc xs) ∧ Q (sizeWord xs.size) h) ∨
  (fn = rtToNat ∧ ∃ n, args = [sizeWord n] ∧ n < 2 ^ 63 ∧ Q (.imm n) h) ∨
  (fn = rtEmpty ∧ ∃ n, args = [.imm n] ∧ Q (.ptr (unused h)) (h.writeCell (unused h) (arrayCell 1 #[]))) ∨
  (fn = w.cpuWord ∧ args = [] ∧ Q (.word .usize 0#64) h) ∨
  (fn = w.entry ∧ ∃ a rc xs b n z, args = [.ptr a, sizeWord (8 * xs.size), .ptr b, n, .word .usize z] ∧
    h.lookup? a = some (arrayCell rc xs) ∧ Q (.word .usize 1#64) (h.writeCell b (arrayCell 1 (f xs))))

theorem contracts_met (w : ArrayWrapper) (f : Array UInt32 → Array UInt32) (ds : List Decl)
    (free : ∀ n ∈ [rtSize, rtToNat, rtEmpty, w.cpuWord, w.entry], ds.find? (·.name == n) = none) :
    Contracts { decls := ds, extCall := ideal w f } w f (fun _ _ => True) (fun _ => True) where
  outside := free
  size h a rc xs Q ha q := .inl ⟨rfl, a, rc, xs, rfl, ha, q⟩
  toNat h n Q hn q := .inr (.inl ⟨rfl, n, rfl, hn, q⟩)
  empty h n Q q := .inr (.inr (.inl ⟨rfl, n, rfl, q _ (unused_free h) trivial⟩))
  cpuWord h Q q := .inr (.inr (.inr (.inl ⟨rfl, rfl, q _ trivial⟩)))
  entry h a rc xs b z n Q ha _ _ _ _ _ q := .inr (.inr (.inr (.inr ⟨rfl, a, rc, xs, b, n, z, rfl, ha, q _ (by decide)⟩)))

/-! ## A word as the result -/

/-- What a call with the array `xs` at `a` leaves if the result is a word. -/
def Leaves (owned : Bool) (h : Heap) (a : Addr) (rc : Nat) (xs : Array UInt32) (h' : Heap) : Prop :=
  h'.lookup? a = left owned rc xs ∧ ∀ c, c ≠ a → h'.lookup? c = h.lookup? c

/-- In the program `P`, every call of `fn` with an array gives the low bits of `f`. -/
def ComputesWord (P : ProgEnv) (fn : String) (owned : Bool) (t : ScalarTy) (f : Array UInt32 → BitVec 64) : Prop :=
  ∀ env jps h a rc xs x dst rest Q, env.lookup? x = some (.ptr a) → h.lookup? a = some (arrayCell rc xs) → Fits xs →
    (∀ h', Leaves owned h a rc xs h' → OmniEval P (env.bind dst (.word t (t.clamp (f xs)))) jps h' rest Q) →
    OmniEval P env jps h (.call dst (.scalar t) fn [x] rest) Q

/-- `Contracts` without a second array and without the ordinary code. -/
structure WordContracts (P : ProgEnv) (w : ArrayWrapper) (t : ScalarTy) (f : Array UInt32 → BitVec 64) (Cpu : BitVec 64 → Prop) : Prop where
  outside : ∀ n ∈ [rtSize, w.cpuWord, w.entry], P.decls.find? (·.name == n) = none
  size : ∀ h a rc xs Q, h.lookup? a = some (arrayCell rc xs) → Q (sizeWord xs.size) h → P.extCall rtSize [.ptr a] h Q
  cpuWord : ∀ h Q, (∀ z, Cpu z → Q (.word .usize z) h) → P.extCall w.cpuWord [] h Q
  /-- The machine code answers any word with the low bits of `f xs`. -/
  entry : ∀ h a rc xs z Q, h.lookup? a = some (arrayCell rc xs) → Fits xs → Cpu z →
    (∀ r, t.clamp r = t.clamp (f xs) → Q (.word .usize r) h) → P.extCall w.entry [.ptr a, sizeWord (8 * xs.size), .word .usize z] h Q

/-- **The wrapper computes the word that the machine code computes.** `f` is any function. -/
theorem wordWrapper_ok {P : ProgEnv} {w : ArrayWrapper} {t : ScalarTy} {f : Array UInt32 → BitVec 64} {Cpu : BitVec 64 → Prop}
    (here : P.decls.find? (·.name == w.name) = some (wordWrapper w t)) (c : WordContracts P w t f Cpu) :
    ComputesWord P w.name w.owned t f := by
  intro env jps h a rc xs x dst rest Q hx ha fits next
  have ext := fun n hn => c.outside n hn
  simp only [List.forall_mem_cons] at ext
  obtain ⟨e1, e2, e3, -⟩ := ext
  refine .callInternal (argVals := [.ptr a]) (calleeEnv := [(0, .ptr a)])
    (Qmid := fun v h' => v = .word t (t.clamp (f xs)) ∧ Leaves w.owned h a rc xs h')
    (by simp [hx]) here rfl ?_ (by rintro _ h' ⟨rfl, l⟩; exact next h' l)
  refine .callExtern (argVals := [.ptr a]) (Qmid := fun v h' => v = sizeWord xs.size ∧ h = h') rfl e1 (c.size _ _ _ _ _ ha ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .letLit (.letOp (argVals := [sizeWord xs.size, .word .usize 3#64]) (v := sizeWord (8 * xs.size)) rfl ?_ ?_)
  · exact congrArg (fun z => some (Val.word .usize z)) (times8 _)
  refine .callExtern (argVals := []) (Qmid := fun v h' => ∃ z, Cpu z ∧ v = .word .usize z ∧ h = h') rfl e2
    (c.cpuWord _ _ fun z hz => ⟨z, hz, rfl, rfl⟩) ?_
  rintro _ _ ⟨z, hz, rfl, rfl⟩
  refine .callExtern (argVals := [.ptr a, sizeWord (8 * xs.size), .word .usize z])
    (Qmid := fun v h' => ∃ r, t.clamp r = t.clamp (f xs) ∧ v = .word .usize r ∧ h = h') rfl e3
    (c.entry _ a rc xs z _ ha fits hz fun r hr => ⟨r, hr, rfl, rfl⟩) ?_
  rintro _ _ ⟨r, hr, rfl, rfl⟩
  refine .letOp (argVals := [.word .usize r]) (v := .word t (t.clamp (f xs))) rfl ?_ ?_
  · rw [← hr]; cases t <;> rfl
  cases ow : w.owned with
  | false => exact .ret rfl rfl ⟨rfl, ha, fun _ _ => rfl⟩
  | true =>
    obtain ⟨h', d, hd⟩ := dec_array ha
    exact .rcDec (v := .ptr a) rfl d (.ret rfl rfl ⟨rfl, by rw [hd, ite_eq_left rfl], fun k ka => by rw [hd, ite_eq_right ka]⟩)

/-- Externs that do exactly what `WordContracts` says and nothing else. -/
def idealWord (w : ArrayWrapper) (f : Array UInt32 → BitVec 64) (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  (fn = rtSize ∧ ∃ a rc xs, args = [.ptr a] ∧ h.lookup? a = some (arrayCell rc xs) ∧ Q (sizeWord xs.size) h) ∨
  (fn = w.cpuWord ∧ args = [] ∧ Q (.word .usize 0#64) h) ∨
  (fn = w.entry ∧ ∃ a rc xs z, args = [.ptr a, sizeWord (8 * xs.size), .word .usize z] ∧
    h.lookup? a = some (arrayCell rc xs) ∧ Q (.word .usize (f xs)) h)

theorem wordContracts_met (w : ArrayWrapper) (t : ScalarTy) (f : Array UInt32 → BitVec 64) (ds : List Decl)
    (free : ∀ n ∈ [rtSize, w.cpuWord, w.entry], ds.find? (·.name == n) = none) :
    WordContracts { decls := ds, extCall := idealWord w f } w t f (fun _ => True) where
  outside := free
  size _ a rc xs _ ha q := .inl ⟨rfl, a, rc, xs, rfl, ha, q⟩
  cpuWord _ _ q := .inr (.inl ⟨rfl, rfl, q _ trivial⟩)
  entry _ a rc xs z _ ha _ _ q := .inr (.inr ⟨rfl, a, rc, xs, z, rfl, ha, q _ rfl⟩)

end LeanNative.Replace
