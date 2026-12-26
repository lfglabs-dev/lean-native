import LeanNative.Transform.Replace.WordWrapper
import LeanNative.Proofs.Replace.ArrayWrapperProof

/-!
# The wrapper gives back the word that the function gives

`wordWrapper_ok`, as `arrayWrapper_ok`, and with the same limits: `WordContracts` is assumed here, and its part about the machine code
has the shape of `word_correct` in `verification/machine-code/x86-64/entry`. An array of `UInt8` or `UInt16` has the same cell as the
array of its elements as `UInt32`, so `f` is a function on those.
-/

namespace LeanNative.Replace

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-- What a call with the array `xs` at `a` leaves: every other object as it was, and one reference less if the function owns `xs`. -/
def Leaves (owned : Bool) (h : Heap) (a : Addr) (rc : Nat) (xs : Array UInt32) (h' : Heap) : Prop :=
  h'.lookup? a = left owned rc xs ∧ ∀ c, c ≠ a → h'.lookup? c = h.lookup? c

/-- In the program `P`, every call of `fn` with an array gives the word `f xs`, a word of type `t`. -/
def ComputesWord (P : ProgEnv) (fn : String) (owned : Bool) (t : ScalarTy) (f : Array UInt32 → BitVec 64) : Prop :=
  ∀ env jps h a rc xs x dst rest Q, env.lookup? x = some (.ptr a) → h.lookup? a = some (arrayCell rc xs) → Fits xs →
    (∀ h', Leaves owned h a rc xs h' → OmniEval P (env.bind dst (.word t (t.clamp (f xs)))) jps h' rest Q) →
    OmniEval P env jps h (.call dst (.scalar t) fn [x] rest) Q

/-- What the wrapper needs from the code that it calls. `Cpu z`: the bits of the word `z` are true of the CPU. -/
structure WordContracts (P : ProgEnv) (w : WordWrapper) (f : Array UInt32 → BitVec 64) (Cpu : BitVec 64 → Prop) : Prop where
  outside : ∀ n ∈ [rtSize, w.cpuWord, w.entry, rtFree], P.decls.find? (·.name == n) = none
  size : ∀ h a rc xs Q, h.lookup? a = some (arrayCell rc xs) → Q (sizeWord xs.size) h → P.extCall rtSize [.ptr a] h Q
  cpuWord : ∀ h Q, (∀ z, Cpu z → Q (.word .usize z) h) → P.extCall w.cpuWord [] h Q
  /-- An array with one reference and no objects in its slots is gone afterwards, and nothing else changes. -/
  free : ∀ h a xs Q, h.lookup? a = some (arrayCell 1 xs) →
    (∀ v h', h'.lookup? a = none → (∀ c, c ≠ a → h'.lookup? c = h.lookup? c) → Q v h') → P.extCall rtFree [.ptr a] h Q
  /-- With the bits of the mask, the machine code answers a word with the lower bits of `f xs`, and writes to no object. -/
  entry : ∀ h a rc xs z Q, h.lookup? a = some (arrayCell rc xs) → Fits xs → Cpu z → z &&& w.mask = w.mask →
    (∀ r, w.result.clamp r = w.result.clamp (f xs) → Q (.word .i64 r) h) →
    P.extCall w.entry [.ptr a, sizeWord (8 * xs.size), .word .usize z] h Q

/-- **The wrapper computes what the ordinary code computes.** `f` is any function; `least` and `mask` are any numbers. -/
theorem wordWrapper_ok {P : ProgEnv} {w : WordWrapper} {f : Array UInt32 → BitVec 64} {Cpu : BitVec 64 → Prop}
    (here : P.decls.find? (·.name == w.name) = some (wordWrapper w)) (c : WordContracts P w f Cpu)
    (ordinary : ComputesWord P w.ordinary w.owned w.result f) : ComputesWord P w.name w.owned w.result f := by
  intro env jps h a rc xs x dst rest Q hx ha fits next
  have ext := fun n hn => c.outside n hn
  simp only [List.forall_mem_cons] at ext
  obtain ⟨e1, e2, e3, e4, -⟩ := ext
  have slow : ∀ env' : VarEnv, env'.lookup? 0 = some (.ptr a) → OmniEval P env' [] h
      (.call 8 (.scalar w.result) w.ordinary [0] (.ret 8))
      (fun v h' => v = .word w.result (w.result.clamp (f xs)) ∧ Leaves w.owned h a rc xs h') := fun env' h0 =>
    ordinary _ _ h a rc xs 0 8 _ _ h0 ha fits fun h' g => .ret (by rfl) (by rfl) ⟨rfl, g⟩
  refine .callInternal (argVals := [.ptr a]) (calleeEnv := [(0, .ptr a)])
    (Qmid := fun v h' => v = .word w.result (w.result.clamp (f xs)) ∧ Leaves w.owned h a rc xs h')
    (by simp [hx]) here rfl ?_ (by rintro _ h' ⟨rfl, g⟩; exact next h' g)
  refine .callExtern (argVals := [.ptr a]) (Qmid := fun v h' => v = sizeWord xs.size ∧ h = h') rfl e1 (c.size _ _ _ _ _ ha ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .letLit ?_
  cases few : (ScalarTy.clamp .usize (BitVec.ofNat 64 xs.size)).ult (ScalarTy.clamp .usize (ScalarTy.clamp .usize w.least)) with
  | true => exact .guardTrue (congrArg some few) (slow _ rfl)
  | false =>
  refine .guardFalse (congrArg some few) ?_
  refine .callExtern (argVals := []) (Qmid := fun v h' => ∃ z, Cpu z ∧ v = .word .usize z ∧ h = h') rfl e2
    (c.cpuWord _ _ fun z hz => ⟨z, hz, rfl, rfl⟩) ?_
  rintro _ _ ⟨z, hz, rfl, rfl⟩
  refine .letLit (.letOp (argVals := [.word .usize z, .word .usize (ScalarTy.clamp .usize w.mask)]) (v := .word .usize (z &&& w.mask)) rfl
    (congrArg (fun z => some (Val.word .usize z)) ((clamp_usize _).trans (congrArg (z &&& ·) (clamp_usize _)))) ?_)
  cases can : ScalarTy.clamp .usize (z &&& w.mask) == ScalarTy.clamp .usize (ScalarTy.clamp .usize w.mask) with
  | false => exact .guardFalse (congrArg some can) (slow _ rfl)
  | true =>
  refine .guardTrue (congrArg some can) ?_
  rw [clamp_usize, clamp_usize, clamp_usize] at can
  refine .letLit (.letOp (argVals := [sizeWord xs.size, .word .usize 3#64]) (v := sizeWord (8 * xs.size)) rfl
    (congrArg (fun z => some (Val.word .usize z)) (times8 _)) ?_)
  refine .callExtern (argVals := [.ptr a, sizeWord (8 * xs.size), .word .usize z])
    (Qmid := fun v h' => ∃ r, w.result.clamp r = w.result.clamp (f xs) ∧ v = .word .i64 r ∧ h = h') rfl e3
    (c.entry _ a rc xs z _ ha fits hz (eq_of_beq can) fun r hr => ⟨r, hr, rfl, rfl⟩) ?_
  rintro _ _ ⟨r, hr, rfl, rfl⟩
  refine .letOp (argVals := [.word .i64 r]) (v := .word w.result (w.result.clamp (f xs))) rfl ?_ ?_
  · rw [← hr]
    have le : w.result.bits ≤ ScalarTy.bits .i64 := by cases w.result <;> decide
    show (if (ScalarTy.i64 == ScalarTy.i64) && decide (w.result.bits ≤ ScalarTy.bits .i64) then _ else none) = _
    rw [decide_eq_true le]; rfl
  cases ow : w.owned with
  | false => exact .ret (by rfl) (by rfl) ⟨rfl, ha, fun _ _ => rfl⟩
  | true =>
    by_cases one : rc = 1
    · subst one
      refine .guardTrue (show (h.lookup? a).map (·.rc == 1) = some true by rw [ha]; rfl) ?_
      refine .callExtern (argVals := [.ptr a])
        (Qmid := fun _ h' => h'.lookup? a = none ∧ ∀ c, c ≠ a → h'.lookup? c = h.lookup? c) rfl e4
        (c.free _ _ _ _ ha fun _ _ gone others => ⟨gone, others⟩) ?_
      rintro _ _ ⟨gone, others⟩
      exact .ret (by rfl) (by rfl) ⟨rfl, gone, others⟩
    · refine .guardFalse (show (h.lookup? a).map (·.rc == 1) = some false by
        rw [ha]; exact congrArg some (beq_eq_false_iff_ne.mpr one)) ?_
      obtain ⟨h', d, hd⟩ := dec_array ha
      exact .rcDec (v := .ptr a) rfl d (.ret (by rfl) (by rfl)
        ⟨rfl, by rw [hd, ite_eq_left rfl], fun k hk => by rw [hd, ite_eq_right hk]⟩)

/-! ## The contracts can be met -/

/-- Externs that do exactly what `WordContracts` says and nothing else, on a CPU with everything. -/
def idealWord (w : WordWrapper) (f : Array UInt32 → BitVec 64) (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) :
    Prop :=
  (fn = rtSize ∧ ∃ a rc xs, args = [.ptr a] ∧ h.lookup? a = some (arrayCell rc xs) ∧ Q (sizeWord xs.size) h) ∨
  (fn = w.cpuWord ∧ args = [] ∧ Q (.word .usize (BitVec.allOnes 64)) h) ∨
  (fn = rtFree ∧ ∃ a xs, args = [.ptr a] ∧ h.lookup? a = some (arrayCell 1 xs) ∧ Q .unit (h.eraseCell a)) ∨
  (fn = w.entry ∧ ∃ a rc xs z, args = [.ptr a, sizeWord (8 * xs.size), .word .usize z] ∧
    h.lookup? a = some (arrayCell rc xs) ∧ Q (.word .i64 (f xs)) h)

theorem wordContracts_met (w : WordWrapper) (f : Array UInt32 → BitVec 64) (ds : List Decl)
    (free : ∀ n ∈ [rtSize, w.cpuWord, w.entry, rtFree], ds.find? (·.name == n) = none) :
    WordContracts { decls := ds, extCall := idealWord w f } w f (fun _ => True) where
  outside := free
  size h a rc xs Q ha q := .inl ⟨rfl, a, rc, xs, rfl, ha, q⟩
  cpuWord h Q q := .inr (.inl ⟨rfl, rfl, q _ trivial⟩)
  free h a xs Q ha q := .inr (.inr (.inl ⟨rfl, a, xs, rfl, ha, q _ _ (by rw [lookup_erase, ite_eq_left rfl])
    fun c hc => by rw [lookup_erase, ite_eq_right hc]⟩))
  entry h a rc xs z Q ha _ _ _ q := .inr (.inr (.inr ⟨rfl, a, rc, xs, z, rfl, ha, q _ rfl⟩))

end LeanNative.Replace
