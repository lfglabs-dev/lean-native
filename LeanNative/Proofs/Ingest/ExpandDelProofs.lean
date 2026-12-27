import LeanNative.IR.IngestValidate
import LeanNative.Semantics.LCNFEval
import LeanNative.Proofs.Ingest.IngestRelHeap

/-! # Every deletion that the validator accepts is tested (`LeanNative.Proofs.Ingest.ExpandDelProofs`)

These theorems are about any code that `IngestValidate.testedDrop?` accepts at a `del t`, not about the function
that wrote it. Whatever the flag and the count are, that code frees the cell of `t` exactly if the flag is `0`, the cell is
exclusive and it has as many object fields as the code clears (`tested_del`). Otherwise the heap stays as it is
(`tested_keep`, `tested_skip`): the cell leaks, and nothing is freed. That the compiler emits `del` only for cells which
pass the tests is not proved, and nothing here depends on it. -/
namespace LeanNative.Proofs.Ingest.ExpandDelProofs
open Lean Lean.Compiler.LCNF
open LeanNative.Semantics LeanNative.Semantics.Wave1Specs LeanNative.Semantics.LCNFImpure
open LeanNative.IR.IngestValidate
open LeanNative.IR.ExpandDel (countName)
open LeanNative.Proofs.Passes.HeapRename (lookup_writeCell_self)

theorem decList_boxes (f : Nat) (h : Heap) : ∀ n, heapRcDecList f h (List.replicate n (.imm 0)) = some h
  | 0 => by simp [heapRcDecList]
  | n+1 => by
    rw [List.replicate_succ, heapRcDecList]
    have : heapRcDecAux f h (.imm 0) 1 = some h := by cases f <;> simp [heapRcDecAux]
    simp [this, decList_boxes f h n]

/-- A drop of an exclusive cell with only `box(0)` in it frees the cell and nothing else. -/
theorem drop_cleared {h : Heap} {a : Nat} {o : HeapObj} {n : Nat} (hc : h.lookup? a = some o) (rc : o.rc = 1)
    (hn : o.objs = List.replicate n (.imm 0)) : heapRcDec h (.ptr a) 1 = some (h.eraseCell a) := by
  have pos : ∃ f, h.cells.length = f + 1 := by
    cases hl : h.cells with
    | nil => simp [Heap.lookup?, hl] at hc
    | cons c cs => exact ⟨cs.length, rfl⟩
  obtain ⟨f, hf⟩ := pos
  rw [heapRcDec, hf, heapRcDecAux]
  · simp [hc, rc, hn, decList_boxes]
  · simp

theorem erased_wf (h : Heap) : valWellFormed h (.imm 0) = true := rfl

/-! ## Names and environments -/

theorem fvar_self (x : FVarId) : (x == x) = true := show (x.name == x.name) = true from beq_self_eq_true _

theorem fvar_eq {x y : FVarId} (h : (x == y) = true) : x = y := by
  cases x; cases y; exact congrArg _ (eq_of_beq (α := Name) h)

theorem fvar_beq_false {x y : FVarId} (h : x ≠ y) : (x == y) = false := by
  cases e : (x == y) with
  | false => rfl
  | true => exact absurd (fvar_eq e) h

theorem delId_ne {x y : FVarId} (hx : isDelId x = false) (hy : isDelId y = true) : x ≠ y := by
  rintro rfl; rw [hx] at hy; cases hy

theorem lookup_bind_self (ρ : LEnv) (x : FVarId) (v : Val) : LEnv.lookup? (LEnv.bind ρ x v) x = some v := by
  simp [LEnv.bind, LEnv.lookup?, fvar_self]

theorem lookup_bind_other (ρ : LEnv) {x y : FVarId} (v : Val) (h : x ≠ y) :
    LEnv.lookup? (LEnv.bind ρ y v) x = LEnv.lookup? ρ x := by
  unfold LEnv.bind LEnv.lookup?
  rw [List.find?_cons]
  simp only [fvar_beq_false (Ne.symm h)]
  congr 1
  induction ρ with
  | nil => rfl
  | cons p ps ih =>
    rw [List.filter_cons]
    by_cases hp : (p.1 == x) = true
    · have : (p.1 != y) = true := by rw [fvar_eq hp, bne, fvar_beq_false h]; rfl
      simp [this, hp]
    · simp only [Bool.not_eq_true] at hp
      split <;> simp [hp, ih]

/-! ## The stores and the drop -/

/-- The accepted stores and the drop free the cell, and then the rest runs. -/
theorem clearing_run {prog ρ jps t j a Q n} (ht : LEnv.lookup? ρ t = some (.ptr a)) :
    ∀ (fuel i : Nat) {h : Heap} {o : HeapObj} {code : Code .impure}, isClearing t j n fuel i code = true →
      h.lookup? a = some o → o.rc = 1 → o.objs.length = n → o.objs.take i = List.replicate i (.imm 0) →
      LCNFEval prog ρ jps (h.eraseCell a) (.jmp j #[]) Q → LCNFEval prog ρ jps h code Q
  | 0, _, _, _, _, ok, _, _, _, _, _ => by simp [isClearing] at ok
  | fuel + 1, i, h, o, code, ok, hc, rc, len, done, run => by
    unfold isClearing at ok
    split at ok
    · next x f k _ =>
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨hx, hf⟩, ok⟩ := ok
      cases fvar_eq hx; cases eq_of_beq hf
      have lt : i < o.objs.length := by
        by_cases h : i < o.objs.length
        · exact h
        · exact absurd ok (clearing_bound (by omega))
      refine .oset (v := .imm 0) ht rfl (h' := h.writeCell a { o with objs := o.objs.set i (.imm 0) }) ?_ ?_
      · unfold heapObjSet
        rw [hc]
        dsimp only
        rw [ite_eq_left rc, ite_eq_left lt, ite_eq_left (erased_wf _)]
      · refine clearing_run ht fuel (i + 1) ok (lookup_writeCell_self _ _ _ (by simp [rc])) rc (by simpa using len) ?_
          (by rw [Ingest.eraseCell_writeCell_self]; exact run)
        dsimp only
        rw [List.take_add_one, List.take_set_of_le (Nat.le_refl i), done, List.replicate_succ']
        simp [lt]
    · next x j' _ =>
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨⟨hx, hj⟩, hi⟩, he⟩ := ok
      cases fvar_eq hx; cases fvar_eq hj; cases Array.isEmpty_iff.mp he
      have hi := eq_of_beq hi
      refine .dec ht (.inl rfl) (drop_cleared (n := i) hc rc ?_) run
      rw [← done, List.take_of_length_le (by omega)]
    · simp at ok
where
  clearing_bound {t j n i} : ∀ {fuel} {k : Code .impure}, n ≤ i → ¬ isClearing t j n fuel (i + 1) k = true
    | 0, _, _, ok => by simp [isClearing] at ok
    | fuel + 1, k, le, ok => by
      unfold isClearing at ok
      split at ok
      · simp only [Bool.and_eq_true] at ok
        exact clearing_bound (Nat.le_succ_of_le le) ok.2
      · simp only [Bool.and_eq_true, beq_iff_eq] at ok
        omega
      · simp at ok

/-! ## The tests -/

/-- What `lean_ctor_num_objs` answers for a live cell: a word that is equal to a small number exactly if the cell has that
many object fields. The heap stays as it is. -/
def CountSpec (prog : LProg) : Prop :=
  findLocal prog countName = none ∧ ∀ (h : Heap) (a : Nat) (o : HeapObj), h.lookup? a = some o →
    ∃ w : UInt32, (∀ n : UInt32, n.toNat < 256 → (w = n ↔ o.objs.length = n.toNat)) ∧
      prog.extCall countName [.ptr a] h fun v h' => v = .word .i32 (BitVec.ofNat 64 w.toNat) ∧ h' = h

theorem rdU32_word (w : UInt32) : rdU32 (.word .i32 (BitVec.ofNat 64 w.toNat)) = some w := by
  have := w.toNat_lt
  simp only [rdU32, Option.some.injEq]
  apply UInt32.toNat.inj
  simp

theorem decEq_words (w n : UInt32) : lcnfScalarFap ``UInt32.decEq
    [.word .i32 (BitVec.ofNat 64 w.toNat), .word .i32 (BitVec.ofNat 64 n.toNat)] = some (wrBool (decide (w = n))) := by
  have : lcnfScalarFap ``UInt32.decEq = lcBin rdU32 wrBool (fun a b => decide (a = b)) := rfl
  rw [this, lcBin, rdU32_word, rdU32_word]

theorem countName_ext (ws : List Val) : lcnfScalarFap countName ws = none := rfl

/-- One test: `b` leads to `hot`, and every other value to `j`. -/
theorem test_run {prog ρ jps h x j n c hot Q} {s : LeanNative.IR.ScalarTy} {b : BitVec 64} (ok : test? j n c = some (x, hot))
    (hx : LEnv.lookup? ρ x = some (.word s b))
    (run : if b.toNat = n then LCNFEval prog ρ jps h hot Q else LCNFEval prog ρ jps h (.jmp j #[]) Q) :
    LCNFEval prog ρ jps h c Q := by
  unfold test? at ok
  split at ok
  · split at ok
    · next c' hot' _ j' as ha =>
      split at ok
      · next e =>
        simp only [Bool.and_eq_true, beq_iff_eq] at e
        cases ok; obtain ⟨⟨rfl, hj⟩, he⟩ := e; cases fvar_eq hj; cases Array.isEmpty_iff.mp he
        by_cases e : b.toNat = c'.cidx
        · rw [ite_eq_left e] at run
          exact .cases hx (t := b.toNat) rfl (by simp [ha, selectAlt, findCtorAlt, e]) run
        · rw [ite_eq_right e] at run
          exact .cases hx (t := b.toNat) rfl (by simp [ha, selectAlt, findCtorAlt, findDefault, Ne.symm e]) run
      · cases ok
    · cases ok
  · cases ok

theorem shared_run {prog ρ jps h t j c hot a o Q} (ok : sharedTest? t j c = some hot) (nt : isDelId t = false)
    (ht : LEnv.lookup? ρ t = some (.ptr a)) (hc : h.lookup? a = some o)
    (run : ∀ ρ', LEnv.lookup? ρ' t = some (.ptr a) →
      if o.rc = 1 then LCNFEval prog ρ' jps h hot Q else LCNFEval prog ρ' jps h (.jmp j #[]) Q) :
    LCNFEval prog ρ jps h c Q := by
  unfold sharedTest? at ok
  split at ok
  · next s k =>
    split at ok
    · next x _ y hot' hs htest =>
      split at ok
      · next e =>
        simp only [Bool.and_eq_true] at e
        cases ok; obtain ⟨⟨hd, hx⟩, hy⟩ := e; cases fvar_eq hx; cases fvar_eq hy
        refine .isShared hs ht hc (test_run htest (lookup_bind_self _ _ _) ?_)
        have := run (LEnv.bind ρ s.fvarId (.word .i8 (if o.rc ≠ 1 then 1#64 else 0#64)))
          ((lookup_bind_other _ _ (delId_ne nt hd)).trans ht)
        by_cases e : o.rc = 1 <;> simp [e] at this ⊢ <;> exact this
      · cases ok
    · cases ok
  · cases ok

theorem count_run {prog ρ jps h t j c n hot a o Q} (C : CountSpec prog) (ok : countTest? t j c = some (n, hot))
    (nt : isDelId t = false) (ht : LEnv.lookup? ρ t = some (.ptr a)) (hc : h.lookup? a = some o)
    (run : ∀ ρ', LEnv.lookup? ρ' t = some (.ptr a) →
      if o.objs.length = n then LCNFEval prog ρ' jps h hot Q else LCNFEval prog ρ' jps h (.jmp j #[]) Q) :
    LCNFEval prog ρ jps h c Q := by
  unfold countTest? at ok
  split at ok
  · next a1 b1 e1 k =>
    split at ok
    · next f as _ n' g bs _ y hot' ha hb he htest =>
      split at ok
      · next x a' b' has hbs =>
        split at ok
        · next e =>
          simp only [Bool.and_eq_true, List.all_cons, List.all_nil, bne, Bool.not_eq_true', decide_eq_true_eq] at e
          cases ok
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨da, db, de, -⟩, hf⟩, hg⟩, hx⟩, ha'⟩, hb'⟩, hab⟩, hy⟩, lt⟩ := e
          cases eq_of_beq hf; cases eq_of_beq hg; cases fvar_eq hx; cases fvar_eq ha'; cases fvar_eq hb'; cases fvar_eq hy
          obtain ⟨w, hw, call⟩ := C.2 h a o hc
          refine .fapExt (vs := [.ptr a]) ha (by simp [argVals, has, argVal, ht]) countName_ext C.1 call ?_
          rintro v h' ⟨rfl, rfl⟩
          have ne : a1.fvarId ≠ b1.fvarId := by intro e; rw [e, fvar_self] at hab; cases hab
          refine .lit hb rfl (.fapPrim he (vs := [.word .i32 (BitVec.ofNat 64 w.toNat), .word .i32 (BitVec.ofNat 64 n'.toNat)])
            (by simp [argVals, hbs, argVal, lookup_bind_self, lookup_bind_other _ _ ne]) (decEq_words w n')
            (test_run htest (lookup_bind_self _ _ _) ?_))
          have := run _ (((lookup_bind_other _ (wrBool (decide (w = n'))) (delId_ne nt de)).trans
            ((lookup_bind_other _ (.word .i32 (BitVec.ofNat 64 n'.toNat)) (delId_ne nt db)).trans
              (lookup_bind_other ρ (.word .i32 (BitVec.ofNat 64 w.toNat)) (delId_ne nt da)))).trans ht)
          have hw := hw n' lt
          by_cases e : w = n'
          · rw [ite_eq_left (hw.mp e)] at this
            simpa [e] using this
          · rw [ite_eq_right fun h => e (hw.mpr h)] at this
            simpa [e] using this
        · cases ok
      · cases ok
    · cases ok
  · cases ok

/-! ## The whole replacement -/

/-- The three tests pass: the flag, the count of references, and the number of fields. -/
def Passes (f : BitVec 64) (o : HeapObj) (n : Nat) : Prop := f = 0 ∧ o.rc = 1 ∧ o.objs.length = n

/-- **The accepted code on a live cell**, for every flag and every count: it frees the cell or leaves the heap as it is. -/
theorem tested_run {prog ρ jps t j a c flag n f Q} {h : Heap} {o : HeapObj} [Decidable (Passes f o n)] (C : CountSpec prog)
    (ok : testedDrop? t j c = some (flag, n)) (nt : isDelId t = false) (ht : LEnv.lookup? ρ t = some (.ptr a))
    (hc : h.lookup? a = some o) (hf : LEnv.lookup? ρ flag = some (.word .i8 f))
    (run : ∀ ρ', LCNFEval prog ρ' jps (if Passes f o n then h.eraseCell a else h) (.jmp j #[]) Q) :
    LCNFEval prog ρ jps h c Q := by
  simp only [testedDrop?, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨flag', k⟩, h1, k2, h2, ⟨n', hot⟩, h3, ok⟩ := ok
  split at ok
  · next e =>
    cases ok
    simp only [Bool.and_eq_true] at e
    refine test_run h1 hf ?_
    split
    · next f0 =>
      have f0 : f = 0 := BitVec.eq_of_toNat_eq f0
      refine shared_run h2 nt ht hc fun ρ1 ht1 => ?_
      split
      · next rc =>
        refine count_run C h3 nt ht1 hc fun ρ2 ht2 => ?_
        split
        · next len =>
          have := run ρ2
          rw [ite_eq_left ⟨f0, rc, len⟩] at this
          exact clearing_run ht2 _ 0 e.2 hc rc len (by simp) this
        · next len => have := run ρ2; rwa [ite_eq_right fun p => len p.2.2] at this
      · next rc => have := run ρ1; rwa [ite_eq_right fun p => rc p.2.1] at this
    · next f0 => have := run ρ; rwa [ite_eq_right fun p => f0 (by rw [p.1]; rfl)] at this
  · cases ok

/-- The join points that the rest of the code sees: one more, with a name that no source has. -/
def rest (j : FVarId) (k : Code .impure) (ρ : LEnv) (jps : List LJPEntry) : List LJPEntry :=
  .mk j [] ρ jps k :: jps.filter fun e => e.id != j

theorem rest_jump {prog ρ ρ' jps h j Q} {k : Code .impure} (run : LCNFEval prog ρ (rest j k ρ jps) h k Q) :
    LCNFEval prog ρ' (rest j k ρ jps) h (.jmp j #[]) Q :=
  .jmp (vs := []) (ps := []) (ρ' := ρ) rfl (by simp [rest, LJPEntry.id, fvar_self]) rfl run

/-- **The cell passes the tests**: the replacement has every run of `del t; k`. -/
theorem tested_del {prog ρ jps t j a c flag n nm ty k Q} {h : Heap} {o : HeapObj} (C : CountSpec prog)
    (ok : testedDrop? t j c = some (flag, n)) (nt : isDelId t = false) (ht : LEnv.lookup? ρ t = some (.ptr a))
    (hc : h.lookup? a = some o) (hf : LEnv.lookup? ρ flag = some (.word .i8 0)) (rc : o.rc = 1) (len : o.objs.length = n)
    (run : LCNFEval prog ρ (rest j k ρ jps) (h.eraseCell a) k Q) : LCNFEval prog ρ jps h (.jp (.mk j nm #[] ty k) c) Q := by
  classical
  refine .jp (tested_run C ok nt ht hc hf fun ρ' => rest_jump ?_)
  rw [ite_eq_left ⟨rfl, rc, len⟩]; exact run

/-- **The cell fails a test**: the rest runs on the same heap. The cell leaks, and nothing is freed. -/
theorem tested_keep {prog ρ jps t j a c flag n f nm ty k Q} {h : Heap} {o : HeapObj} (C : CountSpec prog)
    (ok : testedDrop? t j c = some (flag, n)) (nt : isDelId t = false) (ht : LEnv.lookup? ρ t = some (.ptr a))
    (hc : h.lookup? a = some o) (hf : LEnv.lookup? ρ flag = some (.word .i8 f)) (fails : ¬ Passes f o n)
    (run : LCNFEval prog ρ (rest j k ρ jps) h k Q) : LCNFEval prog ρ jps h (.jp (.mk j nm #[] ty k) c) Q := by
  classical
  refine .jp (tested_run C ok nt ht hc hf fun ρ' => rest_jump ?_)
  rw [ite_eq_right fails]; exact run

/-- **The flag is not `0`**: nothing is read of `t`, which may be a scalar, and the heap stays as it is. That is `del` on a
scalar too. -/
theorem tested_skip {prog ρ jps t j c flag n f nm ty k Q} {h : Heap} (ok : testedDrop? t j c = some (flag, n))
    (hf : LEnv.lookup? ρ flag = some (.word .i8 f)) (f0 : f ≠ 0)
    (run : LCNFEval prog ρ (rest j k ρ jps) h k Q) : LCNFEval prog ρ jps h (.jp (.mk j nm #[] ty k) c) Q := by
  simp only [testedDrop?, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨flag', k'⟩, h1, k2, h2, ⟨n', hot⟩, h3, ok⟩ := ok
  split at ok
  · cases ok
    refine .jp (test_run h1 hf ?_)
    split
    · next e => exact absurd (BitVec.eq_of_toNat_eq e) f0
    · exact rest_jump run
  · cases ok

/-! ## The count -/

/-- `CountSpec` can be met: an oracle that answers the number of fields, and `256` for more. -/
def countModel : LProg := { extCall := fun _ vs h Q => match vs with
  | [.ptr a] => ∃ o, h.lookup? a = some o ∧ Q (.word .i32 (BitVec.ofNat 64 (UInt32.ofNat (min o.objs.length 256)).toNat)) h
  | _ => False }

theorem countModel_spec : CountSpec countModel := by
  refine ⟨rfl, fun h a o hc => ⟨.ofNat (min o.objs.length 256), fun n lt => ?_, o, hc, rfl, rfl⟩⟩
  rw [← UInt32.toNat_inj, UInt32.toNat_ofNat']
  omega

/-- An oracle that answers `1` for every cell does not meet it, since a cell without fields passes the test for `1`. -/
def countWrong : LProg := { extCall := fun _ vs h Q => match vs with
  | [.ptr _] => Q (.word .i32 1) h
  | _ => False }

theorem countWrong_not_spec : ¬ CountSpec countWrong := by
  intro C
  obtain ⟨w, hw, call⟩ := C.2 { cells := [(0, ⟨1, 0, [], []⟩)], nextAddr := 1 } 0 ⟨1, 0, [], []⟩ rfl
  have : w = 1 := by
    have e : (1#64) = BitVec.ofNat 64 w.toNat := by have := call.1; injection this
    apply UInt32.toNat.inj
    have := congrArg BitVec.toNat e
    have := w.toNat_lt
    simp at *
    omega
  have := (hw 1 (by decide)).mp this
  cases this

/-! ## Planted faults -/

/-- An exclusive cell at 1 whose field is the exclusive cell at 0. -/
def parent : Heap := { cells := [(1, ⟨1, 0, [.ptr 0], []⟩), (0, ⟨1, 0, [], []⟩)], nextAddr := 2 }

/-- `del` keeps the field alive. -/
theorem del_keeps : ((parent.eraseCell 1).lookup? 0).isSome = true := by decide

/-- A plain drop does not: the field dies too, and later uses of it are stuck. -/
theorem plain_drop_frees_field : ((heapRcDec parent (.ptr 1) 1).bind (·.lookup? 0)) = none := by
  simp [parent, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell]

/-- One field too many is stuck, since the store is outside the cell. -/
theorem one_too_many_stuck : heapObjSet parent 1 1 (.imm 0) = none := by decide

/-- On a shared cell the stores are stuck too, so the premise on the count is needed. -/
theorem shared_stuck : heapObjSet { parent with cells := [(1, ⟨2, 0, [.ptr 0], []⟩)] } 1 0 (.imm 0) = none := by decide

/-- A drop of a shared cell takes one count and leaves the cell and its field to the other owner. -/
theorem shared_drop_keeps : ((heapRcDec { parent with cells := [(1, ⟨2, 0, [.ptr 0], []⟩), (0, ⟨1, 0, [], []⟩)] } (.ptr 1) 1).map
    fun h => (h.lookup? 1, h.lookup? 0)) = some (some ⟨1, 0, [.ptr 0], []⟩, some ⟨1, 0, [], []⟩) := by
  simp [parent, heapRcDec, heapRcDecAux, Heap.lookup?, Heap.writeCell]

/-- After `del` the cell is gone: a store into it and a second drop are both stuck. -/
theorem used_after_stuck : heapObjSet (parent.eraseCell 1) 1 0 (.imm 0) = none ∧
    heapRcDec (parent.eraseCell 1) (.ptr 1) 1 = none := by
  constructor
  · decide
  · simp [parent, heapRcDec, heapRcDecAux, Heap.lookup?, Heap.eraseCell]

end LeanNative.Proofs.Ingest.ExpandDelProofs
