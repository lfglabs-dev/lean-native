import LeanNative.Semantics.Equiv

/-!
# Certified Representation Isomorphisms, Unboxed Little-Endian Buffers & Finite-Domain Bit-Slicing (`LeanNative.Semantics.RepIso`)

Connects domain-guarded data refinement (`RepIso A R`) directly to `LNIR0` `OmniEval` observational
refinement (`ObsEquiv` / `RefinesOn` in `LeanNative.Semantics.Equiv`), with zero new semantics island
and two distinct live instantiations:
1. `leBytesIso (s : ScalarTy)`: homogeneous clamped machine words `List (BitVec 64)` ↔ flat
   little-endian byte buffers `List UInt8` (`s ∈ {.i8, .i16, .i32, .i64, .usize}`).
2. `bitpackIso n b`: bounded finite-domain arrays (`List Nat`, `x < 2^b`, `n * b ≤ 64`) ↔ single
   64-bit machine words `BitVec 64`, plus a pure-kernel (`0 bv_decide`) 64-lane 8-input 4-plane
   Carry-Save Adder tree (`bitSlicedSum8`) and cellular threshold synthesis (`lifeStepMask64`).
-/

namespace LeanNative.Semantics

open LeanNative.IR
open LeanNative.IR.LNIR0

/-! ## 1. Core `RepIso` Contract, Combinators & Clause Independence -/

/-- Domain-guarded representation isomorphism from abstract state `A` to concrete machine representation `R`. -/
structure RepIso (A R : Type) where
  validA       : A → Prop
  validR       : R → Prop
  encode       : A → R
  decode       : R → A
  encode_valid : ∀ a, validA a → validR (encode a)
  left_inv     : ∀ a, validA a → decode (encode a) = a

namespace RepIso

/-- `encode` is injective on `validA` states. -/
theorem encode_injective {A R : Type} (I : RepIso A R) {a₁ a₂ : A}
    (h₁ : I.validA a₁) (h₂ : I.validA a₂) (hEq : I.encode a₁ = I.encode a₂) :
    a₁ = a₂ := by
  have d₁ := I.left_inv a₁ h₁
  have d₂ := I.left_inv a₂ h₂
  rw [hEq] at d₁
  exact d₁.symm.trans d₂

/-- Identity representation isomorphism on domain `P`. -/
def id (A : Type) (P : A → Prop := fun _ => True) : RepIso A A where
  validA := P
  validR := P
  encode a := a
  decode a := a
  encode_valid _ h := h
  left_inv _ _ := rfl

/-- Sequential composition of representation isomorphisms (`A → B → C`). -/
def comp {A B C : Type} (I₁ : RepIso A B) (I₂ : RepIso B C)
    (hCompat : ∀ b, I₁.validR b → I₂.validA b) : RepIso A C where
  validA := I₁.validA
  validR := I₂.validR
  encode a := I₂.encode (I₁.encode a)
  decode c := I₁.decode (I₂.decode c)
  encode_valid a ha := I₂.encode_valid _ (hCompat _ (I₁.encode_valid a ha))
  left_inv a ha := by
    rw [I₂.left_inv (I₁.encode a) (hCompat _ (I₁.encode_valid a ha)), I₁.left_inv a ha]

/-- Product of two independent representation isomorphisms (`A₁ × A₂ → R₁ × R₂`). -/
def prod {A₁ R₁ A₂ R₂ : Type} (I₁ : RepIso A₁ R₁) (I₂ : RepIso A₂ R₂) :
    RepIso (A₁ × A₂) (R₁ × R₂) where
  validA p := I₁.validA p.1 ∧ I₂.validA p.2
  validR p := I₁.validR p.1 ∧ I₂.validR p.2
  encode p := (I₁.encode p.1, I₂.encode p.2)
  decode p := (I₁.decode p.1, I₂.decode p.2)
  encode_valid p hp := ⟨I₁.encode_valid p.1 hp.1, I₂.encode_valid p.2 hp.2⟩
  left_inv p hp := Prod.ext (I₁.left_inv p.1 hp.1) (I₂.left_inv p.2 hp.2)

/-- Clause independence 1: `left_inv` alone does not imply `encode_valid`. -/
theorem no_overlap_drop_encode_valid :
    ∃ (validA validR : Nat → Prop) (enc dec : Nat → Nat),
      (∀ a, validA a → dec (enc a) = a) ∧ ¬ (∀ a, validA a → validR (enc a)) := by
  refine ⟨fun _ => True, fun r => r = 0, (· + 1), (· - 1), ?_, ?_⟩
  · intro a _; dsimp
  · intro h; exact absurd (h 0 trivial) (by decide)

/-- Clause independence 2: `encode_valid` alone does not imply `left_inv`. -/
theorem no_overlap_drop_left_inv :
    ∃ (validA validR : Nat → Prop) (enc dec : Nat → Nat),
      (∀ a, validA a → validR (enc a)) ∧ ¬ (∀ a, validA a → dec (enc a) = a) := by
  refine ⟨fun _ => True, fun r => r = 0, fun _ => 0, fun _ => 0, ?_, ?_⟩
  · intro _ _; rfl
  · intro h; exact absurd (h 1 trivial) (by decide)

end RepIso

/-! ## 2. Step & Query Simulation Laws Across Iterated Loops -/

/-- Concrete state transition `stepR` simulates abstract transition `stepA` across `I`. -/
def StepSim {A R Op : Type} (I : RepIso A R) (stepA : Op → A → A) (stepR : Op → R → R) : Prop :=
  ∀ op a, I.validA a → I.validA (stepA op a) ∧ stepR op (I.encode a) = I.encode (stepA op a)

/-- Concrete read/observation `queryR` produces the exact abstract result `queryA` on encoded states. -/
def QuerySim {A R QOp Out : Type} (I : RepIso A R) (queryA : QOp → A → Out) (queryR : QOp → R → Out) : Prop :=
  ∀ q a, I.validA a → queryR q (I.encode a) = queryA q a

theorem StepSim.foldl_commutes {A R Op : Type} {I : RepIso A R}
    {stepA : Op → A → A} {stepR : Op → R → R} (hStep : StepSim I stepA stepR)
    (ops : List Op) {a₀ : A} (h₀ : I.validA a₀) :
    I.validA (ops.foldl (fun a op => stepA op a) a₀) ∧
      ops.foldl (fun r op => stepR op r) (I.encode a₀) =
        I.encode (ops.foldl (fun a op => stepA op a) a₀) := by
  induction ops generalizing a₀ with
  | nil => exact ⟨h₀, rfl⟩
  | cons op rest ih =>
    obtain ⟨hValid₁, hEnc₁⟩ := hStep op a₀ h₀
    simp only [List.foldl_cons, hEnc₁]
    exact ih hValid₁

theorem QuerySim.after_foldl {A R Op QOp Out : Type} {I : RepIso A R}
    {stepA : Op → A → A} {stepR : Op → R → R}
    {queryA : QOp → A → Out} {queryR : QOp → R → Out}
    (hStep : StepSim I stepA stepR) (hQuery : QuerySim I queryA queryR)
    (ops : List Op) (q : QOp) {a₀ : A} (h₀ : I.validA a₀) :
    queryR q (ops.foldl (fun r op => stepR op r) (I.encode a₀)) =
      queryA q (ops.foldl (fun a op => stepA op a) a₀) := by
  obtain ⟨hValF, hEncF⟩ := hStep.foldl_commutes ops h₀
  rw [hEncF]
  exact hQuery q _ hValF

theorem QuerySim.of_decode {A R QOp Out : Type} (I : RepIso A R) (queryA : QOp → A → Out) :
    QuerySim I queryA (fun q r => queryA q (I.decode r)) := by
  intro q a ha
  dsimp
  rw [I.left_inv a ha]

/-! ## 3. Boundary-Isolated `OmniEval` Refinement Bridge (`refinesOn_of_repIso`) -/

/-- A runtime `Val` that carries no heap address (machine word, tagged immediate, or unit). -/
def NoPtrVal : Val → Prop
  | .word _ _ | .imm _ | .unit => True
  | .ptr _ => False

theorem denote_eq_of_noPtrVal {v : Val} (hv : NoPtrVal v) (h₁ h₂ : Heap) :
    denote h₁ v = denote h₂ v := by
  cases v with
  | word _ _ => simp [denote, denoteAux]
  | imm _ => simp [denote, denoteAux]
  | unit => simp [denote, denoteAux]
  | ptr _ => exact False.elim hv

/-- All caller-visible heap addresses strictly below `N` keep their liveness and `ValTree` denotation. -/
def BelowPreserved (N : Addr) (h h' : Heap) : Prop :=
  ∀ a, a < N → h'.isLive a = h.isLive a ∧ denote h' (.ptr a) = denote h (.ptr a)

theorem obsEquiv_of_belowPreserved {roots : List Addr} {N : Addr}
    (hRoots : ∀ r ∈ roots, r < N) {v : Val} (hv : NoPtrVal v)
    {h h₁ h₂ : Heap} (hP₁ : BelowPreserved N h h₁) (hP₂ : BelowPreserved N h h₂) :
    ObsEquiv roots v h₁ v h₂ := by
  unfold ObsEquiv observe
  refine Prod.ext (denote_eq_of_noPtrVal hv h₁ h₂) ?_
  apply List.map_congr_left
  intro r hr
  obtain ⟨hl₁, hd₁⟩ := hP₁ r (hRoots r hr)
  obtain ⟨hl₂, hd₂⟩ := hP₂ r (hRoots r hr)
  rw [hl₁, hl₂, hd₁, hd₂]

/-- Boundary-isolated `OmniEval` refinement from a `RepIso`: when `cRef` executes an abstract
    initialization + update trace + exit query in an isolated region (`BelowPreserved h.nextAddr`)
    and `cOpt` executes the `RepIso`-encoded concrete trace + concrete query, `cOpt` refines `cRef`. -/
theorem refinesOn_of_repIso
    {A R Op QOp Out : Type}
    (I : RepIso A R)
    {stepA : Op → A → A} {stepR : Op → R → R}
    {queryA : QOp → A → Out} {queryR : QOp → R → Out}
    (hStep : StepSim I stepA stepR)
    (hQuery : QuerySim I queryA queryR)
    (initA : VarEnv → Heap → A)
    (traceOf : VarEnv → Heap → List Op)
    (exitQ : VarEnv → Heap → QOp)
    (outVal : Out → Val)
    (hNoPtr : ∀ out, NoPtrVal (outVal out))
    {progRef progOpt : ProgEnv}
    {Admitted : List Addr → VarEnv → Heap → Prop}
    {cRef cOpt : Code}
    (hAdm : ∀ roots env h, Admitted roots env h → I.validA (initA env h) ∧ ∀ r ∈ roots, r < h.nextAddr)
    (hSerRef : ExternSerial progRef)
    (hDetRef : ExternDet progRef)
    (hRef : SatisfiesOn progRef Admitted cRef fun env h v h' =>
      v = outVal (queryA (exitQ env h) ((traceOf env h).foldl (fun a op => stepA op a) (initA env h))) ∧
        BelowPreserved h.nextAddr h h')
    (hOpt : SatisfiesOn progOpt Admitted cOpt fun env h v h' =>
      v = outVal (queryR (exitQ env h) ((traceOf env h).foldl (fun r op => stepR op r) (I.encode (initA env h)))) ∧
        BelowPreserved h.nextAddr h h') :
    RefinesOn progRef progOpt Admitted cRef cOpt := by
  intro roots env h Q hAd hObs hEvalRef
  obtain ⟨hValid₀, hRoots⟩ := hAdm roots env h hAd
  have hBoth := OmniEval.conj hDetRef hEvalRef (hRef roots env h hAd)
  obtain ⟨vRef, hRef', hQRef, hvRef, hPresRef⟩ := OmniEval.nonempty hSerRef hBoth
  refine OmniEval.mono (hOpt roots env h hAd) ?_
  intro vOpt hOpt' ⟨hvOpt, hPresOpt⟩
  have hEqOut := QuerySim.after_foldl hStep hQuery (traceOf env h) (exitQ env h) hValid₀
  rw [hEqOut] at hvOpt
  have hValEq : vOpt = vRef := hvOpt.trans hvRef.symm
  subst hValEq
  rw [hvRef] at hQRef ⊢
  exact hObs _ hRef' _ hOpt'
    (obsEquiv_of_belowPreserved hRoots (hNoPtr _) hPresRef hPresOpt) hQRef

/-- Two-way observational equivalence (`EquivOn`) from a boundary-isolated `RepIso`. -/
theorem equivOn_of_repIso
    {A R Op QOp Out : Type}
    (I : RepIso A R)
    {stepA : Op → A → A} {stepR : Op → R → R}
    {queryA : QOp → A → Out} {queryR : QOp → R → Out}
    (hStep : StepSim I stepA stepR)
    (hQuery : QuerySim I queryA queryR)
    (initA : VarEnv → Heap → A)
    (traceOf : VarEnv → Heap → List Op)
    (exitQ : VarEnv → Heap → QOp)
    (outVal : Out → Val)
    (hNoPtr : ∀ out, NoPtrVal (outVal out))
    {progRef progOpt : ProgEnv}
    {Admitted : List Addr → VarEnv → Heap → Prop}
    {cRef cOpt : Code}
    (hAdm : ∀ roots env h, Admitted roots env h → I.validA (initA env h) ∧ ∀ r ∈ roots, r < h.nextAddr)
    (hSerRef : ExternSerial progRef) (hDetRef : ExternDet progRef)
    (hSerOpt : ExternSerial progOpt) (hDetOpt : ExternDet progOpt)
    (hRef : SatisfiesOn progRef Admitted cRef fun env h v h' =>
      v = outVal (queryA (exitQ env h) ((traceOf env h).foldl (fun a op => stepA op a) (initA env h))) ∧
        BelowPreserved h.nextAddr h h')
    (hOpt : SatisfiesOn progOpt Admitted cOpt fun env h v h' =>
      v = outVal (queryR (exitQ env h) ((traceOf env h).foldl (fun r op => stepR op r) (I.encode (initA env h)))) ∧
        BelowPreserved h.nextAddr h h') :
    EquivOn progRef progOpt Admitted cRef cOpt := by
  refine ⟨refinesOn_of_repIso I hStep hQuery initA traceOf exitQ outVal hNoPtr hAdm hSerRef hDetRef hRef hOpt, ?_⟩
  intro roots env h Q hAd hObs hEvalOpt
  obtain ⟨hValid₀, hRoots⟩ := hAdm roots env h hAd
  have hBoth := OmniEval.conj hDetOpt hEvalOpt (hOpt roots env h hAd)
  obtain ⟨vOpt, hOpt', hQOpt, hvOpt, hPresOpt⟩ := OmniEval.nonempty hSerOpt hBoth
  refine OmniEval.mono (hRef roots env h hAd) ?_
  intro vRef hRef' ⟨hvRef, hPresRef⟩
  have hEqOut := QuerySim.after_foldl hStep hQuery (traceOf env h) (exitQ env h) hValid₀
  rw [hEqOut] at hvOpt
  have hValEq : vRef = vOpt := hvRef.trans hvOpt.symm
  subst hValEq
  rw [hvRef] at hQOpt ⊢
  exact hObs _ hOpt' _ hRef'
    (obsEquiv_of_belowPreserved hRoots (hNoPtr _) hPresOpt hPresRef) hQOpt

def escapeRefCode : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 42) (.alloc 0 0 [] [(1, .i64)] (.ret 0))

def escapeBadCode : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 42) (.ret 1)

/-- `FALSE_GOAL` 1 (Escaping alias refutation): when an abstract heap cell `0` escapes as `.ptr 0`,
    replacing it directly by a concrete machine word `.word .i64 42` violates `RefinesOn`. -/
theorem aliased_escape_breaks_rep_iso :
    ¬ RefinesOn {} {} (fun roots env h => roots = [] ∧ env = [] ∧ h = {})
      escapeRefCode escapeBadCode := by
  intro hRefines
  have hEvalRef : OmniEval {} [] [] {} escapeRefCode
      (fun v h' => ∃ sc, denote h' v = some (.node 0 [] sc)) :=
    .letLit (.alloc (objVals := []) (scPairs := [(.i64, 42#64)]) (v := .ptr 0)
      (h' := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := layoutScalars [(.i64, 42#64)] })], nextAddr := 1 })
      rfl rfl rfl
      (.ret (v := .ptr 0) rfl rfl
        ⟨layoutScalars [(.i64, 42#64)], by simp [denote, denoteAux, denoteListAux, Heap.lookup?]⟩))
  have hObs : ObsClosed []
      (fun v h' => ∃ sc, denote h' v = some (.node 0 [] sc)) := by
    intro v₁ h₁ v₂ h₂ hEq ⟨sc, hQ⟩
    have hd : denote h₁ v₁ = denote h₂ v₂ := congrArg Prod.fst hEq
    exact ⟨sc, hd ▸ hQ⟩
  have hEvalBad := hRefines [] [] {} _ ⟨rfl, rfl, rfl⟩ hObs hEvalRef
  unfold escapeBadCode at hEvalBad
  cases hEvalBad with
  | letLit hk =>
    cases hk with
    | ret hx _ hQ =>
      simp only [VarEnv.bind, VarEnv.lookup?, evalLit, List.filter, List.find?] at hx
      cases hx
      obtain ⟨sc, hsc⟩ := hQ
      simp [denote, denoteAux] at hsc

/-! ## 4. Instantiation 1: Little-Endian Unboxed Scalar Buffer Refinement (`leBytesIso`) -/

/-- Serialize the low `k` bytes of `w : BitVec 64` in little-endian order. -/
def wordToLEBytes : Nat → BitVec 64 → List UInt8
  | 0, _ => []
  | k + 1, w => UInt8.ofNat (w.toNat % 256) :: wordToLEBytes k (w >>> 8)

/-- Reconstruct a 64-bit word from `List UInt8` in little-endian order. -/
def leBytesToWord : List UInt8 → BitVec 64
  | [] => 0#64
  | b :: bs => BitVec.ofNat 64 (b.toNat + 256 * (leBytesToWord bs).toNat)

theorem wordToLEBytes_length (k : Nat) (w : BitVec 64) :
    (wordToLEBytes k w).length = k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [wordToLEBytes, ih]

private theorem take_exact_append {α : Type} {xs ys : List α} {k : Nat} (h : xs.length = k) :
    (xs ++ ys).take k = xs := by
  subst h; exact List.take_left

private theorem drop_exact_append {α : Type} {xs ys : List α} {k : Nat} (h : xs.length = k) :
    (xs ++ ys).drop k = ys := by
  subst h; exact List.drop_left

private theorem take_add_append {α : Type} {xs ys : List α} {k m : Nat} (h : xs.length = k) :
    (xs ++ ys).take (k + m) = xs ++ ys.take m := by
  subst h
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem leBytesToWord_toNat_lt : ∀ (bs : List UInt8), (leBytesToWord bs).toNat < 2 ^ (8 * bs.length)
  | [] => by simp [leBytesToWord]
  | b :: bs => by
    have ih := leBytesToWord_toNat_lt bs
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hpow : 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have hlt : b.toNat + 256 * (leBytesToWord bs).toNat < 256 * 2 ^ (8 * bs.length) := by omega
    simp only [leBytesToWord, BitVec.toNat_ofNat, List.length_cons]
    by_cases hfit : 8 * (bs.length + 1) ≤ 64
    · have hle64 : 2 ^ (8 * (bs.length + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hfit
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt64 : (b.toNat + 256 * (leBytesToWord bs).toNat) % 2 ^ 64 < 2 ^ 64 :=
        Nat.mod_lt _ (by decide)
      have hle : 2 ^ 64 ≤ 2 ^ (8 * (bs.length + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

theorem leBytesToWord_wordToLEBytes (k : Nat) (hk : 8 * k ≤ 64) (w : BitVec 64) :
    (leBytesToWord (wordToLEBytes k w)).toNat = w.toNat % 2 ^ (8 * k) := by
  induction k generalizing w with
  | zero => simp [wordToLEBytes, leBytesToWord, Nat.mod_one]
  | succ k ih =>
    simp only [wordToLEBytes, leBytesToWord]
    have hk' : 8 * k ≤ 64 := by omega
    have ihw := ih hk' (w >>> 8)
    have hsh : (w >>> 8).toNat = w.toNat / 256 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hb : (UInt8.ofNat (w.toNat % 256)).toNat = w.toNat % 256 := by
      simp [UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]
    rw [hb, ihw, hsh]
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have hcomb : w.toNat % 256 + 256 * (w.toNat / 256 % 2 ^ (8 * k)) = w.toNat % (256 * 2 ^ (8 * k)) := by
      have h1 := Nat.div_add_mod (w.toNat % (256 * 2 ^ (8 * k))) 256
      have h2 : w.toNat % (256 * 2 ^ (8 * k)) % 256 = w.toNat % 256 :=
        Nat.mod_mod_of_dvd w.toNat (Nat.dvd_mul_right 256 _)
      have h3 : w.toNat % (256 * 2 ^ (8 * k)) / 256 = w.toNat / 256 % 2 ^ (8 * k) := by
        rw [Nat.mod_mul_right_div_self]
      omega
    rw [hcomb, ← hpow, BitVec.toNat_ofNat]
    have hle64 : 2 ^ (8 * (k + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    have hlt : w.toNat % 2 ^ (8 * (k + 1)) < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hle64
    exact Nat.mod_eq_of_lt hlt

/-- Multi-byte scalar types stored in flat little-endian `ByteArray`s (`s ≠ .i1`). -/
def isByteAlignedScalar (s : ScalarTy) : Bool :=
  match s with
  | .i1 => false
  | .i8 | .i16 | .i32 | .i64 | .usize => true

theorem byteSize_bits_eq (s : ScalarTy) (hs : isByteAlignedScalar s = true) :
    8 * s.byteSize = s.bits ∧ s.bits ≤ 64 ∧ 1 ≤ s.byteSize := by
  cases s <;> first | contradiction | decide

theorem clamp_toNat_eq_mod (s : ScalarTy) (w : BitVec 64) :
    (s.clamp w).toNat = w.toNat % 2 ^ s.bits := by
  cases s <;> simp only [ScalarTy.clamp, ScalarTy.mask64, ScalarTy.bits, BitVec.toNat_and]
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 1
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 8
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 16
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 32
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 64
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 64

theorem leBytes_word_roundtrip (s : ScalarTy) (hs : isByteAlignedScalar s = true)
    (w : BitVec 64) (hw : s.clamp w = w) :
    leBytesToWord (wordToLEBytes s.byteSize w) = w := by
  obtain ⟨h8, _, _⟩ := byteSize_bits_eq s hs
  apply BitVec.eq_of_toNat_eq
  rw [leBytesToWord_wordToLEBytes s.byteSize (by omega) w, h8]
  have hcl := clamp_toNat_eq_mod s w
  rw [hw] at hcl
  exact hcl.symm

/-- Encode a homogeneous scalar array `List (BitVec 64)` into a flat little-endian `List UInt8`. -/
def encodeScalarWords (s : ScalarTy) (ws : List (BitVec 64)) : List UInt8 :=
  ws.flatMap (wordToLEBytes s.byteSize)

/-- Decode `n` `s`-words from a flat little-endian `List UInt8`. -/
def decodeScalarWords (s : ScalarTy) : Nat → List UInt8 → List (BitVec 64)
  | 0, _ => []
  | n + 1, bs =>
    leBytesToWord (bs.take s.byteSize) :: decodeScalarWords s n (bs.drop s.byteSize)

theorem encodeScalarWords_length (s : ScalarTy) (ws : List (BitVec 64)) :
    (encodeScalarWords s ws).length = ws.length * s.byteSize := by
  induction ws with
  | nil => simp [encodeScalarWords]
  | cons w ws ih =>
    have hcons : encodeScalarWords s (w :: ws) = wordToLEBytes s.byteSize w ++ encodeScalarWords s ws := rfl
    rw [hcons, List.length_append, wordToLEBytes_length, ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem decodeScalarWords_encodeScalarWords (s : ScalarTy) (hs : isByteAlignedScalar s = true)
    (ws : List (BitVec 64)) (hClamped : ∀ w ∈ ws, s.clamp w = w) :
    decodeScalarWords s ws.length (encodeScalarWords s ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hcons : encodeScalarWords s (w :: ws) = wordToLEBytes s.byteSize w ++ encodeScalarWords s ws := rfl
    rw [List.length_cons, hcons, decodeScalarWords,
      take_exact_append (wordToLEBytes_length s.byteSize w),
      drop_exact_append (wordToLEBytes_length s.byteSize w),
      leBytes_word_roundtrip s hs w (hClamped w (.head _)),
      ih (fun x hx => hClamped x (.tail _ hx))]

/-- `RepIso` between an `n`-element clamped scalar array `List (BitVec 64)` and its flat
    `n * s.byteSize`-byte little-endian buffer `List UInt8`. -/
def leBytesIso (s : ScalarTy) (n : Nat) (hs : isByteAlignedScalar s = true) :
    RepIso (List (BitVec 64)) (List UInt8) where
  validA ws := ws.length = n ∧ ∀ w ∈ ws, s.clamp w = w
  validR bs := bs.length = n * s.byteSize
  encode := encodeScalarWords s
  decode := decodeScalarWords s n
  encode_valid ws h := by rw [encodeScalarWords_length, h.1]
  left_inv ws h := by
    rw [← h.1]
    exact decodeScalarWords_encodeScalarWords s hs ws h.2

/-- Concrete word read at element index `i` from a flat little-endian `List UInt8`. -/
def leBytesGet (s : ScalarTy) (bs : List UInt8) (i : Nat) : BitVec 64 :=
  leBytesToWord ((bs.drop (i * s.byteSize)).take s.byteSize)

/-- Concrete word write at element index `i` into a flat little-endian `List UInt8`. -/
def leBytesSet (s : ScalarTy) (bs : List UInt8) (i : Nat) (v : BitVec 64) : List UInt8 :=
  if (i + 1) * s.byteSize ≤ bs.length then
    bs.take (i * s.byteSize) ++ wordToLEBytes s.byteSize (s.clamp v) ++ bs.drop ((i + 1) * s.byteSize)
  else bs

private theorem leBytesGet_encode (s : ScalarTy) (hs : isByteAlignedScalar s = true) :
    ∀ (ws : List (BitVec 64)), (∀ w ∈ ws, s.clamp w = w) → ∀ i < ws.length,
      leBytesGet s (encodeScalarWords s ws) i = ws.getD i 0#64
  | [], _, i, hi => by simp at hi
  | w :: ws, hcl, 0, _ => by
    have hcons : encodeScalarWords s (w :: ws) = wordToLEBytes s.byteSize w ++ encodeScalarWords s ws := rfl
    rw [leBytesGet, Nat.zero_mul, List.drop_zero, hcons,
      take_exact_append (wordToLEBytes_length s.byteSize w),
      leBytes_word_roundtrip s hs w (hcl w (.head _)), List.getD_cons_zero]
  | w :: ws, hcl, i + 1, hi => by
    have hcons : encodeScalarWords s (w :: ws) = wordToLEBytes s.byteSize w ++ encodeScalarWords s ws := rfl
    have hi' : i < ws.length := by simp at hi; omega
    have hmul : (i + 1) * s.byteSize = s.byteSize + i * s.byteSize := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [leBytesGet, hcons, hmul, ← List.drop_drop,
      drop_exact_append (wordToLEBytes_length s.byteSize w), List.getD_cons_succ]
    exact leBytesGet_encode s hs ws (fun x hx => hcl x (.tail _ hx)) i hi'

theorem leBytes_get_sim (s : ScalarTy) (n : Nat) (hs : isByteAlignedScalar s = true) :
    QuerySim (leBytesIso s n hs)
      (fun i ws => if i < ws.length then ws.getD i 0#64 else 0#64)
      (fun i bs => if i < n then leBytesGet s bs i else 0#64) := by
  intro i ws ⟨hlen, hcl⟩
  subst hlen
  by_cases hi : i < ws.length
  · simp only [hi, ↓reduceIte, leBytesIso]
    exact leBytesGet_encode s hs ws hcl i hi
  · simp [hi]

private theorem leBytesSet_encode (s : ScalarTy) (hs : isByteAlignedScalar s = true) (v : BitVec 64) :
    ∀ (ws : List (BitVec 64)) (i : Nat),
      leBytesSet s (encodeScalarWords s ws) i v = encodeScalarWords s (ws.set i (s.clamp v))
  | [], i => by
    simp only [leBytesSet, encodeScalarWords, List.flatMap_nil, List.length_nil, List.set_nil]
    obtain ⟨_, _, hpos⟩ := byteSize_bits_eq s hs
    have hgt : 1 ≤ (i + 1) * s.byteSize := Nat.mul_pos (Nat.succ_pos i) hpos
    have hnot : ¬ (i + 1) * s.byteSize ≤ 0 := by omega
    simp [hnot]
  | w :: ws, 0 => by
    have hcons : encodeScalarWords s (w :: ws) = wordToLEBytes s.byteSize w ++ encodeScalarWords s ws := rfl
    have hcons' : encodeScalarWords s (s.clamp v :: ws) =
        wordToLEBytes s.byteSize (s.clamp v) ++ encodeScalarWords s ws := rfl
    rw [List.set_cons_zero, hcons', leBytesSet, encodeScalarWords_length, List.length_cons]
    have hfit : (0 + 1) * s.byteSize ≤ (ws.length + 1) * s.byteSize :=
      Nat.mul_le_mul_right s.byteSize (Nat.succ_le_succ (Nat.zero_le _))
    rw [ite_eq_left hfit]
    simp only [Nat.zero_mul, List.take_zero, List.nil_append, Nat.zero_add,
      Nat.one_mul, hcons, drop_exact_append (wordToLEBytes_length s.byteSize w)]
  | w :: ws, i + 1 => by
    have hcons : encodeScalarWords s (w :: ws) = wordToLEBytes s.byteSize w ++ encodeScalarWords s ws := rfl
    have hcons' : encodeScalarWords s (w :: ws.set i (s.clamp v)) =
        wordToLEBytes s.byteSize w ++ encodeScalarWords s (ws.set i (s.clamp v)) := rfl
    have ih := leBytesSet_encode s hs v ws i
    rw [List.set_cons_succ, hcons', leBytesSet, encodeScalarWords_length, List.length_cons]
    rw [leBytesSet, encodeScalarWords_length] at ih
    by_cases hfit : (i + 1) * s.byteSize ≤ ws.length * s.byteSize
    · have hfit' : (i + 1 + 1) * s.byteSize ≤ (ws.length + 1) * s.byteSize := by
        rw [Nat.add_mul (i + 1) 1, Nat.add_mul ws.length 1, Nat.one_mul]
        exact Nat.add_le_add_right hfit s.byteSize
      rw [ite_eq_left hfit] at ih
      rw [ite_eq_left hfit']
      have hmul1 : (i + 1) * s.byteSize = s.byteSize + i * s.byteSize := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hmul2 : (i + 1 + 1) * s.byteSize = s.byteSize + (i + 1) * s.byteSize := by
        rw [Nat.add_mul (i + 1) 1, Nat.one_mul, Nat.add_comm]
      rw [hcons, hmul1, take_add_append (wordToLEBytes_length s.byteSize w),
        hmul2, ← List.drop_drop, drop_exact_append (wordToLEBytes_length s.byteSize w),
        List.append_assoc, List.append_assoc, ← List.append_assoc ((encodeScalarWords s ws).take _), ih]
    · have hfit' : ¬ (i + 1 + 1) * s.byteSize ≤ (ws.length + 1) * s.byteSize := by
        rw [Nat.add_mul (i + 1) 1, Nat.add_mul ws.length 1, Nat.one_mul]
        intro hle
        exact hfit (Nat.le_of_add_le_add_right hle)
      rw [ite_eq_right hfit] at ih
      rw [ite_eq_right hfit', hcons, ih]

theorem leBytes_set_sim (s : ScalarTy) (n : Nat) (hs : isByteAlignedScalar s = true) :
    StepSim (leBytesIso s n hs)
      (fun (p : Nat × BitVec 64) ws => ws.set p.1 (s.clamp p.2))
      (fun (p : Nat × BitVec 64) bs => leBytesSet s bs p.1 p.2) := by
  rintro ⟨i, v⟩ ws ⟨hlen, hcl⟩
  have hcl_v : s.clamp (s.clamp v) = s.clamp v := by
    apply BitVec.eq_of_toNat_eq
    rw [clamp_toNat_eq_mod, clamp_toNat_eq_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]
  refine ⟨⟨by rw [List.length_set, hlen], fun w hw => ?_⟩, leBytesSet_encode s hs v ws i⟩
  rcases List.mem_or_eq_of_mem_set hw with hmem | rfl
  · exact hcl w hmem
  · exact hcl_v

/-! ## 5. Instantiation 2: Finite-Domain Register Bit-Packing (`bitpackIso`) & 8-Input Bit-Sliced CSA -/

/-- Mask of the lowest `b` bits of a 64-bit word (`2^b - 1`). -/
def laneMask64 (b : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (2 ^ b - 1)

/-- Extract `b`-bit unsigned value at lane `i` (`w >>> (i * b) &&& (2^b - 1)`). -/
def bitpackGet (b : Nat) (w : BitVec 64) (i : Nat) : Nat :=
  ((w >>> (i * b)) &&& laneMask64 b).toNat

/-- Update `b`-bit lane `i` in `w` to `v % 2^b`. -/
def bitpackSet (b : Nat) (w : BitVec 64) (i v : Nat) : BitVec 64 :=
  let m := laneMask64 b
  let clear := ~~~(m <<< (i * b))
  let field := ((BitVec.ofNat 64 v) &&& m) <<< (i * b)
  (w &&& clear) ||| field

/-- Pack a list of `b`-bit lanes `xs` into a 64-bit machine word (`xs[i]` at bit offset `i * b`). -/
def bitpackEncode (b : Nat) (xs : List Nat) : BitVec 64 :=
  (List.range xs.length).foldl (fun acc i => bitpackSet b acc i (xs.getD i 0)) 0#64

/-- Unpack `n` `b`-bit lanes from a 64-bit machine word. -/
def bitpackDecode (n b : Nat) (w : BitVec 64) : List Nat :=
  (List.range n).map (bitpackGet b w)

private theorem getLsbD_laneMask64 (b : Nat) (hb : b ≤ 64) (k : Nat) :
    (laneMask64 b).getLsbD k = decide (k < b) := by
  unfold laneMask64
  by_cases hk64 : k < 64
  · rw [BitVec.getLsbD_ofNat]
    simp only [hk64, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    exact (decide_eq_false (by omega)).symm

private theorem getLsbD_bitpackSet (b : Nat) (hb : b ≤ 64) (w : BitVec 64)
    (i v k : Nat) (_hFit : (i + 1) * b ≤ 64) :
    (bitpackSet b w i v).getLsbD k =
      if i * b ≤ k ∧ k < (i + 1) * b then (BitVec.ofNat 64 v).getLsbD (k - i * b)
      else w.getLsbD k := by
  by_cases hk64 : k < 64
  · unfold bitpackSet
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk64, decide_true,
      Bool.true_and, BitVec.getLsbD_shiftLeft]
    by_cases hlo : k < i * b
    · have hnot : ¬ (i * b ≤ k ∧ k < (i + 1) * b) := by omega
      simp [hlo, hnot]
    · have hge : i * b ≤ k := by omega
      rw [getLsbD_laneMask64 b hb (k - i * b)]
      by_cases hhi : k < (i + 1) * b
      · have hsub : k - i * b < b := by rw [Nat.add_mul, Nat.one_mul] at hhi; omega
        simp [hlo, hge, hhi, hsub]
      · have hnsub : ¬ (k - i * b < b) := by rw [Nat.add_mul, Nat.one_mul] at hhi; omega
        simp [hlo, hge, hhi, hnsub]
  · have hge : 64 ≤ k := by omega
    rw [BitVec.getLsbD_of_ge (bitpackSet b w i v) k hge, BitVec.getLsbD_of_ge w k hge]
    have hnot : ¬ (i * b ≤ k ∧ k < (i + 1) * b) := by omega
    simp [hnot]

theorem bitpackGet_eq_of_same_window (b : Nat) (hb : b ≤ 64) (w₁ w₂ : BitVec 64) (i : Nat)
    (_hFit : (i + 1) * b ≤ 64)
    (hBits : ∀ r < b, w₁.getLsbD (i * b + r) = w₂.getLsbD (i * b + r)) :
    bitpackGet b w₁ i = bitpackGet b w₂ i := by
  unfold bitpackGet
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_laneMask64 b hb k]
  by_cases hkb : k < b
  · simp only [hkb, decide_true, Bool.and_true]
    exact hBits k hkb
  · simp [hkb]

theorem bitpackGet_bitpackSet_self (b : Nat) (hb : b ≤ 64) (w : BitVec 64) (i v : Nat)
    (hFit : (i + 1) * b ≤ 64) (hv : v < 2 ^ b) :
    bitpackGet b (bitpackSet b w i v) i = v := by
  unfold bitpackGet
  have hEq : ((bitpackSet b w i v) >>> (i * b)) &&& laneMask64 b = BitVec.ofNat 64 v := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_laneMask64 b hb k]
    by_cases hkb : k < b
    · have hwin : i * b ≤ i * b + k ∧ i * b + k < (i + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [getLsbD_bitpackSet b hb w i v (i * b + k) hFit]
      simp [hkb, hwin, Nat.add_sub_cancel_left]
    · simp only [hkb, decide_false, Bool.and_false]
      rw [BitVec.getLsbD_ofNat]
      simp only [hk, decide_true, Bool.true_and]
      have hpow : 2 ^ b ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv hpow)).symm
  rw [hEq, BitVec.toNat_ofNat]
  have hle64 : 2 ^ b ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hb
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv hle64)

theorem bitpackGet_bitpackSet_ne (b : Nat) (hb : b ≤ 64) (w : BitVec 64) (i j v : Nat)
    (hij : i ≠ j) (hFitI : (i + 1) * b ≤ 64) (hFitJ : (j + 1) * b ≤ 64) :
    bitpackGet b (bitpackSet b w i v) j = bitpackGet b w j := by
  apply bitpackGet_eq_of_same_window b hb _ _ j hFitJ
  intro r hr
  rw [getLsbD_bitpackSet b hb w i v (j * b + r) hFitI]
  have hDisj : ¬ (i * b ≤ j * b + r ∧ j * b + r < (i + 1) * b) := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have : (i + 1) * b ≤ j * b := Nat.mul_le_mul_right b hlt
      omega
    · have : (j + 1) * b ≤ i * b := Nat.mul_le_mul_right b hgt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  simp [hDisj]

private theorem foldl_bitpackSet_get (b : Nat) (hb : b ≤ 64) (xs : List Nat)
    (hFit : xs.length * b ≤ 64) (hBound : ∀ x ∈ xs, x < 2 ^ b) :
    ∀ (m : Nat), m ≤ xs.length → ∀ (j : Nat), j < m →
      bitpackGet b ((List.range m).foldl (fun acc i => bitpackSet b acc i (xs.getD i 0)) 0#64) j =
        xs.getD j 0 := by
  intro m hm
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hFitM : (m + 1) * b ≤ 64 := by
      have : (m + 1) * b ≤ xs.length * b := Nat.mul_le_mul_right b hm
      omega
    by_cases hjm : j = m
    · subst hjm
      have hmem : xs.getD j 0 < 2 ^ b := by
        have hlt : j < xs.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hBound _ (List.getElem_mem _)
      exact bitpackGet_bitpackSet_self b hb _ j _ hFitM hmem
    · have hlt : j < m := by omega
      have hFitJ : (j + 1) * b ≤ 64 := by
        have : (j + 1) * b ≤ (m + 1) * b := Nat.mul_le_mul_right b (by omega)
        omega
      rw [bitpackGet_bitpackSet_ne b hb _ m j _ (Ne.symm hjm) hFitM hFitJ]
      exact ih (by omega) j hlt

theorem bitpackDecode_bitpackEncode (n b : Nat) (hb : b ≤ 64) (hFit : n * b ≤ 64)
    (xs : List Nat) (hlen : xs.length = n) (hBound : ∀ x ∈ xs, x < 2 ^ b) :
    bitpackDecode n b (bitpackEncode b xs) = xs := by
  subst hlen
  unfold bitpackDecode bitpackEncode
  apply List.ext_getElem
  · simp
  · intro j h1 _
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range]
    have hget := foldl_bitpackSet_get b hb xs hFit hBound xs.length (Nat.le_refl _) j h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hget
    exact hget

/-- `RepIso` packing an `n`-element finite-domain array (`x < 2^b`, `n * b ≤ 64`) into a single `BitVec 64` word! -/
def bitpackIso (n b : Nat) (hb : b ≤ 64) (hFit : n * b ≤ 64) :
    RepIso (List Nat) (BitVec 64) where
  validA xs := xs.length = n ∧ ∀ x ∈ xs, x < 2 ^ b
  validR _ := True
  encode := bitpackEncode b
  decode := bitpackDecode n b
  encode_valid _ _ := trivial
  left_inv xs h := bitpackDecode_bitpackEncode n b hb hFit xs h.1 h.2

theorem bitpack_get_sim (n b : Nat) (hb : b ≤ 64) (hFit : n * b ≤ 64) :
    QuerySim (bitpackIso n b hb hFit)
      (fun i xs => if i < xs.length then xs.getD i 0 else 0)
      (fun i w => if i < n then bitpackGet b w i else 0) := by
  intro i xs ⟨hlen, hBound⟩
  subst hlen
  by_cases hi : i < xs.length
  · simp only [hi, ↓reduceIte, bitpackIso, bitpackEncode]
    exact foldl_bitpackSet_get b hb xs hFit hBound xs.length (Nat.le_refl _) i hi
  · simp [hi]

private theorem bitpackEncode_high_zero (b : Nat) (hb : b ≤ 64) (ys : List Nat)
    (hFitY : ys.length * b ≤ 64) :
    ∀ (m : Nat), m ≤ ys.length → ∀ k, ys.length * b ≤ k →
      ((List.range m).foldl (fun acc j => bitpackSet b acc j (ys.getD j 0)) 0#64).getLsbD k = false := by
  intro m hm
  induction m with
  | zero => intro _ _; simp
  | succ m ihm =>
    intro k hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hFitM : (m + 1) * b ≤ 64 := by
      have : (m + 1) * b ≤ ys.length * b := Nat.mul_le_mul_right b hm
      omega
    rw [getLsbD_bitpackSet b hb _ m _ k hFitM]
    have hOut : ¬ (m * b ≤ k ∧ k < (m + 1) * b) := by
      have : (m + 1) * b ≤ ys.length * b := Nat.mul_le_mul_right b hm
      omega
    rw [ite_eq_right hOut]
    exact ihm (by omega) k hk

theorem bitpack_set_sim (n b : Nat) (hb : b ≤ 64) (hFit : n * b ≤ 64) :
    StepSim (bitpackIso n b hb hFit)
      (fun (p : Nat × Nat) xs => xs.set p.1 (p.2 % 2 ^ b))
      (fun (p : Nat × Nat) w => if p.1 < n then bitpackSet b w p.1 (p.2 % 2 ^ b) else w) := by
  rintro ⟨i, v⟩ xs ⟨hlen, hBound⟩
  have hvlt : v % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
  have hValid' : (xs.set i (v % 2 ^ b)).length = n ∧ ∀ x ∈ xs.set i (v % 2 ^ b), x < 2 ^ b := by
    refine ⟨by rw [List.length_set, hlen], fun x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with hmem | rfl
    · exact hBound x hmem
    · exact hvlt
  refine ⟨hValid', ?_⟩
  subst hlen
  dsimp only [bitpackIso]
  by_cases hi : i < xs.length
  · rw [ite_eq_left hi]
    have hLaneBits : ∀ (w₁ w₂ : BitVec 64) (j : Nat), (j + 1) * b ≤ 64 →
        bitpackGet b w₁ j = bitpackGet b w₂ j →
        ∀ r < b, w₁.getLsbD (j * b + r) = w₂.getLsbD (j * b + r) := by
      intro w₁ w₂ j _ hEqG r hr
      unfold bitpackGet at hEqG
      have hBvEq : (w₁ >>> (j * b)) &&& laneMask64 b = (w₂ >>> (j * b)) &&& laneMask64 b :=
        BitVec.eq_of_toNat_eq hEqG
      have hBit := congrArg (fun u => u.getLsbD r) hBvEq
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_laneMask64 b hb r,
        hr, decide_true, Bool.and_true] at hBit
      exact hBit
    apply BitVec.eq_of_getLsbD_eq
    intro k _
    by_cases hIn : k < xs.length * b
    · have hb_pos : 0 < b := by
        cases b with
        | zero => simp at hIn
        | succ b' => exact Nat.succ_pos b'
      let j := k / b
      let r := k % b
      have hk_eq : k = j * b + r := by
        have hdm := (Nat.div_add_mod k b).symm
        rwa [Nat.mul_comm] at hdm
      have hr : r < b := Nat.mod_lt k hb_pos
      have hj : j < xs.length := (Nat.div_lt_iff_lt_mul hb_pos).mpr hIn
      have hFitJ : (j + 1) * b ≤ 64 := by
        have : (j + 1) * b ≤ xs.length * b := Nat.mul_le_mul_right b (by omega); omega
      have hFitI : (i + 1) * b ≤ 64 := by
        have : (i + 1) * b ≤ xs.length * b := Nat.mul_le_mul_right b (by omega); omega
      rw [hk_eq]
      apply hLaneBits _ _ j hFitJ _ r hr
      have hRhs : bitpackGet b (bitpackEncode b (xs.set i (v % 2 ^ b))) j =
          (xs.set i (v % 2 ^ b)).getD j 0 :=
        foldl_bitpackSet_get b hb (xs.set i (v % 2 ^ b)) (by rw [List.length_set]; exact hFit)
          hValid'.2 (xs.set i (v % 2 ^ b)).length (Nat.le_refl _) j (by rw [List.length_set]; exact hj)
      rw [hRhs]
      by_cases hij : i = j
      · rw [← hij, bitpackGet_bitpackSet_self b hb _ i _ hFitI hvlt]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
      · rw [bitpackGet_bitpackSet_ne b hb _ i j _ hij hFitI hFitJ]
        have hLhs := foldl_bitpackSet_get b hb xs hFit hBound xs.length (Nat.le_refl _) j hj
        unfold bitpackEncode
        rw [hLhs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_set_ne hij]
    · have hGe : xs.length * b ≤ k := by omega
      have hFitI : (i + 1) * b ≤ 64 := by
        have : (i + 1) * b ≤ xs.length * b := Nat.mul_le_mul_right b (by omega); omega
      rw [getLsbD_bitpackSet b hb _ i _ k hFitI]
      have hOut : ¬ (i * b ≤ k ∧ k < (i + 1) * b) := by
        have : (i + 1) * b ≤ xs.length * b := Nat.mul_le_mul_right b (by omega); omega
      rw [ite_eq_right hOut]
      unfold bitpackEncode
      rw [bitpackEncode_high_zero b hb xs hFit xs.length (Nat.le_refl _) k hGe,
        bitpackEncode_high_zero b hb (xs.set i (v % 2 ^ b)) (by rw [List.length_set]; exact hFit)
          (xs.set i (v % 2 ^ b)).length (Nat.le_refl _) k (by rw [List.length_set]; exact hGe)]
  · rw [ite_eq_right hi]
    have hge : xs.length ≤ i := by omega
    rw [List.set_eq_of_length_le hge]

/-- `FALSE_GOAL` 2 (Unmasked bitpack write refutation): omitting the clear-mask `w &&& ~~~(m <<< (i * b))`
    ORs new bits into stale in-lane bits instead of overwriting (`1 ||| 0 = 1 ≠ 0`), while omitting the
    value-mask `& m` spills overflow bits into neighboring lanes (`bitpack_overflow_write_corrupts_neighbor`). -/
theorem bitpack_unmasked_write_corrupts_neighbor :
    let badSet (b : Nat) (w : BitVec 64) (i v : Nat) : BitVec 64 :=
      w ||| (((BitVec.ofNat 64 v) &&& laneMask64 b) <<< (i * b))
    bitpackGet 1 (badSet 1 1#64 0 0) 0 ≠ 0 := by
  decide

/-- `FALSE_GOAL` 2b (Unclamped bitpack write spills into neighbor lane): omitting `(BitVec.ofNat 64 v) &&& laneMask64 b`
    allows an out-of-range value `v = 2` written at lane `0` (`b = 1`) to corrupt neighbor lane `1`. -/
theorem bitpack_overflow_write_corrupts_neighbor :
    let unmaskedValSet (b : Nat) (w : BitVec 64) (i v : Nat) : BitVec 64 :=
      (w &&& ~~~(laneMask64 b <<< (i * b))) ||| ((BitVec.ofNat 64 v) <<< (i * b))
    bitpackGet 1 (unmaskedValSet 1 0#64 0 2) 1 ≠ 0 := by
  decide

/-! ## 6. Pure-Kernel (`0 bv_decide`) 64-Lane 8-Input Bit-Sliced Carry-Save Adder & Threshold Synthesis -/

/-- 64-lane bitwise half-adder: `(sum, carry) = (a ^^^ b, a &&& b)` (2 bitwise ops). -/
def halfAdder64 (a b : BitVec 64) : BitVec 64 × BitVec 64 :=
  (a ^^^ b, a &&& b)

/-- 64-lane bitwise full-adder: `(sum, carry) = (a ^^^ b ^^^ c, (a &&& b) ||| ((a ^^^ b) &&& c))` (5 bitwise ops). -/
def fullAdder64 (a b c : BitVec 64) : BitVec 64 × BitVec 64 :=
  let ab := a ^^^ b
  (ab ^^^ c, (a &&& b) ||| (ab &&& c))

/-- 64-lane 8-input 4-plane Carry-Save Adder tree computing 64 4-bit sums `(s₀, s₁, s₂, s₃)` in 26 bitwise ops
    (4 full-adders × 5 ops + 3 half-adders × 2 ops = 26 ops across 64 lanes, `< 0.41` ops/lane). -/
def bitSlicedSum8 (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let (u₀, c₀) := fullAdder64 p₀ p₁ p₂
  let (u₁, c₁) := fullAdder64 p₃ p₄ p₅
  let (u₂, c₂) := halfAdder64 p₆ p₇
  let (s₀, d₀) := fullAdder64 u₀ u₁ u₂
  let (v₁, e₁) := fullAdder64 c₀ c₁ c₂
  let (s₁, e₂) := halfAdder64 v₁ d₀
  let (s₂, s₃) := halfAdder64 e₁ e₂
  (s₀, s₁, s₂, s₃)

/-- Extract the 4-bit unsigned integer at lane `i` from a 4-plane bit-sliced sum `(s₀, s₁, s₂, s₃)`. -/
def plane4At (s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (i : Nat) : Nat :=
  let (s₀, s₁, s₂, s₃) := s
  (if s₀.getLsbD i then 1 else 0) +
  2 * (if s₁.getLsbD i then 1 else 0) +
  4 * (if s₂.getLsbD i then 1 else 0) +
  8 * (if s₃.getLsbD i then 1 else 0)

/-- Exact integer sum of 8 Boolean bitplanes at lane `i`. -/
def boolBit (b : Bool) : Nat := if b then 1 else 0

def exactSum8At (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : BitVec 64) (i : Nat) : Nat :=
  boolBit (p₀.getLsbD i) + boolBit (p₁.getLsbD i) + boolBit (p₂.getLsbD i) + boolBit (p₃.getLsbD i) +
  boolBit (p₄.getLsbD i) + boolBit (p₅.getLsbD i) + boolBit (p₆.getLsbD i) + boolBit (p₇.getLsbD i)

private def csa8Bool (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) : Bool × Bool × Bool × Bool :=
  let ab0 := xor b₀ b₁
  let u₀ := xor ab0 b₂
  let c₀ := (b₀ && b₁) || (ab0 && b₂)
  let ab1 := xor b₃ b₄
  let u₁ := xor ab1 b₅
  let c₁ := (b₃ && b₄) || (ab1 && b₅)
  let u₂ := xor b₆ b₇
  let c₂ := b₆ && b₇
  let u01 := xor u₀ u₁
  let s₀ := xor u01 u₂
  let d₀ := (u₀ && u₁) || (u01 && u₂)
  let c01 := xor c₀ c₁
  let v₁ := xor c01 c₂
  let e₁ := (c₀ && c₁) || (c01 && c₂)
  let s₁ := xor v₁ d₀
  let e₂ := v₁ && d₀
  let s₂ := xor e₁ e₂
  let s₃ := e₁ && e₂
  (s₀, s₁, s₂, s₃)

private theorem csa8Bool_eq (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) :
    let (s₀, s₁, s₂, s₃) := csa8Bool b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇
    (if s₀ then 1 else 0) + 2 * (if s₁ then 1 else 0) + 4 * (if s₂ then 1 else 0) + 8 * (if s₃ then 1 else 0) =
      boolBit b₀ + boolBit b₁ + boolBit b₂ + boolBit b₃ +
      boolBit b₄ + boolBit b₅ + boolBit b₆ + boolBit b₇ := by
  cases b₀ <;> cases b₁ <;>
    cases b₂ <;> cases b₃ <;>
    cases b₄ <;> cases b₅ <;>
    cases b₆ <;> cases b₇ <;> rfl

/-- Pure-kernel (`0 bv_decide`) lane soundness of the 64-way 8-input Carry-Save Adder tree! -/
theorem bitSlicedSum8_lane_eq (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : BitVec 64) (i : Nat) (_hi : i < 64) :
    plane4At (bitSlicedSum8 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇) i =
      exactSum8At p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ i := by
  unfold plane4At bitSlicedSum8 fullAdder64 halfAdder64 exactSum8At
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and]
  exact csa8Bool_eq (p₀.getLsbD i) (p₁.getLsbD i) (p₂.getLsbD i) (p₃.getLsbD i)
    (p₄.getLsbD i) (p₅.getLsbD i) (p₆.getLsbD i) (p₇.getLsbD i)

/-- 64-lane predicate mask for `sum == 2` (`~~~s₃ &&& ~~~s₂ &&& s₁ &&& ~~~s₀`). -/
def eq2Mask64 (s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) : BitVec 64 :=
  let (s₀, s₁, s₂, s₃) := s
  (~~~s₃) &&& (~~~s₂) &&& s₁ &&& (~~~s₀)

/-- 64-lane predicate mask for `sum == 3` (`~~~s₃ &&& ~~~s₂ &&& s₁ &&& s₀`). -/
def eq3Mask64 (s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) : BitVec 64 :=
  let (s₀, s₁, s₂, s₃) := s
  (~~~s₃) &&& (~~~s₂) &&& s₁ &&& s₀

/-- 64-lane cellular transition mask (`sum == 3 || (sum == 2 && center)` in 6 bitwise ops after `bitSlicedSum8`
    — 2 bitwise `~~~`, 3 bitwise `&&&`, and 1 bitwise `|||`, for 32 total ops across 64 lanes = 0.5 ops/lane —
    factored as `(~~~s₃) &&& (~~~s₂) &&& s₁ &&& (s₀ ||| center)`). -/
def lifeStepMask64 (center : BitVec 64) (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : BitVec 64) : BitVec 64 :=
  let (s₀, s₁, s₂, s₃) := bitSlicedSum8 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇
  (~~~s₃) &&& (~~~s₂) &&& s₁ &&& (s₀ ||| center)

private theorem plane4_eq2_bool (b₀ b₁ b₂ b₃ : Bool) :
    ((!b₃) && (!b₂) && b₁ && (!b₀)) =
      decide ((if b₀ then 1 else 0) + 2 * (if b₁ then 1 else 0) +
              4 * (if b₂ then 1 else 0) + 8 * (if b₃ then 1 else 0) = 2) := by
  cases b₀ <;> cases b₁ <;>
    cases b₂ <;> cases b₃ <;> rfl

private theorem plane4_eq3_bool (b₀ b₁ b₂ b₃ : Bool) :
    ((!b₃) && (!b₂) && b₁ && b₀) =
      decide ((if b₀ then 1 else 0) + 2 * (if b₁ then 1 else 0) +
              4 * (if b₂ then 1 else 0) + 8 * (if b₃ then 1 else 0) = 3) := by
  cases b₀ <;> cases b₁ <;>
    cases b₂ <;> cases b₃ <;> rfl

private theorem plane4_life_bool (c b₀ b₁ b₂ b₃ : Bool) :
    ((!b₃) && (!b₂) && b₁ && (b₀ || c)) =
      let s := (if b₀ then 1 else 0) + 2 * (if b₁ then 1 else 0) +
               4 * (if b₂ then 1 else 0) + 8 * (if b₃ then 1 else 0)
      (decide (s = 3) || (decide (s = 2) && c)) := by
  cases c <;> cases b₀ <;>
    cases b₁ <;> cases b₂ <;>
    cases b₃ <;> rfl

theorem eq2Mask64_lane_eq (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : BitVec 64) (i : Nat) (hi : i < 64) :
    (eq2Mask64 (bitSlicedSum8 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇)).getLsbD i =
      decide (exactSum8At p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ i = 2) := by
  rw [← bitSlicedSum8_lane_eq p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ i hi]
  unfold eq2Mask64 plane4At
  rcases bitSlicedSum8 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ with ⟨s₀, s₁, s₂, s₃⟩
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
  exact plane4_eq2_bool (s₀.getLsbD i) (s₁.getLsbD i) (s₂.getLsbD i) (s₃.getLsbD i)

theorem eq3Mask64_lane_eq (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : BitVec 64) (i : Nat) (hi : i < 64) :
    (eq3Mask64 (bitSlicedSum8 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇)).getLsbD i =
      decide (exactSum8At p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ i = 3) := by
  rw [← bitSlicedSum8_lane_eq p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ i hi]
  unfold eq3Mask64 plane4At
  rcases bitSlicedSum8 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ with ⟨s₀, s₁, s₂, s₃⟩
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
  exact plane4_eq3_bool (s₀.getLsbD i) (s₁.getLsbD i) (s₂.getLsbD i) (s₃.getLsbD i)

/-- Pure-kernel (`0 bv_decide`) 64-lane cellular transition theorem: 32 total bitwise ops (0.5 ops/lane) evaluate
    `sum == 3 || (sum == 2 && center)` simultaneously across all 64 bit positions! -/
theorem lifeStepMask64_lane_eq (center p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : BitVec 64) (i : Nat) (hi : i < 64) :
    (lifeStepMask64 center p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇).getLsbD i =
      (decide (exactSum8At p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ i = 3) ||
        (decide (exactSum8At p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ i = 2) && center.getLsbD i)) := by
  rw [← bitSlicedSum8_lane_eq p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ i hi]
  unfold lifeStepMask64 plane4At
  rcases bitSlicedSum8 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ with ⟨s₀, s₁, s₂, s₃⟩
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true]
  exact plane4_life_bool (center.getLsbD i) (s₀.getLsbD i) (s₁.getLsbD i) (s₂.getLsbD i) (s₃.getLsbD i)

/-- `FALSE_GOAL` 3 (3-plane mod-8 overflow refutation): dropping the 4th carry bitplane `s₃` causes
    all-ones (`8` active neighbors) to wrap to `(s₀, s₁, s₂) = (0, 0, 0)`, colliding with `0` active neighbors! -/
theorem threePlane_sum8_collides_zero_and_eight :
    let (s₀_zero, s₁_zero, s₂_zero, _) := bitSlicedSum8 0 0 0 0 0 0 0 0
    let (s₀_eight, s₁_eight, s₂_eight, s₃_eight) :=
      bitSlicedSum8 (BitVec.allOnes 64) (BitVec.allOnes 64) (BitVec.allOnes 64) (BitVec.allOnes 64)
                    (BitVec.allOnes 64) (BitVec.allOnes 64) (BitVec.allOnes 64) (BitVec.allOnes 64)
    (s₀_eight, s₁_eight, s₂_eight) = (s₀_zero, s₁_zero, s₂_zero) ∧ s₃_eight = BitVec.allOnes 64 := by
  decide

/-- Positive reachability witness: 64-lane `lifeStepMask64` evaluates a concrete mixed neighborhood word. -/
theorem bitSlicedSum8_trace_witness :
    lifeStepMask64 0b0110#64 0b0111#64 0b0111#64 0b0001#64 0#64 0#64 0#64 0#64 0#64 = 0b0111#64 := by
  decide

end LeanNative.Semantics
