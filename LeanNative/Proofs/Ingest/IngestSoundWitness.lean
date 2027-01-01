import LeanNative.Proofs.Ingest.IngestSoundFinal
import LeanNative.Proofs.Ingest.LCNFEvalWit
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Unfold


/-!
# Non-vacuity witness for `ingest_sound_final` (`LeanNative.Proofs.Ingest.IngestSoundWitness`)

A real three-declaration `.impure` LCNF program: C1's `inc64` (`sampleImpureAddOneLCNF`), `callInc` (local
call of `inc64`) and `callExt` (call of the tabled extern `extAdd2`, C symbol `wit_ext_add2`).

- Checked clauses, closed by `decide` / `rfl`: `ProgInFragment`, `progSimFrag`, `ingestDecls = .ok`,
  `lowerImpureDecl = .ok` (each declaration). `MangleInjective` is `decide` after the three mangled names are
  computed: `Lean.Name.mangle` is defined through private well-founded helpers (`String.mangleAux`,
  `checkDisambiguation`) that neither `decide` nor the kernel reduces, so `mangle_decl` unfolds their
  equation lemmas character by character (`mangling_priv%` names the private constants).
- Environment hypotheses, satisfied by a concrete oracle pair: `extL` (`extAdd2 w = w + 2`), `extN`
  (`wit_ext_add2 w = w + 2`, plus `shimN`: the field writes of `strictShim`, which decodes its arguments and is
  stuck wherever the C setter is undefined).
  `ExtResultsConform`, `OracleAgree`, `ShimAgree` hold; `InputsConform` holds for every `x : UInt64` on `{}`.
  `extN_not_vacuous`: the oracle does not accept `False` as postcondition of the extern.
- The former setter laws are false for this oracle: `extN_not_freeOset`, `extN_not_freeUset`, `extN_not_freeSset`,
  `extN_not_freeSetTag` (`ShimAgree`) and `extN_not_freeSetters` (`OracleAgree`).
- `wit_sound_inc64` / `wit_sound_callInc` / `wit_sound_callExt`: `ingest_sound_final` instantiated, giving
  `OmniEval progN envN [] {} body (· = x + 1 / x + 2 ∧ heap unchanged)` on the ingested module.
-/

open Lean Elab Term in
/-- The private helpers of `Lean.Compiler.NameMangling` by name (their bodies are well-founded, so neither
    `decide` nor the kernel evaluates `Name.mangle`; we unfold their equation lemmas instead). -/
elab "mangling_priv% " s:ident : term => do
  return mkConst (Name.num (`_private ++ `Lean.Compiler.NameMangling) 0 ++ s.getId.eraseMacroScopes)

/-- Evaluate `String.Internal.mangle` on a literal by unfolding `String.mangleAux` one character at a time. -/
macro "mangle_str" : tactic => `(tactic| (
  unfold String.Internal.mangle
  repeat (first
    | rw [mangling_priv% String.mangleAux.eq_def, dite_eq_left (by decide)]
    | (rw [mangling_priv% String.mangleAux.eq_def, dite_eq_right (by decide)]
       simp (config := {decide := true}) only [ite_true, ite_false]))
  decide))

open Lean Elab Tactic in
/-- Unfold a private `Lean.Compiler.NameMangling` definition in the goal (structural `Name.mangleAux`). -/
elab "unfold_mangling " s:ident : tactic => do
  let n := Name.num (`_private ++ `Lean.Compiler.NameMangling) 0 ++ s.getId.eraseMacroScopes
  liftMetaTactic1 fun g => Meta.unfoldTarget g n

/-- `checkDisambiguation m m.startPos = false` for a literal `m` whose first character is a letter other than
    `x`, `u`, `U` (one unfolding: the first character decides). -/
macro "check_disamb" : tactic => `(tactic| (
  rw [mangling_priv% Lean.checkDisambiguation.eq_def, dite_eq_left (by decide)]
  decide))

theorem cd_of {m s : String} (h : m = s)
    (hs : (mangling_priv% Lean.checkDisambiguation) s s.startPos = false) :
    (mangling_priv% Lean.checkDisambiguation) m m.startPos = false := by
  subst h; exact hs

/-- `mangleDeclName "" n = "l_" ++ s` for a one-component name `n = .str .anonymous s` of letters and digits. -/
macro "mangle_decl " h:term : tactic => `(tactic| (
  unfold LeanNative.IR.LCNFIngest.mangleDeclName
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  unfold Lean.Name.mangle
  unfold_mangling Lean.Name.mangleAux
  simp only []
  rw [ite_eq_right (by rw [cd_of $h (by check_disamb)]; decide), $h:term]
  decide))

namespace LeanNative.Proofs.Ingest.IngestSoundWitness
open Lean.Compiler.LCNF (Code LetDecl Arg Decl)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Ingest LeanNative.Semantics.Wave1Specs

theorem m_inc64 : String.Internal.mangle "inc64" = "inc64" := by mangle_str
theorem m_callInc : String.Internal.mangle "callInc" = "callInc" := by mangle_str
theorem m_callExt : String.Internal.mangle "callExt" = "callExt" := by mangle_str


theorem mangle_inc64 : mangleDeclName "" `inc64 = "l_inc64" := by mangle_decl m_inc64
theorem mangle_callInc : mangleDeclName "" `callInc = "l_callInc" := by mangle_decl m_callInc
theorem mangle_callExt : mangleDeclName "" `callExt = "l_callExt" := by mangle_decl m_callExt

/-! ## The program: `inc64` (C1's witness), a local call, an extern call -/

def u64 : Lean.Expr := Lean.mkConst `UInt64
def fvA : Lean.FVarId := { name := `a0 }
def fvR : Lean.FVarId := { name := `r1 }

/-- `def n (a : UInt64) : UInt64 := callee a`. -/
def wrapDecl (n callee : Lean.Name) : Decl .impure :=
  { name := n, levelParams := [], type := .forallE `a u64 u64 .default,
    params := #[{ fvarId := fvA, binderName := `a, type := u64, borrow := false }], safe := true,
    value := .code (.let { fvarId := fvR, binderName := `r, type := u64, value := .fap callee #[.fvar fvA] }
      (.return fvR)),
    recursive := false, inlineAttr? := none }

def callLocalDecl : Decl .impure := wrapDecl `callInc `inc64
def callExtDecl : Decl .impure := wrapDecl `callExt `extAdd2

/-- The extern `extAdd2 : UInt64 → UInt64` (C symbol `wit_ext_add2`, a project FFI symbol). -/
def extInfo : CalleeInfo :=
  { sym := "wit_ext_add2", keep := [true], params := [.scalar .i64], retTy := .scalar .i64, arity := 1,
    isExtern := false }

def callees : List (Lean.Name × CalleeInfo) := [(`extAdd2, extInfo)]

/-- LCNF-side oracle: `extAdd2 w = w + 2`, heap unchanged. -/
def extL : Lean.Name → List Val → Heap → (Val → Heap → Prop) → Prop := fun fn args h Q =>
  fn = `extAdd2 ∧ ∃ w, args = [.word .i64 w] ∧ Q (.word .i64 (w + 2#64)) h

def lp : LProg := { decls := [sampleImpureAddOneLCNF, callLocalDecl, callExtDecl], extCall := extL }

/-! ## Checked clauses, by `decide` / `rfl` -/

theorem wit_inFrag : ProgInFragment lp callees = true := by decide
theorem wit_simFrag : progSimFrag lp callees = true := by decide

theorem wit_names : lp.decls.map (fun d => mangleDeclName "" d.name) = ["l_inc64", "l_callInc", "l_callExt"] := by
  simp only [lp, List.map, sampleImpureAddOneLCNF, callLocalDecl, callExtDecl, wrapDecl,
    mangle_inc64, mangle_callInc, mangle_callExt]

theorem wit_mangle : MangleInjective "" (lp.decls.map (·.name)) callees = true := by
  unfold MangleInjective
  simp only [List.map_map, Function.comp_def]
  rw [wit_names]
  decide

def witDecls : List LNIR0.Decl :=
  match ingestDecls "" callees lp.decls with
  | .ok ds => ds
  | .error _ => []

theorem wit_ingest : ingestDecls "" callees lp.decls = .ok witDecls := rfl

def lowered (d : Decl .impure) : LNIR0.Decl :=
  match lowerImpureDecl d "" 16384 callees with
  | .ok dN => dN
  | .error _ => default

theorem wit_lower_inc64 : lowerImpureDecl sampleImpureAddOneLCNF "" 16384 callees = .ok (lowered sampleImpureAddOneLCNF) := rfl
theorem wit_lower_callInc : lowerImpureDecl callLocalDecl "" 16384 callees = .ok (lowered callLocalDecl) := rfl
theorem wit_lower_callExt : lowerImpureDecl callExtDecl "" 16384 callees = .ok (lowered callExtDecl) := rfl

/-! ## Environment hypotheses: a concrete LNIR0 oracle satisfying them -/

/-- The `lean_native_rt_ctor_set*` functions of the C runtime as functions of the words they receive. They are
    stuck where the C is undefined: an unaligned scalar offset, a tag above `LeanMaxCtorTag` (243), a field value
    that is no `lean_object *`. -/
def strictShim (sym : String) (args : List Val) (h : Heap) : Option Heap :=
  match args with
  | [v] =>
    if sym = "lean_native_rt_del_object" then heapDelShallow h v else none
  | [.ptr a, .word .i8 c] =>
    if sym = "lean_native_rt_ctor_set_tag" ∧ c.toNat < 244 then heapTagSet h a c.toNat else none
  | [.ptr a, .word .i32 i, .word s b] =>
    if sym = "lean_native_rt_ctor_set_usize" ∧ s = .usize then do
      let o ← h.lookup? a
      let j ← fieldSlot? o (i.toNat * 8) .usize
      heapScalarSet h a j .usize b
    else if sym = "lean_native_rt_ctor_set_uint" ++ toString (s.byteSize * 8) ∧ i.toNat % s.byteSize = 0 then
      writeLcnfScalar? h a i.toNat s b
    else none
  | [.ptr a, .word .i32 i, v] =>
    if sym = "lean_native_rt_ctor_set" ∧ isObjVal v = true then heapObjSet h a i.toNat v else none
  | _ => none

/-- Outcomes of the shims: the heap `strictShim` computes, and `.unit`. -/
def shimN (sym : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  ∃ h', strictShim sym args h = some h' ∧ Q .unit h'

/-- LNIR0-side oracle: `wit_ext_add2 w = w + 2` (heap unchanged), plus the runtime shims. -/
def extN (sym : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  (sym = "wit_ext_add2" ∧ ∃ w, args = [.word .i64 w] ∧ Q (.word .i64 (w + 2#64)) h) ∨ shimN sym args h Q

def progN : ProgEnv := { decls := witDecls, extCall := extN }

theorem clamp_i64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

theorem wit_extConf : ExtResultsConform callees lp.extCall := by
  intro fn info ht args h Q _ hh hE
  obtain ⟨rfl, w, rfl, hQ⟩ := hE
  have hi : info = extInfo := by
    have : tabled callees `extAdd2 = some extInfo := rfl
    rw [this] at ht; exact (Option.some.inj ht).symm
  subst hi
  refine ⟨rfl, w, rfl, hQ, ?_, hh⟩
  show valClsB (.word .i64 (w + 2#64)) (.word .i64) = true
  simp [valClsB, clamp_i64]

/-! ## The FFI boundary needs its premise on the arguments -/

/-- The callee table of `lean_object *id(lean_object *x) { return x; }`. -/
def idInfo : CalleeInfo :=
  { sym := "wit_id", keep := [true], params := [.obj], retTy := .obj, arity := 1, isExtern := false }

/-- What that C function does: it hands back its argument, whatever the caller put there. -/
def idL : Lean.Name → List Val → Heap → (Val → Heap → Prop) → Prop := fun fn args h Q =>
  fn = `extId ∧ ∃ v, args = [v] ∧ Q v h

/-- The law before the premise `ExtArgsConf`: the declared return class for arguments of any class. -/
def FreeResultsLaw (callees : List (Lean.Name × CalleeInfo))
    (extL : Lean.Name → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  ∀ fn info, tabled callees fn = some info → ∀ args h Q, HeapConf h → extL fn args h Q →
    extL fn args h (fun v h' => Q v h' ∧ ValConf (lnirCls info.retTy) v ∧ HeapConf h')

theorem idL_extConf : ExtResultsConform [(`extId, idInfo)] idL := by
  intro fn info ht args h Q hA hh hE
  obtain ⟨rfl, v, rfl, hQ⟩ := hE
  have hi : info = idInfo := by
    have : tabled [(`extId, idInfo)] `extId = some idInfo := rfl
    rw [this] at ht; exact (Option.some.inj ht).symm
  subst hi
  exact ⟨rfl, v, rfl, hQ, hA.2.1, hh⟩

/-- Given the raw word 0, `id` returns that word, which is not an object. -/
theorem idL_not_freeResults : ¬ FreeResultsLaw [(`extId, idInfo)] idL := by
  intro hL
  obtain ⟨-, v, hv, -, hc, -⟩ := hL `extId idInfo rfl [.word .i64 0#64] {} (fun _ _ => True)
    (fun p hp => absurd hp List.not_mem_nil) ⟨rfl, _, rfl, trivial⟩
  cases hv
  exact absurd (show valClsB (.word .i64 0#64) .obj = true from hc) (by decide)

theorem wit_oracle : OracleAgree callees lp.extCall progN.extCall := by
  intro f info hf args h Q hE
  obtain ⟨rfl, w, rfl, hQ⟩ := hE
  have hi : info = extInfo := by
    have : (callees.find? (·.1 == `extAdd2)).map (·.2) = some extInfo := rfl
    rw [this] at hf; exact (Option.some.inj hf).symm
  subst hi
  exact Or.inl ⟨rfl, w, rfl, hQ⟩

theorem witDecls_names : witDecls.map (·.name) = ["l_inc64", "l_callInc", "l_callExt"] := by
  rw [← wit_names]; rfl

theorem sset_sym {ty : Lean.Expr} {s : String} {sw : ScalarTy} (h : ssetShim? ty = .ok (s, sw)) :
    s = "lean_native_rt_ctor_set_uint8" ∨ s = "lean_native_rt_ctor_set_uint16" ∨
      s = "lean_native_rt_ctor_set_uint32" ∨ s = "lean_native_rt_ctor_set_uint64" := by
  unfold ssetShim? at h
  cases hc : classifyImpureType? ty with
  | error e => simp [hc, bind, Except.bind] at h
  | ok t =>
    simp only [hc, bind, Except.bind] at h
    split at h <;> simp_all

theorem sset_sym_of {ty : Lean.Expr} {shim : String} {sw s : ScalarTy} (h : ssetShim? ty = .ok (shim, sw))
    (hs : scalarOfType? ty = some s) :
    shim = "lean_native_rt_ctor_set_uint" ++ toString (s.byteSize * 8) ∧ s ≠ .usize := by
  simp only [ssetShim?, classify_of_scalarOfType hs, bind, Except.bind] at h
  cases s <;> simp at h <;> (rw [← h.1]; decide)

/-- An ingest index literal below `2 ^ 32` reaches the C function unchanged. -/
theorem clampLit {i : Nat} (hi : i < 2 ^ 32) : (ScalarTy.i32.clamp (BitVec.ofNat 64 i)).toNat = i := by
  have hn : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  rw [clamp_of_lt _ _ (by rw [hn]; exact hi), hn]

theorem clampTag {c : Nat} (hc : c < 244) : (ScalarTy.i8.clamp (BitVec.ofNat 64 c)).toNat = c := by
  have hn : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  rw [clamp_of_lt _ _ (by rw [hn]; show c < 2 ^ 8; omega), hn]

theorem wit_shim {ok : HeapObj → Prop} : ShimAgreeOn ok progN where
  ext := by
    intro s hs
    rw [List.find?_eq_none]
    intro d hd
    have hn : d.name ∈ witDecls.map (·.name) := List.mem_map_of_mem hd
    rw [witDecls_names] at hn
    have : s ≠ d.name := by
      rcases hs with rfl | rfl | rfl | rfl | ⟨ty, sw, hsw⟩
      all_goals first
        | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
           rcases hn with h | h | h <;> rw [h] <;> decide)
        | (rcases sset_sym hsw with rfl | rfl | rfl | rfl <;>
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hn <;>
           rcases hn with h | h | h <;> rw [h] <;> decide)
    intro hb; exact this (beq_iff_eq.1 hb).symm
  oset := fun h h' a i v _ hi hv _ hs hQ => Or.inr ⟨h', by
    cases v <;> simp [isObjVal] at hv <;> simp [strictShim, isObjVal, clampLit hi, hs], hQ⟩
  uset := fun h h' a o i j b _ hi hl hf _ hs hQ => Or.inr ⟨h', by
    simp [strictShim, clampLit hi, hl, hf, hs], hQ⟩
  sset := fun ty shim sw s h h' a o i off b _ hsh hsc hi hal hl _ hs hQ => Or.inr ⟨h', by
    obtain ⟨he, hu⟩ := sset_sym_of hsh hsc
    rw [Nat.mul_comm] at hs
    simp only [strictShim, clampLit hi]
    rw [ite_eq_right fun h => hu h.2, ite_eq_left ⟨he, hal⟩, hs], hQ⟩
  setTag := fun h h' a c _ hc _ hs hQ => Or.inr ⟨h', by simp [strictShim, clampTag hc, hc, hs], hQ⟩
  del := fun h h' v _ hs hQ => Or.inr ⟨h', by simp [strictShim, hs], hQ⟩

/-! ## The former setter laws -/

/-- `ShimAgree.oset` for any stored value. -/
def FreeOset (progN : ProgEnv) : Prop :=
  ∀ (h h' : Heap) (a : Addr) (i : Nat) (v : Val) (Qm : Val → Heap → Prop),
    heapObjSet h a i v = some h' → Qm .unit h' →
    progN.extCall "lean_native_rt_ctor_set" [.ptr a, .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 i)), v] h Qm

/-- `ShimAgree.uset` for any index. -/
def FreeUset (progN : ProgEnv) : Prop :=
  ∀ (h h' : Heap) (a : Addr) (o : HeapObj) (i j : Nat) (b : BitVec 64) (Qm : Val → Heap → Prop),
    h.lookup? a = some o → fieldSlot? o (i * 8) .usize = some j → heapScalarSet h a j .usize b = some h' →
    Qm .unit h' →
    progN.extCall "lean_native_rt_ctor_set_usize"
      [.ptr a, .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 i)), .word .usize b] h Qm

/-- `ShimAgree.sset` for any offset. -/
def FreeSset (progN : ProgEnv) : Prop :=
  ∀ (ty : Lean.Expr) (shim : String) (sw s : ScalarTy) (h h' : Heap) (a : Addr) (o : HeapObj)
    (i off : Nat) (b : BitVec 64) (Qm : Val → Heap → Prop),
    ssetShim? ty = .ok (shim, sw) → scalarOfType? ty = some s →
    h.lookup? a = some o → writeLcnfScalar? h a (i * 8 + off) s b = some h' →
    Qm .unit h' →
    progN.extCall shim [.ptr a, .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 (8 * i + off))), .word s b] h Qm

/-- `ShimAgree.setTag` for any tag. -/
def FreeSetTag (progN : ProgEnv) : Prop :=
  ∀ (h h' : Heap) (a : Addr) (c : Nat) (Qm : Val → Heap → Prop),
    heapTagSet h a c = some h' → Qm .unit h' →
    progN.extCall "lean_native_rt_ctor_set_tag" [.ptr a, .word .i8 (ScalarTy.i8.clamp (BitVec.ofNat 64 c))] h Qm

/-- A heap with one exclusive cell. -/
def oneCell (objs : List Val) (scalars : List (ScalarTy × BitVec 64)) : Heap :=
  { cells := [(0, ⟨1, 0, objs, scalars, false⟩)], nextAddr := 1 }

theorem shim_stuck {sym : String} {args : List Val} {h : Heap} (hsym : sym ≠ "wit_ext_add2")
    (hs : strictShim sym args h = none) {Q : Val → Heap → Prop} : ¬ progN.extCall sym args h Q := by
  rintro (⟨h1, -⟩ | ⟨h', h1, -⟩)
  · exact hsym h1
  · rw [hs] at h1; cases h1

/-- A `uint64_t` is stored as an object field. -/
theorem extN_not_freeOset : ¬ FreeOset progN := fun hL =>
  shim_stuck (by decide) (by decide)
    (hL (oneCell [.imm 0] []) _ 0 0 (.word .i64 0#64) (fun _ _ => True) rfl trivial)

/-- Index `2 ^ 32` reaches the C function as index 0, which is an object field. -/
theorem extN_not_freeUset : ¬ FreeUset progN := by
  intro hL
  obtain ⟨objs, hlen⟩ : ∃ objs : List Val, objs.length = 2 ^ 32 := ⟨.replicate _ (.imm 0), List.length_replicate⟩
  have h0 : (ScalarTy.i32.clamp (BitVec.ofNat 64 (2 ^ 32))).toNat = 0 := by decide
  refine shim_stuck (by decide) ?_
    (hL (oneCell objs [(.usize, 0#64)]) _ 0 _ (2 ^ 32) 0 0#64 (fun _ _ => True) rfl ?_ rfl trivial)
  · simp only [strictShim, h0]
    simp [oneCell, Heap.lookup?, fieldSlot?, hlen]
  · simp [fieldSlot?, slotAt?, hlen]

/-- A `uint16_t` is stored at byte offset 1. -/
theorem extN_not_freeSset : ¬ FreeSset progN := fun hL =>
  shim_stuck (by decide) (by decide)
    (hL (Lean.mkConst ``UInt16) _ _ .i16 (oneCell [] (List.replicate 3 (.i8, 0#64))) _ 0 _ 0 1 0#64
      (fun _ _ => True) rfl rfl rfl rfl trivial)

/-- 244 is the tag of closures. -/
theorem extN_not_freeSetTag : ¬ FreeSetTag progN := fun hL =>
  shim_stuck (by decide) (by decide) (hL (oneCell [] []) _ 0 244 (fun _ _ => True) rfl trivial)

/-- No serial and deterministic oracle fulfils the former tag law: tags 0 and 256 are the same call. -/
theorem freeSetTag_not_serialDet {prog : ProgEnv} (hS : ExternSerial prog) (hD : ExternDet prog) :
    ¬ FreeSetTag prog := by
  intro hL
  obtain ⟨_, _, h1, h2⟩ := hS _ _ _ _ (hD _ _ _ _ _
    (hL (oneCell [] []) _ 0 0 (fun _ h' => h' = _) rfl rfl)
    (hL (oneCell [] []) _ 0 256 (fun _ h' => h' = _) rfl rfl))
  exact absurd (h1.symm.trans h2) (by decide)

/-- Slot index of the scalar stored at byte `off` of a cell's scalar area. -/
def scalarSlotAtByte? : Nat → List (ScalarTy × BitVec 64) → Option Nat
  | _, [] => none
  | 0, _ :: _ => some 0
  | off, (s, _) :: rest =>
    if off < s.byteSize then none else (scalarSlotAtByte? (off - s.byteSize) rest).map (· + 1)

/-- `lean_ctor_set_*` at byte offset `byteOff` from the first object field (`EmitC` offsets). -/
def heapScalarSetAtByte (h : Heap) (a : Addr) (byteOff : Nat) (ty : ScalarTy) (bv : BitVec 64) :
    Option Heap := do
  let o ← h.lookup? a
  let objBytes := o.objs.length * 8
  if byteOff < objBytes then none
  else
    let slot ← scalarSlotAtByte? (byteOff - objBytes) o.scalars
    heapScalarSet h a slot ty bv

/-- Successful Lean-side step `(v, h')` is accepted by the `LNIR0` oracle with the same outcome. -/
def ExtAccepts (extN : String → List Val → Heap → (Val → Heap → Prop) → Prop) (sym : String)
    (args : List Val) (h : Heap) (out : Option (Val × Heap)) : Prop :=
  ∀ Q, (∃ v h', out = some (v, h') ∧ Q v h') → extN sym args h Q

/-- The setter clauses that `OracleAgree` had: any index, value, offset and tag. -/
def FreeSetters (extN : String → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  (∀ h a (i : Nat) y, ExtAccepts extN "lean_native_rt_ctor_set"
      [.ptr a, .word .i32 (BitVec.ofNat 64 i), y] h ((heapObjSet h a i y).map (Val.unit, ·))) ∧
  (∀ h a (i : Nat) bv, ExtAccepts extN "lean_native_rt_ctor_set_usize"
      [.ptr a, .word .i32 (BitVec.ofNat 64 i), .word .usize bv] h
      ((heapScalarSetAtByte h a (8 * i) .usize bv).map (Val.unit, ·))) ∧
  (∀ h a (off : Nat) (s : ScalarTy) bv, (s = .i8 ∨ s = .i16 ∨ s = .i32 ∨ s = .i64) →
      ExtAccepts extN ("lean_native_rt_ctor_set_uint" ++ toString (s.byteSize * 8))
        [.ptr a, .word .i32 (BitVec.ofNat 64 off), .word s bv] h
        ((heapScalarSetAtByte h a off s bv).map (Val.unit, ·))) ∧
  (∀ h a (tag : Nat), ExtAccepts extN "lean_native_rt_ctor_set_tag"
      [.ptr a, .word .i8 (BitVec.ofNat 64 tag)] h ((heapTagSet h a tag).map (Val.unit, ·)))

/-- The scalar clause already fails: a `uint16_t` behind one byte. -/
theorem extN_not_freeSetters : ¬ FreeSetters progN.extCall := fun ⟨_, _, hL, _⟩ =>
  shim_stuck (by decide) (by decide)
    (hL (oneCell [] [(.i8, 0#64), (.i16, 0#64)]) 0 1 .i16 0#64 (by decide) (fun _ _ => True) ⟨_, _, rfl, trivial⟩)

/-! ## Inputs and LCNF runs -/

theorem args_u64 (p : Lean.Compiler.LCNF.Param .impure) (hp : p.type = u64) (x : BitVec 64) :
    argsConformB [p] [.word .i64 x] = true := by
  unfold argsConformB; rw [hp]
  show (valClsB (.word .i64 x) (.word .i64) && argsConformB [] []) = true
  simp [valClsB, clamp_i64, argsConformB]

theorem wit_inputs_inc64 (x : BitVec 64) : InputsConform sampleImpureAddOneLCNF [.word .i64 x] {} :=
  ⟨args_u64 _ rfl x, heapConformB_empty⟩
theorem wit_inputs_callInc (x : BitVec 64) : InputsConform callLocalDecl [.word .i64 x] {} :=
  ⟨args_u64 _ rfl x, heapConformB_empty⟩
theorem wit_inputs_callExt (x : BitVec 64) : InputsConform callExtDecl [.word .i64 x] {} :=
  ⟨args_u64 _ rfl x, heapConformB_empty⟩

theorem hnp_inc64 : ∀ ws, lcnfScalarFap `inc64 ws = none := fun _ => rfl
theorem hnp_ext : ∀ ws, lcnfScalarFap `extAdd2 ws = none := fun _ => rfl

theorem ev_inc64 {ok : HeapObj → Prop} (x : BitVec 64) :
    LCNFEvalOn ok lp [(⟨`x0⟩, .word .i64 x)] [] {} (LCNFEvalWit.inc64BodyWith ``UInt64.add)
      (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) :=
  LCNFEvalWit.inc64_lcnfEval lp x {}

theorem ev_callInc {ok : HeapObj → Prop} (x : BitVec 64) :
    LCNFEvalOn ok lp [(fvA, .word .i64 x)] [] {}
      (.let { fvarId := fvR, binderName := `r, type := u64, value := .fap `inc64 #[.fvar fvA] } (.return fvR))
      (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) :=
  .fapLocal rfl rfl hnp_inc64 rfl LCNFEvalWit.inc64_value (LCNFEvalWit.inc64_bind x) (ev_inc64 x)
    (fun _ _ ⟨hv, hh⟩ => .ret rfl (by subst hv; rfl) ⟨by subst hv; rfl, hh⟩)

theorem ev_callExt {ok : HeapObj → Prop} (x : BitVec 64) :
    LCNFEvalOn ok lp [(fvA, .word .i64 x)] [] {}
      (.let { fvarId := fvR, binderName := `r, type := u64, value := .fap `extAdd2 #[.fvar fvA] } (.return fvR))
      (fun v h' => v = .word .i64 (x + 2#64) ∧ h' = {}) :=
  .fapExt (Qmid := fun v h' => v = .word .i64 (x + 2#64) ∧ h' = {}) rfl rfl hnp_ext rfl ⟨rfl, x, rfl, rfl, rfl⟩
    (fun _ _ ⟨hv, hh⟩ => .ret rfl (by subst hv; rfl) ⟨by subst hv; rfl, hh⟩)

/-! ## `ingest_sound_final`, instantiated: concrete `OmniEval` conclusions on the ingested module -/

/-- `inc64 x` (C1's witness): the lowered body returns `x + 1` with the heap unchanged. -/
theorem wit_sound_inc64 (x : BitVec 64) :
    ∃ envN, bindParamList (lowered sampleImpureAddOneLCNF).params [.word .i64 x] [] = some envN ∧
      OmniEval progN envN [] {} (lowered sampleImpureAddOneLCNF).body
        (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) :=
  let ⟨envN, hb, hO, _⟩ := ingest_sound_final wit_inFrag wit_simFrag wit_extConf applyResultsConform_none wit_oracle applyAgree_none
    wit_shim wit_ingest
    wit_mangle (d := sampleImpureAddOneLCNF) (by simp [lp]) wit_lower_inc64 LCNFEvalWit.inc64_value
    (wit_inputs_inc64 x) (LCNFEvalWit.inc64_bind x) (ev_inc64 x)
  ⟨envN, hb, hO⟩

/-- Local call `callInc x = inc64 x`: through `callInternal` into the lowered `inc64`. -/
theorem wit_sound_callInc (x : BitVec 64) :
    ∃ envN, bindParamList (lowered callLocalDecl).params [.word .i64 x] [] = some envN ∧
      OmniEval progN envN [] {} (lowered callLocalDecl).body
        (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) :=
  let ⟨envN, hb, hO, _⟩ := ingest_sound_final wit_inFrag wit_simFrag wit_extConf applyResultsConform_none wit_oracle applyAgree_none
    wit_shim wit_ingest
    wit_mangle (d := callLocalDecl) (by simp [lp]) wit_lower_callInc rfl (wit_inputs_callInc x) rfl (ev_callInc x)
  ⟨envN, hb, hO⟩

/-- Extern call `callExt x = extAdd2 x`: through `callExtern` to `wit_ext_add2`. -/
theorem wit_sound_callExt (x : BitVec 64) :
    ∃ envN, bindParamList (lowered callExtDecl).params [.word .i64 x] [] = some envN ∧
      OmniEval progN envN [] {} (lowered callExtDecl).body
        (fun v h' => v = .word .i64 (x + 2#64) ∧ h' = {}) :=
  let ⟨envN, hb, hO, _⟩ := ingest_sound_final wit_inFrag wit_simFrag wit_extConf applyResultsConform_none wit_oracle applyAgree_none
    wit_shim wit_ingest
    wit_mangle (d := callExtDecl) (by simp [lp]) wit_lower_callExt rfl (wit_inputs_callExt x) rfl (ev_callExt x)
  ⟨envN, hb, hO⟩

/-- The LNIR0 oracle is not degenerate: it does not accept the empty postcondition on the extern
    (so `wit_sound_callExt` is not obtained from an oracle that "returns into `False`"). -/
theorem extN_not_vacuous (w : BitVec 64) (h : Heap) : ¬ extN "wit_ext_add2" [.word .i64 w] h (fun _ _ => False) := by
  rintro (⟨_, _, _, hQ⟩ | hS)
  · exact hQ
  · exact hS.elim fun _ h => h.2

end LeanNative.Proofs.Ingest.IngestSoundWitness
