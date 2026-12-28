import LeanNative.Proofs.Ingest.IngestUnfoldCexWorld

/-!
# Two or more scalar bytes in a cell: why `simFragW` keeps `c.ssize ≤ 1` and `sproj` of one byte

The two semantics give such a cell different scalar slots. `LCNFEval.ctorScalarArea` makes `c.ssize` slots of one byte;
ingest allocates the slots of `padTys` (for two bytes: one `.i16`). `ingest_sound_final_world` uses one postcondition `Q`
for both heaps, so it cannot hold for these cells:

1. `CexScalar.refutesProj`: a program makes a cell with two scalar bytes and reads the first. `LCNFEval` gives 0. The lowered
   function has no run at all, because `evalPrimOp` reads a slot only at its own type.
2. `CexScalar.refutesCtor`: a program only makes the cell and returns it. Both sides run, and `Q` can tell the heaps apart.

3. `CexScalar.refutesWide`: a program reads a `UInt16` from an argument whose cell has the byte slots of the source model.

In all three, every hypothesis but `progSimFragW` holds. This is about the two models. It does not show a wrong output of the compiler:
on the machine both layouts are the same bytes.
-/

namespace LeanNative.Proofs.Ingest.CexScalar

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure
open CexWorld (fx fy fr tObj pX shimAgree_true)

def tU8 : Lean.Expr := .const ``UInt8 []

/-- A constructor with no object and two bytes of scalars, such as `structure P where (a b : UInt8)`. -/
def ci : Lean.Compiler.LCNF.CtorInfo := { name := `P.mk, cidx := 0, size := 0, usize := 0, ssize := 2 }

/-- The lowered declaration, with the body `k` after the allocation. -/
def lowered (ret : LNIRType) (k : LNIR0.Code) : LNIR0.Decl :=
  { name := mangleDeclName "" `main, params := [{ id := 0, name := (`x : Lean.Name).toString, ty := .obj, borrow := false }],
    retTy := ret, body := .letLit 1 (.scalar .i16) (.word .i16 0) (.alloc 2 0 [] [(1, .i16)] k), recursive := false }

def progN (dN : LNIR0.Decl) : ProgEnv := { decls := [dN], extCall := fun _ _ _ _ => True }
def progL (d : Lean.Compiler.LCNF.Decl .impure) : LProg := { decls := [d], extCall := fun _ _ _ _ => False }

theorem ingest_one {d : Lean.Compiler.LCNF.Decl .impure} {dN : LNIR0.Decl} (hp : d.params.isEmpty = false)
    (hl : lowerImpureDecl d "" 16384 [] = .ok dN) : ingestDecls "" [] (progL d).decls = .ok (progN dN).decls := by
  have hf : [d].filter (fun d => !d.params.isEmpty) = [d] := by simp [hp]
  simp only [ingestDecls, progL, progN]
  rw [hf, List.mapM_cons, hl]; rfl

/-! ## 1. Reading a field -/

def codeP : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨fy, `y, tObj, .ctor ci #[]⟩ (.let ⟨fr, `r, tU8, .sproj 0 0 fy⟩ (.return fr))

def declP : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .forallE `x tObj tU8 .default,
    params := #[pX], safe := true, value := .code codeP, inlineAttr? := none }

def dNP : LNIR0.Decl := lowered (.scalar .i8) (.letOp 3 (.scalar .i8) (.projScalar 0 .i8) [2] (.ret 3))

theorem p_lower : lowerImpureDecl declP "" 16384 [] = .ok dNP := by rfl

/-- The lowered function has no run, whatever one asks of the result. -/
theorem p_stuck (Q : Val → Heap → Prop) (env : VarEnv) : ¬ OmniEval (progN dNP) env [] {} dNP.body Q := by
  intro h
  cases h with
  | letLit h =>
    cases h with
    | alloc ho hs ha h =>
      cases ho; cases hs; cases ha
      cases h with
      | letOp hm hv _ => cases hm; cases hv

/-- Every hypothesis of `ingest_sound_final_world` but `progSimFragW` holds, and its conclusion fails. -/
theorem refutesProj :
    ProgInFragment (progL declP) [] = true ∧ ExtResultsConform [] (progL declP).extCall ∧
    OracleAgree [] (progL declP).extCall (progN dNP).extCall ∧ ShimAgree (progN dNP) ∧
    ingestDecls "" [] (progL declP).decls = .ok (progN dNP).decls ∧
    MangleInjective "" ((progL declP).decls.map (·.name)) [] = true ∧
    declP ∈ (progL declP).decls ∧ lowerImpureDecl declP "" 16384 [] = .ok dNP ∧ declP.value = .code codeP ∧
    InputsConform declP [.imm 0] {} ∧ bindL? declP.params.toList [.imm 0] [] = some [(fx, .imm 0)] ∧
    LCNFEval (progL declP) [(fx, .imm 0)] [] {} codeP (fun v _ => v = .word .i8 0) ∧
    progSimFragW (progL declP) [] = false ∧
    ¬ ∃ envN, bindParamList dNP.params (eraseWorld declP.params.toList [.imm 0]) [] = some envN ∧
      OmniEval (progN dNP) envN [] {} dNP.body (fun v _ => v = .word .i8 0) := by
  refine ⟨by decide, fun _ _ ht => by simp [tabled] at ht, fun f info hf => by simp at hf,
    shimAgree_true _ (by decide +kernel), ingest_one rfl p_lower, by decide, List.mem_singleton_self _, p_lower, rfl,
    ⟨by decide, rfl⟩, by rfl, ?_, by decide, fun ⟨envN, _, h⟩ => p_stuck _ envN h⟩
  refine .ctorAlloc rfl rfl (by decide) rfl rfl (by rfl) ?_
  exact .sproj (s := .i8) rfl rfl rfl rfl (by rfl) (.ret rfl rfl rfl)

/-! ## 2. The constructor alone -/

def codeC : Lean.Compiler.LCNF.Code .impure := .let ⟨fy, `y, tObj, .ctor ci #[]⟩ (.return fy)

def declC : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .forallE `x tObj tObj .default,
    params := #[pX], safe := true, value := .code codeC, inlineAttr? := none }

def dNC : LNIR0.Decl := lowered .obj (.ret 2)

theorem c_lower : lowerImpureDecl declC "" 16384 [] = .ok dNC := by rfl

/-- The result is a cell with the scalar slots `s`. -/
def IsCell (s : List (ScalarTy × BitVec 64)) (v : Val) (h : Heap) : Prop :=
  ∃ a o, v = .ptr a ∧ h.lookup? a = some o ∧ o.scalars = s

/-- The lowered function does run, and gives one slot of two bytes. -/
theorem c_target : OmniEval (progN dNC) [(0, .imm 0)] [] {} dNC.body (IsCell [(.i16, 0)]) :=
  .letLit (.alloc rfl (by rfl) (by rfl) (.ret (by rfl) (by rfl) ⟨_, _, rfl, by rfl, rfl⟩))

theorem c_not_bytes (env : VarEnv) :
    ¬ OmniEval (progN dNC) env [] {} dNC.body (IsCell [(.i8, 0), (.i8, 0)]) := by
  intro h
  cases h with
  | letLit h =>
    cases h with
    | alloc ho hs ha h =>
      cases ho; cases hs; cases ha
      cases h with
      | ret hv _ hq =>
        cases hv
        obtain ⟨a, o, ha, hl, hs⟩ := hq
        cases ha; cases hl; cases hs

/-- Every hypothesis of `ingest_sound_final_world` but `progSimFragW` holds, and its conclusion fails. -/
theorem refutesCtor :
    ProgInFragment (progL declC) [] = true ∧ ExtResultsConform [] (progL declC).extCall ∧
    OracleAgree [] (progL declC).extCall (progN dNC).extCall ∧ ShimAgree (progN dNC) ∧
    ingestDecls "" [] (progL declC).decls = .ok (progN dNC).decls ∧
    MangleInjective "" ((progL declC).decls.map (·.name)) [] = true ∧
    declC ∈ (progL declC).decls ∧ lowerImpureDecl declC "" 16384 [] = .ok dNC ∧ declC.value = .code codeC ∧
    InputsConform declC [.imm 0] {} ∧ bindL? declC.params.toList [.imm 0] [] = some [(fx, .imm 0)] ∧
    LCNFEval (progL declC) [(fx, .imm 0)] [] {} codeC (IsCell [(.i8, 0), (.i8, 0)]) ∧
    progSimFragW (progL declC) [] = false ∧
    ¬ ∃ envN, bindParamList dNC.params (eraseWorld declC.params.toList [.imm 0]) [] = some envN ∧
      OmniEval (progN dNC) envN [] {} dNC.body (IsCell [(.i8, 0), (.i8, 0)]) := by
  refine ⟨by decide, fun _ _ ht => by simp [tabled] at ht, fun f info hf => by simp at hf,
    shimAgree_true _ (by decide +kernel), ingest_one rfl c_lower, by decide, List.mem_singleton_self _, c_lower, rfl,
    ⟨by decide, rfl⟩, by rfl, ?_, by decide, fun ⟨envN, _, h⟩ => c_not_bytes envN h⟩
  exact .ctorAlloc rfl rfl (by decide) rfl rfl (by rfl) (.ret (by rfl) (by rfl) ⟨_, _, rfl, by rfl, rfl⟩)

/-! ## 3. Reading a wider field, without a constructor -/

def tU16 : Lean.Expr := .const ``UInt16 []

def codeR : Lean.Compiler.LCNF.Code .impure := .let ⟨fr, `r, tU16, .sproj 0 0 fx⟩ (.return fr)

def declR : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .forallE `x tObj tU16 .default,
    params := #[pX], safe := true, value := .code codeR, inlineAttr? := none }

def dNR : LNIR0.Decl :=
  { name := mangleDeclName "" `main, params := [{ id := 0, name := (`x : Lean.Name).toString, ty := .obj, borrow := false }],
    retTy := .scalar .i16, body := .letOp 1 (.scalar .i16) (.projScalar 0 .i16) [0] (.ret 1), recursive := false }

/-- One cell with two byte slots, as `LCNFEval` makes it for `ci`. -/
def heapR : Heap := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := ctorScalarArea ci })], nextAddr := 1 }

theorem r_lower : lowerImpureDecl declR "" 16384 [] = .ok dNR := by rfl

/-- Every hypothesis of `ingest_sound_final_world` but `progSimFragW` holds, and its conclusion fails. -/
theorem refutesWide :
    ProgInFragment (progL declR) [] = true ∧ ExtResultsConform [] (progL declR).extCall ∧
    OracleAgree [] (progL declR).extCall (progN dNR).extCall ∧ ShimAgree (progN dNR) ∧
    ingestDecls "" [] (progL declR).decls = .ok (progN dNR).decls ∧
    MangleInjective "" ((progL declR).decls.map (·.name)) [] = true ∧
    declR ∈ (progL declR).decls ∧ lowerImpureDecl declR "" 16384 [] = .ok dNR ∧ declR.value = .code codeR ∧
    InputsConform declR [.ptr 0] heapR ∧ bindL? declR.params.toList [.ptr 0] [] = some [(fx, .ptr 0)] ∧
    LCNFEval (progL declR) [(fx, .ptr 0)] [] heapR codeR (fun v _ => v = .word .i16 0) ∧
    progSimFragW (progL declR) [] = false ∧
    ¬ ∃ envN, bindParamList dNR.params (eraseWorld declR.params.toList [.ptr 0]) [] = some envN ∧
      OmniEval (progN dNR) envN [] heapR dNR.body (fun v _ => v = .word .i16 0) := by
  refine ⟨by decide, fun _ _ ht => by simp [tabled] at ht, fun f info hf => by simp at hf,
    shimAgree_true _ (by decide +kernel), ingest_one rfl r_lower, by decide, List.mem_singleton_self _, r_lower, rfl,
    ⟨by decide, rfl⟩, by rfl, .sproj (s := .i16) rfl rfl rfl rfl (by rfl) (.ret rfl rfl rfl), by decide, ?_⟩
  rintro ⟨envN, hb, h⟩
  cases hb
  cases h with
  | letOp hm hv _ => cases hm; cases hv

end LeanNative.Proofs.Ingest.CexScalar
