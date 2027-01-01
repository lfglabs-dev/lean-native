import LeanNative.Proofs.Ingest.IngestSoundWitness
import LeanNative.Proofs.Ingest.IngestUnfoldCexWorld

/-!
# Constructors with scalar fields of any width: witnesses

`LCNFEval` and `LNIR0` keep the scalar area of a cell as bytes, so `simFragW` has no clause on `c.ssize` and
allows every width of an `sproj`, at an aligned offset. `ingest_sound_final_world` is applied here to concrete programs, with the setters of `strictShim` as the runtime:

1. `twoBytes_read`, `twoBytes_cell`, `wide_read`: a cell with two scalar bytes, read, returned, and a `UInt16` read from an argument.
2. `packed_sum`, `packed_cell`: a structure with an object, a `UInt64`, a `UInt16` and a `UInt8`, made, set, read, and
   returned with its exact bytes.
3. `reuse_source`, `reuse_sameLayout`, `reuse_regrouped`, `reuse_otherLayout`: such a cell reused. The fragment has no `reuse`, so
   these are runs of the two semantics and not instances of the theorem.
4. `read_*_stuck`: reads past the end, at the offset of an object, and the reads of `read_width_stuck` have no run. `read_inBytes`
   states what the semantics defines: any aligned or unaligned word that lies in the bytes. For C, the law
   `RtLawsOn.getScalar` speaks only about the aligned ones.
-/

namespace LeanNative.Proofs.Ingest.ScalarWitness

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure
open CexWorld (fx fy fr tObj pX shimNames shimAgree_true)
open IngestSoundWitness (strictShim shimN sset_sym_of clampLit clampTag)

def tU8 : Lean.Expr := .const ``UInt8 []
def tU16 : Lean.Expr := .const ``UInt16 []
def tU64 : Lean.Expr := .const ``UInt64 []

/-! ## The theorem for a program of one declaration -/

def progL (d : Lean.Compiler.LCNF.Decl .impure) : LProg := { decls := [d] }
def progN (dN : LNIR0.Decl) : ProgEnv := { decls := [dN], extCall := shimN }

theorem shimAgree_strict {ok : HeapObj → Prop} {dN : LNIR0.Decl} (hn : dN.name ∉ shimNames) : ShimAgreeOn ok (progN dN) where
  ext := (shimAgree_true (ok := ok) [dN] (fun d hd => by cases List.mem_singleton.1 hd; exact hn)).ext
  oset := fun h h' a i v _ hi hv _ hs hQ => ⟨h', by
    cases v <;> simp [isObjVal] at hv <;> simp [strictShim, isObjVal, clampLit hi, hs], hQ⟩
  uset := fun h h' a o i j b _ hi hl hf _ hs hQ => ⟨h', by simp [strictShim, clampLit hi, hl, hf, hs], hQ⟩
  sset := fun ty shim sw s h h' a o i off b _ hsh hsc hi hal hl _ hs hQ => ⟨h', by
    obtain ⟨he, hu⟩ := sset_sym_of hsh hsc
    rw [Nat.mul_comm] at hs
    simp only [strictShim, clampLit hi]
    rw [ite_eq_right fun h => hu h.2, ite_eq_left ⟨he, hal⟩, hs], hQ⟩
  setTag := fun h h' a c _ hc _ hs hQ => ⟨h', by simp [strictShim, clampTag hc, hc, hs], hQ⟩
  del := fun h h' v _ hs hQ => ⟨h', by simp [strictShim, hs], hQ⟩

theorem ingest_one {d : Lean.Compiler.LCNF.Decl .impure} {dN : LNIR0.Decl} (hp : d.params.isEmpty = false)
    (hl : lowerImpureDecl d "" 16384 [] = .ok dN) : ingestDecls "" [] (progL d).decls = .ok (progN dN).decls := by
  have hf : [d].filter (fun d => !d.params.isEmpty) = [d] := by simp [hp]
  simp only [ingestDecls, progL, progN]
  rw [hf, List.mapM_cons, hl]; rfl

/-- `ingest_sound_final_world` for one declaration without callees. -/
theorem sound_one {d : Lean.Compiler.LCNF.Decl .impure} {dN : LNIR0.Decl} (hp : d.params.isEmpty = false)
    (hP : ProgInFragment (progL d) [] = true) (hPF : progSimFragW (progL d) [] = true) (hn : dN.name ∉ shimNames)
    (hs : MangleInjective "" [d.name] [] = true) (hl : lowerImpureDecl d "" 16384 [] = .ok dN)
    {code : Lean.Compiler.LCNF.Code .impure} (hcode : d.value = .code code) {args : List Val} {h : Heap}
    (hI : InputsConform d args h) {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {Q : Val → Heap → Prop} (hev : LCNFEvalOn CtorObj (progL d) ρ [] h code Q) :
    ∃ envN, bindParamList dN.params (eraseWorld d.params.toList args) [] = some envN ∧
      OmniEval (progN dN) envN [] h dN.body Q := by
  obtain ⟨envN, hb, he, -⟩ := ingest_sound_final_world hP hPF (fun _ _ ht => by simp [tabled] at ht)
    (fun _ _ _ _ _ _ _ _ _ hE => hE.elim) (fun f info hf => by simp at hf) applyAgree_none (shimAgree_strict hn)
    (ingest_one hp hl) hs (List.mem_singleton_self d) hl hcode hI hbind hev
  exact ⟨envN, hb, he⟩

/-- The setters do not accept every postcondition, so the runs below say something about the lowered code. -/
theorem shimN_not_vacuous (sym : String) (args : List Val) (h : Heap) : ¬ shimN sym args h fun _ _ => False :=
  fun ⟨_, _, hF⟩ => hF

/-! ## 1. Two bytes -/

/-- A constructor with no object and two bytes of scalars, such as `structure P where (a b : UInt8)`. -/
def ci : Lean.Compiler.LCNF.CtorInfo := { name := `P.mk, cidx := 0, size := 0, usize := 0, ssize := 2 }

/-- The lowered declaration, with the body `k` after the allocation. -/
def lowered (ret : LNIRType) (k : LNIR0.Code) : LNIR0.Decl :=
  { name := mangleDeclName "" `main, params := [{ id := 0, name := (`x : Lean.Name).toString, ty := .obj, borrow := false }],
    retTy := ret, body := .letLit 1 (.scalar .i16) (.word .i16 0) (.alloc 2 0 [] [(1, .i16)] k), recursive := false }

def codeP : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨fy, `y, tObj, .ctor ci #[]⟩ (.let ⟨fr, `r, tU8, .sproj 0 0 fy⟩ (.return fr))

def declP : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .forallE `x tObj tU8 .default,
    params := #[pX], safe := true, value := .code codeP, inlineAttr? := none }

def dNP : LNIR0.Decl := lowered (.scalar .i8) (.letOp 3 (.scalar .i8) (.projScalar 0 .i8) [2] (.ret 3))

theorem p_lower : lowerImpureDecl declP "" 16384 [] = .ok dNP := by rfl

/-- Ingest allocates one `.i16`; the cell has two bytes, and the first can be read. -/
theorem twoBytes_read : progSimFragW (progL declP) [] = true ∧
    ∃ envN, bindParamList dNP.params (eraseWorld declP.params.toList [.imm 0]) [] = some envN ∧
      OmniEval (progN dNP) envN [] {} dNP.body (fun v _ => v = .word .i8 0) := by
  refine ⟨by decide, sound_one rfl (by decide) (by decide) (by decide +kernel) (by decide) p_lower rfl
    (ρ := [(fx, .imm 0)]) ⟨by decide, rfl⟩ (by rfl) ?_⟩
  refine .ctorAlloc rfl rfl (by decide) rfl rfl (by rfl) ?_
  exact .sproj (s := .i8) rfl rfl rfl rfl (by rfl) (.ret rfl rfl rfl)

def codeC : Lean.Compiler.LCNF.Code .impure := .let ⟨fy, `y, tObj, .ctor ci #[]⟩ (.return fy)

def declC : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .forallE `x tObj tObj .default,
    params := #[pX], safe := true, value := .code codeC, inlineAttr? := none }

def dNC : LNIR0.Decl := lowered .obj (.ret 2)

theorem c_lower : lowerImpureDecl declC "" 16384 [] = .ok dNC := by rfl

/-- The result is a cell with the scalar slots `s`. -/
def IsCell (s : List (ScalarTy × BitVec 64)) (v : Val) (h : Heap) : Prop :=
  ∃ a o, v = .ptr a ∧ h.lookup? a = some o ∧ o.scalars = s

/-- Both sides give the same cell. -/
theorem twoBytes_cell : progSimFragW (progL declC) [] = true ∧
    ∃ envN, bindParamList dNC.params (eraseWorld declC.params.toList [.imm 0]) [] = some envN ∧
      OmniEval (progN dNC) envN [] {} dNC.body (IsCell [(.i8, 0), (.i8, 0)]) := by
  refine ⟨by decide, sound_one rfl (by decide) (by decide) (by decide +kernel) (by decide) c_lower rfl
    (ρ := [(fx, .imm 0)]) ⟨by decide, rfl⟩ (by rfl) ?_⟩
  exact .ctorAlloc rfl rfl (by decide) rfl rfl (by rfl) (.ret (by rfl) (by rfl) ⟨_, _, rfl, by rfl, rfl⟩)

/-- The cell is not the one slot that ingest wrote down. -/
theorem twoBytes_not_typed (env : VarEnv) :
    ¬ OmniEval (progN dNC) env [] {} dNC.body (IsCell [(.i16, 0)]) := by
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

def codeR : Lean.Compiler.LCNF.Code .impure := .let ⟨fr, `r, tU16, .sproj 0 0 fx⟩ (.return fr)

def declR : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .forallE `x tObj tU16 .default,
    params := #[pX], safe := true, value := .code codeR, inlineAttr? := none }

def dNR : LNIR0.Decl :=
  { name := mangleDeclName "" `main, params := [{ id := 0, name := (`x : Lean.Name).toString, ty := .obj, borrow := false }],
    retTy := .scalar .i16, body := .letOp 1 (.scalar .i16) (.projScalar 0 .i16) [0] (.ret 1), recursive := false }

/-- One cell with the bytes `0xcd`, `0xab`. -/
def heapR : Heap := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [(.i8, 0xcd), (.i8, 0xab)] })], nextAddr := 1 }

theorem r_lower : lowerImpureDecl declR "" 16384 [] = .ok dNR := by rfl

/-- A `UInt16` read from two bytes, the low one first. -/
theorem wide_read : progSimFragW (progL declR) [] = true ∧
    ∃ envN, bindParamList dNR.params (eraseWorld declR.params.toList [.ptr 0]) [] = some envN ∧
      OmniEval (progN dNR) envN [] heapR dNR.body (fun v _ => v = .word .i16 0xabcd) := by
  refine ⟨by decide, sound_one rfl (by decide) (by decide) (by decide +kernel) (by decide) r_lower rfl
    (ρ := [(fx, .ptr 0)]) ⟨by decide, rfl⟩ (by rfl) ?_⟩
  exact .sproj (s := .i16) rfl rfl rfl rfl (by rfl) (.ret rfl rfl rfl)

/-! ## 2. `UInt64`, `UInt16` and `UInt8` behind an object -/

/-- `structure Rec where (o : Obj) (a : UInt64) (b : UInt16) (c : UInt8)`: one object, then the bytes `a` at 0, `b` at 8,
    `c` at 10. -/
def ciRec : Lean.Compiler.LCNF.CtorInfo := { name := `Rec.mk, cidx := 0, size := 1, usize := 0, ssize := 11 }

def fa : FVarId := ⟨`a⟩
def fb : FVarId := ⟨`b⟩
def fc : FVarId := ⟨`c⟩
def ra : FVarId := ⟨`ra⟩
def rb : FVarId := ⟨`rb⟩
def rc : FVarId := ⟨`rc⟩
def fbw : FVarId := ⟨`bw⟩
def fcw : FVarId := ⟨`cw⟩
def fs : FVarId := ⟨`s⟩
def ft : FVarId := ⟨`t⟩

def pA : Lean.Compiler.LCNF.Param .impure := ⟨fa, `a, tU64, false⟩
def pB : Lean.Compiler.LCNF.Param .impure := ⟨fb, `b, tU16, false⟩
def pC : Lean.Compiler.LCNF.Param .impure := ⟨fc, `c, tU8, false⟩

/-- Write the three fields of `fy`, then `k`. -/
def setAll (k : Lean.Compiler.LCNF.Code .impure) : Lean.Compiler.LCNF.Code .impure :=
  .sset fy 1 0 fa tU64 (.sset fy 1 8 fb tU16 (.sset fy 1 10 fc tU8 k))

/-- Read the three fields of `fy` and return their sum. -/
def sumAll : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨ra, `ra, tU64, .sproj 1 0 fy⟩ (.let ⟨rb, `rb, tU16, .sproj 1 8 fy⟩ (.let ⟨rc, `rc, tU8, .sproj 1 10 fy⟩
    (.let ⟨fbw, `bw, tU64, .fap ``UInt16.toUInt64 #[.fvar rb]⟩ (.let ⟨fcw, `cw, tU64, .fap ``UInt8.toUInt64 #[.fvar rc]⟩
      (.let ⟨fs, `s, tU64, .fap ``UInt64.add #[.fvar ra, .fvar fbw]⟩
        (.let ⟨fr, `r, tU64, .fap ``UInt64.add #[.fvar fs, .fvar fcw]⟩ (.return fr)))))))

def recDecl (ret : Lean.Expr) (k : Lean.Compiler.LCNF.Code .impure) : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [],
    type := .forallE `x tObj (.forallE `a tU64 (.forallE `b tU16 (.forallE `c tU8 ret .default) .default) .default) .default,
    params := #[pX, pA, pB, pC], safe := true,
    value := .code (.let ⟨fy, `y, tObj, .ctor ciRec #[.fvar fx]⟩ (setAll k)), inlineAttr? := none }

def declSum : Lean.Compiler.LCNF.Decl .impure := recDecl tU64 sumAll
def declRec : Lean.Compiler.LCNF.Decl .impure := recDecl tObj (.return fy)

def lowerOf (d : Lean.Compiler.LCNF.Decl .impure) : LNIR0.Decl :=
  match lowerImpureDecl d "" 16384 [] with
  | .ok dN => dN
  | .error _ => default

theorem sum_lower : lowerImpureDecl declSum "" 16384 [] = .ok (lowerOf declSum) := by rfl
theorem rec_lower : lowerImpureDecl declRec "" 16384 [] = .ok (lowerOf declRec) := by rfl

def recArgs : List Val := [.imm 0, .word .i64 0x1122334455667788, .word .i16 0x99aa, .word .i8 0xbb]

/-- The environment of the source program: `recArgs` at the parameters. -/
def recEnv : LEnv :=
  [(fc, .word .i8 0xbb), (fb, .word .i16 0x99aa), (fa, .word .i64 0x1122334455667788), (fx, .imm 0)]

/-- The bytes of the three fields, each with its low byte first. -/
def recBytes : List (ScalarTy × BitVec 64) :=
  [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11, 0xaa, 0x99, 0xbb].map (.i8, ·)

/-- Made, set and read: the three fields come back. -/
theorem packed_sum : progSimFragW (progL declSum) [] = true ∧
    ∃ envN, bindParamList (lowerOf declSum).params (eraseWorld declSum.params.toList recArgs) [] = some envN ∧
      OmniEval (progN (lowerOf declSum)) envN [] {} (lowerOf declSum).body
        (fun v _ => v = .word .i64 (0x1122334455667788 + 0x99aa + 0xbb)) := by
  refine ⟨by decide, sound_one rfl (by decide) (by decide) (by decide +kernel) (by decide) sum_lower rfl
    (ρ := recEnv) ⟨by decide, rfl⟩ (by rfl) ?_⟩
  refine .ctorAlloc rfl rfl (by decide) rfl rfl (by rfl) ?_
  refine .sset (s := .i64) rfl rfl rfl rfl (.of (by rfl) (by decide)) (by rfl) ?_
  refine .sset (s := .i16) rfl rfl rfl rfl (.of (by rfl) (by decide)) (by rfl) ?_
  refine .sset (s := .i8) rfl rfl rfl rfl (.of (by rfl) (by decide)) (by rfl) ?_
  refine .sproj (s := .i64) rfl rfl rfl rfl (by rfl) ?_
  refine .sproj (s := .i16) rfl rfl rfl rfl (by rfl) ?_
  refine .sproj (s := .i8) rfl rfl rfl rfl (by rfl) ?_
  refine .fapPrim rfl rfl (by rfl) ?_
  refine .fapPrim rfl rfl (by rfl) ?_
  refine .fapPrim rfl rfl (by rfl) ?_
  refine .fapPrim rfl rfl (by rfl) ?_
  exact .ret rfl rfl rfl

/-- Made, set and returned: the eleven bytes. -/
theorem packed_cell : progSimFragW (progL declRec) [] = true ∧
    ∃ envN, bindParamList (lowerOf declRec).params (eraseWorld declRec.params.toList recArgs) [] = some envN ∧
      OmniEval (progN (lowerOf declRec)) envN [] {} (lowerOf declRec).body (IsCell recBytes) := by
  refine ⟨by decide, sound_one rfl (by decide) (by decide) (by decide +kernel) (by decide) rec_lower rfl
    (ρ := recEnv) ⟨by decide, rfl⟩ (by rfl) ?_⟩
  refine .ctorAlloc rfl rfl (by decide) rfl rfl (by rfl) ?_
  refine .sset (s := .i64) rfl rfl rfl rfl (.of (by rfl) (by decide)) (by rfl) ?_
  refine .sset (s := .i16) rfl rfl rfl rfl (.of (by rfl) (by decide)) (by rfl) ?_
  refine .sset (s := .i8) rfl rfl rfl rfl (.of (by rfl) (by decide)) (by rfl) ?_
  exact .ret (by rfl) (by rfl) ⟨_, _, rfl, by rfl, by decide⟩

/-! ## 3. Reuse -/

/-- One exclusive cell with the object `box(7)` and the scalar slots `s`. -/
def heapU (s : List (ScalarTy × BitVec 64)) : Heap :=
  { cells := [(0, { rc := 1, tag := 0, objs := [.imm 7], scalars := s })], nextAddr := 1 }

/-- One exclusive cell at address `a` with the object `box(0)` and the scalar slots `s`. -/
def heapV (a : Addr) (s : List (ScalarTy × BitVec 64)) : Heap :=
  { cells := [(a, { rc := 1, tag := 0, objs := [.imm 0], scalars := s })], nextAddr := a + 1 }

theorem release_heapU (s : List (ScalarTy × BitVec 64)) : releaseFields (heapU s) 0 1 = some (heapV 0 s) := by
  simp [releaseFields, heapU, heapV, heapRcDec, heapRcDecAux, Heap.lookup?, Heap.writeCell]

theorem reuse_heapU (s t : List (ScalarTy × BitVec 64)) :
    heapReuse (heapU s) (.ptr 0) 0 [.imm 0] t =
      if (layoutScalars s).map Prod.fst = (layoutScalars t).map Prod.fst then some (.ptr 0, heapV 0 t)
      else some (.ptr 1, heapV 1 t) := by
  simp [heapReuse, heapAlloc, heapU, heapV, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.writeCell, Heap.eraseCell,
    valWellFormed]

/-- Source: `reset` and `reuse` of the cell at address 0, the three writes, the three reads. -/
theorem reuse_source (prog : LProg) :
    LCNFEvalOn CtorObj prog ((fr, .ptr 0) :: recEnv) [] (heapU (ctorScalarArea ciRec))
      (.let ⟨ft, `t, tObj, .reset 1 fr⟩ (.let ⟨fy, `y, tObj, .reuse ft ciRec false #[.fvar fx]⟩ (setAll sumAll)))
      (fun v h => v = .word .i64 (0x1122334455667788 + 0x99aa + 0xbb) ∧ IsCell recBytes (.ptr 0) h) := by
  refine .resetExcl rfl rfl (by rfl) rfl (release_heapU _) ?_
  refine .reuseInPlace rfl rfl rfl (by rfl) ?_
  refine .sset (s := .i64) rfl rfl rfl rfl (.of (by rfl) (by decide)) (by rfl) ?_
  refine .sset (s := .i16) rfl rfl rfl rfl (.of (by rfl) (by decide)) (by rfl) ?_
  refine .sset (s := .i8) rfl rfl rfl rfl (.of (by rfl) (by decide)) (by rfl) ?_
  refine .sproj (s := .i64) rfl rfl rfl rfl (by rfl) ?_
  refine .sproj (s := .i16) rfl rfl rfl rfl (by rfl) ?_
  refine .sproj (s := .i8) rfl rfl rfl rfl (by rfl) ?_
  refine .fapPrim rfl rfl (by rfl) ?_
  refine .fapPrim rfl rfl (by rfl) ?_
  refine .fapPrim rfl rfl (by rfl) ?_
  refine .fapPrim rfl rfl (by rfl) ?_
  exact .ret rfl rfl ⟨rfl, _, _, rfl, by rfl, by decide⟩

/-- `reuse` of the cell in variable 4 with an object and the scalar fields `ss`, whose values are the variables 1, 2, 3. -/
def reuseCode (ss : List (VarId × ScalarTy)) : LNIR0.Code := .reuse 5 4 0 [0] ss (.ret 5)

def reuseEnv : VarEnv :=
  [(0, .imm 0), (1, .word .i64 0x1122334455667788), (2, .word .i16 0x99aa), (3, .word .i8 0xbb), (4, .ptr 0)]

/-- The result is the cell at address `a`, with the bytes `recBytes`. -/
def RecAt (a : Addr) (v : Val) (h : Heap) : Prop :=
  v = .ptr a ∧ ∃ o, h.lookup? a = some o ∧ o.objs = [.imm 0] ∧ o.scalars = recBytes

/-- Target: eleven bytes over eleven bytes keep the address. -/
theorem reuse_sameLayout (prog : ProgEnv) :
    OmniEval prog reuseEnv [] (heapU recBytes) (reuseCode [(1, .i64), (2, .i16), (3, .i8)]) (RecAt 0) := by
  exact .reuse rfl rfl (by rfl) ((reuse_heapU _ _).trans (ite_eq_left (by decide)))
    (.ret (by rfl) (by rfl) ⟨rfl, _, by rfl, rfl, by decide⟩)

/-- Only the bytes count: a cell made with a `UInt64` and three `UInt8` is reused in place for a `UInt64`, a `UInt16`
    and a `UInt8`, as `lean_ctor_set_uint*` see no fields. -/
theorem reuse_regrouped (prog : ProgEnv) :
    OmniEval prog reuseEnv [] (heapU (layoutScalars [(.i64, 0), (.i8, 0), (.i8, 0), (.i8, 0)]))
      (reuseCode [(1, .i64), (2, .i16), (3, .i8)]) (RecAt 0) := by
  exact .reuse rfl rfl (by rfl) ((reuse_heapU _ _).trans (ite_eq_left (by decide)))
    (.ret (by rfl) (by rfl) ⟨rfl, _, by rfl, rfl, by decide⟩)

/-- For another number of bytes LNIR0 gives the result a new address. This is an address of the semantics: C compares
    the sizes of the blocks, which are rounded to eight bytes, and gives the same block again for these ten and eleven bytes.
    The old address is dead then, so the new one may stand for its pointer. -/
theorem reuse_otherLayout (prog : ProgEnv) :
    OmniEval prog reuseEnv [] (heapU (layoutScalars [(.i64, 0), (.i16, 0)]))
      (reuseCode [(1, .i64), (2, .i16), (3, .i8)]) (RecAt 1) := by
  exact .reuse rfl rfl (by rfl) ((reuse_heapU _ _).trans (ite_eq_right (by decide)))
    (.ret (by rfl) (by rfl) ⟨rfl, _, by rfl, rfl, by decide⟩)

/-! ## 4. Reads with no meaning -/

/-- A read that `evalPrimOp` does not define has no run, whatever one asks of the result. -/
theorem read_stuck {prog : ProgEnv} {h : Heap} {off : Nat} {s : ScalarTy}
    (hs : evalPrimOp (.projScalar off s) [.ptr 0] h = none) (Q : Val → Heap → Prop) :
    ¬ OmniEval prog [(0, .ptr 0)] [] h (.letOp 1 (.scalar s) (.projScalar off s) [0] (.ret 1)) Q := by
  intro he
  cases he with
  | letOp hm hv _ => cases hm; cases hs.symm.trans hv

/-- The `sproj` of the source at the same place. -/
theorem sproj_stuck {prog : LProg} {h : Heap} {o : HeapObj} {i off : Nat} {ty : Lean.Expr} {s : ScalarTy}
    (ht : scalarOfType? ty = some s) (hl : h.lookup? 0 = some o) (hr : readLcnfScalar? o (i * 8 + off) s = none)
    (Q : Val → Heap → Prop) :
    ¬ LCNFEval prog [(fx, .ptr 0)] [] h (.let ⟨fr, `r, ty, .sproj i off fx⟩ (.return fr)) Q := by
  intro he
  cases he with
  | sproj hv ht' hx hl' hr' _ =>
    cases hv; cases hx
    rw [ht] at ht'; cases ht'
    rw [hl] at hl'; cases hl'
    rw [hr] at hr'; cases hr'
  | _ => simp_all

/-- The reads `(off, s)`, counted from the first field, that neither semantics defines on the cell at address 0 of `h`. -/
def Undefined (h : Heap) (rs : List (Nat × ScalarTy)) : Prop :=
  ∀ r ∈ rs, evalPrimOp (.projScalar r.1 r.2) [.ptr 0] h = none ∧
    ∃ o, h.lookup? 0 = some o ∧ readLcnfScalar? o r.1 r.2 = none

/-- Past the end of the eleven bytes, which are at 8 to 18: at the end, and over it. -/
theorem read_pastEnd_stuck :
    Undefined (heapU recBytes) [(19, .i8), (18, .i16), (16, .i32), (12, .i64), (40, .i8)] := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, _, rfl, by decide⟩

/-- At the offset of the object. -/
theorem read_object_stuck : Undefined (heapU recBytes) [(0, .i64), (0, .i8), (4, .i32), (7, .i16)] := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨by decide, _, rfl, by decide⟩

/-- Of a width that the slots do not give: `.i1` over bytes, `.usize` over fewer than eight, and any fixed width at or inside a `USize` field, which comes before the bytes. -/
theorem read_width_stuck :
    Undefined (heapU recBytes) [(8, .i1), (12, .usize)] ∧
    Undefined (heapU [(.usize, 5), (.i8, 1)]) [(8, .i8), (8, .i16), (8, .i64), (10, .i8), (16, .usize), (16, .i16)] := by
  constructor <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl <;> exact ⟨by decide, _, rfl, by decide⟩
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, _, rfl, by decide⟩

/-- The semantics defines a word that lies in the bytes even where it crosses fields: here the high half of the
    `UInt64`, and the `UInt16` above the two high bytes of the `UInt64`. A `.usize` is read from the eight bytes of the
    `UInt64` too; the reverse is stuck (`read_width_stuck`). The second is at offset 14, where C leaves
    `lean_ctor_get_uint32` undefined; `rtCode` refuses such a read (`RtWitness.rejects_unaligned`), and so do `simFrag` and `simFragW` (`frag_unaligned`). -/
theorem read_inBytes :
    evalPrimOp (.projScalar 12 .i32) [.ptr 0] (heapU recBytes) = some (.word .i32 0x11223344) ∧
    evalPrimOp (.projScalar 14 .i32) [.ptr 0] (heapU recBytes) = some (.word .i32 0x99aa1122) ∧
    evalPrimOp (.projScalar 8 .usize) [.ptr 0] (heapU recBytes) = some (.word .usize 0x1122334455667788) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The two reads of `read_inBytes` in the source, before the checks: they differ in the offset alone. -/
theorem frag_unaligned :
    let read (off : Nat) : Lean.Compiler.LCNF.Code .impure := .let ⟨⟨`r⟩, `r, .const ``UInt32 [], .sproj 1 off ⟨`x⟩⟩ (.return ⟨`r⟩)
    simFrag [] [] 2 (read 4) = true ∧ simFragW [] [] 2 (read 4) = true ∧
    simFrag [] [] 2 (read 6) = false ∧ simFragW [] [] 2 (read 6) = false := by decide

end LeanNative.Proofs.Ingest.ScalarWitness
