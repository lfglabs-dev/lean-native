import LeanNative.IR.LNIR0
import LeanNative.Dataflow.LowerSimd

/-!
# Pass: Certified SWAR / Bit-Sliced / $\mathbb{F}_2$-Linear / AND-Nibble / CSA Loop Specialization
(`LeanNative.Transform.SimdLoopSpecialize`)

Live production `LNIR0` pass in `Pipeline.defaultPasses` (`BuildExe.optimizeModule` /
`BuildExe.optimizeModuleCore`) combining Wave-3 closed vector/SWAR loop lowerers with live
parameterized bit-parallel SWAR and $\mathbb{F}_2$-linear loop specializations:

1. **Live Self-Tail-Recursive Kernighan Bit-Clear → Branchless 12-Op SWAR Popcount
   (`KernighanCert` / `buildSwarPopcount64Body`)**:
   - Recognizes general 2-parameter `.i64` self-tail-recursive declarations
     `f(x, acc) = if x == 0 then acc else f(x & (x - 1), acc + 1)` (in either parameter order and
     any ANF literal/operation ordering, including post-`UnpackLoops` `while` loops) and replaces
     the $O(\text{popcount}(x))$ data-dependent branching loop with 12 straight-line SWAR bit-slicing
     operations (`0` loops, `0` recursive calls) paired with `<4 x i64>` `SimdLower.swarPopcount64VecInstrs`.
2. **Live Post-`RangeSpec` Cyclic-`.jp` $\mathbb{F}_2$-Linear Shift-XOR Countdown Loop →
   4-Bit $\mathbb{F}_2$-Basis Products (`F2ShiftXorCert` / `buildF2ShiftXor4Loop`)**:
   - Traverses declaration preambles and `.cases`/`.guard` fast-path branches to recognize cyclic
     `.jp jId [s : .i32/.i64, rem : .i64]` loops updating `s ↦ (s >>> 1) ^^^ (if (s & 1) == 1 then poly else 0)`.
   - Exploits $\mathbb{F}_2$-linearity $\text{step}(a \oplus b) = \text{step}(a) \oplus \text{step}(b)$
     to fold 4 iterations per fast-loop trip, `s ↦ (s >>> 4) ⊕ ⨁ₖ ((s >>> k) & 1) * step⁴(1 ≪ k)` with the
     four products independent and the XORs in a balanced tree (`buildF2ShiftXor4Loop` says why), handing `< 4`-trip remainders to the verbatim original `.jp jId`.
3. **Closed SWAR Zero-Byte (`lowerSwarZeroSimd`), Universal AND-Nibble LUT (`lowerNibbleClassifySimd`),
   and Cost-Gated Harley–Seal CSA (`lowerTriAddSimd`) Lowerers**.
-/

namespace LeanNative.Transform.SimdLoopSpecialize

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Dataflow
open LeanNative.Backend.SimdLower

/-- Baseline 4-lane portable 256-bit SIMD hardware profile (`v4i64` / `v32i8`). -/
def defaultSimdProfile : HardwareProfile :=
  { cpuCores := 4, simdLanes := 4 }

/-- Scalar `LNIR0` instruction-count profitability gate for `nibbleClassifyOptBody`. -/
def scalarNibbleProfitable (df : Code) : Bool :=
  match matchNibbleClassifyRef? df with
  | some (_, _, bs) => decide (9 ≤ bs.length)
  | none => false

/-! ## 1. Pure 64-Bit SWAR Popcount & $\mathbb{F}_2$-Linear Shift-XOR Step Algebra -/

/-- Branchless 64-bit SWAR bit-sliced population count (`popcountSwar64 x ∈ [0, 64]`). -/
def popcountSwar64 (x : BitVec 64) : BitVec 64 :=
  let x1 := x - ((x >>> 1) &&& 0x5555555555555555#64)
  let x2 := (x1 &&& 0x3333333333333333#64) + ((x1 >>> 2) &&& 0x3333333333333333#64)
  let x3 := (x2 + (x2 >>> 4)) &&& 0x0F0F0F0F0F0F0F0F#64
  (x3 * 0x0101010101010101#64) >>> 56

/-- Runtime-parameterized `[0, %bound)` `<4 x i64>` SWAR zero-byte reduction loop in `LNIR0`
(consumed by `SimdFnLower.extractSimdPlan?` as `SimdKernelKind.swarZero64Param`). -/
def swarZeroBodyParam (bound : VarId) (init : UInt64) : Code :=
  let i := bound + 1
  let acc := bound + 2
  let m7f := bound + 3
  let t0 := bound + 4
  let t1 := bound + 5
  let t2 := bound + 6
  let t3 := bound + 7
  let mask := bound + 8
  let nextAcc := bound + 9
  let one := bound + 10
  let nextI := bound + 11
  let iInit := bound + 12
  let accInit := bound + 13
  .jp 0 [⟨i, "i", .scalar .i64, false⟩, ⟨acc, "acc", .scalar .i64, false⟩]
    (.guard (.wordUlt .i64 i bound)
      (litWord m7f 0x7F7F7F7F7F7F7F7F <|
       .letOp t0 (.scalar .i64) (.band .i64) [i, m7f] <|
       .letOp t1 (.scalar .i64) (.add .i64) [t0, m7f] <|
       .letOp t2 (.scalar .i64) (.bor .i64) [t1, i] <|
       .letOp t3 (.scalar .i64) (.bor .i64) [t2, m7f] <|
       .letOp mask (.scalar .i64) (.not .i64) [t3] <|
       .letOp nextAcc (.scalar .i64) (.add .i64) [acc, mask] <|
       litWord one 1 <|
       .letOp nextI (.scalar .i64) (.add .i64) [i, one] (.jmp 0 [nextI, nextAcc]))
      (.ret acc))
    (litWord iInit 0 (litWord accInit init (.jmp 0 [iInit, accInit])))

/-- Runtime-parameterized `[0, %bound)` `<4 x i64>` SWAR popcount reduction loop in `LNIR0`
(consumed by `SimdFnLower.extractSimdPlan?` as `SimdKernelKind.swarPopcount64Param`). -/
def swarPopcountBodyParam (bound : VarId) (init : UInt64) : Code :=
  let i := bound + 1
  let acc := bound + 2
  let c1 := bound + 3
  let c2 := bound + 4
  let c4 := bound + 5
  let c56 := bound + 6
  let m55 := bound + 7
  let m33 := bound + 8
  let m0F := bound + 9
  let m01 := bound + 10
  let t1 := bound + 11
  let t2 := bound + 12
  let x1 := bound + 13
  let t3 := bound + 14
  let t4 := bound + 15
  let t5 := bound + 16
  let x2 := bound + 17
  let t6 := bound + 18
  let t7 := bound + 19
  let x3 := bound + 20
  let t8 := bound + 21
  let pc := bound + 22
  let nextAcc := bound + 23
  let nextI := bound + 24
  let iInit := bound + 25
  let accInit := bound + 26
  .jp 0 [⟨i, "i", .scalar .i64, false⟩, ⟨acc, "acc", .scalar .i64, false⟩]
    (.guard (.wordUlt .i64 i bound)
      (litWord c1 1 <| litWord c2 2 <| litWord c4 4 <| litWord c56 56 <|
       litWord m55 0x5555555555555555 <| litWord m33 0x3333333333333333 <|
       litWord m0F 0x0F0F0F0F0F0F0F0F <| litWord m01 0x0101010101010101 <|
       .letOp t1 (.scalar .i64) (.lshr .i64) [i, c1] <|
       .letOp t2 (.scalar .i64) (.band .i64) [t1, m55] <|
       .letOp x1 (.scalar .i64) (.sub .i64) [i, t2] <|
       .letOp t3 (.scalar .i64) (.band .i64) [x1, m33] <|
       .letOp t4 (.scalar .i64) (.lshr .i64) [x1, c2] <|
       .letOp t5 (.scalar .i64) (.band .i64) [t4, m33] <|
       .letOp x2 (.scalar .i64) (.add .i64) [t3, t5] <|
       .letOp t6 (.scalar .i64) (.lshr .i64) [x2, c4] <|
       .letOp t7 (.scalar .i64) (.add .i64) [x2, t6] <|
       .letOp x3 (.scalar .i64) (.band .i64) [t7, m0F] <|
       .letOp t8 (.scalar .i64) (.mul .i64) [x3, m01] <|
       .letOp pc (.scalar .i64) (.lshr .i64) [t8, c56] <|
       .letOp nextAcc (.scalar .i64) (.add .i64) [acc, pc] <|
       .letOp nextI (.scalar .i64) (.add .i64) [i, c1] (.jmp 0 [nextI, nextAcc]))
      (.ret acc))
    (litWord iInit 0 (litWord accInit init (.jmp 0 [iInit, accInit])))

/-- Width-clamped 1-bit $\mathbb{F}_2$-linear shift-XOR step (`sTy ∈ {.i32, .i64}`). -/
def f2ShiftXorStep (sTy : ScalarTy) (poly : BitVec 64) (s : BitVec 64) : BitVec 64 :=
  let sc := sTy.clamp s
  let shr := sTy.clamp (sc >>> 1)
  if (sc &&& 1#64) == 1#64 then sTy.clamp (shr ^^^ sTy.clamp poly) else shr

/-- 4-fold composition of `f2ShiftXorStep`. -/
def f2ShiftXorStep4 (sTy : ScalarTy) (poly : BitVec 64) (s : BitVec 64) : BitVec 64 :=
  f2ShiftXorStep sTy poly
    (f2ShiftXorStep sTy poly
      (f2ShiftXorStep sTy poly
        (f2ShiftXorStep sTy poly s)))

/-! ## 2. Recognizer C1: Self-Tail-Recursive Kernighan Bit-Clear → Branchless 12-Op SWAR Popcount -/

private def litW (dst : VarId) (s : ScalarTy) (bv : BitVec 64) (k : Code) : Code :=
  .letLit dst (.scalar s) (.word s bv) k

private def binW (dst : VarId) (s : ScalarTy) (op : PrimOp) (a b : VarId) (k : Code) : Code :=
  .letOp dst (.scalar s) op [a, b] k

inductive KernHeader where
  | casesEqZero (cmpVar flagVar zVar : VarId) (xLeft stepFirst : Bool)
  | guardEqZero (zVar : VarId) (xLeft : Bool)
  | guardNonZero
  deriving Repr, DecidableEq, Inhabited, BEq

inductive KernBind where
  | lit64 (dst : VarId) (bv : BitVec 64)
  | subX1 (dst oneVar : VarId)
  | andXm1 (dst xm1Var : VarId) (xLeft : Bool)
  | addAcc1 (dst oneVar : VarId) (accLeft : Bool)
  deriving Repr, DecidableEq, Inhabited, BEq

structure KernighanCert where
  xId     : VarId
  accId   : VarId
  xFirst  : Bool
  preLits : List (VarId × BitVec 64)
  header  : KernHeader
  steps   : List KernBind
  xNext   : VarId
  accNext : VarId
  callDst : VarId
  deriving Repr, DecidableEq, Inhabited, BEq

def wrapKernLits : List (VarId × BitVec 64) → Code → Code
  | [], k => k
  | (dst, bv) :: rest, k => .letLit dst (.scalar .i64) (.word .i64 bv) (wrapKernLits rest k)

def rebuildKernSteps (xId accId : VarId) : List KernBind → Code → Code
  | [], k => k
  | b :: rest, k =>
    let next := rebuildKernSteps xId accId rest k
    match b with
    | .lit64 dst bv => .letLit dst (.scalar .i64) (.word .i64 bv) next
    | .subX1 dst oneV => .letOp dst (.scalar .i64) (.sub .i64) [xId, oneV] next
    | .andXm1 dst xm1V xLeft =>
      let args := if xLeft then [xId, xm1V] else [xm1V, xId]
      .letOp dst (.scalar .i64) (.band .i64) args next
    | .addAcc1 dst oneV accLeft =>
      let args := if accLeft then [accId, oneV] else [oneV, accId]
      .letOp dst (.scalar .i64) (.add .i64) args next

def rebuildKernBody (fnName : String) (cert : KernighanCert) : Code :=
  let callArgs := if cert.xFirst then [cert.xNext, cert.accNext] else [cert.accNext, cert.xNext]
  let stepCode :=
    rebuildKernSteps cert.xId cert.accId cert.steps
      (.call cert.callDst (.scalar .i64) fnName callArgs (.ret cert.callDst))
  let afterPre :=
    match cert.header with
    | .casesEqZero cmpV flagV zV xLeft stepFirst =>
      let eqArgs := if xLeft then [cert.xId, zV] else [zV, cert.xId]
      let stepAlt : Alt Code := .litAlt (.word .i8 0) stepCode
      let retAlt : Alt Code := .litAlt (.word .i8 1) (.ret cert.accId)
      let alts := if stepFirst then [stepAlt, retAlt] else [retAlt, stepAlt]
      .letOp cmpV (.scalar .i1) (.eq .i64) eqArgs
        (.letOp flagV (.scalar .i8) (.zext .i1 .i8) [cmpV]
          (.cases flagV alts none))
    | .guardEqZero zV xLeft =>
      let lhs := if xLeft then cert.xId else zV
      let rhs := if xLeft then zV else cert.xId
      .guard (.wordEq .i64 lhs rhs) (.ret cert.accId) stepCode
    | .guardNonZero =>
      .guard (.nonZero .i64 cert.xId) stepCode (.ret cert.accId)
  wrapKernLits cert.preLits afterPre

abbrev LitMap64 := List (VarId × BitVec 64)

def lookupLit64? (m : LitMap64) (v : VarId) : Option (BitVec 64) :=
  (m.find? (·.1 == v)).map Prod.snd

def bindLit64 (m : LitMap64) (v : VarId) (bv : BitVec 64) : LitMap64 :=
  (v, bv) :: m.filter (·.1 != v)

def eraseLit64 (m : LitMap64) (v : VarId) : LitMap64 :=
  m.filter (·.1 != v)

/-- Symbolic roles tracked while validating `KernBind` steps. -/
structure KernState where
  lits    : LitMap64
  xm1Vars : List VarId
  xNexts  : List VarId
  accNexts : List VarId

def stepKernState (xId accId : VarId) (st : KernState) : KernBind → Option KernState
  | .lit64 dst bv =>
    if dst == xId || dst == accId then none
    else some { lits := bindLit64 st.lits dst bv
                xm1Vars := st.xm1Vars.filter (· != dst)
                xNexts := st.xNexts.filter (· != dst)
                accNexts := st.accNexts.filter (· != dst) }
  | .subX1 dst oneV =>
    if dst == xId || dst == accId || lookupLit64? st.lits oneV != some 1#64 then none
    else some { lits := eraseLit64 st.lits dst
                xm1Vars := dst :: st.xm1Vars.filter (· != dst)
                xNexts := st.xNexts.filter (· != dst)
                accNexts := st.accNexts.filter (· != dst) }
  | .andXm1 dst xm1V _ =>
    if dst == xId || dst == accId || !st.xm1Vars.contains xm1V then none
    else some { lits := eraseLit64 st.lits dst
                xm1Vars := st.xm1Vars.filter (· != dst)
                xNexts := dst :: st.xNexts.filter (· != dst)
                accNexts := st.accNexts.filter (· != dst) }
  | .addAcc1 dst oneV _ =>
    if dst == xId || dst == accId || lookupLit64? st.lits oneV != some 1#64 then none
    else some { lits := eraseLit64 st.lits dst
                xm1Vars := st.xm1Vars.filter (· != dst)
                xNexts := st.xNexts.filter (· != dst)
                accNexts := dst :: st.accNexts.filter (· != dst) }

def validateKernSteps (xId accId : VarId) : KernState → List KernBind → Option KernState
  | st, [] => some st
  | st, b :: rest => do
    let st' ← stepKernState xId accId st b
    validateKernSteps xId accId st' rest

def applyKernPreLits (xId accId : VarId) : LitMap64 → List (VarId × BitVec 64) → Option LitMap64
  | m, [] => some m
  | m, (dst, bv) :: rest =>
    if dst == xId || dst == accId then none
    else applyKernPreLits xId accId (bindLit64 m dst bv) rest

def validKernCert (d : Decl) (nv0 : VarId) (cert : KernighanCert) : Bool :=
  if d.retTy != .scalar .i64 || !decide (d.maxVar < nv0) then false
  else match d.params with
    | [p0, p1] =>
      if p0.ty != .scalar .i64 || p1.ty != .scalar .i64 || p0.id == p1.id then false
      else
        let paramsMatch :=
          if cert.xFirst then cert.xId == p0.id && cert.accId == p1.id
          else cert.xId == p1.id && cert.accId == p0.id
        if !paramsMatch then false
        else match applyKernPreLits cert.xId cert.accId [] cert.preLits with
          | none => false
          | some preMap =>
            let hdrLits? : Option LitMap64 :=
              match cert.header with
              | .casesEqZero cmpV flagV zV _ _ =>
                if cmpV != cert.xId && cmpV != cert.accId &&
                   flagV != cert.xId && flagV != cert.accId &&
                   cmpV != flagV && lookupLit64? preMap zV == some 0#64 then
                  some (eraseLit64 (eraseLit64 preMap cmpV) flagV)
                else none
              | .guardEqZero zV _ =>
                if lookupLit64? preMap zV == some 0#64 then some preMap else none
              | .guardNonZero => some preMap
            match hdrLits? >>= fun hl =>
              validateKernSteps cert.xId cert.accId ⟨hl, [], [], []⟩ cert.steps with
            | none => false
            | some stEnd =>
              stEnd.xNexts.contains cert.xNext &&
              stEnd.accNexts.contains cert.accNext
    | _ => false

/-- Emit guarded 12-op branchless 64-bit SWAR popcount body (`x == 0 → ret accId`, else
`ret (accId + popcountSwar64 xId)`), allocating fresh `VarId`s strictly `≥ nv0`. -/
def buildSwarPopcount64Body (nv0 xId accId : VarId) : Code :=
  let z0  := nv0
  let c1  := nv0 + 1
  let c2  := nv0 + 2
  let c4  := nv0 + 3
  let c56 := nv0 + 4
  let m55 := nv0 + 5
  let m33 := nv0 + 6
  let m0F := nv0 + 7
  let m01 := nv0 + 8
  let t1  := nv0 + 9
  let t2  := nv0 + 10
  let x1  := nv0 + 11
  let t3  := nv0 + 12
  let t4  := nv0 + 13
  let t5  := nv0 + 14
  let x2  := nv0 + 15
  let t6  := nv0 + 16
  let t7  := nv0 + 17
  let x3  := nv0 + 18
  let t8  := nv0 + 19
  let pc  := nv0 + 20
  let res := nv0 + 21
  litW z0 .i64 0#64 <|
  .guard (.wordEq .i64 xId z0)
    (.ret accId)
    (litW c1  .i64 1#64 <|
     litW c2  .i64 2#64 <|
     litW c4  .i64 4#64 <|
     litW c56 .i64 56#64 <|
     litW m55 .i64 0x5555555555555555#64 <|
     litW m33 .i64 0x3333333333333333#64 <|
     litW m0F .i64 0x0F0F0F0F0F0F0F0F#64 <|
     litW m01 .i64 0x0101010101010101#64 <|
     binW t1  .i64 (.lshr .i64) xId c1 <|
     binW t2  .i64 (.band .i64) t1 m55 <|
     binW x1  .i64 (.sub  .i64) xId t2 <|
     binW t3  .i64 (.band .i64) x1 m33 <|
     binW t4  .i64 (.lshr .i64) x1 c2 <|
     binW t5  .i64 (.band .i64) t4 m33 <|
     binW x2  .i64 (.add  .i64) t3 t5 <|
     binW t6  .i64 (.lshr .i64) x2 c4 <|
     binW t7  .i64 (.add  .i64) x2 t6 <|
     binW x3  .i64 (.band .i64) t7 m0F <|
     binW t8  .i64 (.mul  .i64) x3 m01 <|
     binW pc  .i64 (.lshr .i64) t8 c56 <|
     binW res .i64 (.add  .i64) accId pc <|
     .ret res)

private def extractKernPreLits (p0 p1 : VarId) : Code → List (VarId × BitVec 64) × Code
  | .letLit dst (.scalar .i64) (.word .i64 bv) k =>
    if dst != p0 && dst != p1 then
      let (rest, tl) := extractKernPreLits p0 p1 k
      ((dst, bv) :: rest, tl)
    else ([], .letLit dst (.scalar .i64) (.word .i64 bv) k)
  | c => ([], c)

private def extractKernSteps (fnName : String) (xId accId : VarId) (xFirst : Bool) :
    Code → Option (List KernBind × VarId × VarId × VarId)
  | .letLit dst (.scalar .i64) (.word .i64 bv) k => do
    let (rest, xn, an, cd) ← extractKernSteps fnName xId accId xFirst k
    some (.lit64 dst bv :: rest, xn, an, cd)
  | .letOp dst (.scalar .i64) (.sub .i64) [a, b] k =>
    if a == xId then do
      let (rest, xn, an, cd) ← extractKernSteps fnName xId accId xFirst k
      some (.subX1 dst b :: rest, xn, an, cd)
    else none
  | .letOp dst (.scalar .i64) (.band .i64) [a, b] k =>
    if a == xId then do
      let (rest, xn, an, cd) ← extractKernSteps fnName xId accId xFirst k
      some (.andXm1 dst b true :: rest, xn, an, cd)
    else if b == xId then do
      let (rest, xn, an, cd) ← extractKernSteps fnName xId accId xFirst k
      some (.andXm1 dst a false :: rest, xn, an, cd)
    else none
  | .letOp dst (.scalar .i64) (.add .i64) [a, b] k =>
    if a == accId then do
      let (rest, xn, an, cd) ← extractKernSteps fnName xId accId xFirst k
      some (.addAcc1 dst b true :: rest, xn, an, cd)
    else if b == accId then do
      let (rest, xn, an, cd) ← extractKernSteps fnName xId accId xFirst k
      some (.addAcc1 dst a false :: rest, xn, an, cd)
    else none
  | .call callDst (.scalar .i64) fn [a0, a1] (.ret rDst) =>
    if fn == fnName && callDst == rDst then
      if xFirst then some ([], a0, a1, callDst)
      else some ([], a1, a0, callDst)
    else none
  | _ => none

def extractKernCert? (d : Decl) : Option KernighanCert :=
  match d.params with
  | [p0, p1] =>
    if p0.ty != .scalar .i64 || p1.ty != .scalar .i64 || p0.id == p1.id then none
    else
      let (preLits, afterPre) := extractKernPreLits p0.id p1.id d.body
      let tryOrder (xFirst : Bool) : Option KernighanCert :=
        let xId := if xFirst then p0.id else p1.id
        let accId := if xFirst then p1.id else p0.id
        let hdrStep? : Option (KernHeader × Code) :=
          match afterPre with
          | .letOp cmpV (.scalar .i1) (.eq .i64) [a, b]
              (.letOp flagV (.scalar .i8) (.zext .i1 .i8) [cSrc]
                (.cases scrut alts none)) =>
            if cSrc == cmpV && scrut == flagV then
              let alts? :=
                match alts with
                | [.litAlt (.word .i8 b1) stepC, .litAlt (.word .i8 b2) (.ret rAcc)] =>
                  if b1 == 0#64 && b2 == 1#64 && rAcc == accId then some (true, stepC) else none
                | [.litAlt (.word .i8 b1) (.ret rAcc), .litAlt (.word .i8 b2) stepC] =>
                  if b1 == 1#64 && b2 == 0#64 && rAcc == accId then some (false, stepC) else none
                | _ => none
              match alts? with
              | some (stepFirst, stepC) =>
                if a == xId then some (.casesEqZero cmpV flagV b true stepFirst, stepC)
                else if b == xId then some (.casesEqZero cmpV flagV a false stepFirst, stepC)
                else none
              | none => none
            else none
          | .guard (.wordEq .i64 a b) (.ret rAcc) stepC =>
            if rAcc == accId then
              if a == xId then some (.guardEqZero b true, stepC)
              else if b == xId then some (.guardEqZero a false, stepC)
              else none
            else none
          | .guard (.nonZero .i64 a) stepC (.ret rAcc) =>
            if a == xId && rAcc == accId then some (.guardNonZero, stepC) else none
          | _ => none
        match hdrStep? with
        | none => none
        | some (header, stepC) =>
          match extractKernSteps d.name xId accId xFirst stepC with
          | some (steps, xNext, accNext, callDst) =>
            some { xId, accId, xFirst, preLits, header, steps, xNext, accNext, callDst }
          | none => none
      match tryOrder true with
      | some c => some c
      | none => tryOrder false
  | _ => none

/-- Fail-closed certified matcher for 2-parameter `.i64` self-tail-recursive Kernighan bit-clear loops. -/
def matchKernighanDecl? (d : Decl) : Option KernighanCert :=
  let nv0 := d.maxVar + 1
  match extractKernCert? d with
  | none => none
  | some cert =>
    if validKernCert d nv0 cert && d.body.exactEq (rebuildKernBody d.name cert) then some cert
    else none

/-! ## 2b. Recognizer C1b: Self-Tail-Recursive Trailing-Zeros Bit-Shift Loop → SWAR `popcount(~x & (x - 1))` -/

/-- Branchless 64-bit SWAR count-trailing-zeros for nonzero `x : BitVec 64` via `(~~~x) &&& (x - 1#64)`. -/
def ctzSwar64 (x : BitVec 64) : BitVec 64 :=
  popcountSwar64 ((~~~x) &&& (x - 1#64))

inductive CtzBind where
  | lit64 (dst : VarId) (bv : BitVec 64)
  | bandLsb (dst oneV : VarId) (xLeft : Bool)
  | eqLsb0 (dst lsbV zeroV : VarId) (lsbLeft : Bool)
  | zextFlag (dst cmpV : VarId)
  | lshrX1 (dst oneV : VarId)
  | addAcc1 (dst oneV : VarId) (accLeft : Bool)
  deriving Repr, DecidableEq, Inhabited, BEq

inductive CtzBranch where
  | casesFlag (flagVar : VarId) (retOnZero : Bool)
  | guardEqZero (lsbV zeroV : VarId) (lsbLeft : Bool)
  | guardNonZero (lsbV : VarId)
  deriving Repr, DecidableEq, Inhabited, BEq

structure CtzShiftCert where
  xId       : VarId
  accId     : VarId
  xFirst    : Bool
  preBinds  : List CtzBind
  branch    : CtzBranch
  stepBinds : List CtzBind
  xNext     : VarId
  accNext   : VarId
  callDst   : VarId
  deriving Repr, DecidableEq, Inhabited, BEq

def rebuildCtzBinds (xId accId : VarId) : List CtzBind → Code → Code
  | [], k => k
  | b :: rest, k =>
    let next := rebuildCtzBinds xId accId rest k
    match b with
    | .lit64 dst bv => .letLit dst (.scalar .i64) (.word .i64 bv) next
    | .bandLsb dst oneV xLeft =>
      let args := if xLeft then [xId, oneV] else [oneV, xId]
      .letOp dst (.scalar .i64) (.band .i64) args next
    | .eqLsb0 dst lsbV zeroV lsbLeft =>
      let args := if lsbLeft then [lsbV, zeroV] else [zeroV, lsbV]
      .letOp dst (.scalar .i1) (.eq .i64) args next
    | .zextFlag dst cmpV =>
      .letOp dst (.scalar .i8) (.zext .i1 .i8) [cmpV] next
    | .lshrX1 dst oneV =>
      .letOp dst (.scalar .i64) (.lshr .i64) [xId, oneV] next
    | .addAcc1 dst oneV accLeft =>
      let args := if accLeft then [accId, oneV] else [oneV, accId]
      .letOp dst (.scalar .i64) (.add .i64) args next

def rebuildCtzBody (fnName : String) (cert : CtzShiftCert) : Code :=
  let callArgs := if cert.xFirst then [cert.xNext, cert.accNext] else [cert.accNext, cert.xNext]
  let stepCode :=
    rebuildCtzBinds cert.xId cert.accId cert.stepBinds
      (.call cert.callDst (.scalar .i64) fnName callArgs (.ret cert.callDst))
  let brCode :=
    match cert.branch with
    | .casesFlag flagV retOnZero =>
      let alt0 : Alt Code := .litAlt (.word .i8 0) (if retOnZero then .ret cert.accId else stepCode)
      let alt1 : Alt Code := .litAlt (.word .i8 1) (if retOnZero then stepCode else .ret cert.accId)
      let alts := if retOnZero then [alt0, alt1] else [alt1, alt0]
      .cases flagV alts none
    | .guardEqZero lsbV zeroV lsbLeft =>
      let lhs := if lsbLeft then lsbV else zeroV
      let rhs := if lsbLeft then zeroV else lsbV
      .guard (.wordEq .i64 lhs rhs) stepCode (.ret cert.accId)
    | .guardNonZero lsbV =>
      .guard (.nonZero .i64 lsbV) (.ret cert.accId) stepCode
  rebuildCtzBinds cert.xId cert.accId cert.preBinds brCode

structure CtzState where
  lits     : LitMap64
  lsbVars  : List VarId
  cmp0Vars : List VarId
  flg0Vars : List VarId
  xNexts   : List VarId
  accNexts : List VarId

def eraseCtzVar (st : CtzState) (dst : VarId) : CtzState :=
  { lits := eraseLit64 st.lits dst
    lsbVars := st.lsbVars.filter (· != dst)
    cmp0Vars := st.cmp0Vars.filter (· != dst)
    flg0Vars := st.flg0Vars.filter (· != dst)
    xNexts := st.xNexts.filter (· != dst)
    accNexts := st.accNexts.filter (· != dst) }

def stepCtzState (xId accId : VarId) (st : CtzState) : CtzBind → Option CtzState
  | .lit64 dst bv =>
    if dst == xId || dst == accId then none
    else
      let st0 := eraseCtzVar st dst
      some { st0 with lits := bindLit64 st0.lits dst bv }
  | .bandLsb dst oneV _ =>
    if dst == xId || dst == accId || lookupLit64? st.lits oneV != some 1#64 then none
    else
      let st0 := eraseCtzVar st dst
      some { st0 with lsbVars := dst :: st0.lsbVars }
  | .eqLsb0 dst lsbV zeroV _ =>
    if dst == xId || dst == accId || !st.lsbVars.contains lsbV ||
       lookupLit64? st.lits zeroV != some 0#64 then none
    else
      let st0 := eraseCtzVar st dst
      some { st0 with cmp0Vars := dst :: st0.cmp0Vars }
  | .zextFlag dst cmpV =>
    if dst == xId || dst == accId || !st.cmp0Vars.contains cmpV then none
    else
      let st0 := eraseCtzVar st dst
      some { st0 with flg0Vars := dst :: st0.flg0Vars }
  | .lshrX1 dst oneV =>
    if dst == xId || dst == accId || lookupLit64? st.lits oneV != some 1#64 then none
    else
      let st0 := eraseCtzVar st dst
      some { st0 with xNexts := dst :: st0.xNexts }
  | .addAcc1 dst oneV _ =>
    if dst == xId || dst == accId || lookupLit64? st.lits oneV != some 1#64 then none
    else
      let st0 := eraseCtzVar st dst
      some { st0 with accNexts := dst :: st0.accNexts }

def validateCtzBinds (xId accId : VarId) : CtzState → List CtzBind → Option CtzState
  | st, [] => some st
  | st, b :: rest => do
    let st' ← stepCtzState xId accId st b
    validateCtzBinds xId accId st' rest

def validCtzCert (d : Decl) (nv0 : VarId) (cert : CtzShiftCert) : Bool :=
  if d.retTy != .scalar .i64 || !decide (d.maxVar < nv0) then false
  else match d.params with
    | [p0, p1] =>
      if p0.ty != .scalar .i64 || p1.ty != .scalar .i64 || p0.id == p1.id then false
      else
        let paramsMatch :=
          if cert.xFirst then cert.xId == p0.id && cert.accId == p1.id
          else cert.xId == p1.id && cert.accId == p0.id
        if !paramsMatch then false
        else
          match validateCtzBinds cert.xId cert.accId ⟨[], [], [], [], [], []⟩ cert.preBinds with
          | none => false
          | some stPre =>
            let brOk :=
              match cert.branch with
              | .casesFlag flagV true => stPre.flg0Vars.contains flagV
              | .casesFlag _ false => false
              | .guardEqZero lsbV zeroV _ =>
                stPre.lsbVars.contains lsbV && lookupLit64? stPre.lits zeroV == some 0#64
              | .guardNonZero lsbV => stPre.lsbVars.contains lsbV
            if !brOk then false
            else
              match validateCtzBinds cert.xId cert.accId stPre cert.stepBinds with
              | none => false
              | some stEnd =>
                stEnd.xNexts.contains cert.xNext &&
                stEnd.accNexts.contains cert.accNext
    | _ => false

/-- Emit `x != 0`-guarded branchless 64-bit SWAR trailing-zeros body (`x == 0` diverges via
`.jp nj0 [] (.jmp nj0 []) (.jmp nj0 [])`, `(x & 1) != 0 → ret accId`, else
`ret (accId + popcountSwar64 ((~~~x) &&& (x - 1)))`), allocating fresh `VarId`s strictly `≥ nv0`
and fresh `JoinPointId` `nj0`. -/
def buildSwarCtz64Body (nv0 : VarId) (nj0 : JoinPointId) (xId accId : VarId) : Code :=
  let c1   := nv0
  let lsb0 := nv0 + 1
  let notX := nv0 + 2
  let xm1  := nv0 + 3
  let mask := nv0 + 4
  let c2   := nv0 + 5
  let c4   := nv0 + 6
  let c56  := nv0 + 7
  let m55  := nv0 + 8
  let m33  := nv0 + 9
  let m0F  := nv0 + 10
  let m01  := nv0 + 11
  let t1   := nv0 + 12
  let t2   := nv0 + 13
  let x1   := nv0 + 14
  let t3   := nv0 + 15
  let t4   := nv0 + 16
  let t5   := nv0 + 17
  let x2   := nv0 + 18
  let t6   := nv0 + 19
  let t7   := nv0 + 20
  let x3   := nv0 + 21
  let t8   := nv0 + 22
  let pc   := nv0 + 23
  let res  := nv0 + 24
  .guard (.nonZero .i64 xId)
    (litW c1 .i64 1#64 <|
     binW lsb0 .i64 (.band .i64) xId c1 <|
     .guard (.nonZero .i64 lsb0)
       (.ret accId)
       (.letOp notX (.scalar .i64) (.not .i64) [xId] <|
        binW xm1  .i64 (.sub  .i64) xId c1 <|
        binW mask .i64 (.band .i64) notX xm1 <|
        litW c2   .i64 2#64 <|
        litW c4   .i64 4#64 <|
        litW c56  .i64 56#64 <|
        litW m55  .i64 0x5555555555555555#64 <|
        litW m33  .i64 0x3333333333333333#64 <|
        litW m0F  .i64 0x0F0F0F0F0F0F0F0F#64 <|
        litW m01  .i64 0x0101010101010101#64 <|
        binW t1   .i64 (.lshr .i64) mask c1 <|
        binW t2   .i64 (.band .i64) t1 m55 <|
        binW x1   .i64 (.sub  .i64) mask t2 <|
        binW t3   .i64 (.band .i64) x1 m33 <|
        binW t4   .i64 (.lshr .i64) x1 c2 <|
        binW t5   .i64 (.band .i64) t4 m33 <|
        binW x2   .i64 (.add  .i64) t3 t5 <|
        binW t6   .i64 (.lshr .i64) x2 c4 <|
        binW t7   .i64 (.add  .i64) x2 t6 <|
        binW x3   .i64 (.band .i64) t7 m0F <|
        binW t8   .i64 (.mul  .i64) x3 m01 <|
        binW pc   .i64 (.lshr .i64) t8 c56 <|
        binW res  .i64 (.add  .i64) accId pc <|
        .ret res))
    (.jp nj0 [] (.jmp nj0 []) (.jmp nj0 []))

private def parseCtzOneBind? (xId accId : VarId) (lsbVars cmp0Vars : List VarId) :
    VarId → LNIRType → PrimOp → List VarId → Option CtzBind
  | dst, .scalar .i64, .band .i64, [a, b] =>
    if a == xId then some (.bandLsb dst b true)
    else if b == xId then some (.bandLsb dst a false)
    else none
  | dst, .scalar .i1, .eq .i64, [a, b] =>
    if lsbVars.contains a then some (.eqLsb0 dst a b true)
    else if lsbVars.contains b then some (.eqLsb0 dst b a false)
    else none
  | dst, .scalar .i8, .zext .i1 .i8, [c] =>
    if cmp0Vars.contains c then some (.zextFlag dst c) else none
  | dst, .scalar .i64, .lshr .i64, [a, b] =>
    if a == xId then some (.lshrX1 dst b) else none
  | dst, .scalar .i64, .add .i64, [a, b] =>
    if a == accId then some (.addAcc1 dst b true)
    else if b == accId then some (.addAcc1 dst a false)
    else none
  | _, _, _, _ => none

private def extractCtzStepBinds (fnName : String) (xId accId : VarId) (xFirst : Bool)
    (lsbVars cmp0Vars : List VarId) :
    Code → Option (List CtzBind × VarId × VarId × VarId)
  | .letLit dst (.scalar .i64) (.word .i64 bv) k =>
    if dst != xId && dst != accId then do
      let (rest, xn, an, cd) ← extractCtzStepBinds fnName xId accId xFirst
        (lsbVars.filter (· != dst)) (cmp0Vars.filter (· != dst)) k
      some (.lit64 dst bv :: rest, xn, an, cd)
    else none
  | .letOp dst ty prim args k => do
    let bnd ← parseCtzOneBind? xId accId lsbVars cmp0Vars dst ty prim args
    let lsbs' := match bnd with | .bandLsb .. => dst :: lsbVars.filter (· != dst) | _ => lsbVars.filter (· != dst)
    let cmps' := match bnd with | .eqLsb0 .. => dst :: cmp0Vars.filter (· != dst) | _ => cmp0Vars.filter (· != dst)
    let (rest, xn, an, cd) ← extractCtzStepBinds fnName xId accId xFirst lsbs' cmps' k
    some (bnd :: rest, xn, an, cd)
  | .call callDst (.scalar .i64) fn [a0, a1] (.ret rDst) =>
    if fn == fnName && callDst == rDst then
      if xFirst then some ([], a0, a1, callDst)
      else some ([], a1, a0, callDst)
    else none
  | _ => none

private def extractCtzPreAndBranch (fnName : String) (xId accId : VarId) (xFirst : Bool)
    (lsbVars cmp0Vars : List VarId) :
    Code → Option (List CtzBind × CtzBranch × List CtzBind × VarId × VarId × VarId)
  | .letLit dst (.scalar .i64) (.word .i64 bv) k =>
    if dst != xId && dst != accId then do
      let (pre, br, stp, xn, an, cd) ← extractCtzPreAndBranch fnName xId accId xFirst
        (lsbVars.filter (· != dst)) (cmp0Vars.filter (· != dst)) k
      some (.lit64 dst bv :: pre, br, stp, xn, an, cd)
    else none
  | .letOp dst ty prim args k => do
    let bnd ← parseCtzOneBind? xId accId lsbVars cmp0Vars dst ty prim args
    let lsbs' := match bnd with | .bandLsb .. => dst :: lsbVars.filter (· != dst) | _ => lsbVars.filter (· != dst)
    let cmps' := match bnd with | .eqLsb0 .. => dst :: cmp0Vars.filter (· != dst) | _ => cmp0Vars.filter (· != dst)
    let (pre, br, stp, xn, an, cd) ← extractCtzPreAndBranch fnName xId accId xFirst lsbs' cmps' k
    some (bnd :: pre, br, stp, xn, an, cd)
  | .cases flagV [.litAlt (.word .i8 b1) (.ret rAcc), .litAlt (.word .i8 b2) stepC] none =>
    if b1 == 0#64 && b2 == 1#64 && rAcc == accId then do
      let (stp, xn, an, cd) ← extractCtzStepBinds fnName xId accId xFirst lsbVars cmp0Vars stepC
      some ([], .casesFlag flagV true, stp, xn, an, cd)
    else none
  | .guard (.wordEq .i64 a b) stepC (.ret rAcc) =>
    if rAcc == accId then
      if lsbVars.contains a then do
        let (stp, xn, an, cd) ← extractCtzStepBinds fnName xId accId xFirst lsbVars cmp0Vars stepC
        some ([], .guardEqZero a b true, stp, xn, an, cd)
      else if lsbVars.contains b then do
        let (stp, xn, an, cd) ← extractCtzStepBinds fnName xId accId xFirst lsbVars cmp0Vars stepC
        some ([], .guardEqZero b a false, stp, xn, an, cd)
      else none
    else none
  | .guard (.nonZero .i64 lsbV) (.ret rAcc) stepC =>
    if rAcc == accId && lsbVars.contains lsbV then do
      let (stp, xn, an, cd) ← extractCtzStepBinds fnName xId accId xFirst lsbVars cmp0Vars stepC
      some ([], .guardNonZero lsbV, stp, xn, an, cd)
    else none
  | _ => none

def extractCtzCert? (d : Decl) : Option CtzShiftCert :=
  match d.params with
  | [p0, p1] =>
    if p0.ty != .scalar .i64 || p1.ty != .scalar .i64 || p0.id == p1.id then none
    else
      let tryOrder (xFirst : Bool) : Option CtzShiftCert :=
        let xId := if xFirst then p0.id else p1.id
        let accId := if xFirst then p1.id else p0.id
        match extractCtzPreAndBranch d.name xId accId xFirst [] [] d.body with
        | some (preBinds, branch, stepBinds, xNext, accNext, callDst) =>
          some { xId, accId, xFirst, preBinds, branch, stepBinds, xNext, accNext, callDst }
        | none => none
      match tryOrder true with
      | some c => some c
      | none => tryOrder false
  | _ => none

/-- Fail-closed certified matcher for 2-parameter `.i64` self-tail-recursive trailing-zeros loops. -/
def matchCtzDecl? (d : Decl) : Option CtzShiftCert :=
  let nv0 := d.maxVar + 1
  match extractCtzCert? d with
  | none => none
  | some cert =>
    if validCtzCert d nv0 cert && d.body.exactEq (rebuildCtzBody d.name cert) then some cert
    else none

/-! ## 3. Recognizer C2: Post-`RangeSpec` Cyclic-`.jp` $\mathbb{F}_2$-Linear Shift-XOR Loop -/

inductive F2Bind where
  | lit (dst : VarId) (ty : ScalarTy) (bv : BitVec 64)
  | subRem1 (dst one64 : VarId)
  | bandLsb (dst oneS : VarId) (sLeft : Bool)
  | eqLsb1 (dst lsbV oneS : VarId) (lsbLeft : Bool)
  | zextFlag (dst cmpV : VarId)
  | lshrS1 (dst oneS : VarId)
  | bxorPoly (dst shrV polyV : VarId) (shrLeft : Bool)
  deriving Repr, DecidableEq, Inhabited, BEq

inductive F2Header where
  | casesEqZero (cmpVar flagVar zVar : VarId) (remLeft exitFirst : Bool)
  | guardEqZero (zVar : VarId) (remLeft : Bool)
  | guardNonZero
  deriving Repr, DecidableEq, Inhabited, BEq

structure F2ShiftXorCert where
  jId       : JoinPointId
  params    : List Param
  initArgs  : List VarId
  sTy       : ScalarTy
  sFirst    : Bool
  polyBits  : BitVec 64
  preLits   : List (VarId × ScalarTy × BitVec 64)
  header    : F2Header
  preBinds  : List F2Bind
  flagVar   : VarId
  zeroFirst : Bool
  arm0Binds : List F2Bind
  arm1Binds : List F2Bind
  shr0Var   : VarId
  xor1Var   : VarId
  remNext0  : VarId
  remNext1  : VarId
  deriving Repr, DecidableEq, Inhabited, BEq

def wrapF2PreLits : List (VarId × ScalarTy × BitVec 64) → Code → Code
  | [], k => k
  | (dst, s, bv) :: rest, k => .letLit dst (.scalar s) (.word s bv) (wrapF2PreLits rest k)

def rebuildF2Binds (sTy : ScalarTy) (sId remId : VarId) : List F2Bind → Code → Code
  | [], k => k
  | b :: rest, k =>
    let next := rebuildF2Binds sTy sId remId rest k
    match b with
    | .lit dst ty bv => .letLit dst (.scalar ty) (.word ty bv) next
    | .subRem1 dst one64 => .letOp dst (.scalar .i64) (.sub .i64) [remId, one64] next
    | .bandLsb dst oneS sLeft =>
      let args := if sLeft then [sId, oneS] else [oneS, sId]
      .letOp dst (.scalar sTy) (.band sTy) args next
    | .eqLsb1 dst lsbV oneS lsbLeft =>
      let args := if lsbLeft then [lsbV, oneS] else [oneS, lsbV]
      .letOp dst (.scalar .i1) (.eq sTy) args next
    | .zextFlag dst cmpV =>
      .letOp dst (.scalar .i8) (.zext .i1 .i8) [cmpV] next
    | .lshrS1 dst oneS =>
      .letOp dst (.scalar sTy) (.lshr sTy) [sId, oneS] next
    | .bxorPoly dst shrV polyV shrLeft =>
      let args := if shrLeft then [shrV, polyV] else [polyV, shrV]
      .letOp dst (.scalar sTy) (.bxor sTy) args next

def f2PairArgs (sFirst : Bool) (sV remV : VarId) : List VarId :=
  if sFirst then [sV, remV] else [remV, sV]

def rebuildF2LoopBody (cert : F2ShiftXorCert) : Code :=
  let (sId, remId) :=
    match cert.params with
    | [p0, p1] => if cert.sFirst then (p0.id, p1.id) else (p1.id, p0.id)
    | _ => (0, 0)
  let arm0Code :=
    rebuildF2Binds cert.sTy sId remId cert.arm0Binds
      (.jmp cert.jId (f2PairArgs cert.sFirst cert.shr0Var cert.remNext0))
  let arm1Code :=
    rebuildF2Binds cert.sTy sId remId cert.arm1Binds
      (.jmp cert.jId (f2PairArgs cert.sFirst cert.xor1Var cert.remNext1))
  let alt0 : Alt Code := .litAlt (.word .i8 0) arm0Code
  let alt1 : Alt Code := .litAlt (.word .i8 1) arm1Code
  let lsbAlts := if cert.zeroFirst then [alt0, alt1] else [alt1, alt0]
  let stepCode :=
    rebuildF2Binds cert.sTy sId remId cert.preBinds (.cases cert.flagVar lsbAlts none)
  let afterPre :=
    match cert.header with
    | .casesEqZero cmpV flagV zV remLeft exitFirst =>
      let eqArgs := if remLeft then [remId, zV] else [zV, remId]
      let retAlt : Alt Code := .litAlt (.word .i8 1) (.ret sId)
      let goAlt : Alt Code := .litAlt (.word .i8 0) stepCode
      let alts := if exitFirst then [retAlt, goAlt] else [goAlt, retAlt]
      .letOp cmpV (.scalar .i1) (.eq .i64) eqArgs
        (.letOp flagV (.scalar .i8) (.zext .i1 .i8) [cmpV]
          (.cases flagV alts none))
    | .guardEqZero zV remLeft =>
      let lhs := if remLeft then remId else zV
      let rhs := if remLeft then zV else remId
      .guard (.wordEq .i64 lhs rhs) (.ret sId) stepCode
    | .guardNonZero =>
      .guard (.nonZero .i64 remId) stepCode (.ret sId)
  wrapF2PreLits cert.preLits afterPre

def rebuildF2ShiftXorLoop (cert : F2ShiftXorCert) : Code :=
  .jp cert.jId cert.params (rebuildF2LoopBody cert) (.jmp cert.jId cert.initArgs)

abbrev TypedLitMap := List (VarId × ScalarTy × BitVec 64)

def lookupTypedLit? (m : TypedLitMap) (v : VarId) : Option (ScalarTy × BitVec 64) :=
  (m.find? (·.1 == v)).map Prod.snd

def bindTypedLit (m : TypedLitMap) (v : VarId) (s : ScalarTy) (bv : BitVec 64) : TypedLitMap :=
  (v, (s, s.clamp bv)) :: m.filter (·.1 != v)

def eraseTypedLit (m : TypedLitMap) (v : VarId) : TypedLitMap :=
  m.filter (·.1 != v)

structure F2SymState where
  lits     : TypedLitMap
  remNexts : List VarId
  lsbs     : List VarId
  cmpLsbs  : List VarId
  flagLsbs : List VarId
  shrs     : List VarId
  xoreds   : List VarId

def eraseF2Var (st : F2SymState) (dst : VarId) : F2SymState :=
  { lits := eraseTypedLit st.lits dst
    remNexts := st.remNexts.filter (· != dst)
    lsbs := st.lsbs.filter (· != dst)
    cmpLsbs := st.cmpLsbs.filter (· != dst)
    flagLsbs := st.flagLsbs.filter (· != dst)
    shrs := st.shrs.filter (· != dst)
    xoreds := st.xoreds.filter (· != dst) }

def stepF2SymState (sTy : ScalarTy) (poly : BitVec 64) (sId remId : VarId)
    (st : F2SymState) : F2Bind → Option F2SymState
  | .lit dst ty bv =>
    if dst == sId || dst == remId then none
    else
      let st0 := eraseF2Var st dst
      some { st0 with lits := bindTypedLit st0.lits dst ty bv }
  | .subRem1 dst one64 =>
    if dst == sId || dst == remId || lookupTypedLit? st.lits one64 != some (.i64, 1#64) then none
    else
      let st0 := eraseF2Var st dst
      some { st0 with remNexts := dst :: st0.remNexts }
  | .bandLsb dst oneS _ =>
    if dst == sId || dst == remId || lookupTypedLit? st.lits oneS != some (sTy, 1#64) then none
    else
      let st0 := eraseF2Var st dst
      some { st0 with lsbs := dst :: st0.lsbs }
  | .eqLsb1 dst lsbV oneS _ =>
    if dst == sId || dst == remId || !st.lsbs.contains lsbV ||
       lookupTypedLit? st.lits oneS != some (sTy, 1#64) then none
    else
      let st0 := eraseF2Var st dst
      some { st0 with cmpLsbs := dst :: st0.cmpLsbs }
  | .zextFlag dst cmpV =>
    if dst == sId || dst == remId || !st.cmpLsbs.contains cmpV then none
    else
      let st0 := eraseF2Var st dst
      some { st0 with flagLsbs := dst :: st0.flagLsbs }
  | .lshrS1 dst oneS =>
    if dst == sId || dst == remId || lookupTypedLit? st.lits oneS != some (sTy, 1#64) then none
    else
      let st0 := eraseF2Var st dst
      some { st0 with shrs := dst :: st0.shrs }
  | .bxorPoly dst shrV polyV _ =>
    if dst == sId || dst == remId || !st.shrs.contains shrV ||
       lookupTypedLit? st.lits polyV != some (sTy, sTy.clamp poly) then none
    else
      let st0 := eraseF2Var st dst
      some { st0 with xoreds := dst :: st0.xoreds }

def validateF2Binds (sTy : ScalarTy) (poly : BitVec 64) (sId remId : VarId) :
    F2SymState → List F2Bind → Option F2SymState
  | st, [] => some st
  | st, b :: rest => do
    let st' ← stepF2SymState sTy poly sId remId st b
    validateF2Binds sTy poly sId remId st' rest

def applyF2PreLits (sId remId : VarId) :
    TypedLitMap → List (VarId × ScalarTy × BitVec 64) → Option TypedLitMap
  | m, [] => some m
  | m, (dst, ty, bv) :: rest =>
    if dst == sId || dst == remId then none
    else applyF2PreLits sId remId (bindTypedLit m dst ty bv) rest

def validF2Cert (nv0 : VarId) (nj0 : JoinPointId) (cert : F2ShiftXorCert) : Bool :=
  let src := rebuildF2ShiftXorLoop cert
  if !(decide (src.maxVar < nv0) && decide (src.maxJp < nj0)) then false
  else if !(cert.sTy == .i32 || cert.sTy == .i64) then false
  else if cert.polyBits != cert.sTy.clamp cert.polyBits then false
  else match cert.params, cert.initArgs with
    | [p0, p1], [_, _] =>
      if p0.id == p1.id then false
      else
        let (pS, pRem) := if cert.sFirst then (p0, p1) else (p1, p0)
        if pS.ty != .scalar cert.sTy || pRem.ty != .scalar .i64 then false
        else
          let sId := pS.id
          let remId := pRem.id
          match applyF2PreLits sId remId [] cert.preLits with
          | none => false
          | some preMap =>
            let hdrMap? : Option TypedLitMap :=
              match cert.header with
              | .casesEqZero cmpV flagV zV _ _ =>
                if cmpV != sId && cmpV != remId &&
                   flagV != sId && flagV != remId &&
                   cmpV != flagV && lookupTypedLit? preMap zV == some (.i64, 0#64) then
                  some (eraseTypedLit (eraseTypedLit preMap cmpV) flagV)
                else none
              | .guardEqZero zV _ =>
                if lookupTypedLit? preMap zV == some (.i64, 0#64) then some preMap else none
              | .guardNonZero => some preMap
            match hdrMap? >>= fun hm =>
              validateF2Binds cert.sTy cert.polyBits sId remId ⟨hm, [], [], [], [], [], []⟩ cert.preBinds with
            | none => false
            | some stPre =>
              if !stPre.flagLsbs.contains cert.flagVar then false
              else
                match validateF2Binds cert.sTy cert.polyBits sId remId stPre cert.arm0Binds,
                      validateF2Binds cert.sTy cert.polyBits sId remId stPre cert.arm1Binds with
                | some st0, some st1 =>
                  st0.shrs.contains cert.shr0Var &&
                  st0.remNexts.contains cert.remNext0 &&
                  st1.xoreds.contains cert.xor1Var &&
                  st1.remNexts.contains cert.remNext1
                | _, _ => false
    | _, _ => false

/-- Emit the guarded do-while 4-bit parallel $\mathbb{F}_2$-basis shift-XOR loop around
`rebuildF2ShiftXorLoop cert`, handing `< 4`-trip remainders directly to the original `.jp`.

The next trip needs `sNext`, so the latency of one trip bounds the loop on every CPU. Hence the four terms do not depend
on each other and the XORs form a tree. A term is the product of a bit and a constant. LLVM makes a select or a mask of
it, no multiplication, and keeps the four terms in general registers at every `--cpu` level: the form needs no knowledge of
the target. Two forms with the same value are worse. A chain of selects has four dependent pairs of operations per trip.
Masks `(-b) & c` are equal lanes, which the SLP vectorizer of `clang` packs on AVX2, AVX-512 and NEON, and each trip then
moves the state to a vector register and back. `Tests/F2LoopFormTests` checks the machine code for each target. -/
def buildF2ShiftXor4Loop (nv0 : VarId) (nj0 : JoinPointId) (cert : F2ShiftXorCert) : Code :=
  let sTy := cert.sTy
  let poly := sTy.clamp cert.polyBits
  let origBody := rebuildF2LoopBody cert
  let (initS, initRem) :=
    match cert.initArgs with
    | [a0, a1] => if cert.sFirst then (a0, a1) else (a1, a0)
    | _ => (0, 0)
  let c0 := f2ShiftXorStep4 sTy poly 1#64
  let c1 := f2ShiftXorStep4 sTy poly 2#64
  let c2 := f2ShiftXorStep4 sTy poly 4#64
  let c3 := f2ShiftXorStep4 sTy poly 8#64
  let nvFour  := nv0
  let pS      := nv0 + 1
  let pR      := nv0 + 2
  let k1Lit   := nv0 + 3
  let k2Lit   := nv0 + 4
  let k3Lit   := nv0 + 5
  let k4Lit   := nv0 + 6
  let oneSLit := nv0 + 7
  let c0Lit   := nv0 + 8
  let c1Lit   := nv0 + 9
  let c2Lit   := nv0 + 10
  let c3Lit   := nv0 + 11
  let hiVar   := nv0 + 12
  let sh1     := nv0 + 13
  let sh2     := nv0 + 14
  let sh3     := nv0 + 15
  let b0      := nv0 + 16
  let b1      := nv0 + 17
  let b2      := nv0 + 18
  let b3      := nv0 + 19
  let t0      := nv0 + 20
  let t1      := nv0 + 21
  let t2      := nv0 + 22
  let t3      := nv0 + 23
  let x01     := nv0 + 24
  let x23     := nv0 + 25
  let xAll    := nv0 + 26
  let sNext   := nv0 + 27
  let r4      := nv0 + 28
  let fastParams : List Param :=
    [ ⟨pS, "s", .scalar sTy, false⟩
    , ⟨pR, "r", .scalar .i64, false⟩ ]
  let fastBody : Code :=
    litW k1Lit sTy 1#64 <|
    litW k2Lit sTy 2#64 <|
    litW k3Lit sTy 3#64 <|
    litW k4Lit sTy 4#64 <|
    litW oneSLit sTy 1#64 <|
    litW c0Lit sTy c0 <|
    litW c1Lit sTy c1 <|
    litW c2Lit sTy c2 <|
    litW c3Lit sTy c3 <|
    binW hiVar sTy (.lshr sTy) pS k4Lit <|
    binW sh1   sTy (.lshr sTy) pS k1Lit <|
    binW sh2   sTy (.lshr sTy) pS k2Lit <|
    binW sh3   sTy (.lshr sTy) pS k3Lit <|
    binW b0    sTy (.band sTy) pS  oneSLit <|
    binW b1    sTy (.band sTy) sh1 oneSLit <|
    binW b2    sTy (.band sTy) sh2 oneSLit <|
    binW b3    sTy (.band sTy) sh3 oneSLit <|
    binW t0    sTy (.mul sTy) b0 c0Lit <|
    binW t1    sTy (.mul sTy) b1 c1Lit <|
    binW t2    sTy (.mul sTy) b2 c2Lit <|
    binW t3    sTy (.mul sTy) b3 c3Lit <|
    binW x01   sTy (.bxor sTy) t0 t1 <|
    binW x23   sTy (.bxor sTy) t2 t3 <|
    binW xAll  sTy (.bxor sTy) x01 x23 <|
    binW sNext sTy (.bxor sTy) hiVar xAll <|
    binW r4    .i64 (.sub .i64) pR nvFour <|
    .guard (.wordUlt .i64 r4 nvFour)
      (.jmp cert.jId (f2PairArgs cert.sFirst sNext r4))
      (.jmp nj0 [sNext, r4])
  .jp cert.jId cert.params origBody <|
    litW nvFour .i64 4#64 <|
    .guard (.wordUlt .i64 initRem nvFour)
      (.jmp cert.jId cert.initArgs)
      (.jp nj0 fastParams fastBody
        (.jmp nj0 [initS, initRem]))

def f2FreshVarSpan : Nat := 40

private def extractF2PreLits (sId remId : VarId) :
    Code → List (VarId × ScalarTy × BitVec 64) × Code
  | .letLit dst (.scalar s) (.word s' bv) k =>
    if s == s' && dst != sId && dst != remId then
      let (rest, tl) := extractF2PreLits sId remId k
      ((dst, s, bv) :: rest, tl)
    else ([], .letLit dst (.scalar s) (.word s' bv) k)
  | c => ([], c)

private def parseF2OneBind? (sTy : ScalarTy) (sId remId : VarId) (lits : TypedLitMap)
    (lsbs cmpLsbs shrs : List VarId) :
    VarId → LNIRType → PrimOp → List VarId → Option (F2Bind × Option (BitVec 64))
  | dst, .scalar .i64, .sub .i64, [a, b] =>
    if a == remId then some (.subRem1 dst b, none) else none
  | dst, .scalar ty, .band bTy, [a, b] =>
    if ty == sTy && bTy == sTy then
      if a == sId then some (.bandLsb dst b true, none)
      else if b == sId then some (.bandLsb dst a false, none)
      else none
    else none
  | dst, .scalar .i1, .eq eTy, [a, b] =>
    if eTy == sTy then
      if lsbs.contains a then some (.eqLsb1 dst a b true, none)
      else if lsbs.contains b then some (.eqLsb1 dst b a false, none)
      else none
    else none
  | dst, .scalar .i8, .zext .i1 .i8, [c] =>
    if cmpLsbs.contains c then some (.zextFlag dst c, none) else none
  | dst, .scalar ty, .lshr lTy, [a, b] =>
    if ty == sTy && lTy == sTy && a == sId then some (.lshrS1 dst b, none) else none
  | dst, .scalar ty, .bxor xTy, [a, b] =>
    if ty == sTy && xTy == sTy then
      if shrs.contains a then
        match lookupTypedLit? lits b with
        | some (pTy, pbv) => if pTy == sTy then some (.bxorPoly dst a b true, some pbv) else none
        | none => none
      else if shrs.contains b then
        match lookupTypedLit? lits a with
        | some (pTy, pbv) => if pTy == sTy then some (.bxorPoly dst b a false, some pbv) else none
        | none => none
      else none
    else none
  | _, _, _, _ => none

private def extractF2ArmBinds (jId : JoinPointId) (sTy : ScalarTy) (sId remId : VarId)
    (sFirst : Bool) :
    TypedLitMap → List VarId → List VarId → List VarId → Option (BitVec 64) → Code →
      Option (List F2Bind × Option (BitVec 64) × VarId × VarId)
  | _, _, _, _, poly?, .jmp backJ [a0, a1] =>
    if backJ == jId then
      let (sv, rv) := if sFirst then (a0, a1) else (a1, a0)
      some ([], poly?, sv, rv)
    else none
  | lits, lsbs, cmps, shrs, poly?, .letLit dst (.scalar s) (.word s' bv) k =>
    if s == s' && dst != sId && dst != remId then do
      let lits' := bindTypedLit lits dst s bv
      let (rest, pOut, sv, rv) ← extractF2ArmBinds jId sTy sId remId sFirst
        lits' (lsbs.filter (· != dst)) (cmps.filter (· != dst)) (shrs.filter (· != dst)) poly? k
      some (.lit dst s bv :: rest, pOut, sv, rv)
    else none
  | lits, lsbs, cmps, shrs, poly?, .letOp dst ty prim args k => do
    let (bnd, pFound?) ← parseF2OneBind? sTy sId remId lits lsbs cmps shrs dst ty prim args
    let lits' := eraseTypedLit lits dst
    let lsbs' := match bnd with | .bandLsb .. => dst :: lsbs.filter (· != dst) | _ => lsbs.filter (· != dst)
    let cmps' := match bnd with | .eqLsb1 .. => dst :: cmps.filter (· != dst) | _ => cmps.filter (· != dst)
    let shrs' := match bnd with | .lshrS1 .. => dst :: shrs.filter (· != dst) | _ => shrs.filter (· != dst)
    let polyNext? := match pFound? with | some p => some p | none => poly?
    let (rest, pOut, sv, rv) ← extractF2ArmBinds jId sTy sId remId sFirst lits' lsbs' cmps' shrs' polyNext? k
    some (bnd :: rest, pOut, sv, rv)
  | _, _, _, _, _, _ => none

private def extractF2PreAndCases (jId : JoinPointId) (sTy : ScalarTy) (sId remId : VarId)
    (sFirst : Bool) :
    TypedLitMap → List VarId → List VarId → List VarId → Code →
      Option (List F2Bind × VarId × Bool × List F2Bind × List F2Bind × BitVec 64 × VarId × VarId × VarId × VarId)
  | lits, lsbs, cmps, shrs, .cases flagRaw alts none => do
    let splitAlts? :=
      match alts with
      | [.litAlt (.word .i8 b1) c0, .litAlt (.word .i8 b2) c1] =>
        if b1 == 0#64 && b2 == 1#64 then some (true, c0, c1)
        else if b1 == 1#64 && b2 == 0#64 then some (false, c1, c0)
        else none
      | _ => none
    let (zeroFirst, arm0C, arm1C) ← splitAlts?
    let (b0s, _, shr0V, remN0) ← extractF2ArmBinds jId sTy sId remId sFirst lits lsbs cmps shrs none arm0C
    let (b1s, poly?, xor1V, remN1) ← extractF2ArmBinds jId sTy sId remId sFirst lits lsbs cmps shrs none arm1C
    let poly ← poly?
    some ([], flagRaw, zeroFirst, b0s, b1s, sTy.clamp poly, shr0V, xor1V, remN0, remN1)
  | lits, lsbs, cmps, shrs, .letLit dst (.scalar s) (.word s' bv) k =>
    if s == s' && dst != sId && dst != remId then do
      let lits' := bindTypedLit lits dst s bv
      let (rest, fl, zf, b0s, b1s, poly, s0, x1, r0, r1) ←
        extractF2PreAndCases jId sTy sId remId sFirst
          lits' (lsbs.filter (· != dst)) (cmps.filter (· != dst)) (shrs.filter (· != dst)) k
      some (.lit dst s bv :: rest, fl, zf, b0s, b1s, poly, s0, x1, r0, r1)
    else none
  | lits, lsbs, cmps, shrs, .letOp dst ty prim args k => do
    let (bnd, _) ← parseF2OneBind? sTy sId remId lits lsbs cmps shrs dst ty prim args
    let lits' := eraseTypedLit lits dst
    let lsbs' := match bnd with | .bandLsb .. => dst :: lsbs.filter (· != dst) | _ => lsbs.filter (· != dst)
    let cmps' := match bnd with | .eqLsb1 .. => dst :: cmps.filter (· != dst) | _ => cmps.filter (· != dst)
    let shrs' := match bnd with | .lshrS1 .. => dst :: shrs.filter (· != dst) | _ => shrs.filter (· != dst)
    let (rest, fl, zf, b0s, b1s, poly, s0, x1, r0, r1) ←
      extractF2PreAndCases jId sTy sId remId sFirst lits' lsbs' cmps' shrs' k
    some (bnd :: rest, fl, zf, b0s, b1s, poly, s0, x1, r0, r1)
  | _, _, _, _, _ => none

def extractF2ShiftXorCert? (c : Code) : Option F2ShiftXorCert :=
  match c with
  | .jp jId [p0, p1] loopBody (.jmp jmpId [i0, i1]) =>
    if jId != jmpId || p0.id == p1.id then none
    else
      let tryOrder (sFirst : Bool) : Option F2ShiftXorCert :=
        let (pS, pRem) := if sFirst then (p0, p1) else (p1, p0)
        match pS.ty with
        | .scalar sTy =>
          if !(sTy == .i32 || sTy == .i64) || pRem.ty != .scalar .i64 then none
          else
            let sId := pS.id
            let remId := pRem.id
            let (preLits, afterPre) := extractF2PreLits sId remId loopBody
            let hdrStep? : Option (F2Header × Code) :=
              match afterPre with
              | .letOp cmpV (.scalar .i1) (.eq .i64) [a, b]
                  (.letOp flagV (.scalar .i8) (.zext .i1 .i8) [cSrc]
                    (.cases scrut alts none)) =>
                if cSrc == cmpV && scrut == flagV then
                  let alts? :=
                    match alts with
                    | [.litAlt (.word .i8 b1) (.ret rS), .litAlt (.word .i8 b2) stepC] =>
                      if b1 == 1#64 && b2 == 0#64 && rS == sId then some (true, stepC) else none
                    | [.litAlt (.word .i8 b1) stepC, .litAlt (.word .i8 b2) (.ret rS)] =>
                      if b1 == 0#64 && b2 == 1#64 && rS == sId then some (false, stepC) else none
                    | _ => none
                  match alts? with
                  | some (exitFirst, stepC) =>
                    if a == remId then some (.casesEqZero cmpV flagV b true exitFirst, stepC)
                    else if b == remId then some (.casesEqZero cmpV flagV a false exitFirst, stepC)
                    else none
                  | none => none
                else none
              | .guard (.wordEq .i64 a b) (.ret rS) stepC =>
                if rS == sId then
                  if a == remId then some (.guardEqZero b true, stepC)
                  else if b == remId then some (.guardEqZero a false, stepC)
                  else none
                else none
              | .guard (.nonZero .i64 a) stepC (.ret rS) =>
                if a == remId && rS == sId then some (.guardNonZero, stepC) else none
              | _ => none
            match hdrStep? with
            | none => none
            | some (header, stepC) =>
              match applyF2PreLits sId remId [] preLits with
              | none => none
              | some preMap =>
                let hm :=
                  match header with
                  | .casesEqZero cmpV flagV _ _ _ => eraseTypedLit (eraseTypedLit preMap cmpV) flagV
                  | _ => preMap
                match extractF2PreAndCases jId sTy sId remId sFirst hm [] [] [] stepC with
                | some (preBinds, flagVar, zeroFirst, arm0Binds, arm1Binds, polyBits, shr0Var, xor1Var, remNext0, remNext1) =>
                  some {
                    jId, params := [p0, p1], initArgs := [i0, i1]
                    sTy, sFirst, polyBits, preLits, header, preBinds, flagVar
                    zeroFirst, arm0Binds, arm1Binds, shr0Var, xor1Var, remNext0, remNext1
                  }
                | none => none
        | _ => none
      match tryOrder true with
      | some cert => some cert
      | none => tryOrder false
  | _ => none

/-- Fail-closed certified matcher for cyclic-`.jp` $\mathbb{F}_2$-linear shift-XOR countdown loops. -/
def matchF2ShiftXor? (nv0 : VarId) (nj0 : JoinPointId) (c : Code) : Option F2ShiftXorCert :=
  match extractF2ShiftXorCert? c with
  | none => none
  | some cert =>
    if validF2Cert nv0 nj0 cert && c.exactEq (rebuildF2ShiftXorLoop cert) then some cert
    else none

/-! ## 4. Context Traversal, Eligibility Helpers & Unified `specializeDeclWithPlan` -/

mutual

def hasTwoParamCyclicJpAlt : Alt Code → Bool
  | .ctorAlt _ _ _ b | .litAlt _ b => hasTwoParamCyclicJp b

def hasTwoParamCyclicJpAlts : List (Alt Code) → Bool
  | [] => false
  | a :: rest => hasTwoParamCyclicJpAlt a || hasTwoParamCyclicJpAlts rest

def hasTwoParamCyclicJpOpt : Option Code → Bool
  | none => false
  | some c => hasTwoParamCyclicJp c

/-- True iff `c` contains at least one 2-parameter `.jp j [_, _] _ (.jmp j [_, _])` site. -/
def hasTwoParamCyclicJp : Code → Bool
  | .jp jId [_, _] b (.jmp jmpId [_, _]) => (jId == jmpId) || hasTwoParamCyclicJp b
  | .jp _ _ b k => hasTwoParamCyclicJp b || hasTwoParamCyclicJp k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => hasTwoParamCyclicJp k
  | .cases _ alts def? => hasTwoParamCyclicJpAlts alts || hasTwoParamCyclicJpOpt def?
  | .guard _ f r => hasTwoParamCyclicJp f || hasTwoParamCyclicJp r
  | .jmp .. | .ret _ | .unreachable => false

end

mutual

def walkF2Alt (nv : VarId) (nj : JoinPointId) :
    Alt Code → Alt Code × VarId × JoinPointId × List (JoinPointId × Bool)
  | .ctorAlt t ob sb b =>
    let (b', nv', nj', s) := walkF2Code nv nj b
    (.ctorAlt t ob sb b', nv', nj', s)
  | .litAlt l b =>
    let (b', nv', nj', s) := walkF2Code nv nj b
    (.litAlt l b', nv', nj', s)

def walkF2Alts (nv : VarId) (nj : JoinPointId) :
    List (Alt Code) → List (Alt Code) × VarId × JoinPointId × List (JoinPointId × Bool)
  | [] => ([], nv, nj, [])
  | a :: rest =>
    let (a', nv1, nj1, s1) := walkF2Alt nv nj a
    let (r', nv2, nj2, s2) := walkF2Alts nv1 nj1 rest
    (a' :: r', nv2, nj2, s1 ++ s2)

def walkF2Opt (nv : VarId) (nj : JoinPointId) :
    Option Code → Option Code × VarId × JoinPointId × List (JoinPointId × Bool)
  | none => (none, nv, nj, [])
  | some c =>
    let (c', nv', nj', s) := walkF2Code nv nj c
    (some c', nv', nj', s)

/-- Traverse context prefixes, branches, and unmatched `.jp` bodies (such as `RangeSpec` outer
re-test `.jp` wrappers) to specialize 2-parameter cyclic $\mathbb{F}_2$-linear shift-XOR `.jp` loops. -/
def walkF2Code (nv : VarId) (nj : JoinPointId) :
    Code → Code × VarId × JoinPointId × List (JoinPointId × Bool)
  | .letLit dst ty lit k =>
    let (k', nv', nj', s) := walkF2Code nv nj k
    (.letLit dst ty lit k', nv', nj', s)
  | .letOp dst ty op args k =>
    let (k', nv', nj', s) := walkF2Code nv nj k
    (.letOp dst ty op args k', nv', nj', s)
  | .alloc dst tag objs scs k =>
    let (k', nv', nj', s) := walkF2Code nv nj k
    (.alloc dst tag objs scs k', nv', nj', s)
  | .reuse dst slot tag objs scs k =>
    let (k', nv', nj', s) := walkF2Code nv nj k
    (.reuse dst slot tag objs scs k', nv', nj', s)
  | .rcInc src n k =>
    let (k', nv', nj', s) := walkF2Code nv nj k
    (.rcInc src n k', nv', nj', s)
  | .rcDec src n k =>
    let (k', nv', nj', s) := walkF2Code nv nj k
    (.rcDec src n k', nv', nj', s)
  | .call dst ty fn args k =>
    let (k', nv', nj', s) := walkF2Code nv nj k
    (.call dst ty fn args k', nv', nj', s)
  | .cases scrut alts def? =>
    let (alts', nv1, nj1, s1) := walkF2Alts nv nj alts
    let (def', nv2, nj2, s2) := walkF2Opt nv1 nj1 def?
    (.cases scrut alts' def', nv2, nj2, s1 ++ s2)
  | .guard cond fast ref =>
    let (f', nv1, nj1, s1) := walkF2Code nv nj fast
    let (r', nv2, nj2, s2) := walkF2Code nv1 nj1 ref
    (.guard cond f' r', nv2, nj2, s1 ++ s2)
  | .jp jId params body k =>
    let whole := Code.jp jId params body k
    match matchF2ShiftXor? nv nj whole with
    | some cert =>
      (buildF2ShiftXor4Loop nv nj cert, nv + f2FreshVarSpan, nj + 1, [(jId, true)])
    | none =>
      let ownSite :=
        match params, k with
        | [_, _], .jmp jmpId [_, _] => if jId == jmpId then [(jId, false)] else []
        | _, _ => []
      let (body', nv1, nj1, sb) := walkF2Code nv nj body
      let (k', nv2, nj2, sk) := walkF2Code nv1 nj1 k
      (.jp jId params body' k', nv2, nj2, ownSite ++ sb ++ sk)
  | .jmp jId args => (.jmp jId args, nv, nj, [])
  | .ret src => (.ret src, nv, nj, [])
  | .unreachable => (.unreachable, nv, nj, [])

end

/-- True iff `d` is a 2-parameter `.i64` declaration calling `d.name`. -/
def isTwoParamI64SelfRec (d : Decl) : Bool :=
  d.retTy == .scalar .i64 &&
  (match d.params with
   | [p0, p1] => p0.ty == .scalar .i64 && p1.ty == .scalar .i64
   | _ => false) &&
  d.body.callees.contains d.name

/-- Eligibility pre-filter covering all closed `.i64`, 2-param `.i64` self-recursive, and
nested 2-param cyclic `.jp` declarations. -/
def eligibleDecl (d : Decl) : Bool :=
  (d.params.isEmpty && d.retTy == .scalar .i64) ||
  isTwoParamI64SelfRec d ||
  hasTwoParamCyclicJp d.body

/-- Attempt certified SIMD/SWAR/$\mathbb{F}_2$-linear specialization on `d`, returning the
specialized `Decl`, its `Dataflow.Lowered` plan, and decision site records `(isDeclSite, siteId, applied)`. -/
def specializeDeclFull (h : HardwareProfile := defaultSimdProfile) (d : Decl) :
    Decl × Lowered × List (Bool × Nat × Bool) :=
  if d.params.isEmpty && d.retTy == .scalar .i64 then
    let closedSite (applied : Bool) : List (Bool × Nat × Bool) :=
      match d.body with
      | .jp 0 .. => [(false, 0, applied)]
      | _ => []
    match lowerSwarZeroSimd d.body h 4 with
    | .simd body' v => ({ d with body := body' }, .simd body' v, closedSite true)
    | _ =>
      match lowerNibbleClassifySimd d.body true with
      | .simd body' v =>
        let app := scalarNibbleProfitable d.body
        let d' := if app then { d with body := body' } else d
        (d', .simd body' v, closedSite app)
      | _ =>
        match lowerNibbleClassifySimd d.body false with
        | .simd body' v =>
          let app := scalarNibbleProfitable d.body
          let d' := if app then { d with body := body' } else d
          (d', .simd body' v, closedSite app)
        | _ =>
          match lowerTriAddSimd d.body h 4 with
          | .simd body' v => ({ d with body := body' }, .simd body' v, closedSite false)
          | _ =>
            if hasTwoParamCyclicJp d.body then
              let (b', _, _, jSites) := walkF2Code (d.maxVar + 1) (d.body.maxJp + 1) d.body
              let f2Sites := jSites.map fun (jId, app) => (false, jId, app)
              let topIsTwoParamJp0 :=
                match d.body with
                | .jp 0 [_, _] _ (.jmp 0 [_, _]) => true
                | _ => false
              let allSites := if topIsTwoParamJp0 then f2Sites else closedSite false ++ f2Sites
              ({ d with body := b' }, .sequential b', allSites)
            else
              (d, .sequential d.body, closedSite false)
  else if isTwoParamI64SelfRec d then
    match matchKernighanDecl? d with
    | some cert =>
      let body' := buildSwarPopcount64Body (d.maxVar + 1) cert.xId cert.accId
      ({ d with body := body' }, .sequential body', [(true, 0, true)])
    | none =>
      match matchCtzDecl? d with
      | some cert =>
        let body' := buildSwarCtz64Body (d.maxVar + 1) (d.body.maxJp + 1) cert.xId cert.accId
        ({ d with body := body' }, .sequential body', [(true, 0, true)])
      | none =>
        if hasTwoParamCyclicJp d.body then
          let (b', _, _, jSites) := walkF2Code (d.maxVar + 1) (d.body.maxJp + 1) d.body
          ({ d with body := b' }, .sequential b',
           (true, 0, false) :: jSites.map fun (jId, app) => (false, jId, app))
        else
          (d, .sequential d.body, [(true, 0, false)])
  else if hasTwoParamCyclicJp d.body then
    let (b', _, _, jSites) := walkF2Code (d.maxVar + 1) (d.body.maxJp + 1) d.body
    ({ d with body := b' }, .sequential b', jSites.map fun (jId, app) => (false, jId, app))
  else
    (d, .sequential d.body, [])

def specializeDeclWithPlan (h : HardwareProfile := defaultSimdProfile) (d : Decl) :
    Decl × Lowered :=
  let (d', low, _) := specializeDeclFull h d
  (d', low)

def runDecl (d : Decl) : Decl :=
  (specializeDeclFull defaultSimdProfile d).1

def runModule (m : Module) : Module :=
  { moduleName := m.moduleName
    decls := m.decls.map runDecl
    externSigs := m.externSigs
    constReads := m.constReads }

/-- Collect all certified `VectorLoop` plans emitted across `m` by `SimdLoopSpecialize`. -/
def collectSimdPlans (m : Module) (h : HardwareProfile := defaultSimdProfile) :
    List (String × VectorLoop) :=
  m.decls.filterMap fun d =>
    match (specializeDeclWithPlan h d).2 with
    | .simd _ v => some (d.name, v)
    | _ => none

end LeanNative.Transform.SimdLoopSpecialize
