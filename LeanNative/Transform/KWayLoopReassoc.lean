import LeanNative.IR.LNIR0
import LeanNative.Dataflow.Lower

/-!
# Pass: Superscalar 4-Way Loop Reassociation & $O(\log n)$ Affine Loop Collapsing
(`LeanNative.Transform.KWayLoopReassoc`)

Live production `LNIR0` pass in `Pipeline.defaultPasses` (`BuildExe.optimizeModule` /
`BuildExe.optimizeModuleCore`) consuming the unified monoid / commutative-monoid /
affine-composition foundation in `LeanNative.Dataflow.Recurrence` and `LeanNative.Dataflow.Lower`:

1. **General Post-`RangeSpec` Cyclic-`.jp` Superscalar 4-Way Countdown Reduction Splitting
   (`CountdownRedCert` / `buildKWay4Countdown`)**:
   - Traverses declaration preambles and `.cases` / `.guard` arms (including `RangeSpec` fast-path
     branches) to recognize general cyclic `.jp jId params loopBody (.jmp jId initArgs)` `.i64`
     countdown reductions over any associative + commutative word monoid
     `RedOp64 ∈ {.add, .bxor, .bor, .band}` — supporting arbitrary invariant parameter positions,
     re-bound `RangeSpec` ANF temporaries (`DagRef` SSA extraction), and both unconditional
     (`acc := acc ⊕ term`) and conditional 2-arm filter-reductions (`if cond then acc := acc ⊕ val`).
   - Emits a guarded do-while 4-way superscalar accumulator loop `jp freshJ [r, hit, a0, a1, a2, a3]`
     advancing `r -= 4` while `4 ≤ r` with branchless `PrimOp.select` per lane, tree-reducing
     `((a0 ⊕ a1) ⊕ (a2 ⊕ a3))` on exit into the verbatim original `.jp jId` for the `< 4`-trip
     scalar remainder (preserving unconditional `OmniEval` `PassSound` with zero parameter-typing
     assumptions).
2. **Dynamic & Closed Range Square-Sum 4-Way Splitting (`kWaySquareBodyParam4` / `kWaySquareBody 4`)**.
3. **$O(\log n)$ Non-Commutative Affine Loop Collapsing (`monoidBinPow AffineU64.comp`)**.
-/

namespace LeanNative.Transform.KWayLoopReassoc

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Dataflow

/-! ## 1. Existing Closed / Parameterized Square & $O(\log n)$ Affine Recognizers -/

/-- Fail-closed AST recognizer for `squareBodyParam bound init`. -/
def matchSquareBodyParam? (c : Code) : Option (VarId × UInt64) :=
  match c with
  | .jp 0 [⟨i0, _, .scalar .i64, false⟩, ⟨_, _, .scalar .i64, false⟩]
      (.guard (.wordUlt .i64 iG bound) _ _)
      (.letLit _ (.scalar .i64) (.word .i64 _)
        (.letLit _ (.scalar .i64) (.word .i64 initBV) _)) =>
    let init := UInt64.ofBitVec initBV
    if i0 == bound + 1 && iG == i0 && c.exactEq (squareBodyParam bound init) then
      some (bound, init)
    else none
  | _ => none

/-- Fail-closed AST recognizer for `squareBody 0 hi init`, gated at `4 ≤ hi.toNat`. -/
def matchSquareBodyClosed? (c : Code) : Option (UInt64 × UInt64) :=
  match c with
  | .jp 0 _ (.letLit 2 (.scalar .i64) (.word .i64 hiBV) _)
      (.letLit 7 (.scalar .i64) (.word .i64 _)
        (.letLit 8 (.scalar .i64) (.word .i64 initBV) _)) =>
    let hi := UInt64.ofBitVec hiBV
    let init := UInt64.ofBitVec initBV
    if 4 ≤ hi.toNat && c.exactEq (squareBody 0 hi init) then
      some (hi, init)
    else none
  | _ => none

/-- Fail-closed AST recognizer for `affineLoopBody hi a b init`, gated at `2 ≤ hi.toNat`. -/
def matchAffineLoopClosed? (c : Code) : Option (UInt64 × UInt64 × UInt64 × UInt64) :=
  match c with
  | .jp 0 _
      (.letLit 2 (.scalar .i64) (.word .i64 hiBV)
        (.guard _
          (.letLit 3 (.scalar .i64) (.word .i64 aBV)
            (.letOp 4 _ _ _
              (.letLit 5 (.scalar .i64) (.word .i64 bBV) _))) _))
      (.letLit 9 (.scalar .i64) (.word .i64 _)
        (.letLit 10 (.scalar .i64) (.word .i64 initBV) _)) =>
    let hi := UInt64.ofBitVec hiBV
    let a := UInt64.ofBitVec aBV
    let b := UInt64.ofBitVec bBV
    let init := UInt64.ofBitVec initBV
    if 2 ≤ hi.toNat && c.exactEq (affineLoopBody hi a b init) then
      some (hi, a, b, init)
    else none
  | _ => none

/-! ## 2. General Post-`RangeSpec` Cyclic-`.jp` `.i64` Countdown Monoid Reduction Certificate -/

/-- Associative + commutative 64-bit word reduction monoids. -/
inductive RedOp64 where
  | add | bxor | bor | band
  deriving Repr, DecidableEq, Inhabited, BEq

def RedOp64.prim : RedOp64 → PrimOp
  | .add  => .add .i64
  | .bxor => .bxor .i64
  | .bor  => .bor .i64
  | .band => .band .i64

def RedOp64.eval : RedOp64 → BitVec 64 → BitVec 64 → BitVec 64
  | .add  => (· + ·)
  | .bxor => (· ^^^ ·)
  | .bor  => (· ||| ·)
  | .band => (· &&& ·)

def RedOp64.idBits : RedOp64 → BitVec 64
  | .add | .bxor | .bor => 0#64
  | .band => BitVec.allOnes 64

def matchRedOp64? : PrimOp → Option RedOp64
  | .add .i64  => some .add
  | .bxor .i64 => some .bxor
  | .bor .i64  => some .bor
  | .band .i64 => some .band
  | _ => none

/-- Abstract SSA value reference inside an accumulator-independent loop-step DAG. -/
inductive DagRef where
  | invParam (slot : Nat)
  | curIv
  | node (idx : Nat)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Pure scalar ANF node inside a loop-step DAG. -/
inductive DagNode where
  | lit (ty : ScalarTy) (bits : BitVec 64)
  | op  (ty : ScalarTy) (prim : PrimOp) (args : List DagRef)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Source-aligned step instruction pairing original `VarId` bindings with resolved `DagNode`. -/
structure CertStep where
  dst     : VarId
  node    : DagNode
  rawArgs : List VarId
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Countdown loop exit header shapes (`rem == 0 → ret acc`). -/
inductive CountdownHeader where
  | casesEqZero (cmpVar flagVar zVar : VarId) (ivLeft exitFirst : Bool)
  | guardEqZero (zVar : VarId) (ivLeft : Bool)
  | guardNonZero
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Reduction tail shapes at the end of a countdown iteration. -/
inductive CountdownTail where
  | uncond (accDst termRaw ivNextRaw : VarId) (accLeft : Bool) (backArgs : List VarId)
  | condCases (flagRaw accDst termRaw ivNextRaw : VarId)
      (skipFirst accLeft : Bool) (backArgsSkip backArgsHit : List VarId)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Complete fail-closed certificate for a cyclic `.jp` `.i64` countdown reduction loop. -/
structure CountdownRedCert where
  jId       : JoinPointId
  params    : List Param
  initArgs  : List VarId
  ivSlot    : Nat
  accSlot   : Nat
  redOp     : RedOp64
  preLits   : List (VarId × ScalarTy × BitVec 64)
  header    : CountdownHeader
  steps     : List CertStep
  oneIdx    : Nat
  ivSubIdx  : Nat
  termRef   : DagRef
  flagIdx?  : Option Nat
  tail      : CountdownTail
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Whitelist of pure scalar `PrimOp`s that neither touch the heap nor depend on `ProgEnv`. -/
def isPureScalarPrim : PrimOp → Bool
  | .copy
  | .add _ | .sub _ | .mul _
  | .udiv _ | .urem _ | .sdiv _ | .srem _
  | .band _ | .bor _ | .bxor _
  | .shl _ | .lshr _ | .ashr _
  | .eq _ | .ne _ | .ult _ | .ule _ | .slt _ | .sle _
  | .not _ | .neg _
  | .zext _ _ | .sext _ _ | .trunc _ _
  | .select _ => true
  | .box _ | .unbox _ | .projObj _ | .projScalar _ _
  | .ctorTag | .isShared | .fnAddr _ => false

/-- True iff every successful `evalPrimOp prim` call is guaranteed to return `Val.word .i64 _`. -/
def primAlwaysOutI64 : PrimOp → Bool
  | .add .i64 | .sub .i64 | .mul .i64
  | .udiv .i64 | .urem .i64 | .sdiv .i64 | .srem .i64
  | .band .i64 | .bor .i64 | .bxor .i64
  | .shl .i64 | .lshr .i64 | .ashr .i64
  | .not .i64 | .neg .i64 | .select .i64
  | .zext _ .i64 | .sext _ .i64 | .trunc _ .i64 => true
  | _ => false

def allDagNodes (cert : CountdownRedCert) : List DagNode :=
  cert.preLits.map (fun (_, s, bv) => DagNode.lit s bv) ++ cert.steps.map (·.node)

/-- Verify statically that a `DagRef` node always produces a `Val.word .i64 _` when evaluated. -/
def dagNodeAlwaysI64 (nodes : List DagNode) : Nat → DagRef → Bool
  | _, .curIv => true
  | _, .invParam _ => false
  | 0, .node _ => false
  | fuel + 1, .node idx =>
    match nodes[idx]? with
    | some (.lit .i64 _) => true
    | some (.op _ .copy [src]) => dagNodeAlwaysI64 nodes fuel src
    | some (.op _ prim _) => primAlwaysOutI64 prim
    | _ => false

/-! ### Reconstructor (`rebuildSourceLoop`) & Fail-Closed Validator (`validCert`) -/

def wrapPreLits : List (VarId × ScalarTy × BitVec 64) → Code → Code
  | [], k => k
  | (dst, s, bv) :: rest, k => .letLit dst (.scalar s) (.word s bv) (wrapPreLits rest k)

def rebuildSteps : List CertStep → Code → Code
  | [], k => k
  | st :: rest, k =>
    let next := rebuildSteps rest k
    match st.node with
    | .lit s bv => .letLit st.dst (.scalar s) (.word s bv) next
    | .op s prim _ => .letOp st.dst (.scalar s) prim st.rawArgs next

def rebuildTail (cert : CountdownRedCert) (acc : VarId) : Code :=
  match cert.tail with
  | .uncond accDst termRaw _ accLeft backArgs =>
    let rArgs := if accLeft then [acc, termRaw] else [termRaw, acc]
    .letOp accDst (.scalar .i64) cert.redOp.prim rArgs (.jmp cert.jId backArgs)
  | .condCases flagRaw accDst termRaw _ skipFirst accLeft backArgsSkip backArgsHit =>
    let rArgs := if accLeft then [acc, termRaw] else [termRaw, acc]
    let skipAlt : Alt Code := .litAlt (.word .i8 0) (.jmp cert.jId backArgsSkip)
    let hitAlt : Alt Code := .litAlt (.word .i8 1)
      (.letOp accDst (.scalar .i64) cert.redOp.prim rArgs (.jmp cert.jId backArgsHit))
    let alts := if skipFirst then [skipAlt, hitAlt] else [hitAlt, skipAlt]
    .cases flagRaw alts none

def rebuildHeader (cert : CountdownRedCert) (iv acc : VarId) (stepCode : Code) : Code :=
  match cert.header with
  | .casesEqZero cmpVar flagVar zVar ivLeft exitFirst =>
    let eqArgs := if ivLeft then [iv, zVar] else [zVar, iv]
    let retAlt : Alt Code := .litAlt (.word .i8 1) (.ret acc)
    let goAlt : Alt Code := .litAlt (.word .i8 0) stepCode
    let alts := if exitFirst then [retAlt, goAlt] else [goAlt, retAlt]
    .letOp cmpVar (.scalar .i1) (.eq .i64) eqArgs
      (.letOp flagVar (.scalar .i8) (.zext .i1 .i8) [cmpVar]
        (.cases flagVar alts none))
  | .guardEqZero zVar ivLeft =>
    let lhs := if ivLeft then iv else zVar
    let rhs := if ivLeft then zVar else iv
    .guard (.wordEq .i64 lhs rhs) (.ret acc) stepCode
  | .guardNonZero =>
    .guard (.nonZero .i64 iv) stepCode (.ret acc)

def rebuildLoopBody (cert : CountdownRedCert) : Code :=
  let iv := (cert.params[cert.ivSlot]?).map (·.id) |>.getD 0
  let acc := (cert.params[cert.accSlot]?).map (·.id) |>.getD 0
  wrapPreLits cert.preLits
    (rebuildHeader cert iv acc
      (rebuildSteps cert.steps (rebuildTail cert acc)))

def rebuildSourceLoop (cert : CountdownRedCert) : Code :=
  .jp cert.jId cert.params (rebuildLoopBody cert) (.jmp cert.jId cert.initArgs)

abbrev SymEnv := List (VarId × DagRef)

def lookupSym? (sym : SymEnv) (x : VarId) : Option DagRef :=
  (sym.find? (·.1 == x)).map Prod.snd

def bindSym (sym : SymEnv) (x : VarId) (r : DagRef) : SymEnv :=
  (x, r) :: sym.filter (·.1 != x)

def eraseSym (sym : SymEnv) (x : VarId) : SymEnv :=
  sym.filter (·.1 != x)

def noDupVars : List VarId → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupVars xs

def initParamSym (params : List Param) (ivSlot accSlot : Nat) : Nat → List Param → SymEnv
  | _, [] => []
  | idx, p :: rest =>
    let tail := initParamSym params ivSlot accSlot (idx + 1) rest
    if idx == ivSlot then bindSym tail p.id .curIv
    else if idx == accSlot then eraseSym tail p.id
    else bindSym tail p.id (.invParam idx)

def applyPreLitsSym (paramIds : List VarId) :
    Nat → SymEnv → List (VarId × ScalarTy × BitVec 64) → Option SymEnv
  | _, sym, [] => some sym
  | idx, sym, (dst, _, _) :: rest =>
    if paramIds.contains dst then none
    else applyPreLitsSym paramIds (idx + 1) (bindSym sym dst (.node idx)) rest

def checkDagRefBound (numParams curIdx : Nat) (ivSlot accSlot : Nat) : DagRef → Bool
  | .curIv => true
  | .invParam slot => decide (slot < numParams) && slot != ivSlot && slot != accSlot
  | .node idx => decide (idx < curIdx)

def validateCertSteps (paramIds : List VarId) (numParams ivSlot accSlot : Nat) :
    Nat → SymEnv → List CertStep → Option SymEnv
  | _, sym, [] => some sym
  | curIdx, sym, st :: rest =>
    if paramIds.contains st.dst then none
    else match st.node with
      | .lit _ _ =>
        if st.rawArgs.isEmpty then
          validateCertSteps paramIds numParams ivSlot accSlot
            (curIdx + 1) (bindSym sym st.dst (.node curIdx)) rest
        else none
      | .op _ prim refs =>
        if isPureScalarPrim prim &&
           refs.all (checkDagRefBound numParams curIdx ivSlot accSlot) &&
           st.rawArgs.mapM (lookupSym? sym) == some refs then
          validateCertSteps paramIds numParams ivSlot accSlot
            (curIdx + 1) (bindSym sym st.dst (.node curIdx)) rest
        else none

def checkBackArgs (params : List Param) (ivSlot accSlot : Nat)
    (ivExpect accExpect : VarId) (backArgs : List VarId) : Bool :=
  backArgs.length == params.length &&
  (List.range params.length).all fun k =>
    match params[k]?, backArgs[k]? with
    | some p, some b =>
      if k == ivSlot then b == ivExpect
      else if k == accSlot then b == accExpect
      else b == p.id
    | _, _ => false

/-- Hardware cost gate: variable integer division (`udiv`/`urem`/`sdiv`/`srem`) uses a single
non-pipelined divider unit and expands to multi-block zero/32-bit bypass branches in LLVM, so
4-way superscalar ALU splitting only targets division-free step DAGs. -/
def isDivPrim : PrimOp → Bool
  | .udiv _ | .urem _ | .sdiv _ | .srem _ => true
  | _ => false

def hasDivInSteps (steps : List CertStep) : Bool :=
  steps.any fun st =>
    match st.node with
    | .op _ prim _ => isDivPrim prim
    | .lit _ _ => false

/-- Complete decidable soundness gate for `CountdownRedCert`. -/
def validCert (nv0 : VarId) (nj0 : JoinPointId) (cert : CountdownRedCert) : Bool :=
  let src := rebuildSourceLoop cert
  let paramIds := cert.params.map (·.id)
  let nParams := cert.params.length
  if !(decide (src.maxVar < nv0) && decide (src.maxJp < nj0)) || hasDivInSteps cert.steps then false
  else if !(noDupVars paramIds && cert.initArgs.length == nParams &&
            decide (cert.ivSlot < nParams) && decide (cert.accSlot < nParams) &&
            cert.ivSlot != cert.accSlot) then false
  else
    match cert.params[cert.ivSlot]?, cert.params[cert.accSlot]? with
    | some pIv, some pAcc =>
      if pIv.ty != .scalar .i64 || pAcc.ty != .scalar .i64 then false
      else
        let sym0 := initParamSym cert.params cert.ivSlot cert.accSlot 0 cert.params
        match applyPreLitsSym paramIds 0 sym0 cert.preLits with
        | none => false
        | some symPre =>
          let nodes := allDagNodes cert
          let isZeroPre (zVar : VarId) : Bool :=
            match lookupSym? symPre zVar with
            | some (.node zIdx) =>
              decide (zIdx < cert.preLits.length) && nodes[zIdx]? == some (.lit .i64 0#64)
            | _ => false
          let symHdr? : Option SymEnv :=
            match cert.header with
            | .casesEqZero cmpVar flagVar zVar _ _ =>
              if !paramIds.contains cmpVar && !paramIds.contains flagVar &&
                 cmpVar != flagVar && isZeroPre zVar then
                some (eraseSym (eraseSym symPre cmpVar) flagVar)
              else none
            | .guardEqZero zVar _ =>
              if isZeroPre zVar then some symPre else none
            | .guardNonZero => some symPre
          match symHdr? >>= fun sh =>
            validateCertSteps paramIds nParams cert.ivSlot cert.accSlot
              cert.preLits.length sh cert.steps with
          | none => false
          | some symEnd =>
            let subOk :=
              decide (cert.oneIdx < cert.ivSubIdx) &&
              decide (cert.ivSubIdx < nodes.length) &&
              nodes[cert.oneIdx]? == some (.lit .i64 1#64) &&
              nodes[cert.ivSubIdx]? == some (.op .i64 (.sub .i64) [.curIv, .node cert.oneIdx])
            if !subOk then false
            else
              match cert.tail, cert.flagIdx? with
              | .uncond accDst termRaw ivNextRaw _ backArgs, none =>
                !paramIds.contains accDst &&
                accDst != ivNextRaw &&
                lookupSym? symEnd ivNextRaw == some (.node cert.ivSubIdx) &&
                lookupSym? symEnd termRaw == some cert.termRef &&
                checkDagRefBound nParams nodes.length cert.ivSlot cert.accSlot cert.termRef &&
                checkBackArgs cert.params cert.ivSlot cert.accSlot ivNextRaw accDst backArgs
              | .condCases flagRaw accDst termRaw ivNextRaw _ _ backSkip backHit, some fIdx =>
                let zextOk :=
                  decide (fIdx < nodes.length) &&
                  match nodes[fIdx]? with
                  | some (.op .i8 (.zext .i1 .i8) [_]) => true
                  | _ => false
                !paramIds.contains accDst &&
                accDst != ivNextRaw &&
                zextOk &&
                lookupSym? symEnd flagRaw == some (.node fIdx) &&
                lookupSym? symEnd ivNextRaw == some (.node cert.ivSubIdx) &&
                lookupSym? symEnd termRaw == some cert.termRef &&
                checkDagRefBound nParams nodes.length cert.ivSlot cert.accSlot cert.termRef &&
                dagNodeAlwaysI64 nodes (nodes.length + 1) cert.termRef &&
                checkBackArgs cert.params cert.ivSlot cert.accSlot ivNextRaw pAcc.id backSkip &&
                checkBackArgs cert.params cert.ivSlot cert.accSlot ivNextRaw accDst backHit
              | _, _ => false
    | _, _ => false

/-! ## 3. Guarded Do-While 4-Way Superscalar Countdown Emitter (`buildKWay4Countdown`) -/

private def litW (dst : VarId) (s : ScalarTy) (bv : BitVec 64) (k : Code) : Code :=
  .letLit dst (.scalar s) (.word s bv) k

private def binW (dst : VarId) (s : ScalarTy) (op : PrimOp) (a b : VarId) (k : Code) : Code :=
  .letOp dst (.scalar s) op [a, b] k

/-- Resolve a `DagRef` to its concrete `VarId` inside lane `laneIdx` (with DAG base `laneBase`,
current lane induction variable `laneIvVar`, and invariant arguments `cert.initArgs`). -/
def resolveLaneRef (cert : CountdownRedCert) (laneIvVar laneBase : VarId) : DagRef → VarId
  | .curIv => laneIvVar
  | .invParam slot => cert.initArgs[slot]?.getD 0
  | .node idx => laneBase + idx

/-- Emit all `nodes` of `cert` for one lane at fresh `VarId` block `[laneBase, laneBase + nodes.length)`. -/
def emitLaneDag (cert : CountdownRedCert) (laneIvVar laneBase : VarId) :
    Nat → List DagNode → Code → Code
  | _, [], k => k
  | idx, nd :: rest, k =>
    let dst := laneBase + idx
    let next := emitLaneDag cert laneIvVar laneBase (idx + 1) rest k
    match nd with
    | .lit s bv => .letLit dst (.scalar s) (.word s bv) next
    | .op s prim refs =>
      .letOp dst (.scalar s) prim (refs.map (resolveLaneRef cert laneIvVar laneBase)) next

/-- Substitute updated `(ivVar, accVar)` into `cert.initArgs` when handing control from the
4-way fast loop back to the original `< 4`-trip scalar tail join `cert.jId`. -/
def countdownTailArgs (cert : CountdownRedCert) (ivVar accVar : VarId) : List VarId :=
  (List.range cert.initArgs.length).map fun k =>
    if k == cert.ivSlot then ivVar
    else if k == cert.accSlot then accVar
    else cert.initArgs[k]?.getD 0

/-- Emit one lane's effective contribution `(effTermVar, hitFlagVar)` after `emitLaneDag`
using 2 extra fresh variables `[extraBase, extraBase + 1]` and pre-bound constants `nvOne8`, `nvId`. -/
def emitLaneEffective (cert : CountdownRedCert) (laneIvVar laneBase extraBase nvOne8 nvId : VarId)
    (k : VarId → VarId → Code) : Code :=
  let rawTermVar := resolveLaneRef cert laneIvVar laneBase cert.termRef
  match cert.flagIdx? with
  | none =>
    k rawTermVar nvOne8
  | some fIdx =>
    let flagVar := laneBase + fIdx
    let selVar := extraBase
    .letOp selVar (.scalar .i64) (.select .i64) [flagVar, rawTermVar, nvId]
      (k selVar flagVar)

/-- Build the guarded do-while 4-way superscalar `.jp` wrapper around `rebuildSourceLoop cert`.
Fresh variable layout above `nv0` (all strictly `> src.maxVar`):
- `nv0 + 0`: `nvFour` (`4#64`)
- `nv0 + 1`: `nvZero8` (`0#8`)
- `nv0 + 2`: `nvOne8` (`1#8`)
- `nv0 + 3`: `nvId` (`cert.redOp.idBits`)
- `nv0 + 4 .. nv0 + 9`: `fastParams` `[pR, pHit, pA0, pA1, pA2, pA3]`
- `nv0 + 10 .. nv0 + 15`: `cOne64, cTwo64, cThree64, r1, r2, r3`
- `nv0 + 16 + lane * (M + 2)` (`lane ∈ 0..3`, `M = nodes.length`): `emitLaneDag` + `emitLaneEffective`
- `afterLanes` (`nv0 + 16 + 4 * (M + 2)`): `b0, b1, b2, b3, h01, h23, hAll, hitNext, r4, s01, s23, sAll, finalAcc`. -/
def buildKWay4Countdown (nv0 : VarId) (nj0 : JoinPointId) (cert : CountdownRedCert) : Code :=
  let origBody := rebuildLoopBody cert
  let initIV := cert.initArgs[cert.ivSlot]?.getD 0
  let initAcc := cert.initArgs[cert.accSlot]?.getD 0
  let nvFour   := nv0
  let nvZero8  := nv0 + 1
  let nvOne8   := nv0 + 2
  let nvId     := nv0 + 3
  let pR       := nv0 + 4
  let pHit     := nv0 + 5
  let pA0      := nv0 + 6
  let pA1      := nv0 + 7
  let pA2      := nv0 + 8
  let pA3      := nv0 + 9
  let cOne64   := nv0 + 10
  let cTwo64   := nv0 + 11
  let cThree64 := nv0 + 12
  let r1       := nv0 + 13
  let r2       := nv0 + 14
  let r3       := nv0 + 15
  let nodes    := allDagNodes cert
  let stride   := nodes.length + 2
  let base0    := nv0 + 16
  let base1    := base0 + stride
  let base2    := base1 + stride
  let base3    := base2 + stride
  let post     := base3 + stride
  let b0       := post
  let b1       := post + 1
  let b2       := post + 2
  let b3       := post + 3
  let h01      := post + 4
  let h23      := post + 5
  let hAll     := post + 6
  let hitNext  := post + 7
  let r4       := post + 8
  let s01      := post + 9
  let s23      := post + 10
  let sAll     := post + 11
  let finalAcc := post + 12
  let fastParams : List Param :=
    [ ⟨pR, "r", .scalar .i64, false⟩
    , ⟨pHit, "hit", .scalar .i8, false⟩
    , ⟨pA0, "a0", .scalar .i64, false⟩
    , ⟨pA1, "a1", .scalar .i64, false⟩
    , ⟨pA2, "a2", .scalar .i64, false⟩
    , ⟨pA3, "a3", .scalar .i64, false⟩ ]
  let redPrim := cert.redOp.prim
  let fastBody : Code :=
    litW cOne64 .i64 1#64 <|
    litW cTwo64 .i64 2#64 <|
    litW cThree64 .i64 3#64 <|
    emitLaneDag cert pR base0 0 nodes <|
    emitLaneEffective cert pR base0 (base0 + nodes.length) nvOne8 nvId fun eff0 flg0 =>
    binW b0 .i64 redPrim pA0 eff0 <|
    binW h01 .i8 (.bor .i8) pHit flg0 <|
    binW r1 .i64 (.sub .i64) pR cOne64 <|
    emitLaneDag cert r1 base1 0 nodes <|
    emitLaneEffective cert r1 base1 (base1 + nodes.length) nvOne8 nvId fun eff1 flg1 =>
    binW b1 .i64 redPrim pA1 eff1 <|
    binW h23 .i8 (.bor .i8) h01 flg1 <|
    binW r2 .i64 (.sub .i64) pR cTwo64 <|
    emitLaneDag cert r2 base2 0 nodes <|
    emitLaneEffective cert r2 base2 (base2 + nodes.length) nvOne8 nvId fun eff2 flg2 =>
    binW b2 .i64 redPrim pA2 eff2 <|
    binW hAll .i8 (.bor .i8) h23 flg2 <|
    binW r3 .i64 (.sub .i64) pR cThree64 <|
    emitLaneDag cert r3 base3 0 nodes <|
    emitLaneEffective cert r3 base3 (base3 + nodes.length) nvOne8 nvId fun eff3 flg3 =>
    binW b3 .i64 redPrim pA3 eff3 <|
    binW hitNext .i8 (.bor .i8) hAll flg3 <|
    binW r4 .i64 (.sub .i64) pR nvFour <|
    .guard (.wordUlt .i64 r4 nvFour)
      (.guard (.nonZero .i8 hitNext)
        (binW s01 .i64 redPrim b0 b1 <|
         binW s23 .i64 redPrim b2 b3 <|
         binW sAll .i64 redPrim s01 s23 <|
         binW finalAcc .i64 redPrim initAcc sAll <|
         .jmp cert.jId (countdownTailArgs cert r4 finalAcc))
        (.jmp cert.jId (countdownTailArgs cert r4 initAcc)))
      (.jmp nj0 [r4, hitNext, b0, b1, b2, b3])
  .jp cert.jId cert.params origBody <|
    litW nvFour .i64 4#64 <|
    .guard (.wordUlt .i64 initIV nvFour)
      (.jmp cert.jId cert.initArgs)
      (litW nvZero8 .i8 0#64 <|
       litW nvOne8 .i8 1#64 <|
       litW nvId .i64 cert.redOp.idBits <|
       .jp nj0 fastParams fastBody
         (.jmp nj0 [initIV, nvZero8, nvId, nvId, nvId, nvId]))

/-! ## 4. Untrusted Structural Extractor (`extractCountdownCert?`) + Fail-Closed Matcher -/

private def extractPreLits (paramIds : List VarId) :
    Code → List (VarId × ScalarTy × BitVec 64) × Code
  | .letLit dst (.scalar s) (.word s' bv) k =>
    if s == s' && !paramIds.contains dst then
      let (rest, tail) := extractPreLits paramIds k
      ((dst, s, bv) :: rest, tail)
    else ([], .letLit dst (.scalar s) (.word s' bv) k)
  | c => ([], c)

private def findRetAccInHeader? (paramIds : List VarId) (params : List Param) :
    Code → Option (Nat × VarId × Code × (VarId → CountdownHeader))
  | .letOp cmpVar (.scalar .i1) (.eq .i64) [a, b]
      (.letOp flagVar (.scalar .i8) (.zext .i1 .i8) [cSrc]
        (.cases scrut alts none)) =>
    if !paramIds.contains cmpVar && !paramIds.contains flagVar &&
       cmpVar != flagVar && cSrc == cmpVar && scrut == flagVar then
      let splitAlts? : Option (VarId × Code × Bool) :=
        match alts with
        | [.litAlt (.word .i8 b1) (.ret accV), .litAlt (.word .i8 b2) stepC] =>
          if b1 == 1#64 && b2 == 0#64 then some (accV, stepC, true) else none
        | [.litAlt (.word .i8 b1) stepC, .litAlt (.word .i8 b2) (.ret accV)] =>
          if b1 == 0#64 && b2 == 1#64 then some (accV, stepC, false) else none
        | _ => none
      match splitAlts? with
      | none => none
      | some (accV, stepC, exitFirst) =>
        match params.findIdx? (fun p => p.id == accV && p.ty == .scalar .i64) with
        | none => none
        | some accSlot =>
          if let some ivSlot := params.findIdx? (fun p => p.id == a && p.ty == .scalar .i64) then
            if ivSlot != accSlot then
              some (ivSlot, accV, stepC, fun _ => .casesEqZero cmpVar flagVar b true exitFirst)
            else none
          else if let some ivSlot := params.findIdx? (fun p => p.id == b && p.ty == .scalar .i64) then
            if ivSlot != accSlot then
              some (ivSlot, accV, stepC, fun _ => .casesEqZero cmpVar flagVar a false exitFirst)
            else none
          else none
    else none
  | .guard (.wordEq .i64 a b) (.ret accV) stepC =>
    match params.findIdx? (fun p => p.id == accV && p.ty == .scalar .i64) with
    | none => none
    | some accSlot =>
      if let some ivSlot := params.findIdx? (fun p => p.id == a && p.ty == .scalar .i64) then
        if ivSlot != accSlot then some (ivSlot, accV, stepC, fun _ => .guardEqZero b true) else none
      else if let some ivSlot := params.findIdx? (fun p => p.id == b && p.ty == .scalar .i64) then
        if ivSlot != accSlot then some (ivSlot, accV, stepC, fun _ => .guardEqZero a false) else none
      else none
  | .guard (.nonZero .i64 a) stepC (.ret accV) =>
    match params.findIdx? (fun p => p.id == accV && p.ty == .scalar .i64),
          params.findIdx? (fun p => p.id == a && p.ty == .scalar .i64) with
    | some accSlot, some ivSlot =>
      if ivSlot != accSlot then some (ivSlot, accV, stepC, fun _ => .guardNonZero) else none
    | _, _ => none
  | _ => none

private def extractStepChainAt (jId : JoinPointId) (paramIds : List VarId) (acc : VarId) :
    Nat → Nat → SymEnv → Code →
      Option (List CertStep × SymEnv × RedOp64 × DagRef × Option Nat × CountdownTail)
  | 0, _, _, _ => none
  | fuel + 1, curIdx, sym, .letLit dst (.scalar s) (.word s' bv) k =>
    if s == s' && !paramIds.contains dst then
      let st : CertStep := { dst, node := .lit s bv, rawArgs := [] }
      let sym' := bindSym sym dst (.node curIdx)
      match extractStepChainAt jId paramIds acc fuel (curIdx + 1) sym' k with
      | some (rest, symEnd, rop, tRef, fIdx?, tl) =>
        some (st :: rest, symEnd, rop, tRef, fIdx?, tl)
      | none => none
    else none
  | fuel + 1, curIdx, sym, .letOp dst (.scalar sOut) prim rawArgs k =>
    -- Check if this is the final unconditional reduction `.letOp dst (.scalar .i64) redPrim [..acc..] (.jmp jId backArgs)`
    match k, matchRedOp64? prim, rawArgs with
    | .jmp backJ backArgs, some rop, [lhs, rhs] =>
      if backJ == jId && sOut == .i64 && !paramIds.contains dst then
        if lhs == acc then
          match lookupSym? sym rhs with
          | some tRef =>
            let ivNextRaw := backArgs[0]?.getD 0 -- exact ivSlot picked by caller
            some ([], sym, rop, tRef, none, .uncond dst rhs ivNextRaw true backArgs)
          | none => none
        else if rhs == acc then
          match lookupSym? sym lhs with
          | some tRef =>
            let ivNextRaw := backArgs[0]?.getD 0
            some ([], sym, rop, tRef, none, .uncond dst lhs ivNextRaw false backArgs)
          | none => none
        else none
      else none
    | _, _, _ =>
      if !paramIds.contains dst && isPureScalarPrim prim then
        match rawArgs.mapM (lookupSym? sym) with
        | some refs =>
          let st : CertStep := { dst, node := .op sOut prim refs, rawArgs }
          let sym' := bindSym sym dst (.node curIdx)
          match extractStepChainAt jId paramIds acc fuel (curIdx + 1) sym' k with
          | some (rest, symEnd, rop, tRef, fIdx?, tl) =>
            some (st :: rest, symEnd, rop, tRef, fIdx?, tl)
          | none => none
        | none => none
      else none
  | _, _, sym, .cases flagRaw alts none =>
    match lookupSym? sym flagRaw with
    | some (.node fIdx) =>
      let parseHitArm? : Code → Option (VarId × RedOp64 × VarId × Bool × List VarId)
        | .letOp accDst (.scalar .i64) prim [lhs, rhs] (.jmp backJ backArgs) =>
          if backJ == jId && !paramIds.contains accDst then
            match matchRedOp64? prim with
            | some rop =>
              if lhs == acc then some (accDst, rop, rhs, true, backArgs)
              else if rhs == acc then some (accDst, rop, lhs, false, backArgs)
              else none
            | none => none
          else none
        | _ => none
      let splitCond? :=
        match alts with
        | [.litAlt (.word .i8 b1) (.jmp j1 backSkip), .litAlt (.word .i8 b2) hitC] =>
          if b1 == 0#64 && b2 == 1#64 && j1 == jId then
            (parseHitArm? hitC).map fun h => (true, backSkip, h)
          else none
        | [.litAlt (.word .i8 b1) hitC, .litAlt (.word .i8 b2) (.jmp j2 backSkip)] =>
          if b1 == 1#64 && b2 == 0#64 && j2 == jId then
            (parseHitArm? hitC).map fun h => (false, backSkip, h)
          else none
        | _ => none
      match splitCond? with
      | some (skipFirst, backSkip, (accDst, rop, termRaw, accLeft, backHit)) =>
        match lookupSym? sym termRaw with
        | some tRef =>
          some ([], sym, rop, tRef, some fIdx,
            .condCases flagRaw accDst termRaw 0 skipFirst accLeft backSkip backHit)
        | none => none
      | none => none
    | _ => none
  | _, _, _, _ => none

private def fixTailIvRaw (ivSlot : Nat) : CountdownTail → Option (VarId × CountdownTail)
  | .uncond accDst termRaw _ accLeft backArgs =>
    backArgs[ivSlot]?.map fun ivR => (ivR, .uncond accDst termRaw ivR accLeft backArgs)
  | .condCases flagRaw accDst termRaw _ skipFirst accLeft backSkip backHit =>
    backSkip[ivSlot]?.map fun ivR =>
      (ivR, .condCases flagRaw accDst termRaw ivR skipFirst accLeft backSkip backHit)

def extractCountdownCert? (c : Code) : Option CountdownRedCert :=
  match c with
  | .jp jId params loopBody (.jmp jmpId initArgs) =>
    if jId != jmpId || params.length != initArgs.length then none
    else
      let paramIds := params.map (·.id)
      let (preLits, afterPre) := extractPreLits paramIds loopBody
      match findRetAccInHeader? paramIds params afterPre with
      | none => none
      | some (ivSlot, accVar, stepC, mkHdr) =>
        match params.findIdx? (·.id == accVar) with
        | none => none
        | some accSlot =>
          let hdr := mkHdr accVar
          let sym0 := initParamSym params ivSlot accSlot 0 params
          match applyPreLitsSym paramIds 0 sym0 preLits with
          | none => none
          | some symPre =>
            let symHdr :=
              match hdr with
              | .casesEqZero cmpV flagV _ _ _ => eraseSym (eraseSym symPre cmpV) flagV
              | _ => symPre
            match extractStepChainAt jId paramIds accVar 128 preLits.length symHdr stepC with
            | none => none
            | some (steps, symEnd, rop, tRef, fIdx?, rawTail) =>
              match fixTailIvRaw ivSlot rawTail with
              | none => none
              | some (ivNextRaw, tail) =>
                match lookupSym? symEnd ivNextRaw with
                | some (.node ivSubIdx) =>
                  let nodes : List DagNode :=
                    preLits.map (fun (_, s, bv) => DagNode.lit s bv) ++ steps.map (·.node)
                  match nodes[ivSubIdx]? with
                  | some (DagNode.op .i64 (.sub .i64) [.curIv, .node oneIdx]) =>
                    some {
                      jId, params, initArgs, ivSlot, accSlot
                      redOp := rop, preLits, header := hdr, steps
                      oneIdx, ivSubIdx, termRef := tRef, flagIdx? := fIdx?, tail
                    }
                  | _ => none
                | _ => none
  | _ => none

/-- Fail-closed certified matcher for general cyclic-`.jp` `.i64` countdown monoid reductions:
verifies `validCert nv0 nj0 cert` AND `c.exactEq (rebuildSourceLoop cert)`. -/
def matchCountdownRed? (nv0 : VarId) (nj0 : JoinPointId) (c : Code) : Option CountdownRedCert :=
  match extractCountdownCert? c with
  | none => none
  | some cert =>
    if validCert nv0 nj0 cert && c.exactEq (rebuildSourceLoop cert) then some cert
    else none

/-! ## 5. Context-Walking Pass Entry Points & Eligibility / Decision Hooks -/

mutual

def hasJpAlt : Alt Code → Bool
  | .ctorAlt _ _ _ b | .litAlt _ b => hasJp b

def hasJpAlts : List (Alt Code) → Bool
  | [] => false
  | a :: rest => hasJpAlt a || hasJpAlts rest

def hasJpOpt : Option Code → Bool
  | none => false
  | some c => hasJp c

/-- True iff `c` contains at least one `.jp` join point anywhere in its AST. -/
def hasJp : Code → Bool
  | .jp .. => true
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => hasJp k
  | .cases _ alts def? => hasJpAlts alts || hasJpOpt def?
  | .guard _ f r => hasJp f || hasJp r
  | .jmp .. | .ret _ | .unreachable => false

end

/-- Upper bound on fresh `VarId`s allocated by one `buildKWay4Countdown` site. -/
def countdownFreshVarSpan (cert : CountdownRedCert) : Nat :=
  32 + 4 * ((allDagNodes cert).length + 2)

/-- Try top-level direct matchers first (on `jp 0`), then general `matchCountdownRed?`. -/
def trySpecializeJpSite? (isTop : Bool) (nv : VarId) (nj : JoinPointId) (c : Code) :
    Option (Code × VarId × JoinPointId) :=
  if isTop then
    match matchSquareBodyParam? c with
    | some (bound, init) =>
      let out := kWaySquareBodyParam4 bound init
      some (out, max nv (out.maxVar + 1), max nj (out.maxJp + 1))
    | none =>
      match matchSquareBodyClosed? c with
      | some (hi, init) =>
        let out := kWaySquareBody 4 hi init
        some (out, max nv (out.maxVar + 1), max nj (out.maxJp + 1))
      | none =>
        match matchAffineLoopClosed? c with
        | some (hi, a, b, init) =>
          let out := affineCollapsedBody hi a b init
          some (out, max nv (out.maxVar + 1), max nj (out.maxJp + 1))
        | none =>
          match matchCountdownRed? nv nj c with
          | some cert =>
            some (buildKWay4Countdown nv nj cert, nv + countdownFreshVarSpan cert, nj + 1)
          | none => none
  else
    match matchCountdownRed? nv nj c with
    | some cert =>
      some (buildKWay4Countdown nv nj cert, nv + countdownFreshVarSpan cert, nj + 1)
    | none => none

def isCandidateJpSite (isTop : Bool) (c : Code) : Option JoinPointId :=
  match c with
  | .jp jId _ _ (.jmp jmpId _) =>
    if isTop && jId == 0 then some 0
    else if jId == jmpId then some jId
    else none
  | .jp 0 .. => if isTop then some 0 else none
  | _ => none

mutual

def walkAlt (nv : VarId) (nj : JoinPointId) :
    Alt Code → Alt Code × VarId × JoinPointId × List (JoinPointId × Bool)
  | .ctorAlt t ob sb b =>
    let (b', nv', nj', s) := walkCode false nv nj b
    (.ctorAlt t ob sb b', nv', nj', s)
  | .litAlt l b =>
    let (b', nv', nj', s) := walkCode false nv nj b
    (.litAlt l b', nv', nj', s)

def walkAlts (nv : VarId) (nj : JoinPointId) :
    List (Alt Code) → List (Alt Code) × VarId × JoinPointId × List (JoinPointId × Bool)
  | [] => ([], nv, nj, [])
  | a :: rest =>
    let (a', nv1, nj1, s1) := walkAlt nv nj a
    let (r', nv2, nj2, s2) := walkAlts nv1 nj1 rest
    (a' :: r', nv2, nj2, s1 ++ s2)

def walkOpt (nv : VarId) (nj : JoinPointId) :
    Option Code → Option Code × VarId × JoinPointId × List (JoinPointId × Bool)
  | none => (none, nv, nj, [])
  | some c =>
    let (c', nv', nj', s) := walkCode false nv nj c
    (some c', nv', nj', s)

/-- Traverse context prefixes, `.cases`/`.guard` branches, and unmatched `.jp` bodies (such as
`RangeSpec` outer re-test `.jp` wrappers) to specialize cyclic `.jp` countdown loops. -/
def walkCode (isTop : Bool) (nv : VarId) (nj : JoinPointId) :
    Code → Code × VarId × JoinPointId × List (JoinPointId × Bool)
  | .letLit dst ty lit k =>
    let (k', nv', nj', s) := walkCode false nv nj k
    (.letLit dst ty lit k', nv', nj', s)
  | .letOp dst ty op args k =>
    let (k', nv', nj', s) := walkCode false nv nj k
    (.letOp dst ty op args k', nv', nj', s)
  | .alloc dst tag objs scs k =>
    let (k', nv', nj', s) := walkCode false nv nj k
    (.alloc dst tag objs scs k', nv', nj', s)
  | .reuse dst slot tag objs scs k =>
    let (k', nv', nj', s) := walkCode false nv nj k
    (.reuse dst slot tag objs scs k', nv', nj', s)
  | .rcInc src n k =>
    let (k', nv', nj', s) := walkCode false nv nj k
    (.rcInc src n k', nv', nj', s)
  | .rcDec src n k =>
    let (k', nv', nj', s) := walkCode false nv nj k
    (.rcDec src n k', nv', nj', s)
  | .call dst ty fn args k =>
    let (k', nv', nj', s) := walkCode false nv nj k
    (.call dst ty fn args k', nv', nj', s)
  | .cases scrut alts def? =>
    let (alts', nv1, nj1, s1) := walkAlts nv nj alts
    let (def', nv2, nj2, s2) := walkOpt nv1 nj1 def?
    (.cases scrut alts' def', nv2, nj2, s1 ++ s2)
  | .guard cond fast ref =>
    let (f', nv1, nj1, s1) := walkCode false nv nj fast
    let (r', nv2, nj2, s2) := walkCode false nv1 nj1 ref
    (.guard cond f' r', nv2, nj2, s1 ++ s2)
  | .jp jId params body k =>
    let whole := Code.jp jId params body k
    match trySpecializeJpSite? isTop nv nj whole with
    | some (out, nv', nj') => (out, nv', nj', [(jId, true)])
    | none =>
      let ownSite :=
        match isCandidateJpSite isTop whole with
        | some sid => [(sid, false)]
        | none => []
      let (body', nv1, nj1, sb) := walkCode false nv nj body
      let (k', nv2, nj2, sk) := walkCode false nv1 nj1 k
      (.jp jId params body' k', nv2, nj2, ownSite ++ sb ++ sk)
  | .jmp jId args => (.jmp jId args, nv, nj, [])
  | .ret src => (.ret src, nv, nj, [])
  | .unreachable => (.unreachable, nv, nj, [])

end

/-- Standalone `Code` entry point preserving backward compatibility with `specializeCode c`. -/
def specializeCode (c : Code) : Code :=
  (walkCode true (c.maxVar + 1) (c.maxJp + 1) c).1

/-! ## 6. 4-Way Estrin Affine `Array` Fold Reassociation (`ArrayFoldCert`) -/

/-- Pure element projection from the `.obj` result of `readFn(arr, i)` to a 64-bit word. -/
inductive ElemProj where
  | projScalar64 (byteOff : Nat)
  | unbox64
  | unboxZext64 (s : ScalarTy)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Step instruction inside the active `i != stop` branch of an indexed affine `Array` fold. -/
inductive ArrayFoldBind where
  | lit (dst : VarId) (ty : LNIRType) (l : Lit)
  | readElem (dst : VarId)
  | proj64 (dst elemV : VarId) (byteOff : Nat)
  | unboxSc (dst elemV : VarId) (s : ScalarTy)
  | zext64 (dst srcV : VarId) (s : ScalarTy)
  | mulAccX (dst : VarId) (accLeft : Bool)
  | addAxTerm (dst lhs rhs : VarId)
  | incIdx (dst oneV : VarId) (idxLeft : Bool)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Complete fail-closed certificate for a self-tail-recursive `.i64` indexed `[i, stop)`
Estrin affine ring recurrence `acc ↦ acc * x + term(arr, i)`. -/
structure ArrayFoldCert where
  idxTy     : ScalarTy
  arrSlot   : Nat
  idxSlot   : Nat
  stopSlot  : Nat
  accSlot   : Nat
  mulSlot   : Nat
  readFn    : String
  elemProj  : ElemProj
  preLits   : List (VarId × LNIRType × Lit)
  cmpVar    : VarId
  flagVar   : VarId
  idxLeft   : Bool
  stepFirst : Bool
  stepBinds : List ArrayFoldBind
  idxNext   : VarId
  accNext   : VarId
  callDst   : VarId
  callArgs  : List VarId
  deriving Repr, DecidableEq, Inhabited, BEq

def wrapAnyLits : List (VarId × LNIRType × Lit) → Code → Code
  | [], k => k
  | (dst, ty, l) :: rest, k => .letLit dst ty l (wrapAnyLits rest k)

def rebuildArrayFoldBinds (cert : ArrayFoldCert) (arrId idxId accId mulId : VarId) :
    List ArrayFoldBind → Code → Code
  | [], k => k
  | b :: rest, k =>
    let next := rebuildArrayFoldBinds cert arrId idxId accId mulId rest k
    match b with
    | .lit dst ty l => .letLit dst ty l next
    | .readElem dst => .call dst .obj cert.readFn [arrId, idxId] next
    | .proj64 dst elemV off => .letOp dst (.scalar .i64) (.projScalar off .i64) [elemV] next
    | .unboxSc dst elemV s => .letOp dst (.scalar s) (.unbox s) [elemV] next
    | .zext64 dst srcV s => .letOp dst (.scalar .i64) (.zext s .i64) [srcV] next
    | .mulAccX dst accLeft =>
      let args := if accLeft then [accId, mulId] else [mulId, accId]
      .letOp dst (.scalar .i64) (.mul .i64) args next
    | .addAxTerm dst lhs rhs =>
      .letOp dst (.scalar .i64) (.add .i64) [lhs, rhs] next
    | .incIdx dst oneV idxLeft =>
      let args := if idxLeft then [idxId, oneV] else [oneV, idxId]
      .letOp dst (.scalar cert.idxTy) (.add cert.idxTy) args next

def arrayFoldParamIds (params : List Param) (cert : ArrayFoldCert) :
    VarId × VarId × VarId × VarId × VarId :=
  let arrId  := (params[cert.arrSlot]?).map (·.id) |>.getD 0
  let idxId  := (params[cert.idxSlot]?).map (·.id) |>.getD 0
  let stopId := (params[cert.stopSlot]?).map (·.id) |>.getD 0
  let accId  := (params[cert.accSlot]?).map (·.id) |>.getD 0
  let mulId  := (params[cert.mulSlot]?).map (·.id) |>.getD 0
  (arrId, idxId, stopId, accId, mulId)

def rebuildArrayFoldCore (params : List Param) (cert : ArrayFoldCert) (endStep : Code) : Code :=
  let (arrId, idxId, stopId, accId, mulId) := arrayFoldParamIds params cert
  let stepCode := rebuildArrayFoldBinds cert arrId idxId accId mulId cert.stepBinds endStep
  let eqArgs := if cert.idxLeft then [idxId, stopId] else [stopId, idxId]
  let stepAlt : Alt Code := .litAlt (.word .i8 0) stepCode
  let retAlt  : Alt Code := .litAlt (.word .i8 1) (.ret accId)
  let alts := if cert.stepFirst then [stepAlt, retAlt] else [retAlt, stepAlt]
  wrapAnyLits cert.preLits
    (.letOp cert.cmpVar (.scalar .i1) (.eq cert.idxTy) eqArgs
      (.letOp cert.flagVar (.scalar .i8) (.zext .i1 .i8) [cert.cmpVar]
        (.cases cert.flagVar alts none)))

def rebuildArrayFoldBody (fnName : String) (params : List Param) (cert : ArrayFoldCert) : Code :=
  rebuildArrayFoldCore params cert
    (.call cert.callDst (.scalar .i64) fnName cert.callArgs (.ret cert.callDst))

def rebuildArrayFoldTailJpBody (tailJp : JoinPointId) (params : List Param) (cert : ArrayFoldCert) : Code :=
  rebuildArrayFoldCore params cert (.jmp tailJp cert.callArgs)

structure ArrayFoldSymState where
  idxOnes   : List VarId
  readCount : Nat
  elemVars  : List VarId
  unboxVars : List VarId
  termVars  : List VarId
  axVars    : List VarId
  accNexts  : List VarId
  idxNexts  : List VarId

def eraseArrayFoldVar (st : ArrayFoldSymState) (dst : VarId) : ArrayFoldSymState :=
  { st with
    idxOnes   := st.idxOnes.filter (· != dst)
    elemVars  := st.elemVars.filter (· != dst)
    unboxVars := st.unboxVars.filter (· != dst)
    termVars  := st.termVars.filter (· != dst)
    axVars    := st.axVars.filter (· != dst)
    accNexts  := st.accNexts.filter (· != dst)
    idxNexts  := st.idxNexts.filter (· != dst) }

def applyArrayPreLits (paramIds : List VarId) (idxTy : ScalarTy) :
    List VarId → List (VarId × LNIRType × Lit) → Option (List VarId)
  | ones, [] => some ones
  | ones, (dst, ty, l) :: rest =>
    if paramIds.contains dst then none
    else
      let ones0 := ones.filter (· != dst)
      let ones1 :=
        match ty, l with
        | .scalar s, .word s' bv =>
          if s == idxTy && s' == idxTy && idxTy.clamp bv == 1#64 then dst :: ones0 else ones0
        | _, _ => ones0
      applyArrayPreLits paramIds idxTy ones1 rest

def stepArrayFoldSym (paramIds : List VarId) (cert : ArrayFoldCert)
    (st : ArrayFoldSymState) : ArrayFoldBind → Option ArrayFoldSymState
  | .lit dst ty l =>
    if paramIds.contains dst then none
    else
      let st0 := eraseArrayFoldVar st dst
      let isOne :=
        match ty, l with
        | .scalar s, .word s' bv => s == cert.idxTy && s' == cert.idxTy && cert.idxTy.clamp bv == 1#64
        | _, _ => false
      some { st0 with idxOnes := if isOne then dst :: st0.idxOnes else st0.idxOnes }
  | .readElem dst =>
    if paramIds.contains dst || st.readCount != 0 then none
    else
      let st0 := eraseArrayFoldVar st dst
      some { st0 with readCount := 1, elemVars := [dst] }
  | .proj64 dst elemV off =>
    if paramIds.contains dst || st.readCount != 1 || !st.elemVars.contains elemV then none
    else match cert.elemProj with
      | .projScalar64 off' =>
        if off == off' then
          let st0 := eraseArrayFoldVar st dst
          some { st0 with termVars := dst :: st0.termVars }
        else none
      | _ => none
  | .unboxSc dst elemV s =>
    if paramIds.contains dst || st.readCount != 1 || !st.elemVars.contains elemV then none
    else match cert.elemProj with
      | .unbox64 =>
        if s == .i64 then
          let st0 := eraseArrayFoldVar st dst
          some { st0 with termVars := dst :: st0.termVars }
        else none
      | .unboxZext64 s' =>
        if s == s' && (s == .i8 || s == .i16 || s == .i32) then
          let st0 := eraseArrayFoldVar st dst
          some { st0 with unboxVars := dst :: st0.unboxVars }
        else none
      | _ => none
  | .zext64 dst srcV s =>
    if paramIds.contains dst || st.readCount != 1 || !st.unboxVars.contains srcV then none
    else match cert.elemProj with
      | .unboxZext64 s' =>
        if s == s' then
          let st0 := eraseArrayFoldVar st dst
          some { st0 with termVars := dst :: st0.termVars }
        else none
      | _ => none
  | .mulAccX dst _ =>
    if paramIds.contains dst || st.readCount != 1 then none
    else
      let st0 := eraseArrayFoldVar st dst
      some { st0 with axVars := dst :: st0.axVars }
  | .addAxTerm dst lhs rhs =>
    if paramIds.contains dst || st.readCount != 1 then none
    else if (st.axVars.contains lhs && st.termVars.contains rhs) ||
            (st.axVars.contains rhs && st.termVars.contains lhs) then
      let st0 := eraseArrayFoldVar st dst
      some { st0 with accNexts := dst :: st0.accNexts }
    else none
  | .incIdx dst oneV _ =>
    if paramIds.contains dst || st.readCount != 1 || !st.idxOnes.contains oneV then none
    else
      let st0 := eraseArrayFoldVar st dst
      some { st0 with idxNexts := dst :: st0.idxNexts }

def validateArrayFoldBinds (paramIds : List VarId) (cert : ArrayFoldCert) :
    ArrayFoldSymState → List ArrayFoldBind → Option ArrayFoldSymState
  | st, [] => some st
  | st, b :: rest => do
    let st' ← stepArrayFoldSym paramIds cert st b
    validateArrayFoldBinds paramIds cert st' rest

def validArrayFoldCert (d : Decl) (nv0 : VarId) (cert : ArrayFoldCert) : Bool :=
  let paramIds := d.params.map (·.id)
  let nP := d.params.length
  if d.retTy != .scalar .i64 || !decide (d.maxVar < nv0) || cert.readFn == d.name then false
  else if !(cert.idxTy == .i64 || cert.idxTy == .usize) then false
  else if !(decide (5 ≤ nP) && decide (nP ≤ 8) && noDupVars paramIds) then false
  else if !(decide (cert.arrSlot < nP) && decide (cert.idxSlot < nP) &&
            decide (cert.stopSlot < nP) && decide (cert.accSlot < nP) &&
            decide (cert.mulSlot < nP) &&
            noDupVars [cert.arrSlot, cert.idxSlot, cert.stopSlot, cert.accSlot, cert.mulSlot]) then false
  else
    let projOk :=
      match cert.elemProj with
      | .projScalar64 _ | .unbox64 => true
      | .unboxZext64 s => s == .i8 || s == .i16 || s == .i32
    if !projOk then false
    else
      match d.params[cert.arrSlot]?, d.params[cert.idxSlot]?,
            d.params[cert.stopSlot]?, d.params[cert.accSlot]?, d.params[cert.mulSlot]? with
      | some pArr, some pIdx, some pStop, some pAcc, some pMul =>
        if pArr.ty != .obj || pIdx.ty != .scalar cert.idxTy ||
           pStop.ty != .scalar cert.idxTy || pAcc.ty != .scalar .i64 ||
           pMul.ty != .scalar .i64 then false
        else if paramIds.contains cert.cmpVar || paramIds.contains cert.flagVar ||
                cert.cmpVar == cert.flagVar then false
        else
          match applyArrayPreLits paramIds cert.idxTy [] cert.preLits with
          | none => false
          | some onesPre =>
            let onesHdr := (onesPre.filter (· != cert.cmpVar)).filter (· != cert.flagVar)
            let st0 : ArrayFoldSymState := ⟨onesHdr, 0, [], [], [], [], [], []⟩
            match validateArrayFoldBinds paramIds cert st0 cert.stepBinds with
            | none => false
            | some stEnd =>
              stEnd.readCount == 1 &&
              stEnd.idxNexts.contains cert.idxNext &&
              stEnd.accNexts.contains cert.accNext &&
              checkBackArgs d.params cert.idxSlot cert.accSlot cert.idxNext cert.accNext cert.callArgs
      | _, _, _, _, _ => false

/-- Emit one element read + pure 64-bit projection at `[slotBase, slotBase + 2]`, passing the
projected `.i64` `VarId` to continuation `k` (with optional `afterCall` hook right after `.call`). -/
def emitArrayElemRead (cert : ArrayFoldCert) (arrId idxVar slotBase : VarId)
    (afterCall : Code → Code) (k : VarId → Code) : Code :=
  let eVar := slotBase
  let uVar := slotBase + 1
  let tVar := slotBase + 2
  .call eVar .obj cert.readFn [arrId, idxVar] <|
    afterCall <|
      match cert.elemProj with
      | .projScalar64 off =>
        .letOp tVar (.scalar .i64) (.projScalar off .i64) [eVar] (k tVar)
      | .unbox64 =>
        .letOp tVar (.scalar .i64) (.unbox .i64) [eVar] (k tVar)
      | .unboxZext64 s =>
        .letOp uVar (.scalar s) (.unbox s) [eVar]
          (.letOp tVar (.scalar .i64) (.zext s .i64) [uVar] (k tVar))

def arrayFoldTailArgs (params : List Param) (cert : ArrayFoldCert) (idxVar accVar : VarId) : List VarId :=
  (List.range params.length).map fun k =>
    if k == cert.idxSlot then idxVar
    else if k == cert.accSlot then accVar
    else (params[k]?).map (·.id) |>.getD 0

/-- Emit 4-way Estrin polynomial-evaluation `.jp` loop with local `< 4`-trip
`tailJp` epilogue (`0` recursive function calls!). -/
def buildKWay4ArrayFold (nv0 : VarId) (nj0 : JoinPointId) (params : List Param)
    (cert : ArrayFoldCert) : Code :=
  let tailJp := nj0
  let fastJp := nj0 + 1
  let idxTy := cert.idxTy
  let (arrId, idxId, stopId, accId, mulId) := arrayFoldParamIds params cert
  let tailBody := rebuildArrayFoldTailJpBody tailJp params cert
  let cFourIdx := nv0
  let initRem  := nv0 + 1
  let cOne8    := nv0 + 2
  let cZero8   := nv0 + 3
  let cZero64  := nv0 + 4
  let pI       := nv0 + 5
  let pFirst   := nv0 + 6
  let pA0      := nv0 + 7
  let curAcc   := nv0 + 8
  let cOneIdx  := nv0 + 9
  let cTwoIdx  := nv0 + 10
  let cThreeIdx := nv0 + 11
  let i1       := nv0 + 12
  let i2       := nv0 + 13
  let i3       := nv0 + 14
  let i4       := nv0 + 15
  let rem4     := nv0 + 16
  let slot0    := nv0 + 17 -- ..19
  let slot1    := nv0 + 20 -- ..22
  let slot2    := nv0 + 23 -- ..25
  let slot3    := nv0 + 26 -- ..28
  let x2       := nv0 + 29
  let x4       := nv0 + 30
  let pAcc     := nv0 + 31
  let b0       := nv0 + 32
  let b1       := nv0 + 33
  let b2       := nv0 + 34
  let b3       := nv0 + 35
  let s01      := nv0 + 36
  let s23      := nv0 + 37
  let sAll     := nv0 + 38
  let fastParams : List Param :=
    [ ⟨pI, "i", .scalar idxTy, false⟩
    , ⟨pFirst, "first", .scalar .i8, false⟩
    , ⟨pA0, "acc", .scalar .i64, false⟩ ]
  let checkMulAfterCall0 (k : Code) : Code :=
    .letOp curAcc (.scalar .i64) (.select .i64) [pFirst, accId, pA0] <|
    binW x2 .i64 (.mul .i64) mulId mulId <|
    binW x4 .i64 (.mul .i64) x2 x2 <|
    binW pAcc .i64 (.mul .i64) curAcc x4 <|
    k
  let fastBody : Code :=
    litW cOneIdx idxTy 1#64 <|
    litW cTwoIdx idxTy 2#64 <|
    litW cThreeIdx idxTy 3#64 <|
    emitArrayElemRead cert arrId pI slot0 checkMulAfterCall0 fun t0 =>
    binW i1 idxTy (.add idxTy) pI cOneIdx <|
    emitArrayElemRead cert arrId i1 slot1 id fun t1 =>
    binW i2 idxTy (.add idxTy) pI cTwoIdx <|
    emitArrayElemRead cert arrId i2 slot2 id fun t2 =>
    binW i3 idxTy (.add idxTy) pI cThreeIdx <|
    emitArrayElemRead cert arrId i3 slot3 id fun t3 =>
    -- Estrin tree: pAcc + ((t0 * x + t1) * x2 + (t2 * x + t3))
    binW b0 .i64 (.mul .i64) t0 mulId <|
    binW b1 .i64 (.add .i64) b0 t1 <|
    binW s01 .i64 (.mul .i64) b1 x2 <|
    binW b2 .i64 (.mul .i64) t2 mulId <|
    binW s23 .i64 (.add .i64) b2 t3 <|
    binW b3 .i64 (.add .i64) s01 s23 <|
    binW sAll .i64 (.add .i64) pAcc b3 <|
    binW i4 idxTy (.add idxTy) pI cFourIdx <|
    binW rem4 idxTy (.sub idxTy) stopId i4 <|
    .guard (.wordUlt idxTy rem4 cFourIdx)
      (.jmp tailJp (arrayFoldTailArgs params cert i4 sAll))
      (.jmp fastJp [i4, cZero8, sAll])
  .jp tailJp params tailBody <|
    litW cFourIdx idxTy 4#64 <|
    .guard (.wordUlt idxTy idxId stopId)
      (binW initRem idxTy (.sub idxTy) stopId idxId <|
       .guard (.wordUlt idxTy initRem cFourIdx)
         tailBody
         (litW cOne8 .i8 1#64 <|
          litW cZero8 .i8 0#64 <|
          litW cZero64 .i64 0#64 <|
          .jp fastJp fastParams fastBody
            (.jmp fastJp [idxId, cOne8, cZero64])))
      tailBody

/-! ### Untrusted Extractor (`extractArrayFoldCert?`) & Fail-Closed Matcher (`matchArrayFoldDecl?`) -/

private def extractAnyPreLits (paramIds : List VarId) :
    Code → List (VarId × LNIRType × Lit) × Code
  | .letLit dst ty l k =>
    if !paramIds.contains dst then
      let (rest, tl) := extractAnyPreLits paramIds k
      ((dst, ty, l) :: rest, tl)
    else ([], .letLit dst ty l k)
  | c => ([], c)

private def extractArrayStepChain (fnName : String) (params : List Param)
    (idxTy : ScalarTy) (idxSlot accSlot : Nat) (idxId accId : VarId) :
    Option (String × Nat × VarId) → Option ElemProj → Option Nat →
    List VarId → List VarId → List VarId → List VarId → Code →
      Option (String × Nat × ElemProj × Nat × List ArrayFoldBind × VarId × VarId × List VarId)
  | readInfo?, proj?, mulSl?, elemVs, unboxVs, termVs, axVs, .letLit dst ty l k => do
    let (rFn, arrSl, pOut, mOut, rest, cd, an, cArgs) ←
      extractArrayStepChain fnName params idxTy idxSlot accSlot idxId accId
        readInfo? proj? mulSl?
        (elemVs.filter (· != dst)) (unboxVs.filter (· != dst))
        (termVs.filter (· != dst)) (axVs.filter (· != dst)) k
    some (rFn, arrSl, pOut, mOut, .lit dst ty l :: rest, cd, an, cArgs)
  | none, proj?, mulSl?, _elemVs, unboxVs, termVs, axVs, .call dst .obj rFn [a0, a1] k =>
    if a1 == idxId && rFn != fnName then
      match params.findIdx? (fun p => p.id == a0 && p.ty == .obj) with
      | some arrSl => do
        let (rOut, aSlOut, pOut, mOut, rest, cd, an, cArgs) ←
          extractArrayStepChain fnName params idxTy idxSlot accSlot idxId accId
            (some (rFn, arrSl, dst)) proj? mulSl? [dst]
            (unboxVs.filter (· != dst)) (termVs.filter (· != dst)) (axVs.filter (· != dst)) k
        some (rOut, aSlOut, pOut, mOut, .readElem dst :: rest, cd, an, cArgs)
      | none => none
    else none
  | some ri, _, mulSl?, elemVs, unboxVs, termVs, axVs, .letOp dst (.scalar .i64) (.projScalar off .i64) [eV] k =>
    if elemVs.contains eV then do
      let (rOut, aSlOut, pOut, mOut, rest, cd, an, cArgs) ←
        extractArrayStepChain fnName params idxTy idxSlot accSlot idxId accId
          (some ri) (some (.projScalar64 off)) mulSl?
          (elemVs.filter (· != dst)) (unboxVs.filter (· != dst))
          (dst :: termVs.filter (· != dst)) (axVs.filter (· != dst)) k
      some (rOut, aSlOut, pOut, mOut, .proj64 dst eV off :: rest, cd, an, cArgs)
    else none
  | some ri, _, mulSl?, elemVs, unboxVs, termVs, axVs, .letOp dst (.scalar s) (.unbox s') [eV] k =>
    if s == s' && elemVs.contains eV then
      if s == .i64 then do
        let (rOut, aSlOut, pOut, mOut, rest, cd, an, cArgs) ←
          extractArrayStepChain fnName params idxTy idxSlot accSlot idxId accId
            (some ri) (some .unbox64) mulSl?
            (elemVs.filter (· != dst)) (unboxVs.filter (· != dst))
            (dst :: termVs.filter (· != dst)) (axVs.filter (· != dst)) k
        some (rOut, aSlOut, pOut, mOut, .unboxSc dst eV .i64 :: rest, cd, an, cArgs)
      else do
        let (rOut, aSlOut, pOut, mOut, rest, cd, an, cArgs) ←
          extractArrayStepChain fnName params idxTy idxSlot accSlot idxId accId
            (some ri) (some (.unboxZext64 s)) mulSl?
            (elemVs.filter (· != dst)) (dst :: unboxVs.filter (· != dst))
            (termVs.filter (· != dst)) (axVs.filter (· != dst)) k
        some (rOut, aSlOut, pOut, mOut, .unboxSc dst eV s :: rest, cd, an, cArgs)
    else none
  | some ri, _proj?, mulSl?, elemVs, unboxVs, termVs, axVs, .letOp dst (.scalar .i64) (.zext s .i64) [uV] k =>
    if unboxVs.contains uV then do
      let (rOut, aSlOut, pOut, mOut, rest, cd, an, cArgs) ←
        extractArrayStepChain fnName params idxTy idxSlot accSlot idxId accId
          (some ri) (some (.unboxZext64 s)) mulSl?
          (elemVs.filter (· != dst)) (unboxVs.filter (· != dst))
          (dst :: termVs.filter (· != dst)) (axVs.filter (· != dst)) k
      some (rOut, aSlOut, pOut, mOut, .zext64 dst uV s :: rest, cd, an, cArgs)
    else none
  | some ri, proj?, _, elemVs, unboxVs, termVs, axVs, .letOp dst (.scalar .i64) (.mul .i64) [a, b] k =>
    let pickMul? :=
      if a == accId then
        (params.findIdx? (fun p => p.id == b && p.ty == .scalar .i64)).map fun ms => (ms, true)
      else if b == accId then
        (params.findIdx? (fun p => p.id == a && p.ty == .scalar .i64)).map fun ms => (ms, false)
      else none
    match pickMul? with
    | some (ms, accLeft) =>
      if ms != accSlot && ms != idxSlot then do
        let (rOut, aSlOut, pOut, mOut, rest, cd, an, cArgs) ←
          extractArrayStepChain fnName params idxTy idxSlot accSlot idxId accId
            (some ri) proj? (some ms)
            (elemVs.filter (· != dst)) (unboxVs.filter (· != dst))
            (termVs.filter (· != dst)) (dst :: axVs.filter (· != dst)) k
        some (rOut, aSlOut, pOut, mOut, .mulAccX dst accLeft :: rest, cd, an, cArgs)
      else none
    | none => none
  | some ri, proj?, mulSl?, elemVs, unboxVs, termVs, axVs, .letOp dst (.scalar sOut) prim [a, b] k =>
    if sOut == idxTy && prim == .add idxTy && (a == idxId || b == idxId) then
      let (oneV, idxLeft) := if a == idxId then (b, true) else (a, false)
      do
        let (rOut, aSlOut, pOut, mOut, rest, cd, an, cArgs) ←
          extractArrayStepChain fnName params idxTy idxSlot accSlot idxId accId
            (some ri) proj? mulSl?
            (elemVs.filter (· != dst)) (unboxVs.filter (· != dst))
            (termVs.filter (· != dst)) (axVs.filter (· != dst)) k
        some (rOut, aSlOut, pOut, mOut, .incIdx dst oneV idxLeft :: rest, cd, an, cArgs)
    else if sOut == .i64 && prim == .add .i64 &&
            ((axVs.contains a && termVs.contains b) || (axVs.contains b && termVs.contains a)) then do
      let (rOut, aSlOut, pOut, mOut, rest, cd, _an, cArgs) ←
        extractArrayStepChain fnName params idxTy idxSlot accSlot idxId accId
          (some ri) proj? mulSl?
          (elemVs.filter (· != dst)) (unboxVs.filter (· != dst))
          (termVs.filter (· != dst)) (axVs.filter (· != dst)) k
      some (rOut, aSlOut, pOut, mOut, .addAxTerm dst a b :: rest, cd, dst, cArgs)
    else none
  | some (rFn, arrSl, _), some proj, some mulSl, _, _, _, _, .call callDst (.scalar .i64) fn cArgs (.ret rDst) =>
    if fn == fnName && callDst == rDst && cArgs.length == params.length then
      some (rFn, arrSl, proj, mulSl, [], callDst, cArgs[accSlot]?.getD 0, cArgs)
    else none
  | _, _, _, _, _, _, _, _ => none

def extractArrayFoldCert? (d : Decl) : Option ArrayFoldCert :=
  let paramIds := d.params.map (·.id)
  if d.retTy != .scalar .i64 || !decide (5 ≤ d.params.length) || !decide (d.params.length ≤ 8) then none
  else
    let (preLits, afterPre) := extractAnyPreLits paramIds d.body
    match afterPre with
    | .letOp cmpVar (.scalar .i1) (.eq idxTy) [a, b]
        (.letOp flagVar (.scalar .i8) (.zext .i1 .i8) [cSrc]
          (.cases scrut alts none)) =>
      if !(idxTy == .i64 || idxTy == .usize) || cSrc != cmpVar || scrut != flagVar then none
      else
        let splitAlts? :=
          match alts with
          | [.litAlt (.word .i8 b1) stepC, .litAlt (.word .i8 b2) (.ret rAcc)] =>
            if b1 == 0#64 && b2 == 1#64 then some (true, rAcc, stepC) else none
          | [.litAlt (.word .i8 b1) (.ret rAcc), .litAlt (.word .i8 b2) stepC] =>
            if b1 == 1#64 && b2 == 0#64 then some (false, rAcc, stepC) else none
          | _ => none
        match splitAlts? with
        | none => none
        | some (stepFirst, rAcc, stepC) =>
          match d.params.findIdx? (fun p => p.id == rAcc && p.ty == .scalar .i64),
                d.params.findIdx? (fun p => p.id == a && p.ty == .scalar idxTy),
                d.params.findIdx? (fun p => p.id == b && p.ty == .scalar idxTy) with
          | some accSlot, some slotA, some slotB =>
            let tryDir (idxLeft : Bool) : Option ArrayFoldCert :=
              let idxSlot := if idxLeft then slotA else slotB
              let stopSlot := if idxLeft then slotB else slotA
              let idxId := if idxLeft then a else b
              match extractArrayStepChain d.name d.params idxTy idxSlot accSlot idxId rAcc
                none none none [] [] [] [] stepC with
              | some (readFn, arrSlot, elemProj, mulSlot, stepBinds, callDst, accNext, callArgs) =>
                let idxNext := callArgs[idxSlot]?.getD 0
                some {
                  idxTy, arrSlot, idxSlot, stopSlot, accSlot, mulSlot, readFn, elemProj
                  preLits, cmpVar, flagVar, idxLeft, stepFirst, stepBinds
                  idxNext, accNext, callDst, callArgs
                }
              | none => none
            match tryDir true with
            | some c => some c
            | none => tryDir false
          | _, _, _ => none
    | _ => none

/-- Fail-closed certified matcher for self-tail-recursive `.i64` indexed `[i, stop)` Estrin folds. -/
def matchArrayFoldDecl? (d : Decl) : Option ArrayFoldCert :=
  let nv0 := d.maxVar + 1
  match extractArrayFoldCert? d with
  | none => none
  | some cert =>
    if validArrayFoldCert d nv0 cert &&
       d.body.exactEq (rebuildArrayFoldBody d.name d.params cert) then
      some cert
    else none

/-- Fast pre-filter for self-tail-recursive `.i64` indexed `[i, stop)` Estrin fold candidates. -/
def isArrayFoldCandDecl (d : Decl) : Bool :=
  d.retTy == .scalar .i64 &&
  decide (5 ≤ d.params.length) &&
  decide (d.params.length ≤ 8) &&
  d.body.callees.contains d.name

def specializeDeclFull (d : Decl) : Decl × List (Bool × Nat × Bool) :=
  if isArrayFoldCandDecl d then
    match matchArrayFoldDecl? d with
    | some cert =>
      let body' := buildKWay4ArrayFold (d.maxVar + 1) (d.body.maxJp + 1) d.params cert
      ({ d with body := body' }, [(true, 0, true)])
    | none =>
      let (body', _, _, jSites) := walkCode true (d.maxVar + 1) (d.body.maxJp + 1) d.body
      ({ d with body := body' }, (true, 0, false) :: jSites.map fun (jId, app) => (false, jId, app))
  else
    let (body', _, _, jSites) := walkCode true (d.maxVar + 1) (d.body.maxJp + 1) d.body
    ({ d with body := body' }, jSites.map fun (jId, app) => (false, jId, app))

def runDecl (d : Decl) : Decl :=
  (specializeDeclFull d).1

def runModule (m : Module) : Module :=
  { m with decls := m.decls.map runDecl }

end LeanNative.Transform.KWayLoopReassoc
