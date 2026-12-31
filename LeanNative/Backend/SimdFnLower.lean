import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Dataflow.LowerSimd
import LeanNative.Transform.SimdLoopSpecialize
import LeanNative.Transform.WordPeephole
import LeanNative.Backend.SimdLower
import LeanNative.Backend.LLVMLower
import LeanNative.Backend.ExtAttrs

/-!
# End-to-End Certified `VectorLoop` → Multi-Block `LLVMFn` Lowering (`LeanNative.Backend.SimdFnLower`)

Bridges Wave-3 and Wave-12 certified `Dataflow.VectorLoop` plans from `SimdLoopSpecialize` /
`Dataflow.LowerSimd` directly into complete, multi-block SSA `LLVMAst.LLVMFn` functions
(`entry` → `vec.hdr` → `vec.body` → `rem.hdr` → `rem.body` → `exit`) containing real vector `.vbin`,
`.insertelement`, `.shufflevector`, and `.extractelement` basic blocks plus exact `n % lanes`
scalar epilogues — across both closed `[0, hi)` and runtime-parameterized `[0, %n)` (`lanes ∈ {4, 8, 16, 32}`)
loops (`swarZero64Param`, `nibbleClassify8Param`, `swarPopcount64Param`, `squareAdd64Param`).

Following the post-`assembleModule` installation discipline of `LeanNative.Backend.ParLower`
(`lowerParFrom`), `SimdFnLower` leaves `LLVMLower.lean` and `TRUSTED.md` untouched and re-verifies
every specialized `LLVMModule` fail-closed through `LLVMLower.verifyModuleRoundtrip`
(`PP.ppModule` + `parseModule`) and `ExtAttrs.verifyAnnotatedExtAttrs?`.
-/

namespace LeanNative.Backend.SimdFnLower

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Dataflow
open LeanNative.Transform.SimdLoopSpecialize
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.SimdLower
open LeanNative.Backend.LLVMLower

/-- Certified SIMD loop family extracted for multi-block `LLVMFn` code generation. -/
inductive SimdKernelKind where
  | swarZero64 (hi init : UInt64)
  | triAdd64 (hi init : UInt64)
  | nibbleClassify8 (hi init : UInt64) (lanes loTbl hiTbl : Nat)
  | squareAdd64Param (paramId : VarId) (init : UInt64)
  | swarZero64Param (paramId : VarId) (init : UInt64)
  | nibbleClassify8Param (paramId : VarId) (init : UInt64) (lanes loTbl hiTbl : Nat)
  | swarPopcount64Param (paramId : VarId) (init : UInt64)
  deriving Repr, DecidableEq, Inhabited

/-- Recognized declaration plan pairing a `SimdKernelKind` with its `Dataflow.VectorLoop`. -/
structure SimdFnPlan where
  declName : String
  kind     : SimdKernelKind
  loop     : VectorLoop
  deriving Repr, Inhabited

/-- Runtime-parameterized `[0, %bound)` `<lanes x i8>` AND-nibble byte-classifier loop in `LNIR0`. -/
def nibbleClassifyBodyParam (bound : VarId) (init : UInt64) (loTbl hiTbl : Nat) : Code :=
  let i := bound + 1
  let acc := bound + 2
  let c0F := bound + 3
  let c4 := bound + 4
  let c7 := bound + 5
  let c8 := bound + 6
  let c3 := bound + 7
  let cFF := bound + 8
  let c0 := bound + 9
  let cLoLo := bound + 10
  let cLoHi := bound + 11
  let cHiLo := bound + 12
  let cHiHi := bound + 13
  let lo := bound + 14
  let lo7 := bound + 15
  let loSh := bound + 16
  let lo8 := bound + 17
  let loIsHi := bound + 18
  let loW := bound + 19
  let loB := bound + 20
  let iSh4 := bound + 21
  let hi := bound + 22
  let hi7 := bound + 23
  let hiSh := bound + 24
  let hi8 := bound + 25
  let hiIsHi := bound + 26
  let hiW := bound + 27
  let hiB := bound + 28
  let both := bound + 29
  let mask := bound + 30
  let nz := bound + 31
  let hit := bound + 32
  let nextAcc := bound + 33
  let c1 := bound + 34
  let nextI := bound + 35
  let iInit := bound + 36
  let accInit := bound + 37
  let loLo := UInt64.ofNat (loTbl &&& ((1 <<< 64) - 1))
  let loHi := UInt64.ofNat ((loTbl >>> 64) &&& ((1 <<< 64) - 1))
  let hiLo := UInt64.ofNat (hiTbl &&& ((1 <<< 64) - 1))
  let hiHi := UInt64.ofNat ((hiTbl >>> 64) &&& ((1 <<< 64) - 1))
  .jp 0 [⟨i, "i", .scalar .i64, false⟩, ⟨acc, "acc", .scalar .i64, false⟩]
    (.guard (.wordUlt .i64 i bound)
      (litWord c0F 0x0F <| litWord c4 4 <| litWord c7 7 <| litWord c8 8 <|
       litWord c3 3 <| litWord cFF 0xFF <| litWord c0 0 <|
       litWord cLoLo loLo <| litWord cLoHi loHi <| litWord cHiLo hiLo <| litWord cHiHi hiHi <|
       .letOp lo (.scalar .i64) (.band .i64) [i, c0F] <|
       .letOp lo7 (.scalar .i64) (.band .i64) [lo, c7] <|
       .letOp loSh (.scalar .i64) (.shl .i64) [lo7, c3] <|
       .letOp lo8 (.scalar .i64) (.band .i64) [lo, c8] <|
       .letOp loIsHi (.scalar .i1) (.ne .i64) [lo8, c0] <|
       .letOp loW (.scalar .i64) (.select .i64) [loIsHi, cLoHi, cLoLo] <|
       .letOp loB (.scalar .i64) (.lshr .i64) [loW, loSh] <|
       .letOp iSh4 (.scalar .i64) (.lshr .i64) [i, c4] <|
       .letOp hi (.scalar .i64) (.band .i64) [iSh4, c0F] <|
       .letOp hi7 (.scalar .i64) (.band .i64) [hi, c7] <|
       .letOp hiSh (.scalar .i64) (.shl .i64) [hi7, c3] <|
       .letOp hi8 (.scalar .i64) (.band .i64) [hi, c8] <|
       .letOp hiIsHi (.scalar .i1) (.ne .i64) [hi8, c0] <|
       .letOp hiW (.scalar .i64) (.select .i64) [hiIsHi, cHiHi, cHiLo] <|
       .letOp hiB (.scalar .i64) (.lshr .i64) [hiW, hiSh] <|
       .letOp both (.scalar .i64) (.band .i64) [loB, hiB] <|
       .letOp mask (.scalar .i64) (.band .i64) [both, cFF] <|
       .letOp nz (.scalar .i1) (.ne .i64) [mask, c0] <|
       .letOp hit (.scalar .i64) (.zext .i1 .i64) [nz] <|
       .letOp nextAcc (.scalar .i64) (.add .i64) [acc, hit] <|
       litWord c1 1 <|
       .letOp nextI (.scalar .i64) (.add .i64) [i, c1] (.jmp 0 [nextI, nextAcc]))
      (.ret acc))
    (litWord iInit 0 (litWord accInit init (.jmp 0 [iInit, accInit])))

/-- Also recognize post-`SimdLoopSpecialize` `swarZeroOptBody hi init` so `lowerModuleSimdChecked`
fires identically whether invoked on pre-pipeline or post-`optimizeModule` `LNIR0.Module`s. -/
def matchSwarZeroOpt? (df : Code) : Option (UInt64 × UInt64) :=
  match extractSwarZeroHeader? df with
  | some (hi, init) =>
    let raw := swarZeroOptBody hi init
    let wp := (LeanNative.Transform.WordPeephole.runDecl
      { name := "", params := [], retTy := .scalar .i64, body := raw }).body
    if Code.exactEq df raw || Code.exactEq df wp then some (hi, init) else none
  | none => none

/-- Constructor-only extractor for post-`SimdLoopSpecialize` `nibbleClassifyOptBody hi init loTbl hiTbl`. -/
def extractNibbleOptTables? : Code → Option (UInt64 × UInt64 × Nat × Nat)
  | .jp _ _
      (.letLit _ _ (.word _ hiBv)
        (.guard _
          (.letLit _ _ _ (.letLit _ _ _ (.letLit _ _ _ (.letLit _ _ _
            (.letLit _ _ _ (.letLit _ _ _ (.letLit _ _ _
              (.letLit _ _ (.word _ loLoBv)
                (.letLit _ _ (.word _ loHiBv)
                  (.letLit _ _ (.word _ hiLoBv)
                    (.letLit _ _ (.word _ hiHiBv) _))))))))))) _))
      (.letLit _ _ (.word _ _)
        (.letLit _ _ (.word _ initBv) _)) =>
    let loTbl := loLoBv.toNat ||| (loHiBv.toNat <<< 64)
    let hiTbl := hiLoBv.toNat ||| (hiHiBv.toNat <<< 64)
    some (UInt64.ofBitVec hiBv, UInt64.ofBitVec initBv, loTbl, hiTbl)
  | _ => none

def matchNibbleClassifyOpt? (df : Code) : Option (UInt64 × UInt64 × Nat × Nat) :=
  match extractNibbleOptTables? df with
  | some (hi, init, loTbl, hiTbl) =>
    let raw := nibbleClassifyOptBody hi init loTbl hiTbl
    let wp := (LeanNative.Transform.WordPeephole.runDecl
      { name := "", params := [], retTy := .scalar .i64, body := raw }).body
    if Code.exactEq df raw || Code.exactEq df wp then
      some (hi, init, loTbl, hiTbl)
    else none
  | none => none

/-- Extract the initial accumulator word from the entry jump into `jp 0`. -/
def extractJp0Init? : Code → Option UInt64
  | .jp 0 _ _ (.letLit _ _ _ (.letLit _ _ (.word .i64 initBV) (.jmp 0 _))) =>
    some (UInt64.ofBitVec initBV)
  | .jp _ _ _ k | .letLit _ _ _ k | .letOp _ _ _ _ k => extractJp0Init? k
  | _ => none

/-- Fail-closed recognizer for runtime-parameterized `UInt64 → UInt64` square-sum range folds. -/
def matchSquareBodyParamAny? (p : Param) (df : Code) : Option UInt64 :=
  match extractJp0Init? df with
  | none => none
  | some init =>
    let wpOf (b : Code) : Code :=
      (LeanNative.Transform.WordPeephole.runDecl
        { name := "", params := [p], retTy := .scalar .i64, body := b }).body
    let cands : List Code :=
      [ squareBodyParam p.id init
      , kWaySquareBodyParam2 p.id init
      , kWaySquareBodyParam4 p.id init
      , wpOf (squareBodyParam p.id init)
      , wpOf (kWaySquareBodyParam2 p.id init)
      , wpOf (kWaySquareBodyParam4 p.id init) ]
    if cands.any (Code.exactEq df) then some init else none

/-- Fail-closed recognizer for runtime-parameterized `swarZeroBodyParam p.id init`. -/
def matchSwarZeroParamAny? (p : Param) (df : Code) : Option UInt64 :=
  match extractJp0Init? df with
  | none => none
  | some init =>
    let raw := swarZeroBodyParam p.id init
    let wp := (LeanNative.Transform.WordPeephole.runDecl
      { name := "", params := [p], retTy := .scalar .i64, body := raw }).body
    if Code.exactEq df raw || Code.exactEq df wp then some init else none

/-- Fail-closed recognizer for runtime-parameterized `swarPopcountBodyParam p.id init`. -/
def matchSwarPopcountParamAny? (p : Param) (df : Code) : Option UInt64 :=
  match extractJp0Init? df with
  | none => none
  | some init =>
    let raw := swarPopcountBodyParam p.id init
    let wp := (LeanNative.Transform.WordPeephole.runDecl
      { name := "", params := [p], retTy := .scalar .i64, body := raw }).body
    if Code.exactEq df raw || Code.exactEq df wp then some init else none

/-- Constructor-only table extractor for `nibbleClassifyBodyParam p.id init loTbl hiTbl`. -/
def extractNibbleParamTables? : Code → Option (UInt64 × Nat × Nat)
  | .jp 0 _
      (.guard _
        (.letLit _ _ _ (.letLit _ _ _ (.letLit _ _ _ (.letLit _ _ _
          (.letLit _ _ _ (.letLit _ _ _ (.letLit _ _ _
            (.letLit _ _ (.word _ loLoBv)
              (.letLit _ _ (.word _ loHiBv)
                (.letLit _ _ (.word _ hiLoBv)
                  (.letLit _ _ (.word _ hiHiBv) _))))))))))) _)
      (.letLit _ _ (.word _ _)
        (.letLit _ _ (.word _ initBv) _)) =>
    let loTbl := loLoBv.toNat ||| (loHiBv.toNat <<< 64)
    let hiTbl := hiLoBv.toNat ||| (hiHiBv.toNat <<< 64)
    some (UInt64.ofBitVec initBv, loTbl, hiTbl)
  | _ => none

def matchNibbleParamAny? (p : Param) (df : Code) : Option (UInt64 × Nat × Nat) :=
  match extractNibbleParamTables? df with
  | none => none
  | some (init, loTbl, hiTbl) =>
    let raw := nibbleClassifyBodyParam p.id init loTbl hiTbl
    let wp := (LeanNative.Transform.WordPeephole.runDecl
      { name := "", params := [p], retTy := .scalar .i64, body := raw }).body
    if Code.exactEq df raw || Code.exactEq df wp then some (init, loTbl, hiTbl) else none

/-- Extract a certified `SimdFnPlan` from a closed or 1-parameter `UInt64` declaration `d`
under hardware profile `h`. -/
def extractSimdPlan? (h : HardwareProfile := defaultSimdProfile) (d : Decl) : Option SimdFnPlan :=
  if d.retTy != .scalar .i64 then none
  else match d.params with
    | [p] =>
      if p.ty != .scalar .i64 then none
      else
        match matchSquareBodyParamAny? p d.body with
        | some init =>
          if lanesAgree h 4 8 && f2LaneCert identityRoute then
            some { declName := d.name
                   kind := .squareAdd64Param p.id init
                   loop := ⟨8, init, 4, identityRoute, lanewiseInstrs .mul .i64 4⟩ }
          else none
        | none =>
          match matchSwarZeroParamAny? p d.body with
          | some init =>
            if lanesAgree h 4 8 && f2LaneCert identityRoute then
              some { declName := d.name
                     kind := .swarZero64Param p.id init
                     loop := ⟨8, init, 4, identityRoute, swarZeroByteInstrs 4⟩ }
            else none
          | none =>
            match matchSwarPopcountParamAny? p d.body with
            | some init =>
              if lanesAgree h 4 8 && f2LaneCert identityRoute then
                some { declName := d.name
                       kind := .swarPopcount64Param p.id init
                       loop := ⟨8, init, 4, identityRoute, swarPopcount64VecInstrs 4⟩ }
              else none
            | none =>
              match matchNibbleParamAny? p d.body with
              | some (init, loTbl, hiTbl) =>
                if f2LaneCert identityRoute then
                  some { declName := d.name
                         kind := .nibbleClassify8Param p.id init 16 loTbl hiTbl
                         loop := ⟨32, init, 16, identityRoute, nibbleClassifyInstrs 16 loTbl hiTbl⟩ }
                else none
              | none => none
    | [] =>
      match lowerSwarZeroSimd d.body h 4 with
      | .simd _ v => some { declName := d.name, kind := .swarZero64 v.n v.init, loop := v }
      | _ =>
        match matchSwarZeroOpt? d.body with
        | some (hi, init) =>
          if lanesAgree h 4 hi.toNat && f2LaneCert identityRoute then
            some { declName := d.name
                   kind := .swarZero64 hi init
                   loop := ⟨hi, init, 4, identityRoute, swarZeroByteInstrs 4⟩ }
          else none
        | none =>
          match lowerNibbleClassifySimd d.body true with
          | .simd _ v =>
            match matchNibbleClassifyRef? d.body >>= fun (_, _, bs) => synthNibbleTables? bs with
            | some (loTbl, hiTbl) =>
              some { declName := d.name
                     kind := .nibbleClassify8 v.n v.init 32 loTbl hiTbl
                     loop := v }
            | none => none
          | _ =>
            match lowerNibbleClassifySimd d.body false with
            | .simd _ v =>
              match matchNibbleClassifyRef? d.body >>= fun (_, _, bs) => synthNibbleTables? bs with
              | some (loTbl, hiTbl) =>
                some { declName := d.name
                       kind := .nibbleClassify8 v.n v.init 16 loTbl hiTbl
                       loop := v }
              | none => none
            | _ =>
              match matchNibbleClassifyOpt? d.body with
              | some (hi, init, loTbl, hiTbl) =>
                if 64 ≤ hi.toNat then
                  some { declName := d.name
                         kind := .nibbleClassify8 hi init 32 loTbl hiTbl
                         loop := ⟨hi, init, 32, identityRoute, nibbleClassifyInstrs 32 loTbl hiTbl⟩ }
                else if 32 ≤ hi.toNat then
                  some { declName := d.name
                         kind := .nibbleClassify8 hi init 16 loTbl hiTbl
                         loop := ⟨hi, init, 16, identityRoute, nibbleClassifyInstrs 16 loTbl hiTbl⟩ }
                else none
              | none =>
                match lowerTriAddSimd d.body h 4 with
                | .simd _ v => some { declName := d.name, kind := .triAdd64 v.n v.init, loop := v }
                | _ => none
    | _ => none

/-! ## Multi-Block SSA Vector + Scalar-Remainder `LLVMFn` Builders -/

private def c64 (n : Nat) : Operand := .constInt .i64 (BitVec.ofNat 64 n)
private def cu64 (u : UInt64) : Operand := .constInt .i64 u.toBitVec

/-- Pack `[%vi, %vi + 1, %vi + 2, %vi + 3]` into `<4 x i64>` register `aReg` (`"ln.simd.a"`). -/
def packIndexVec4i64Instrs : List LLVMInstr :=
  [ .add "vi.1" .none .i64 (.reg "vi") (c64 1)
  , .add "vi.2" .none .i64 (.reg "vi") (c64 2)
  , .add "vi.3" .none .i64 (.reg "vi") (c64 3)
  , .insertelement "va.0" 4 (.int .i64) .constZero (.reg "vi") .i64 (c64 0)
  , .insertelement "va.1" 4 (.int .i64) (.reg "va.0") (.reg "vi.1") .i64 (c64 1)
  , .insertelement "va.2" 4 (.int .i64) (.reg "va.1") (.reg "vi.2") .i64 (c64 2)
  , .insertelement aReg 4 (.int .i64) (.reg "va.2") (.reg "vi.3") .i64 (c64 3) ]

/-- Extract all 4 lanes of `<4 x i64>` `outReg` (`"ln.simd.out"`) and accumulate into `"vacc.next"`. -/
def accumVec4i64Instrs : List LLVMInstr :=
  [ .extractelement "ve.0" 4 (.int .i64) (.reg outReg) .i64 (c64 0)
  , .extractelement "ve.1" 4 (.int .i64) (.reg outReg) .i64 (c64 1)
  , .extractelement "ve.2" 4 (.int .i64) (.reg outReg) .i64 (c64 2)
  , .extractelement "ve.3" 4 (.int .i64) (.reg outReg) .i64 (c64 3)
  , .add "vs.0" .none .i64 (.reg "vacc") (.reg "ve.0")
  , .add "vs.1" .none .i64 (.reg "vs.0") (.reg "ve.1")
  , .add "vs.2" .none .i64 (.reg "vs.1") (.reg "ve.2")
  , .add "vacc.next" .none .i64 (.reg "vs.2") (.reg "ve.3")
  , .add "vi.next" .none .i64 (.reg "vi") (c64 4) ]

/-- Build `<lanes x i8>` input register `aReg` holding `trunc(%vi + k)` for `k ∈ [0, lanes)`. -/
def packIndexVecI8Go (lanes : Nat) (prevVec : Operand) : Nat → Nat → List LLVMInstr
  | _, 0 => []
  | k, 1 =>
    let rIdx := s!"vnb.idx.{k}"
    let rByte := s!"vnb.b.{k}"
    [ .add rIdx .none .i64 (.reg "vi") (c64 k)
    , .trunc rByte .i64 (.reg rIdx) .i8
    , .insertelement aReg lanes (.int .i8) prevVec (.reg rByte) .i64 (c64 k) ]
  | k, rem + 2 =>
    let rIdx := s!"vnb.idx.{k}"
    let rByte := s!"vnb.b.{k}"
    let rVec := s!"vnb.v.{k}"
    .add rIdx .none .i64 (.reg "vi") (c64 k) ::
    .trunc rByte .i64 (.reg rIdx) .i8 ::
    .insertelement rVec lanes (.int .i8) prevVec (.reg rByte) .i64 (c64 k) ::
      packIndexVecI8Go lanes (.reg rVec) (k + 1) (rem + 1)

def packIndexVecI8Instrs (lanes : Nat) : List LLVMInstr :=
  packIndexVecI8Go lanes .constZero 0 lanes

/-- Extract and `zext i8 -> i64` all `lanes` bytes of `outReg`, accumulating into `"vacc.next"`. -/
def accumVecI8Go (lanes : Nat) (prevAcc : RegName) : Nat → Nat → List LLVMInstr
  | _, 0 => []
  | k, 1 =>
    let rExt := s!"vnb.e.{k}"
    let rZext := s!"vnb.z.{k}"
    [ .extractelement rExt lanes (.int .i8) (.reg outReg) .i64 (c64 k)
    , .zext rZext .i8 (.reg rExt) .i64
    , .add "vacc.next" .none .i64 (.reg prevAcc) (.reg rZext) ]
  | k, rem + 2 =>
    let rExt := s!"vnb.e.{k}"
    let rZext := s!"vnb.z.{k}"
    let rSum := s!"vnb.s.{k}"
    .extractelement rExt lanes (.int .i8) (.reg outReg) .i64 (c64 k) ::
    .zext rZext .i8 (.reg rExt) .i64 ::
    .add rSum .none .i64 (.reg prevAcc) (.reg rZext) ::
      accumVecI8Go lanes rSum (k + 1) (rem + 1)

def accumVecI8Instrs (lanes : Nat) : List LLVMInstr :=
  accumVecI8Go lanes "vacc" 0 lanes ++
  [ .add "vi.next" .none .i64 (.reg "vi") (c64 lanes) ]

/-- Generic 6-block SSA vector + scalar-remainder `LLVMFn` skeleton (`entry` → `vec.hdr` → `vec.body` →
`rem.hdr` → `rem.body` → `exit`) executing `vecBodyInstrs` for `[0, (hi / lanes) * lanes)` in steps of
`lanes` and `remBodyInstrs` for `[(hi / lanes) * lanes, hi)` in steps of `1`. -/
def buildVectorLoopFn (fnName : String) (hi init : UInt64) (lanes : Nat)
    (vecBodyInstrs remBodyInstrs : List LLVMInstr) : LLVMFn :=
  let vecHi : UInt64 := UInt64.ofNat ((hi.toNat / lanes) * lanes)
  { name := fnName
    retTy := .int .i64
    params := []
    cc := .ccc
    blocks :=
      [ { label := "entry"
          body := []
          term := .br "vec.hdr" }
      , { label := "vec.hdr"
          phis :=
            [ { dst := "vi", ty := .int .i64
                incomings := [(c64 0, "entry"), (.reg "vi.next", "vec.body")] }
            , { dst := "vacc", ty := .int .i64
                incomings := [(cu64 init, "entry"), (.reg "vacc.next", "vec.body")] } ]
          body := [ .icmp "vcmp" .ult (.int .i64) (.reg "vi") (cu64 vecHi) ]
          term := .condBr (.reg "vcmp") "vec.body" "rem.hdr" }
      , { label := "vec.body"
          body := vecBodyInstrs
          term := .br "vec.hdr" }
      , { label := "rem.hdr"
          phis :=
            [ { dst := "ri", ty := .int .i64
                incomings := [(.reg "vi", "vec.hdr"), (.reg "ri.next", "rem.body")] }
            , { dst := "racc", ty := .int .i64
                incomings := [(.reg "vacc", "vec.hdr"), (.reg "racc.next", "rem.body")] } ]
          body := [ .icmp "rcmp" .ult (.int .i64) (.reg "ri") (cu64 hi) ]
          term := .condBr (.reg "rcmp") "rem.body" "exit" }
      , { label := "rem.body"
          body := remBodyInstrs
          term := .br "rem.hdr" }
      , { label := "exit"
          body := []
          term := .ret (some (.int .i64, .reg "racc")) } ] }

/-- Scalar epilogue body for one iteration `%ri` of `swarZero64`. -/
def swarZeroRemInstrs : List LLVMInstr :=
  let m7f : Operand := .constInt .i64 0x7F7F7F7F7F7F7F7F#64
  let mff : Operand := .constInt .i64 0xFFFFFFFFFFFFFFFF#64
  [ .and_ "rl.0" .i64 (.reg "ri") m7f
  , .add "rl.1" .none .i64 (.reg "rl.0") m7f
  , .or_ "rl.2" .i64 (.reg "rl.1") (.reg "ri")
  , .or_ "rl.3" .i64 (.reg "rl.2") m7f
  , .xor "rmask" .i64 (.reg "rl.3") mff
  , .add "racc.next" .none .i64 (.reg "racc") (.reg "rmask")
  , .add "ri.next" .none .i64 (.reg "ri") (c64 1) ]

/-- Scalar epilogue body for one iteration `%ri` of `triAdd64`. -/
def triAddRemInstrs : List LLVMInstr :=
  [ .xor "rt.b" .i64 (.reg "ri") (c64 1)
  , .and_ "rt.c" .i64 (.reg "ri") (c64 3)
  , .add "rt.ab" .none .i64 (.reg "ri") (.reg "rt.b")
  , .add "rt.abc" .none .i64 (.reg "rt.ab") (.reg "rt.c")
  , .add "racc.next" .none .i64 (.reg "racc") (.reg "rt.abc")
  , .add "ri.next" .none .i64 (.reg "ri") (c64 1) ]

/-- Scalar epilogue body for one iteration `%ri` of `nibbleClassify8` (constant-time 2-table AND-nibble). -/
def nibbleClassifyRemInstrs (loTbl hiTbl : Nat) : List LLVMInstr :=
  let loLo := cu64 (UInt64.ofNat (loTbl &&& ((1 <<< 64) - 1)))
  let loHi := cu64 (UInt64.ofNat ((loTbl >>> 64) &&& ((1 <<< 64) - 1)))
  let hiLo := cu64 (UInt64.ofNat (hiTbl &&& ((1 <<< 64) - 1)))
  let hiHi := cu64 (UInt64.ofNat ((hiTbl >>> 64) &&& ((1 <<< 64) - 1)))
  [ .and_ "rn.lo" .i64 (.reg "ri") (c64 0x0F)
  , .and_ "rn.lo7" .i64 (.reg "rn.lo") (c64 7)
  , .shl "rn.losh" .none .i64 (.reg "rn.lo7") (c64 3)
  , .and_ "rn.lo8" .i64 (.reg "rn.lo") (c64 8)
  , .icmp "rn.lohi" .ne (.int .i64) (.reg "rn.lo8") (c64 0)
  , .select "rn.loword" (.reg "rn.lohi") (.int .i64) loHi loLo
  , .lshr "rn.lobyte" false .i64 (.reg "rn.loword") (.reg "rn.losh")
  , .lshr "rn.ish4" false .i64 (.reg "ri") (c64 4)
  , .and_ "rn.hi" .i64 (.reg "rn.ish4") (c64 0x0F)
  , .and_ "rn.hi7" .i64 (.reg "rn.hi") (c64 7)
  , .shl "rn.hish" .none .i64 (.reg "rn.hi7") (c64 3)
  , .and_ "rn.hi8" .i64 (.reg "rn.hi") (c64 8)
  , .icmp "rn.hihi" .ne (.int .i64) (.reg "rn.hi8") (c64 0)
  , .select "rn.hiword" (.reg "rn.hihi") (.int .i64) hiHi hiLo
  , .lshr "rn.hibyte" false .i64 (.reg "rn.hiword") (.reg "rn.hish")
  , .and_ "rn.both" .i64 (.reg "rn.lobyte") (.reg "rn.hibyte")
  , .and_ "rn.mask" .i64 (.reg "rn.both") (c64 0xFF)
  , .icmp "rn.nz" .ne (.int .i64) (.reg "rn.mask") (c64 0)
  , .zext "rn.hit" .i1 (.reg "rn.nz") .i64
  , .add "racc.next" .none .i64 (.reg "racc") (.reg "rn.hit")
  , .add "ri.next" .none .i64 (.reg "ri") (c64 1) ]

/-- Scalar epilogue body for one iteration `%ri` of `squareAdd64Param`. -/
def squareAddRemInstrs : List LLVMInstr :=
  [ .mul "rsq" .none .i64 (.reg "ri") (.reg "ri")
  , .add "racc.next" .none .i64 (.reg "racc") (.reg "rsq")
  , .add "ri.next" .none .i64 (.reg "ri") (c64 1) ]

/-- Scalar epilogue body for one iteration `%ri` of `swarPopcount64Param`. -/
def swarPopcount64RemInstrs : List LLVMInstr :=
  let m55 : Operand := .constInt .i64 0x5555555555555555#64
  let m33 : Operand := .constInt .i64 0x3333333333333333#64
  let m0F : Operand := .constInt .i64 0x0F0F0F0F0F0F0F0F#64
  let m01 : Operand := .constInt .i64 0x0101010101010101#64
  [ .lshr "rpc.t1" false .i64 (.reg "ri") (c64 1)
  , .and_ "rpc.t2" .i64 (.reg "rpc.t1") m55
  , .sub  "rpc.x1" .none .i64 (.reg "ri") (.reg "rpc.t2")
  , .and_ "rpc.t3" .i64 (.reg "rpc.x1") m33
  , .lshr "rpc.t4" false .i64 (.reg "rpc.x1") (c64 2)
  , .and_ "rpc.t5" .i64 (.reg "rpc.t4") m33
  , .add  "rpc.x2" .none .i64 (.reg "rpc.t3") (.reg "rpc.t5")
  , .lshr "rpc.t6" false .i64 (.reg "rpc.x2") (c64 4)
  , .add  "rpc.t7" .none .i64 (.reg "rpc.x2") (.reg "rpc.t6")
  , .and_ "rpc.x3" .i64 (.reg "rpc.t7") m0F
  , .mul  "rpc.t8" .none .i64 (.reg "rpc.x3") m01
  , .lshr "rpc.pc" false .i64 (.reg "rpc.t8") (c64 56)
  , .add  "racc.next" .none .i64 (.reg "racc") (.reg "rpc.pc")
  , .add  "ri.next" .none .i64 (.reg "ri") (c64 1) ]

/-- Automatic fail-closed SSA register & block-label disjointness gate checking all skeleton block
labels, phis/temporaries, and all instructions in `vecBodyInstrs` and `remBodyInstrs` against `llParams`. -/
def paramRegsDisjoint (llParams : List LLVMParam)
    (vecBodyInstrs remBodyInstrs : List LLVMInstr) : Bool :=
  let reserved : List RegName :=
    ["entry", "vec.hdr", "vec.body", "rem.hdr", "rem.body", "exit",
     "ln.simd.vhi", "vi", "vacc", "vcmp", "vi.next", "vacc.next",
     "ri", "racc", "rcmp", "ri.next", "racc.next"] ++
    instrDefs vecBodyInstrs ++ instrDefs remBodyInstrs
  llParams.all fun p => !reserved.contains p.name

/-- Power-of-two lane-width predicate supported by `buildParamVectorLoopFn`. -/
def validPow2Lanes (lanes : Nat) : Bool :=
  lanes == 4 || lanes == 8 || lanes == 16 || lanes == 32

/-- 6-block SSA `<lanes x iW>` vector + `< lanes`-trip scalar-epilogue `LLVMFn` for runtime-bounded
1-parameter `[0, %n)` loops across `lanes ∈ {4, 8, 16, 32}` (`%ln.simd.vhi = %n & ~(lanes - 1)` in
`entry`, zero unsigned `2^64` wraparound for all `%n ∈ [0, 2^64)`). -/
def buildParamVectorLoopFn (fnName : String) (llParam : LLVMParam) (init : UInt64) (lanes : Nat)
    (vecBodyInstrs remBodyInstrs : List LLVMInstr) : Option LLVMFn :=
  if llParam.ty != .int .i64 || !validPow2Lanes lanes ||
     !paramRegsDisjoint [llParam] vecBodyInstrs remBodyInstrs then none
  else
    let mask : BitVec 64 := ~~~(BitVec.ofNat 64 (lanes - 1))
    some
      { name := fnName
        retTy := .int .i64
        params := [llParam]
        cc := .ccc
        blocks :=
          [ { label := "entry"
              body := [ .and_ "ln.simd.vhi" .i64 (.reg llParam.name) (.constInt .i64 mask) ]
              term := .br "vec.hdr" }
          , { label := "vec.hdr"
              phis :=
                [ { dst := "vi", ty := .int .i64
                    incomings := [(c64 0, "entry"), (.reg "vi.next", "vec.body")] }
                , { dst := "vacc", ty := .int .i64
                    incomings := [(cu64 init, "entry"), (.reg "vacc.next", "vec.body")] } ]
              body := [ .icmp "vcmp" .ult (.int .i64) (.reg "vi") (.reg "ln.simd.vhi") ]
              term := .condBr (.reg "vcmp") "vec.body" "rem.hdr" }
          , { label := "vec.body"
              body := vecBodyInstrs
              term := .br "vec.hdr" }
          , { label := "rem.hdr"
              phis :=
                [ { dst := "ri", ty := .int .i64
                    incomings := [(.reg "vi", "vec.hdr"), (.reg "ri.next", "rem.body")] }
                , { dst := "racc", ty := .int .i64
                    incomings := [(.reg "vacc", "vec.hdr"), (.reg "racc.next", "rem.body")] } ]
              body := [ .icmp "rcmp" .ult (.int .i64) (.reg "ri") (.reg llParam.name) ]
              term := .condBr (.reg "rcmp") "rem.body" "exit" }
          , { label := "rem.body"
              body := remBodyInstrs
              term := .br "rem.hdr" }
          , { label := "exit"
              body := []
              term := .ret (some (.int .i64, .reg "racc")) } ] }

/-- Backward-compatible `<4 x i64>` specialization of `buildParamVectorLoopFn`. -/
def buildParamVectorLoop4i64Fn (fnName : String) (llParam : LLVMParam) (init : UInt64)
    (vecBodyInstrs remBodyInstrs : List LLVMInstr) : Option LLVMFn :=
  buildParamVectorLoopFn fnName llParam init 4 vecBodyInstrs remBodyInstrs

/-- Emit a complete multi-block `LLVMFn` directly embedding `plan.loop.instrs` (`.vbin` / `.shufflevector` /
`.insertelement` / `.extractelement`) in `vec.body` plus the exact `n % lanes` scalar epilogue in `rem.body`. -/
def buildSimdFn (plan : SimdFnPlan) (llParams : List LLVMParam := []) : Option LLVMFn :=
  match plan.kind with
  | .swarZero64 hi init =>
    if llParams.isEmpty && plan.loop.lanes == 4 then
      let vecBody := packIndexVec4i64Instrs ++ plan.loop.instrs ++ accumVec4i64Instrs
      some (buildVectorLoopFn plan.declName hi init 4 vecBody swarZeroRemInstrs)
    else none
  | .triAdd64 hi init =>
    if llParams.isEmpty && plan.loop.lanes == 4 then
      let mkBc : List LLVMInstr :=
        splatInstrsAt 50 "vtri.sp1" .i64 4 1#64 ++
        splatInstrsAt 51 "vtri.sp3" .i64 4 3#64 ++
        [ .vbin bReg .xor 4 .i64 (.reg aReg) (.reg "vtri.sp1")
        , .vbin cReg .and_ 4 .i64 (.reg aReg) (.reg "vtri.sp3") ]
      let vecBody := packIndexVec4i64Instrs ++ mkBc ++ plan.loop.instrs ++ accumVec4i64Instrs
      some (buildVectorLoopFn plan.declName hi init 4 vecBody triAddRemInstrs)
    else none
  | .nibbleClassify8 hi init lanes loTbl hiTbl =>
    if llParams.isEmpty && (lanes == 16 || lanes == 32) && plan.loop.lanes == lanes then
      let vecBody := packIndexVecI8Instrs lanes ++ plan.loop.instrs ++ accumVecI8Instrs lanes
      some (buildVectorLoopFn plan.declName hi init lanes vecBody (nibbleClassifyRemInstrs loTbl hiTbl))
    else none
  | .squareAdd64Param _ init =>
    match llParams with
    | [llParam] =>
      if plan.loop.lanes == 4 then
        let dupB : List LLVMInstr :=
          [ .shufflevector bReg 4 4 (.int .i64) (.reg aReg) (.reg aReg) [0, 1, 2, 3] ]
        let vecBody := packIndexVec4i64Instrs ++ dupB ++ plan.loop.instrs ++ accumVec4i64Instrs
        buildParamVectorLoopFn plan.declName llParam init 4 vecBody squareAddRemInstrs
      else none
    | _ => none
  | .swarZero64Param _ init =>
    match llParams with
    | [llParam] =>
      if plan.loop.lanes == 4 then
        let vecBody := packIndexVec4i64Instrs ++ plan.loop.instrs ++ accumVec4i64Instrs
        buildParamVectorLoopFn plan.declName llParam init 4 vecBody swarZeroRemInstrs
      else none
    | _ => none
  | .nibbleClassify8Param _ init lanes loTbl hiTbl =>
    match llParams with
    | [llParam] =>
      if (lanes == 16 || lanes == 32) && plan.loop.lanes == lanes then
        let vecBody := packIndexVecI8Instrs lanes ++ plan.loop.instrs ++ accumVecI8Instrs lanes
        buildParamVectorLoopFn plan.declName llParam init lanes vecBody (nibbleClassifyRemInstrs loTbl hiTbl)
      else none
    | _ => none
  | .swarPopcount64Param _ init =>
    match llParams with
    | [llParam] =>
      if plan.loop.lanes == 4 then
        let vecBody := packIndexVec4i64Instrs ++ plan.loop.instrs ++ accumVec4i64Instrs
        buildParamVectorLoopFn plan.declName llParam init 4 vecBody swarPopcount64RemInstrs
      else none
    | _ => none

/-- Pure AST transformer replacing recognized declarations in `base` with their certified multi-block
SIMD `LLVMFn`s prior to `verifyModuleRoundtrip`. -/
def rawSimdModule (base : LLVMModule) (m : LNIR0.Module)
    (h : HardwareProfile := defaultSimdProfile) : LLVMModule :=
  let plans := m.decls.filterMap (extractSimdPlan? h)
  let fns' := base.fns.map fun fn =>
    match plans.find? (·.declName == fn.name) >>= fun p => buildSimdFn p fn.params with
    | some simdFn =>
      if simdFn.retTy == fn.retTy && simdFn.params == fn.params then simdFn else fn
    | none => fn
  { base with fns := fns' }

/-- Install certified multi-block SIMD `LLVMFn`s into an already-assembled `LLVMModule` `base`
for every declaration in `m` with a valid `SimdFnPlan`, re-verifying the resulting module
fail-closed via `LLVMLower.verifyModuleRoundtrip` (`PP.ppModule` + `parseModule`). -/
def lowerSimdFrom (base : LLVMModule) (m : LNIR0.Module)
    (h : HardwareProfile := defaultSimdProfile) : Option LLVMModule :=
  verifyModuleRoundtrip (rawSimdModule base m h)

/-- Assemble `m`, install all certified `SimdFnLower` vector `LLVMFn`s, and verify `PP`/`Parse` roundtrip. -/
def lowerModuleSimdChecked (m : LNIR0.Module) (arch : TargetArch := .x86_64)
    (h : HardwareProfile := defaultSimdProfile) : Option LLVMModule := do
  let base ← assembleModule m arch
  lowerSimdFrom base m h

/-- Count how many functions in `ll` contain live `LLVMInstr.vbin` vector instructions. -/
def countVectorizedFns (ll : LLVMModule) : Nat :=
  ll.fns.countP fun fn =>
    fn.blocks.any fun b =>
      b.body.any fun ins =>
        match ins with
        | .vbin .. => true
        | _ => false

/-- Verified LLVM IR text emitter with certified `SimdFnLower` vector `LLVMFn` installation and
target-aware C-ABI extension attributes (`ExtAttrs.verifyAnnotatedExtAttrs?`), fail-closed `none`
on `.hostUnknown`, when `countVectorizedFns ll == 0`, or on any roundtrip mismatch. -/
def emitModuleLLVMSimdExtAttr? (m : LNIR0.Module)
    (arch : TargetArch := TargetArch.hostDefault)
    (h : HardwareProfile := defaultSimdProfile) : Option String :=
  match arch with
  | .hostUnknown => none
  | _ =>
    match lowerModuleSimdChecked m arch h with
    | none => none
    | some ll =>
      if countVectorizedFns ll == 0 then none
      else (ExtAttrs.verifyAnnotatedExtAttrs? arch ll).map PP.ppModule

end LeanNative.Backend.SimdFnLower
