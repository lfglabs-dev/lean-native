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

Bridges Wave-3 certified `Dataflow.VectorLoop` plans from `SimdLoopSpecialize` / `Dataflow.LowerSimd`
directly into complete, multi-block SSA `LLVMAst.LLVMFn` functions (`entry` → `vec.hdr` → `vec.body` →
`rem.hdr` → `rem.body` → `exit`) containing real vector `.vbin`, `.insertelement`, `.shufflevector`,
and `.extractelement` basic blocks plus exact `n % lanes` scalar epilogues.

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
  deriving Repr, DecidableEq, Inhabited

/-- Recognized declaration plan pairing a `SimdKernelKind` with its `Dataflow.VectorLoop`. -/
structure SimdFnPlan where
  declName : String
  kind     : SimdKernelKind
  loop     : VectorLoop
  deriving Repr, Inhabited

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

/-- Extract the initial accumulator word from the entry jump into `jp 0` of a `squareBodyParam` /
`kWaySquareBodyParam{2,4}` loop prior to fail-closed `Code.exactEq` template verification. -/
def extractJp0Init? : Code → Option UInt64
  | .jp 0 _ _ (.letLit _ _ _ (.letLit _ _ (.word .i64 initBV) (.jmp 0 _))) =>
    some (UInt64.ofBitVec initBV)
  | .jp _ _ _ k | .letLit _ _ _ k | .letOp _ _ _ _ k => extractJp0Init? k
  | _ => none

/-- Fail-closed recognizer for runtime-parameterized `UInt64 → UInt64` square-sum range folds
produced by `BuildExe --enable-dataflow` (`squareBodyParam`), both before and after
`KWayLoopReassoc` (`kWaySquareBodyParam2`/`kWaySquareBodyParam4`) and `WordPeephole`. -/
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

/-- Fail-closed SSA register-namespace check for a 1-parameter `LLVMFn` lowered to a `<4 x i64>`
runtime-bounded vector loop. -/
private def paramRegDisjoint4i64 (reg : RegName) : Bool :=
  !reg.startsWith "ln.simd." &&
  !["vi", "vacc", "vcmp", "vi.1", "vi.2", "vi.3", "va.0", "va.1", "va.2",
    "ve.0", "ve.1", "ve.2", "ve.3", "vs.0", "vs.1", "vs.2", "vacc.next", "vi.next",
    "ri", "racc", "rcmp", "rsq", "racc.next", "ri.next"].contains reg

/-- 6-block SSA `<4 x i64>` vector + `< 4`-trip scalar-epilogue `LLVMFn` for runtime-bounded
1-parameter `[0, %n)` loops (`%ln.simd.vhi = %n & -4` in `entry`, zero unsigned wraparound for all
`%n ∈ [0, 2^64)`). -/
def buildParamVectorLoop4i64Fn (fnName : String) (llParam : LLVMParam) (init : UInt64)
    (vecBodyInstrs remBodyInstrs : List LLVMInstr) : Option LLVMFn :=
  if llParam.ty != .int .i64 || !paramRegDisjoint4i64 llParam.name then none
  else
    some
      { name := fnName
        retTy := .int .i64
        params := [llParam]
        cc := .ccc
        blocks :=
          [ { label := "entry"
              body := [ .and_ "ln.simd.vhi" .i64 (.reg llParam.name) (.constInt .i64 0xFFFFFFFFFFFFFFFC#64) ]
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
        buildParamVectorLoop4i64Fn plan.declName llParam init vecBody squareAddRemInstrs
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
