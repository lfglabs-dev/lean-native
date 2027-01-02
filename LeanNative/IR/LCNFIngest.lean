import Lean.Compiler.LCNF.Basic
import Lean.Compiler.LCNF.ToImpureType
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.NameMangling
import Lean.Compiler.ExternAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.ModPkgExt
import Lean.Compiler.ClosedTermCache
import Lean.Compiler.LCNF.SimpleGroundExpr
import Lean.Compiler.LCNF.Specialize
import Lean.Compiler.LCNF.ToExpr
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Util.ForEachExpr
import Lean.Elab.Term
import Lean.Elab.PreDefinition.Structural.Eqns
import Lean.Elab.PreDefinition.WF.Eqns
import Lean.Elab.PreDefinition.PartialFixpoint.Eqns
import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.IR.SignedPrim
import LeanNative.IR.ConstFold
import LeanNative.IR.ToolchainOrigin

/-!
# Direct 1-to-1 `Lean.Compiler.LCNF → LNIR0` Ingest (`LeanNative.IR.LCNFIngest`)

Deterministic, fuel-bounded (zero `partial`) 1-to-1 lowering from upstream
`Lean.Compiler.LCNF.Decl .impure` into clean-room `LNIR0.Decl`:
- `LitValue` → `LNIR0.Code.letLit`
- `LetValue.{oproj,uproj,sproj,box,unbox,isShared}` → `LNIR0.Code.letOp`
- `LetValue.ctor` → `LNIR0.Code.letLit (.imm cidx)` (nullary) or `LNIR0.Code.alloc`
- `LetValue.reset` + `LetValue.reuse` → `LNIR0.Code.reuse`
- `LetValue.fap` → scalar `LNIR0.Code.letOp` for primitive word intrinsics, else `LNIR0.Code.call`
  (toolchain `@[extern]` callees through `lean_native_rt_*` shims, project FFI directly);
  a nullary non-extern callee is a C data global or once-cell, read through the
  `__lnir_const_<sym>` wrapper recorded in `Module.constReads`
- `Code.{inc,dec}` → `LNIR0.Code.{rcInc,rcDec}`; `Code.del` → `lean_native_rt_del_object`
- `Code.cases` → `LNIR0.Code.cases`; `Code.{jp,jmp}` → `LNIR0.Code.{jp,jmp}`
- `Code.{return,unreach}` → `LNIR0.Code.{ret,unreachable}`
- `LetValue.pap` → `PrimOp.fnAddr` + `lean_native_rt_alloc_closure` + `lean_native_rt_closure_set`
- `LetValue.fvar` → `.copy` (no arguments) or `lean_native_rt_apply_{1..16}`
- `Code.{oset,uset,sset,setTag}` → `lean_native_rt_ctor_set{,_usize,_uint*,_tag}` (no implicit decrement)
- `lcVoid` world tokens → `.unit`, erased from parameters and `call` / `jmp` arguments as in `EmitC`
  (`Wave1Specs.eraseWorldDecl`)
-/

namespace LeanNative.IR.LCNFIngest

/-- Nonempty fvar applications use lean_apply_1 through lean_apply_16. -/
def maxApplyArity : Nat := 16

open Lean
open Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.LNIR0

/-- C-ABI view of an impure LCNF callee, read from `getImpureSignature?` in `CoreM`. -/
structure CalleeInfo where
  /-- C symbol: `@[export]` name, `getSymbolStem`, or the standard `@[extern]` C name. -/
  sym      : String
  /-- Per impure parameter: passed at the C call site (`EmitC` drops `lcVoid`, and for `@[extern]` also erased). -/
  keep     : List Bool
  /-- Types of the kept parameters. -/
  params   : List LNIRType
  retTy    : LNIRType
  /-- Impure parameter count (`lean_alloc_closure` arity for `.pap`). -/
  arity    : Nat
  /-- Standard `@[extern]`: call through `lean_native_rt_<sym without "lean_">`. -/
  isExtern : Bool
  /-- `@[extern]` declared outside the Lean toolchain (`Init`/`Std`/`Lean`/`Lake`): a project FFI
      symbol exported from C, called directly with its impure signature exactly as `EmitC` calls it.
      Toolchain externs (often `static inline` in `lean.h`) go through `lean_native_rt_*` shims. -/
  directExtern : Bool := false
  /-- Nullary non-extern callee: `(cType, cExpr)` reading the constant as `EmitC` does. -/
  constRead? : Option (String × String) := none
  /-- `_boxed` wrapper with the C signature `(lean_object** _args)`: only its address may be used, and
      `params` holds the one packed pointer. -/
  packed   : Bool := false
  /-- Only stock C may call it or take its address: the declaration that does is not lowered. -/
  stockOnly : Bool := false
  /-- `BuildExe.whileCopies` accepts the declaration, so `refusedUnsafe` lets it through. -/
  whileCopy : Bool := false
  deriving Inhabited, Repr

/-- Bidirectional symbol table mapping LCNF `FVarId`s to `LNIR0` `VarId`s and `JoinPointId`s. -/
structure IngestCtx where
  vars     : List (FVarId × VarId × LNIRType) := []
  jps      : List (FVarId × JoinPointId) := []
  resetMap : List (FVarId × VarId) := []
  nextVar  : VarId := 0
  nextJp   : JoinPointId := 0
  pkgPfx   : String := ""
  callees  : List (Lean.Name × CalleeInfo) := []
  deriving Inhabited

namespace IngestCtx

def allocVar (ctx : IngestCtx) (fv : FVarId) (ty : LNIRType) : VarId × IngestCtx :=
  let id := ctx.nextVar
  (id, { ctx with vars := (fv, id, ty) :: ctx.vars, nextVar := id + 1 })

def allocTemp (ctx : IngestCtx) : VarId × IngestCtx :=
  let id := ctx.nextVar
  (id, { ctx with nextVar := id + 1 })

def allocJp (ctx : IngestCtx) (fv : FVarId) : JoinPointId × IngestCtx :=
  let id := ctx.nextJp
  (id, { ctx with jps := (fv, id) :: ctx.jps, nextJp := id + 1 })

def recordReset (ctx : IngestCtx) (resetFv : FVarId) (srcVar : VarId) : IngestCtx :=
  { ctx with resetMap := (resetFv, srcVar) :: ctx.resetMap }

def lookupVar? (ctx : IngestCtx) (fv : FVarId) : Option (VarId × LNIRType) :=
  match ctx.vars.find? (fun (k, _, _) => k == fv) with
  | some (_, id, ty) => some (id, ty)
  | none => none

def lookupResetSlot? (ctx : IngestCtx) (fv : FVarId) : Option VarId :=
  match ctx.resetMap.find? (fun (k, _) => k == fv) with
  | some (_, srcVar) => some srcVar
  | none => (ctx.lookupVar? fv).map (·.1)

def lookupCallee? (ctx : IngestCtx) (fn : Lean.Name) : Option CalleeInfo :=
  (ctx.callees.find? (·.1 == fn)).map (·.2)

def lookupJp? (ctx : IngestCtx) (fv : FVarId) : Option JoinPointId :=
  match ctx.jps.find? (fun (k, _) => k == fv) with
  | some (_, id) => some id
  | none => none

end IngestCtx

/-- Map an LCNF `Expr` impure type annotation to an `LNIRType`, failing closed on `Float`/`Float32`
    (XMM/FP calling convention), mapping the `lcVoid` world token to `.unit` (erased from signatures and
    call sites, as `EmitC` does), and `Unit`/`PUnit`/`lcErased`/`tagged` to `.obj` (`lean_box(0)`). -/
def classifyImpureType? (e : Lean.Expr) : Except String LNIRType :=
  let classifyHead (n : Lean.Name) : Except String LNIRType :=
    if n == `UInt8 || n == ``Bool then .ok (.scalar .i8)
    else if n == `UInt16 then .ok (.scalar .i16)
    else if n == `UInt32 then .ok (.scalar .i32)
    else if n == `UInt64 then .ok (.scalar .i64)
    else if n == `USize then .ok (.scalar .usize)
    else if n == `Float || n == `Float32 then .error "Float/Float32 C-ABI delegated to stock backend"
    else if n == ``lcVoid then .ok .unit
    else .ok .obj
  match e with
  | .const n _ => classifyHead n
  | _ =>
    match e.getAppFn with
    | .const n _ => classifyHead n
    | _ => .ok .obj

def scalarTyOfSizeBytes : Nat → Option ScalarTy
  | 1 => some .i8
  | 2 => some .i16
  | 4 => some .i32
  | 8 => some .i64
  | _ => none

/-- Extract the return `LNIRType` of an impure LCNF function signature. -/
def returnTypeOfExpr? : Nat → Lean.Expr → Except String LNIRType
  | 0, e => classifyImpureType? e
  | fuel + 1, .forallE _ _ body _ => returnTypeOfExpr? fuel body
  | _, e => classifyImpureType? e

/-- C symbol mangling matching stock Lean 4.36 (`_lean_main` for `main`, else `Name.mangle pkgPfx`). -/
def mangleDeclName (pkgPfx : String) (n : Lean.Name) : String :=
  if n == `main then "_lean_main"
  else if pkgPfx.isEmpty then n.mangle "l_"
  else n.mangle pkgPfx

/-- Recognize canonical Lean fixed-width scalar primitive operations. -/
def matchScalarPrimOp? (fn : Lean.Name) : Option (PrimOp × LNIRType) :=
  let mkBin (ty : ScalarTy) (op : ScalarTy → PrimOp) : Option (PrimOp × LNIRType) :=
    some (op ty, .scalar ty)
  let mkCmp (ty : ScalarTy) (op : ScalarTy → PrimOp) : Option (PrimOp × LNIRType) :=
    some (op ty, .scalar .i1)
  if fn == ``UInt64.add then mkBin .i64 .add
  else if fn == ``UInt64.sub then mkBin .i64 .sub
  else if fn == ``UInt64.mul then mkBin .i64 .mul
  else if fn == ``UInt64.div then mkBin .i64 .udiv
  else if fn == ``UInt64.mod then mkBin .i64 .urem
  else if fn == ``UInt64.land then mkBin .i64 .band
  else if fn == ``UInt64.lor then mkBin .i64 .bor
  else if fn == ``UInt64.xor then mkBin .i64 .bxor
  else if fn == ``UInt64.shiftLeft then mkBin .i64 .shl
  else if fn == ``UInt64.shiftRight then mkBin .i64 .lshr
  else if fn == ``UInt64.complement then mkBin .i64 .not
  else if fn == ``UInt64.decEq then mkCmp .i64 .eq
  else if fn == ``UInt64.decLt then mkCmp .i64 .ult
  else if fn == ``UInt64.decLe then mkCmp .i64 .ule
  else if fn == ``UInt32.add then mkBin .i32 .add
  else if fn == ``UInt32.sub then mkBin .i32 .sub
  else if fn == ``UInt32.mul then mkBin .i32 .mul
  else if fn == ``UInt32.div then mkBin .i32 .udiv
  else if fn == ``UInt32.mod then mkBin .i32 .urem
  else if fn == ``UInt32.land then mkBin .i32 .band
  else if fn == ``UInt32.lor then mkBin .i32 .bor
  else if fn == ``UInt32.xor then mkBin .i32 .bxor
  else if fn == ``UInt32.shiftLeft then mkBin .i32 .shl
  else if fn == ``UInt32.shiftRight then mkBin .i32 .lshr
  else if fn == ``UInt32.decEq then mkCmp .i32 .eq
  else if fn == ``UInt32.decLt then mkCmp .i32 .ult
  else if fn == ``UInt32.decLe then mkCmp .i32 .ule
  else if fn == ``UInt16.add then mkBin .i16 .add
  else if fn == ``UInt16.sub then mkBin .i16 .sub
  else if fn == ``UInt16.mul then mkBin .i16 .mul
  else if fn == ``UInt16.land then mkBin .i16 .band
  else if fn == ``UInt16.lor then mkBin .i16 .bor
  else if fn == ``UInt16.xor then mkBin .i16 .bxor
  else if fn == ``UInt16.decEq then mkCmp .i16 .eq
  else if fn == ``UInt16.decLt then mkCmp .i16 .ult
  else if fn == ``UInt16.decLe then mkCmp .i16 .ule
  else if fn == ``UInt8.add then mkBin .i8 .add
  else if fn == ``UInt8.sub then mkBin .i8 .sub
  else if fn == ``UInt8.mul then mkBin .i8 .mul
  else if fn == ``UInt8.land then mkBin .i8 .band
  else if fn == ``UInt8.lor then mkBin .i8 .bor
  else if fn == ``UInt8.xor then mkBin .i8 .bxor
  else if fn == ``UInt8.decEq then mkCmp .i8 .eq
  else if fn == ``UInt8.decLt then mkCmp .i8 .ult
  else if fn == ``UInt8.decLe then mkCmp .i8 .ule
  else if fn == ``USize.add then mkBin .usize .add
  else if fn == ``USize.sub then mkBin .usize .sub
  else if fn == ``USize.mul then mkBin .usize .mul
  else if fn == ``USize.div then mkBin .usize .udiv
  else if fn == ``USize.mod then mkBin .usize .urem
  else if fn == ``USize.land then mkBin .usize .band
  else if fn == ``USize.lor then mkBin .usize .bor
  else if fn == ``USize.xor then mkBin .usize .bxor
  else if fn == ``USize.shiftLeft then mkBin .usize .shl
  else if fn == ``USize.shiftRight then mkBin .usize .lshr
  else if fn == ``USize.decEq then mkCmp .usize .eq
  else if fn == ``USize.decLt then mkCmp .usize .ult
  else if fn == ``USize.decLe then mkCmp .usize .ule
  else if fn == ``UInt8.toUInt64 then some (.zext .i8 .i64, .scalar .i64)
  else if fn == ``UInt16.toUInt64 then some (.zext .i16 .i64, .scalar .i64)
  else if fn == ``UInt32.toUInt64 then some (.zext .i32 .i64, .scalar .i64)
  else if fn == ``USize.toUInt64 then some (.zext .usize .i64, .scalar .i64)
  else if fn == ``UInt64.toUSize then some (.zext .i64 .usize, .scalar .usize)
  else if fn == ``UInt64.toUInt32 then some (.trunc .i64 .i32, .scalar .i32)
  else if fn == ``UInt64.toUInt16 then some (.trunc .i64 .i16, .scalar .i16)
  else if fn == ``UInt64.toUInt8 then some (.trunc .i64 .i8, .scalar .i8)
  else if fn == ``UInt32.toUInt8 then some (.trunc .i32 .i8, .scalar .i8)
  else if fn == ``UInt32.toUInt16 then some (.trunc .i32 .i16, .scalar .i16)
  else matchSignedPrimOp? fn

/-- Map `Init` runtime functions (`p5_lane4_coverage_and_lto.json` graduated shims) to their exact
    `RuntimeAbi`-validated `lean_native_rt_*` C shim symbols and `LNIRType` return slots. -/
def matchRuntimeShimFap? (fn : Lean.Name) (runtimeArity : Nat) : Option (String × LNIRType) :=
  if fn == ``Nat.add && runtimeArity == 2 then some ("lean_native_rt_nat_add", .obj)
  else if (fn == ``Nat.beq || fn == ``Nat.decEq) && runtimeArity == 2 then some ("lean_native_rt_nat_dec_eq", .scalar .i8)
  else if (fn == ``Nat.ble || fn == ``Nat.decLe) && runtimeArity == 2 then some ("lean_native_rt_nat_dec_le", .scalar .i8)
  else if fn == ``Array.size && runtimeArity == 1 then some ("lean_native_rt_array_get_size", .obj)
  else if fn == ``Array.usize && runtimeArity == 1 then some ("lean_native_rt_array_size", .scalar .usize)
  else if fn == ``Array.uget && runtimeArity == 2 then some ("lean_native_rt_array_uget", .obj)
  else if fn == ``Array.ugetBorrowed && runtimeArity == 2 then some ("lean_native_rt_array_uget_borrowed", .obj)
  else if fn == ``Array.toList && runtimeArity == 1 then some ("lean_native_rt_array_to_list", .obj)
  else if (fn == ``Array.mkEmpty || fn == ``Array.emptyWithCapacity) && runtimeArity == 1 then
    some ("lean_native_rt_mk_empty_array_with_capacity", .obj)
  else none

/-- Resolve only non-erased runtime `.fvar` arguments for C `@[extern]` runtime-shim calls. -/
def resolveNonErasedFvars (ctx : IngestCtx) : List (Lean.Compiler.LCNF.Arg .impure) → Except String (List VarId)
  | [] => .ok []
  | .erased :: rest => resolveNonErasedFvars ctx rest
  | .fvar fv :: rest => do
    let some (vid, ty) := ctx.lookupVar? fv
      | .error s!"unbound LCNF runtime-shim argument {repr fv}"
    let tail ← resolveNonErasedFvars ctx rest
    if ty == .unit then .ok tail else .ok (vid :: tail)

/-- Drop `.unit` (world-token) arguments, as `EmitC` does for `lcVoid`. -/
def stripWorldArgs (ctx : IngestCtx) (ids : List VarId) : List VarId :=
  ids.filter fun vid => !(ctx.vars.any fun (_, id, ty) => id == vid && ty == .unit)

/-- Keep the arguments whose callee parameter is passed at the C call site. -/
def keepArgs : List Bool → List VarId → List VarId
  | true :: ks, a :: as => a :: keepArgs ks as
  | false :: ks, _ :: as => keepArgs ks as
  | _, _ => []

/-- The program's own module, if the environment was made from its `.olean` (`importCompiled`) and not by elaborating its source. The
    name alone does not show it: a source file, which is elaborated as `Main`, can import another module named `Main`. But only a
    `module` file can say `import all`, and the environment that `importCompiled` makes is not marked as one. -/
def compiledModule? (env : Environment) : Option ModuleIdx :=
  let alone := env.header.imports.size == 1 && env.header.imports.all fun i => i.importAll && i.module == env.mainModule
  if alone && !env.header.isModule then env.getModuleIdx? env.mainModule else none

/-- The declarations of the compiled module with `[init]` or `[builtin_init]`, and which of the two. `initialize` and
    `builtin_initialize` set them too. This asks the two extensions, not the module's constants: after `--from-olean` the module is an
    imported one, and the exported entries of a `module` file do not have its `initialize` actions. What a `module` file marks
    `meta` is not in the list: the initializer that stock's `main` calls leaves it out (`EmitC.emitInitFn`). -/
def startupActions (env : Environment) : List (Lean.Name × String) :=
  let idx? := compiledModule? env
  let isModule := idx?.elim env.header.isModule (env.header.moduleData[·]!.isModule)
  [(Lean.regularInitAttr, "init"), (Lean.builtinInitAttr, "builtin_init")].flatMap fun (attr, what) =>
    let read := idx?.elim #[] fun idx =>
      attr.ext.getModuleEntries env idx ++ attr.ext.getModuleEntries env idx (level := .private) ++ attr.ext.getModuleIREntries env idx
    let all := ((attr.ext.getState env).1.reverse ++ read.toList.map (·.1)).eraseDups
    (all.filter fun n => !(isModule && isMarkedMeta env n)).map (·, what)

/-- The module has start-up actions. -/
def hasStartup (env : Environment) : Bool := !(startupActions env).isEmpty

/-- The `stock.c` wrapper reading nullary constant `sym`. -/
def constReadSym (sym : String) : String := "__lnir_const_" ++ sym

/-- True iff C symbol `sym` is a Lean module initializer or static closed-constant helper. -/
def isInitOrClosedSym (sym : String) : Bool :=
  sym.startsWith "initialize_" ||
  sym.startsWith "runtime_initialize_" ||
  sym.startsWith "meta_initialize_" ||
  sym.startsWith "_init_l_" ||
  sym.startsWith "_init_lp_" ||
  (List.range (sym.toList.length + 1)).any (fun i => "_closed_".toList.isPrefixOf (sym.toList.drop i)) ||
  (List.range (sym.toList.length + 1)).any (fun i => "___init_".toList.isPrefixOf (sym.toList.drop i))

/-- The `lean_native_rt_*` shim forwarding to the standard `@[extern]` C function `cName`. -/
def externShimSym (cName : String) : String :=
  "lean_native_rt_" ++ (if cName.startsWith "lean_" then (cName.drop 5).toString else cName)

/-- Resolve an array of LCNF impure `Arg`s into `LNIR0` `VarId`s, materializing erased args as `lean_box(0)` (`.imm 0`). -/
def resolveArgs (ctx : IngestCtx) (args : List (Lean.Compiler.LCNF.Arg .impure)) :
    Except String (List VarId × IngestCtx × (Code → Code)) :=
  match args with
  | [] => .ok ([], ctx, id)
  | a :: rest => do
    match a with
    | .fvar fv =>
      let some (vid, _) := ctx.lookupVar? fv
        | .error s!"unbound LCNF variable {repr fv}"
      let (restIds, ctx', wrapRest) ← resolveArgs ctx rest
      .ok (vid :: restIds, ctx', wrapRest)
    | .erased =>
      let (tmp, ctx1) := ctx.allocTemp
      let (restIds, ctx2, wrapRest) ← resolveArgs ctx1 rest
      .ok (tmp :: restIds, ctx2, fun k => .letLit tmp .obj (.imm 0) (wrapRest k))

/-- Partition constructor arguments into boxed object fields (`cinfo.size`) and unboxed scalar fields. -/
def splitCtorArgs (ctx : IngestCtx) (cinfo : Lean.Compiler.LCNF.CtorInfo)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) :
    Except String (List VarId × List (VarId × ScalarTy) × IngestCtx × (Code → Code)) := do
  let (allVars, ctx', wrap) ← resolveArgs ctx args
  let objVars := allVars.take cinfo.size
  let scalarVarsRaw := allVars.drop cinfo.size
  let scalarVars ← scalarVarsRaw.mapM fun vid => do
    let tyEntry := ctx'.vars.find? (fun (_, id, _) => id == vid)
    match tyEntry with
    | some (_, _, .scalar sTy) => .ok (vid, sTy)
    | _ => .error s!"constructor {cinfo.name} non-scalar argument {vid} in scalar slot"
  .ok (objVars, scalarVars, ctx', wrap)

/-- Slot types reserving `n` bytes, largest word first. -/
def scalarPaddingTys : Nat → Nat → List ScalarTy
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else
      let s : ScalarTy := if n ≥ 8 then .i64 else if n ≥ 4 then .i32 else if n ≥ 2 then .i16 else .i8
      s :: scalarPaddingTys fuel (n - s.byteSize)

/-- Zero-valued scalar fields of types `tys`, bound to fresh temporaries. -/
def zeroScalars : List ScalarTy → IngestCtx → List (VarId × ScalarTy) × IngestCtx × (Code → Code)
  | [], ctx => ([], ctx, id)
  | s :: rest, ctx =>
    let (v, c1) := ctx.allocTemp
    let (vs, c2, wrap) := zeroScalars rest c1
    ((v, s) :: vs, c2, fun k => .letLit v (.scalar s) (.word s 0#64) (wrap k))

/-- Scalar slots a constructor must still reserve. Impure LCNF allocates a constructor with its object
    fields only and fills the `usize * 8 + ssize` scalar bytes afterwards by `uset` / `sset`, so the
    allocation reserves them up front: one `.usize` slot per `uset` field, then the `sset` area. -/
def ctorPaddingTys (cinfo : Lean.Compiler.LCNF.CtorInfo) (haveBytes : Nat) : List ScalarTy :=
  if haveBytes == 0 then List.replicate cinfo.usize .usize ++ scalarPaddingTys cinfo.ssize cinfo.ssize
  else
    let need := cinfo.usize * 8 + cinfo.ssize
    scalarPaddingTys need (need - haveBytes)

/-- `splitCtorArgs` plus zero padding up to the constructor's full scalar area. -/
def ctorFields (ctx : IngestCtx) (cinfo : Lean.Compiler.LCNF.CtorInfo)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) :
    Except String (List VarId × List (VarId × ScalarTy) × IngestCtx × (Code → Code)) := do
  let (objVars, scalarVars, ctx1, wrap) ← splitCtorArgs ctx cinfo args
  let haveBytes := scalarVars.foldl (fun acc (_, s) => acc + s.byteSize) 0
  let (pad, ctx2, wrapPad) := zeroScalars (ctorPaddingTys cinfo haveBytes) ctx1
  .ok (objVars, scalarVars ++ pad, ctx2, fun k => wrap (wrapPad k))

/-- Bind parameters. `lcVoid` parameters are not `LNIR0` parameters: their `FVarId` is bound to a fresh
    `.unit` variable defined by the returned prefix, so later uses still resolve. -/
def bindParams (ctx : IngestCtx) (ps : List (Lean.Compiler.LCNF.Param .impure)) :
    Except String (List LNIR0.Param × IngestCtx × (Code → Code)) :=
  ps.foldlM (init := ([], ctx, id)) fun (acc, c, wrap) p => do
    let ty ← classifyImpureType? p.type
    let (vid, c') := c.allocVar p.fvarId ty
    if ty == .unit then
      .ok (acc, c', fun k => wrap (.letLit vid .unit .unit k))
    else
      let lp : LNIR0.Param := { id := vid, name := p.binderName.toString, ty := ty, borrow := p.borrow }
      .ok (acc ++ [lp], c', wrap)

/-- `lean_native_rt_ctor_set*` shim and `.scalar` width for an `sset` of LCNF type `ty`. -/
def ssetShim? (ty : Lean.Expr) : Except String (String × ScalarTy) := do
  match ← classifyImpureType? ty with
  | .scalar .i8 => .ok ("lean_native_rt_ctor_set_uint8", .i8)
  | .scalar .i16 => .ok ("lean_native_rt_ctor_set_uint16", .i16)
  | .scalar .i32 => .ok ("lean_native_rt_ctor_set_uint32", .i32)
  | .scalar .i64 => .ok ("lean_native_rt_ctor_set_uint64", .i64)
  | _ => .error "sset of a non-word scalar type delegated to stock backend"

/-- Fuel-bounded, total 1-to-1 lowering of `Lean.Compiler.LCNF.Code .impure` into `LNIR0.Code`. -/
def lowerImpureCode : Nat → IngestCtx → Lean.Compiler.LCNF.Code .impure → Except String (LNIR0.Code × IngestCtx)
  | 0, _, _ => .error "LCNF->LNIR0 lowering fuel exhausted"
  | fuel + 1, ctx, code =>
    match code with
    | .return fv =>
      match ctx.lookupVar? fv with
      | some (vid, _) => .ok (.ret vid, ctx)
      | none => .error s!"unbound return variable {repr fv}"
    | .unreach _ =>
      .ok (.unreachable, ctx)
    | .inc fv n _ _ k => do
      let some (vid, _) := ctx.lookupVar? fv
        | .error s!"unbound inc variable {repr fv}"
      let (k', ctx') ← lowerImpureCode fuel ctx k
      .ok (.rcInc vid n k', ctx')
    | .dec fv n _ _ _ k => do
      let some (vid, _) := ctx.lookupVar? fv
        | .error s!"unbound dec variable {repr fv}"
      let (k', ctx') ← lowerImpureCode fuel ctx k
      .ok (.rcDec vid n k', ctx')
    | .del fv k => do
      let some (vid, _) := ctx.lookupVar? fv
        | .error s!"unbound del variable {repr fv}"
      let (unitV, ctx1) := ctx.allocTemp
      let (k', ctx2) ← lowerImpureCode fuel ctx1 k
      .ok (.call unitV .unit "lean_native_rt_del_object" [vid] k', ctx2)
    | .jp funDecl k =>
      match funDecl with
      | .mk jpFv _ params _ jpBody => do
        let (jpId, ctx1) := ctx.allocJp jpFv
        let (lnParams, ctxBody, wrapBody) ← bindParams ctx1 params.toList
        let (lnBody, ctx2) ← lowerImpureCode fuel ctxBody jpBody
        let ctxK : IngestCtx := { ctx1 with nextVar := ctx2.nextVar, nextJp := ctx2.nextJp }
        let (lnK, ctx3) ← lowerImpureCode fuel ctxK k
        .ok (.jp jpId lnParams (wrapBody lnBody) lnK, ctx3)
    | .jmp jpFv args => do
      let some jpId := ctx.lookupJp? jpFv
        | .error s!"unbound join point {repr jpFv}"
      let (argIds, ctx', wrap) ← resolveArgs ctx args.toList
      .ok (wrap (.jmp jpId (stripWorldArgs ctx' argIds)), ctx')
    | .cases (.mk _ _ scrutFv alts) => do
      let some (scrutId, scrutTy) := ctx.lookupVar? scrutFv
        | .error s!"unbound cases scrutinee {repr scrutFv}"
      let rec lowerAlts (as : List (Lean.Compiler.LCNF.Alt .impure)) (c : IngestCtx)
          (accAlts : List (LNIR0.Alt LNIR0.Code)) (def? : Option LNIR0.Code) :
          Except String (List (LNIR0.Alt LNIR0.Code) × Option LNIR0.Code × IngestCtx) :=
        match as with
        | [] => .ok (accAlts, def?, c)
        | alt :: rest =>
          match alt with
          | .ctorAlt cinfo body _ => do
            -- Note: in impure LCNF (`Lean.Compiler.LCNF.Alt .impure`), `ctorAlt` carries NO field binder
            -- parameters (`Alt.ctorAlt (info : CtorInfo) (k : Code .impure)`): `toImpure` already lowered
            -- all payload reads into explicit `LetValue.oproj` / `uproj` / `sproj` bindings inside `body`.
            let (b', cAfter) ← lowerImpureCode fuel c body
            let cNext : IngestCtx := { c with nextVar := cAfter.nextVar, nextJp := cAfter.nextJp }
            let lnAlt : LNIR0.Alt LNIR0.Code :=
              match scrutTy with
              | .scalar sTy => .litAlt (.word sTy (BitVec.ofNat 64 cinfo.cidx)) b'
              | _ => .ctorAlt cinfo.cidx [] [] b'
            lowerAlts rest cNext (accAlts ++ [lnAlt]) def?
          | .default body => do
            let (b', cAfter) ← lowerImpureCode fuel c body
            let cNext : IngestCtx := { c with nextVar := cAfter.nextVar, nextJp := cAfter.nextJp }
            lowerAlts rest cNext accAlts (some b')
      let (lnAlts, lnDef?, ctx') ← lowerAlts alts.toList ctx [] none
      .ok (.cases scrutId lnAlts lnDef?, ctx')
    | .let letDecl k => do
      let dstTy ← classifyImpureType? letDecl.type
      match letDecl.value with
      | .lit lv =>
        let (litVal, inferredTy) ←
          match lv with
          | .uint8 v  => .ok (Lit.word .i8 (BitVec.ofNat 64 v.toNat), LNIRType.scalar .i8)
          | .uint16 v => .ok (Lit.word .i16 (BitVec.ofNat 64 v.toNat), LNIRType.scalar .i16)
          | .uint32 v => .ok (Lit.word .i32 (BitVec.ofNat 64 v.toNat), LNIRType.scalar .i32)
          | .uint64 v => .ok (Lit.word .i64 v.toBitVec, LNIRType.scalar .i64)
          | .usize v  => .ok (Lit.word .usize v.toBitVec, LNIRType.scalar .usize)
          | .nat n    =>
            if n < 2 ^ 31 then .ok (Lit.imm n, LNIRType.obj)
            else .error "large Nat literal requires stock/runtime shim"
          | .str _    => .error "string literal requires stock/runtime constant"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId inferredTy
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letLit dst inferredTy litVal k', ctx2)
      | .erased =>
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId .obj
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letLit dst .obj (.imm 0) k', ctx2)
      | .oproj idx srcFv _ =>
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound oproj source {repr srcFv}"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId .obj
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letOp dst .obj (.projObj idx) [srcId] k', ctx2)
      | .uproj idx srcFv _ =>
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound uproj source {repr srcFv}"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar .usize)
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letOp dst (.scalar .usize) (.projScalar (idx * 8) .usize) [srcId] k', ctx2)
      | .sproj n offset srcFv _ =>
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound sproj source {repr srcFv}"
        let sTy ← match dstTy with
          | .scalar s => .ok s
          | _ => .error "sproj destination lacks scalar type"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar sTy)
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letOp dst (.scalar sTy) (.projScalar (n * 8 + offset) sTy) [srcId] k', ctx2)
      | .ctor cinfo args _ =>
        if cinfo.name == ``Bool.false then
          let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar .i8)
          let (k', ctx2) ← lowerImpureCode fuel ctx1 k
          .ok (.letLit dst (.scalar .i8) (.word .i8 0#64) k', ctx2)
        else if cinfo.name == ``Bool.true then
          let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar .i8)
          let (k', ctx2) ← lowerImpureCode fuel ctx1 k
          .ok (.letLit dst (.scalar .i8) (.word .i8 1#64) k', ctx2)
        else if cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0 then
          let (dst, ctx1) := ctx.allocVar letDecl.fvarId .obj
          let (k', ctx2) ← lowerImpureCode fuel ctx1 k
          .ok (.letLit dst .obj (.imm cinfo.cidx) k', ctx2)
        else
          let (objVars, scalarVars, ctx1, wrap) ← ctorFields ctx cinfo args.toList
          let (dst, ctx2) := ctx1.allocVar letDecl.fvarId .obj
          let (k', ctx3) ← lowerImpureCode fuel ctx2 k
          .ok (wrap (.alloc dst cinfo.cidx objVars scalarVars k'), ctx3)
      | .reset _ srcFv _ =>
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound reset source {repr srcFv}"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId .obj
        let ctx2 := ctx1.recordReset letDecl.fvarId srcId
        let (k', ctx3) ← lowerImpureCode fuel ctx2 k
        .ok (.letOp dst .obj .copy [srcId] k', ctx3)
      | .reuse slotFv cinfo _ args _ =>
        let some slotId := ctx.lookupResetSlot? slotFv
          | .error s!"unbound reuse slot {repr slotFv}"
        let (objVars, scalarVars, ctx1, wrap) ← ctorFields ctx cinfo args.toList
        let (dst, ctx2) := ctx1.allocVar letDecl.fvarId .obj
        let (k', ctx3) ← lowerImpureCode fuel ctx2 k
        .ok (wrap (.reuse dst slotId cinfo.cidx objVars scalarVars k'), ctx3)
      | .box boxExpr srcFv _ =>
        let some (srcId, srcTy) := ctx.lookupVar? srcFv
          | .error s!"unbound box source {repr srcFv}"
        let sTy ← match srcTy with
          | .scalar s => .ok s
          | _ =>
            match classifyImpureType? boxExpr with
            | .ok (.scalar s) => .ok s
            | _ => .error "box operand lacks scalar type"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId .obj
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        if sTy.bits ≤ 32 then
          .ok (.letOp dst .obj (.box sTy) [srcId] k', ctx2)
        else
          -- On 64-bit Lean (`lean_box_uint64` / `lean_box_usize`), 64-bit scalars box into a `tag=0` `HeapObj` (`rc = 1`):
          .ok (.alloc dst 0 [] [(srcId, sTy)] k', ctx2)
      | .unbox srcFv _ =>
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound unbox source {repr srcFv}"
        let sTy ← match dstTy with
          | .scalar s => .ok s
          | _ => .error "unbox destination lacks scalar type"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar sTy)
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        if sTy.bits ≤ 32 then
          .ok (.letOp dst (.scalar sTy) (.unbox sTy) [srcId] k', ctx2)
        else
          -- On 64-bit Lean (`lean_unbox_uint64` / `lean_unbox_usize`), 64-bit scalars unbox via `projScalar 0`:
          .ok (.letOp dst (.scalar sTy) (.projScalar 0 sTy) [srcId] k', ctx2)
      | .isShared srcFv _ =>
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound isShared source {repr srcFv}"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar .i8)
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letOp dst (.scalar .i8) .isShared [srcId] k', ctx2)
      | .fap fn args _ =>
        let (argIds, ctx1, wrap) ← resolveArgs ctx args.toList
        match matchScalarPrimOp? fn with
        | some (op, opTy) =>
          if opTy == .scalar .i1 then
            let (cmpBit, ctx1b) := ctx1.allocTemp
            let (dst, ctx2) := ctx1b.allocVar letDecl.fvarId (.scalar .i8)
            let (k', ctx3) ← lowerImpureCode fuel ctx2 k
            .ok (wrap (.letOp cmpBit (.scalar .i1) op argIds
                  (.letOp dst (.scalar .i8) (.zext .i1 .i8) [cmpBit] k')), ctx3)
          else
            let (dst, ctx2) := ctx1.allocVar letDecl.fvarId opTy
            let (k', ctx3) ← lowerImpureCode fuel ctx2 k
            .ok (wrap (.letOp dst opTy op argIds k'), ctx3)
        | none =>
          match ctx.lookupCallee? fn with
          | some info =>
            if info.arity == 0 && !info.isExtern then
              -- A nullary constant is data in `EmitC` output, never a function: read it via its wrapper.
              let (dst, ctx2) := ctx.allocVar letDecl.fvarId dstTy
              let (k', ctx3) ← lowerImpureCode fuel ctx2 k
              .ok (.call dst dstTy (constReadSym info.sym) [] k', ctx3)
            else
            let callSym :=
              if info.isExtern && !info.directExtern then externShimSym info.sym else info.sym
            let (dst, ctx2) := ctx1.allocVar letDecl.fvarId dstTy
            let (k', ctx3) ← lowerImpureCode fuel ctx2 k
            .ok (wrap (.call dst dstTy callSym (keepArgs info.keep argIds) k'), ctx3)
          | none =>
          let rtArgIds ← resolveNonErasedFvars ctx args.toList
          match matchRuntimeShimFap? fn rtArgIds.length with
          | some (shimSym, shimRetTy) =>
            let (dst, ctx2) := ctx.allocVar letDecl.fvarId shimRetTy
            let (k', ctx3) ← lowerImpureCode fuel ctx2 k
            .ok (.call dst shimRetTy shimSym rtArgIds k', ctx3)
          | none =>
            let calleeSym := mangleDeclName ctx.pkgPfx fn
            let (dst, ctx2) := ctx1.allocVar letDecl.fvarId dstTy
            let (k', ctx3) ← lowerImpureCode fuel ctx2 k
            .ok (wrap (.call dst dstTy calleeSym (stripWorldArgs ctx1 argIds) k'), ctx3)
      | .pap fn args _ =>
        let some info := ctx.lookupCallee? fn
          | .error s!"pap target {fn} has no impure signature"
        if info.isExtern then .error s!"pap of @[extern] {fn} delegated to stock backend"
        else
        let (argIds, ctx1, wrap) ← resolveArgs ctx args.toList
        let (fnPtr, c1) := ctx1.allocTemp
        let (arV, c2) := c1.allocTemp
        let (nfV, c3) := c2.allocTemp
        let (dst, c4) := c3.allocVar letDecl.fvarId .obj
        let (sets, c5) := argIds.zipIdx.foldl (init := ((id : Code → Code), c4)) fun (acc, c) (a, i) =>
          let (idxV, cA) := c.allocTemp
          let (unitV, cB) := cA.allocTemp
          (fun k => acc (.letLit idxV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 i))
            (.call unitV .unit "lean_native_rt_closure_set" [dst, idxV, a] k)), cB)
        let (k', c6) ← lowerImpureCode fuel c5 k
        .ok (wrap (.letOp fnPtr .obj (.fnAddr info.sym) []
          (.letLit arV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 info.arity))
          (.letLit nfV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 argIds.length))
          (.call dst .obj "lean_native_rt_alloc_closure" [fnPtr, arV, nfV] (sets k'))))), c6)
      | .fvar fv args =>
        let some (fId, _) := ctx.lookupVar? fv
          | .error s!"unbound applied closure {repr fv}"
        if args.isEmpty then
          let (dst, ctx1) := ctx.allocVar letDecl.fvarId dstTy
          let (k', ctx2) ← lowerImpureCode fuel ctx1 k
          .ok (.letOp dst dstTy .copy [fId] k', ctx2)
        else if dstTy != .obj then .error "closure application with an unboxed result"
        else if args.size > maxApplyArity then .error "closure application beyond lean_apply_16 (lean_apply_m)"
        else
          let (argIds, ctx1, wrap) ← resolveArgs ctx args.toList
          let (dst, ctx2) := ctx1.allocVar letDecl.fvarId .obj
          let (k', ctx3) ← lowerImpureCode fuel ctx2 k
          .ok (wrap (.call dst .obj s!"lean_native_rt_apply_{argIds.length}" (fId :: argIds) k'), ctx3)
    | .oset xFv i y k => do
      let some (xId, _) := ctx.lookupVar? xFv
        | .error s!"unbound oset target {repr xFv}"
      let (yIds, ctx1, wrap) ← resolveArgs ctx [y]
      let (idxV, ctx2) := ctx1.allocTemp
      let (unitV, ctx3) := ctx2.allocTemp
      let (k', ctx4) ← lowerImpureCode fuel ctx3 k
      .ok (wrap (.letLit idxV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 i))
        (.call unitV .unit "lean_native_rt_ctor_set" (xId :: idxV :: yIds) k')), ctx4)
    | .uset xFv i yFv k => do
      let some (xId, _) := ctx.lookupVar? xFv
        | .error s!"unbound uset target {repr xFv}"
      let some (yId, _) := ctx.lookupVar? yFv
        | .error s!"unbound uset value {repr yFv}"
      let (idxV, ctx1) := ctx.allocTemp
      let (unitV, ctx2) := ctx1.allocTemp
      let (k', ctx3) ← lowerImpureCode fuel ctx2 k
      .ok (.letLit idxV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 i))
        (.call unitV .unit "lean_native_rt_ctor_set_usize" [xId, idxV, yId] k'), ctx3)
    | .sset xFv i offset yFv ty k => do
      let some (xId, _) := ctx.lookupVar? xFv
        | .error s!"unbound sset target {repr xFv}"
      let some (yId, _) := ctx.lookupVar? yFv
        | .error s!"unbound sset value {repr yFv}"
      let (shim, _) ← ssetShim? ty
      let (offV, ctx1) := ctx.allocTemp
      let (unitV, ctx2) := ctx1.allocTemp
      let (k', ctx3) ← lowerImpureCode fuel ctx2 k
      -- `EmitC.offsetExpression`: `sizeof(void*) * i + offset` on 64-bit targets.
      .ok (.letLit offV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 (8 * i + offset)))
        (.call unitV .unit shim [xId, offV, yId] k'), ctx3)
    | .setTag xFv cidx k => do
      let some (xId, _) := ctx.lookupVar? xFv
        | .error s!"unbound setTag target {repr xFv}"
      let (tagV, ctx1) := ctx.allocTemp
      let (unitV, ctx2) := ctx1.allocTemp
      let (k', ctx3) ← lowerImpureCode fuel ctx2 k
      .ok (.letLit tagV (.scalar .i8) (.word .i8 (BitVec.ofNat 64 cidx))
        (.call unitV .unit "lean_native_rt_ctor_set_tag" [xId, tagV] k'), ctx3)

/-- `EmitC` gives a `_boxed` wrapper with more than `maxApplyArity` parameters the C signature
    `(lean_object** _args)`, because `lean_apply_*` calls such a closure with one packed array. -/
def takesPackedArgs (decl : Lean.Compiler.LCNF.Decl .impure) : Bool :=
  isBoxedName decl.name && decide (maxApplyArity < (decl.params.toList.filter (!·.type.isVoid)).length)

/-- `code` calls a `packed` callee directly, or uses a `stockOnly` callee in any way. `EmitC` writes a direct
    call of a packed wrapper with one argument per parameter, which does not fit the wrapper's C signature, so
    stock C rejects it as well. -/
def usesRefusedCallee (callees : List (Lean.Name × CalleeInfo)) :
    Nat → Lean.Compiler.LCNF.Code .impure → Bool
  | 0, _ => false
  | fuel + 1, code => match code with
    | .let d k =>
      (match d.value with
        | .fap fn _ _ => callees.any fun (n, info) => n == fn && (info.packed || info.stockOnly)
        | .pap fn _ _ => callees.any fun (n, info) => n == fn && info.stockOnly
        | _ => false) || usesRefusedCallee callees fuel k
    | .jp (.mk _ _ _ _ body) k => usesRefusedCallee callees fuel body || usesRefusedCallee callees fuel k
    | .cases (.mk _ _ _ alts) => alts.toList.any fun alt => usesRefusedCallee callees fuel alt.getCode
    | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k | .oset _ _ _ k | .uset _ _ _ k
    | .sset _ _ _ _ _ k | .setTag _ _ k => usesRefusedCallee callees fuel k
    | .return _ | .jmp _ _ | .unreach _ => false

/-- The rule for a whole declaration, shared by ingest and validator: `decl` is itself a wrapper with packed
    arguments, or `usesRefusedCallee`. -/
def refusedCallee (callees : List (Lean.Name × CalleeInfo))
    (decl : Lean.Compiler.LCNF.Decl .impure) : Bool :=
  takesPackedArgs decl || match decl.value with
    | .code code => usesRefusedCallee callees 16384 code
    | _ => false

/-- The policy for `unsafe`, shared by ingest and validator: refused, but for the copies of the toolchain's `while` loop
    that `BuildExe.whileCopies` accepts. Their code is read and checked like that of any other declaration. -/
def refusedUnsafe (callees : List (Lean.Name × CalleeInfo)) (decl : Lean.Compiler.LCNF.Decl .impure) : Bool :=
  !decl.safe && !callees.any fun (n, info) => n == decl.name && info.whileCopy

/-- Pure 1-to-1 lowering of one `Lean.Compiler.LCNF.Decl .impure` into `LNIR0.Decl`. -/
def lowerImpureDecl (decl : Lean.Compiler.LCNF.Decl .impure)
    (pkgPfx : String := "") (fuel : Nat := 16384)
    (callees : List (Lean.Name × CalleeInfo) := []) : Except String LNIR0.Decl := do
  if refusedUnsafe callees decl then
    .error "unsafe declaration excluded by policy"
  if refusedCallee callees decl then
    .error "boxed wrapper with packed arguments, or a callee only stock C may call"
  match decl.value with
  | .extern _ =>
    .error "extern declaration has no Lean body"
  | .code code =>
    let ctx0 : IngestCtx := { pkgPfx := pkgPfx, callees := callees }
    let (params, ctx1, wrapBody) ← bindParams ctx0 decl.params.toList
    let retTy ← returnTypeOfExpr? (decl.params.size + 4) decl.type
    let (body, _) ← lowerImpureCode fuel ctx1 code
    .ok {
      name := mangleDeclName pkgPfx decl.name
      params := params
      retTy := retTy
      body := wrapBody body
      recursive := decl.recursive
    }

/-- Every `fap` / `pap` target in `code` (fuel-bounded). -/
def collectCalleeNames : Nat → Lean.Compiler.LCNF.Code .impure → List Lean.Name
  | 0, _ => []
  | fuel + 1, code =>
    match code with
    | .let decl k =>
      let here := match decl.value with
        | .fap fn _ _ | .pap fn _ _ => [fn]
        | _ => []
      here ++ collectCalleeNames fuel k
    | .jp funDecl k =>
      match funDecl with
      | .mk _ _ _ _ body => collectCalleeNames fuel body ++ collectCalleeNames fuel k
    | .cases (.mk _ _ _ alts) =>
      alts.toList.foldl (init := []) fun acc alt => acc ++ collectCalleeNames fuel alt.getCode
    | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k | .oset _ _ _ k | .uset _ _ _ k
    | .sset _ _ _ _ _ k | .setTag _ _ k => collectCalleeNames fuel k
    | .return _ | .jmp _ _ | .unreach _ => []

/-- C type of a nullary constant of type `ty` (`EmitC` `toCType`). -/
def constCType? : LNIRType → Option String
  | .obj => some "lean_object*"
  | .scalar .i8 => some "uint8_t"
  | .scalar .i16 => some "uint16_t"
  | .scalar .i32 => some "uint32_t"
  | .scalar .i64 => some "uint64_t"
  | .scalar .usize => some "size_t"
  | _ => none

/-- `EmitC.closedTermReadOpName` for a closed term of type `ty`. -/
def closedTermReadOp? : LNIRType → Option String
  | .obj => some "lean_obj_once"
  | .scalar .i8 => some "lean_uint8_once"
  | .scalar .i16 => some "lean_uint16_once"
  | .scalar .i32 => some "lean_uint32_once"
  | .scalar .i64 => some "lean_uint64_once"
  | .scalar .usize => some "lean_usize_once"
  | _ => none

/-- `(cType, cExpr)` reading nullary constant `fn` with C name `sym`, as `EmitC.emitLeanFunReference`
    does: a simple ground value is a `const lean_object*`, a closed term is read through its once-cell,
    and any other constant is the global `sym` set by the module initializer. -/
def constReadOf? (env : Lean.Environment) (fn : Lean.Name) (sym : String) (retTy : LNIRType) :
    Option (String × String) := do
  let cTy ← constCType? retTy
  if Lean.Compiler.LCNF.isSimpleGroundDecl env fn then
    return (cTy, s!"((lean_object*)({sym}))")
  else if Lean.isClosedTermName env fn then
    let op ← closedTermReadOp? retTy
    return (cTy, s!"{op}(&{sym}, &{sym}_once, _init_{sym})")
  else
    return (cTy, sym)

def lowerableExtern (e : Option Lean.ExternEntry) : Bool :=
  match e with
  | none => true
  | some (.standard ..) => true
  | some .opaque => true
  | some (.inline ..) => false
  | some (.adhoc ..) => false

/-- C functions of the runtime that take and return `uint64_t` and keep their own name, with their parameter
    counts. -/
def poolSyms : List (String × Nat) :=
  [("ln_pool_sumsq", 17), ("ln_pool_eqwork", 17), ("ln_pool_eqwork_status", 1), ("ln_eqwork_chunk", 2)]

/-- `sym` is one of `poolSyms`, but the declaration that uses the name has another signature. LLVM would adapt
    such a call to the runtime's own signature when the runtime is linked into the module, so the caller is
    left to stock C. -/
def clashesWithPool (sym : String) (params : List LNIRType) (retTy : LNIRType) : Bool :=
  poolSyms.any fun (s, n) =>
    s == sym && !(params == List.replicate n (.scalar .i64) && retTy == .scalar .i64)

/-! ### Toolchain loop templates (`while` and pure `Array`/`ByteArray` loops)

`repeatM.erased` of `Init/While.lean` (`partial def`) and the `@[specialize]` array/byte-array loop helpers of
`Init/Data/Array/Basic.lean` and `Init/Data/ByteArray/Basic.lean` are marked unsafe by Lean's compiler, and so are the
copies that `@[specialize]` makes of them. `BuildExe.whileCopies` admits a copy only when a fresh compile of a safe
definition in a clean toolchain-only environment produces the exact same normalized code and loop template identity. -/

/-- `repeatM.erased` of the module `Init.While`. -/
def whileName : Lean.Name := Lean.mkPrivateNameCore `Init.While `repeatM.erased

/-- A closed toolchain loop template whose specialized `_at_` copies may be admitted after fresh-compile verification. -/
structure LoopTemplate where
  name : Lean.Name
  modName : Lean.Name
  expectedCode : Lean.Expr
  deriving BEq

/-- The code of `fn` that the compiler keeps and copies when it specializes, with the type. Two such terms are equal
    when they differ only in the names of variables. -/
def baseCode? (env : Lean.Environment) (fn : Lean.Name) : Option Lean.Expr := do
  let d ← Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.baseExt fn
  let .code c := d.value | none
  return .app (Lean.Compiler.LCNF.FunDecl.toExpr (.mk ⟨d.name⟩ d.name d.params d.type c)) d.type

open Lean in
/-- The term that builds `e`, without the names of variables. `none` for what compiled code does not hold. -/
def quoteCode? : Lean.Expr → Option Lean.Expr
  | .bvar i => some (mkApp (mkConst ``Expr.bvar) (toExpr i))
  | .const n us => if us.any (·.hasMVar) then none else
      some (mkApp2 (mkConst ``Expr.const) (toExpr n) (us.foldr (fun u r => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Level) (level u) r)
        (mkApp (mkConst ``List.nil [0]) (mkConst ``Level))))
  | .sort u => some (mkApp (mkConst ``Expr.sort) (level u))
  | .app f a => return mkApp2 (mkConst ``Expr.app) (← quoteCode? f) (← quoteCode? a)
  | .lam _ t b _ => return mkApp4 (mkConst ``Expr.lam) (toExpr Name.anonymous) (← quoteCode? t) (← quoteCode? b) (mkConst ``BinderInfo.default)
  | .forallE _ t b _ => return mkApp4 (mkConst ``Expr.forallE) (toExpr Name.anonymous) (← quoteCode? t) (← quoteCode? b) (mkConst ``BinderInfo.default)
  | .letE _ t v b d => return mkApp5 (mkConst ``Expr.letE) (toExpr Name.anonymous) (← quoteCode? t) (← quoteCode? v) (← quoteCode? b) (toExpr d)
  | .proj n i b => return mkApp3 (mkConst ``Expr.proj) (toExpr n) (toExpr i) (← quoteCode? b)
  | .lit (.natVal n) => some (mkApp (mkConst ``Expr.lit) (mkApp (mkConst ``Literal.natVal) (mkRawNatLit n)))
  | _ => none
where
  level : Level → Lean.Expr
    | .succ u => mkApp (mkConst ``Level.succ) (level u)
    | .max u v => mkApp2 (mkConst ``Level.max) (level u) (level v)
    | .imax u v => mkApp2 (mkConst ``Level.imax) (level u) (level v)
    | .param n => mkApp (mkConst ``Level.param) (toExpr n)
    | _ => mkConst ``Level.zero

open Lean in
/-- `baseCode?` of a public toolchain loop constant in the toolchain that builds this compiler. -/
local elab "expected_public_loop_code " fn:ident : term => do
  let n := fn.getId
  let some e := (baseCode? (← getEnv) n).bind quoteCode? | throwError "the toolchain has no code for {n}"
  return e

open Lean in
/-- `baseCode?` of a module-private toolchain loop constant in the toolchain that builds this compiler. -/
local elab "expected_private_loop_code " mod:ident fn:ident : term => do
  let n := Lean.mkPrivateNameCore mod.getId fn.getId
  let some e := (baseCode? (← getEnv) n).bind quoteCode? | throwError "the toolchain has no code for {n}"
  return e

def expectedWhileCode : Lean.Expr := expected_private_loop_code Init.While repeatM.erased

def whileTemplate : LoopTemplate :=
  { name := whileName, modName := `Init.While, expectedCode := expectedWhileCode }

/-- Closed registry of toolchain loop templates admitted under fresh-compile provenance verification. -/
def loopTemplates : List LoopTemplate :=
  [ whileTemplate
  , { name := Lean.mkPrivateNameCore `Init.Data.Array.Basic `Array.foldlMUnsafe.fold
      modName := `Init.Data.Array.Basic
      expectedCode := expected_private_loop_code Init.Data.Array.Basic Array.foldlMUnsafe.fold }
  , { name := Lean.mkPrivateNameCore `Init.Data.Array.Basic `Array.foldrMUnsafe.fold
      modName := `Init.Data.Array.Basic
      expectedCode := expected_private_loop_code Init.Data.Array.Basic Array.foldrMUnsafe.fold }
  , { name := Lean.mkPrivateNameCore `Init.Data.Array.Basic `Array.forIn'Unsafe.loop
      modName := `Init.Data.Array.Basic
      expectedCode := expected_private_loop_code Init.Data.Array.Basic Array.forIn'Unsafe.loop }
  , { name := Lean.mkPrivateNameCore `Init.Data.Array.Basic `Array.mapMUnsafe.map
      modName := `Init.Data.Array.Basic
      expectedCode := expected_private_loop_code Init.Data.Array.Basic Array.mapMUnsafe.map }
  , { name := Lean.mkPrivateNameCore `Init.Data.Array.Basic `Array.anyMUnsafe.any
      modName := `Init.Data.Array.Basic
      expectedCode := expected_private_loop_code Init.Data.Array.Basic Array.anyMUnsafe.any }
  , { name := `ByteArray.forInUnsafe.loop
      modName := `Init.Data.ByteArray.Basic
      expectedCode := expected_public_loop_code ByteArray.forInUnsafe.loop }
  , { name := `ByteArray.foldlMUnsafe.fold
      modName := `Init.Data.ByteArray.Basic
      expectedCode := expected_public_loop_code ByteArray.foldlMUnsafe.fold }
  ]

/-- Why a call of `fn` can run other code than its own. -/
def redirection? (env : Lean.Environment) (fn : Lean.Name) : Option String :=
  if (Lean.Compiler.getImplementedBy? env fn).isSome then some "implemented_by"
  else if Lean.isExtern env fn then some "extern"
  else if (Lean.Compiler.CSimp.ext.getState env).map.contains fn then some "csimp"
  else none

/-- Why `t` is not the toolchain's loop template as this compiler knows it. -/
def loopRefusal? (t : LoopTemplate) : Lean.CoreM (Option String) := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? t.name | return some "loop: not imported"
  let modName := env.header.moduleNames[idx.toNat]!
  if modName != t.modName then return some "loop: another module"
  if !(← isToolchainModule modName) then return some "loop: not in the toolchain"
  if baseCode? env t.name != some t.expectedCode then return some "loop: other code"
  return (redirection? env t.name).map ("loop: " ++ ·)

/-- Why `whileName` is not the toolchain's loop as this compiler knows it. -/
def whileRefusal? : Lean.CoreM (Option String) := loopRefusal? whileTemplate

/-- A name that lambda lifting or argument reduction gives to a part: `_redArg`, or `_lam_` and a number. -/
def isPartName (s : String) : Bool :=
  s == "_redArg" || (s.startsWith "_lam_" && let n := (s.drop 5).toString; n.toNat?.any (toString · == n))

/-- The copy that `fn` is a part of, by the name alone. -/
def copyOfPart : Lean.Name → Lean.Name
  | fn@(.str p s) => if isPartName s then copyOfPart p else fn
  | fn => fn

/-- Whether the local code was read from a compiled module, and not made from the source just now. Such code can hold a copy
    of an older loop than the one that `whileRefusal?` looks at. -/
def isHydrated (env : Lean.Environment) : Bool := (compiledModule? env).isSome

/-- C-ABI view of callee `fn` (`none` when it has no impure signature or uses `Float`). It is `stockOnly`
    when its symbol `clashesWithPool`: without a record, a call would use the mangled name of `fn`, which can be
    another function. `loops` are the copies of the `while` loop that `BuildExe.whileCopies` accepts. -/
def calleeInfo? (pkgPfx : String) (localNames : List Lean.Name) (fn : Lean.Name) (loops : List Lean.Name := []) :
    Lean.CoreM (Option CalleeInfo) := do
  let env ← getEnv
  if !lowerableExtern (Lean.getExternAttrData? env fn |>.bind (Lean.getExternEntryFor · `c)) then
    return none
  let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | return none
  let ext? := Lean.getExternNameFor env `c fn
  let isExtern := ext?.isSome
  let keep := sig.params.toList.map fun p =>
    !(p.type.isVoid || (isExtern && p.type.isErased))
  let kept := (sig.params.toList.zip keep).filterMap fun (p, k) => if k then some p.type else none
  let packed := !isExtern && isBoxedName fn && decide (maxApplyArity < kept.length)
  let some params := (kept.mapM classifyImpureType?).toOption.map (if packed then fun _ => [.obj] else id)
    | return none
  let some retTy := (classifyImpureType? sig.type).toOption | return none
  let sym :=
    match ext? with
    | some c => c
    | none =>
      if localNames.contains fn && ((Lean.getExportNameFor? env fn).isNone || sig.params.size != 0) then mangleDeclName pkgPfx fn
      else match Lean.getExportNameFor? env fn with
        | some (.str .anonymous s) => s
        | _ => Lean.getSymbolStem env fn
  let arity := sig.params.size
  let whileCopy := localNames.contains fn && loops.contains fn
  if clashesWithPool sym params retTy then
    return some { sym, keep, params, retTy, arity, isExtern, stockOnly := true }
  let fromToolchain ← match env.getModuleIdxFor? fn with
    | some idx => isToolchainModule env.header.moduleNames[idx.toNat]!
    | none => pure false
  if isExtern && !fromToolchain then
    return some { sym, keep, params, retTy, arity, isExtern, directExtern := true }
  if arity == 0 && !isExtern then
    let some constRead := constReadOf? env fn sym retTy | return none
    return some { sym, keep, params, retTy, arity, isExtern, constRead? := some constRead }
  return some { sym, keep, params, retTy, arity, isExtern, packed, whileCopy }

/-! ## Code of `unsafe` definitions

Lean marks a copy of a safe function safe also when an `unsafe` function asked for it and its own code went into it, and so is a
safe definition into which `implemented_by` brings `unsafe` code. The code itself does not show it. So `policyDecls` follows the
definitions, and refuses every one from which an `unsafe` definition of the program or of a library can be reached. It does not
ask whether the compiler really moves the code: types and proofs in a definition's body count too. It does not look into the
toolchain's definitions: their `implemented_by` brings `unsafe` code into almost every program. So a definition that reaches such
code only through them is accepted, and one that itself names an `unsafe` definition of the toolchain is refused. A compiler pass
or a metaprogram that changes the compiler's records can deceive this check. -/

/-- The last variable's type and the body of a function. -/
def lastBinder (type : Expr) : Expr → Expr × Expr
  | .lam _ d b _ => lastBinder d b
  | e => (type, e)

/-- Whether `info` is `T.ctorIdx._impl`, which Lean itself defines for an inductive type `T`: it is marked `unsafe` and only
    reads the tag of its last argument. Decided by its whole content. -/
def isCtorIdxImpl (env : Environment) (info : ConstantInfo) : Bool := Id.run do
  let .str (.str t "ctorIdx") "_impl" := info.name | return false
  let some (.inductInfo i) := env.find? t | return false
  if i.isUnsafe || i.numCtors ≤ 1 || isRuntimeBuiltinType t then return false
  let some (type, body) := info.value?.map (lastBinder (.bvar 0)) | return false
  return type.isAppOf t && body.isAppOfArity ``getObjTagNat 2 && body.appArg! == .bvar 0

/-- Whether `s` begins as a part that the compiler appends to the name of a definition to name a part that it makes of it (Lean
    4.37.1). The policy for `unsafe` code goes by this, which holds for more names than the compiler makes. -/
def isMadePart (s : String) : Bool :=
  s.front == '_' && ["_redArg", "_at_", "_boxed", "_lam_", "_elam_", "_closed_"].any (s.startsWith ·)

/-- Whether `s` is `stem` and a number as the compiler prints it. -/
def isNumbered (stem s : String) : Bool :=
  (s.dropPrefix? stem).any fun n => n.toNat?.any (toString · == n.toString)

/-- A constant that the compiler made: a closed term `f._closed_<i>`, which stock computes when it is first read, or
    `f._closed_<i>._boxed_const_<j>`, which holds a boxed literal or constant. Lean's table of closed terms is not written to an
    `.olean`, so the name decides; but what the user declared is a constant of the environment, and what the compiler made is not. -/
def isCompilerConst (env : Environment) (n : Name) : Bool :=
  let closed : Name → Bool := fun | .str _ s => isNumbered "_closed_" s | _ => false
  let name := n.eraseMacroScopes
  !(env.setExporting false).contains n && (closed name || (name matches .str .. && isNumbered "_boxed_const_" name.getString! && closed name.getPrefix))

/-- Whether the compiler gives such names to the parts that it makes of a definition. -/
def isMadeName : Name → Bool
  | .str p s => isMadePart s || isMadeName p
  | .num p _ => isMadeName p
  | .anonymous => false

/-- Whether `type` is a proposition, so that what has this type is a proof. -/
def isProposition (env : Environment) (type : Expr) : Bool :=
  match Kernel.check env {} type >>= Kernel.whnf env {} with
  | .ok (.sort u) => u.isAlwaysZero
  | _ => false

/-- Whether the constant is a proof for which the compiler makes no code. It makes some for what is `extern` or `export`. -/
def isCodelessProof (env : Environment) (info : ConstantInfo) : Bool :=
  isProposition env info.type && !isExtern env info.name && !isExport env info.name

/-- The constant of which the compiler could make a part with the name `fn`. It appends `_boxed` and `_at_ … spec_N`, and puts
    the other parts in front of the marks of a macro, if the name ends in them. Between `_at_` and `spec_N` stands the name of a
    function. A part can be made of a part, so that the marks can stand before the last one. -/
partial def madeOwner? (env : Environment) (fn : Name) : Option Name :=
  let view := extractMacroScopes fn
  let owner? (p : Name) : Option Name :=
    let p := { view with name := p }.review
    if (env.find? p).any (!isCodelessProof env ·) then some p else madeOwner? env p
  let rec special : Name → Option Name
    | .str p s => (if s == "_at_" then owner? p else none) <|> special p
    | .num p _ => special p
    | .anonymous => none
  match view.name with
  | .str p s =>
    if s == "_redArg" || s == "_boxed" || ["_lam_", "_elam_", "_closed_", "_boxed_const_"].any (isNumbered · s) then owner? p
    else if isNumbered "spec_" s then special (if p matches .str _ "_at_" then p.getPrefix else p) else none
  | _ => none

/-- What the guard reads of the program and its libraries. -/
structure UserCode where
  /-- The environment of the file, and which of the imported modules are the toolchain's; `none` for one that does not count there. If
      the file is a `module`, libraries hide code from it: then its environment counts only for its own definitions, and a second one,
      which hides nothing, for the imported ones. If there is no such environment, see `libraryViews`. -/
  views : List (Environment × Array (Option Bool))
  /-- Whether the file is a `module`. -/
  isModule : Bool
  /-- For `f` the right sides of all constants with a type `f = g`: an attribute `csimp` can have been in force for a part of the
      file. The toolchain counts as one definition, with the name `.anonymous`, which no definition has. -/
  equations : NameMap (Array Name) := {}
  /-- Whether there is an `unsafe` definition. -/
  hasUnsafe : Bool := false
  /-- Whether every definition is refused: no one environment shows all of the libraries, or `isForgedRec` holds of a constant. -/
  refuseAll : Bool := false
  /-- A constant outside the toolchain that the compiler can take for another, and what to say about it; or, with the name
      `.anonymous`, why the libraries cannot be read. -/
  taken : Option (Name × String) := none

/-- What the views have under a name, and whether it is the toolchain's. -/
def UserCode.find (user : UserCode) (fn : Name) : List (Environment × ConstantInfo × Bool) :=
  user.views.filterMap fun (env, toolchain) => do
    let info ← env.find? fn
    return (env, info, ← (env.getModuleIdxFor? fn).elim (some false) (toolchain[·]!))

def UserCode.isToolchain (user : UserCode) (fn : Name) : Bool :=
  let found := user.find fn
  !found.isEmpty && found.all (·.2.2)

def isUnsafeInfo (env : Environment) (info : ConstantInfo) : Bool :=
  info.isUnsafe && !isCtorIdxImpl env info

/-- Whether `a` is `b`, where anything can stand in place of a theorem of `b` with its arguments, and a `let` of a `have`. If both
    have the same type, they differ only in proofs: Lean and its kernel refuse a theorem whose type is no proposition. The state
    holds the pairs that were found equal. -/
partial def sameButProofs (env : Environment) (a b : Expr) : StateM (Std.HashSet (Expr × Expr)) Bool := do
  let all (pairs : List (Expr × Expr)) := pairs.allM fun (a, b) => sameButProofs env a b
  if a == b || (b.getAppFn.constName?.bind env.find?) matches some (.thmInfo _) || (← get).contains (a, b) then return true
  let same ← match a, b with
    | .mdata _ a, b | a, .mdata _ b => all [(a, b)]
    | .app f x, .app g y => all [(f, g), (x, y)]
    | .lam _ t x _, .lam _ u y _ | .forallE _ t x _, .forallE _ u y _ => all [(t, u), (x, y)]
    | .letE _ t v x _, .letE _ u w y _ => all [(t, u), (v, w), (x, y)]
    | .proj s i x, .proj t j y => if s == t && i == j then all [(x, y)] else pure false
    | _, _ => pure false
  if same then modify (·.insert (a, b))
  return same

/-- Whether `info` has a name `f._unsafe_rec`, which the compiler takes for the code of `f`, and can give other values than `f` has.
    It can not if it is marked `partial` as Lean marks it, has the type of an `f` of the same module that is neither `unsafe` nor
    marked `partial`, and one of these holds:
    - That type is a proposition.
    - The body is the one that Lean keeps as the source of `f` for its equations, with the recursive calls renamed, up to proofs.
      This trusts that record, into which a metaprogram can write.
    - There is no such record, `f` is `opaque`, as Lean makes it for a `partial def`, and the body names only such `partial` constants
      as are checked here too. The body may then be any. But no theorem knows more of `f` than its type, which the body has: every
      `_unsafe_rec` that it can call has the type of a constant that exists. -/
def isForgedRec (env : Environment) (info : ConstantInfo) : Bool := Option.isSome do
  let f ← Compiler.isUnsafeRecName? info.name
  let plain (e : Expr) := e.replace fun e => do return .const (← Compiler.isUnsafeRecName? (← e.constName?)) e.constLevels!
  let same (a b : Expr) : Bool := (sameButProofs env a b).run' {}
  let good : Option Bool := do
    let .defnInfo d := info | none
    let owner ← env.find? f
    guard (d.safety == .partial && !owner.isUnsafe && !owner.isPartial && env.getModuleIdxFor? f == env.getModuleIdxFor? d.name)
    guard (owner.levelParams == d.levelParams && same d.type owner.type) -- Lean makes each `let` in the type of `f` a `have`
    if isProposition env d.type then return true
    if let some source := (Elab.Structural.eqnInfoExt.find? env f).map (·.value) <|> (Elab.WF.eqnInfoExt.find? env f).map (·.value) <|>
      (Elab.PartialFixpoint.eqnInfoExt.find? env f).map (·.value) then return same (plain d.value) source
    guard (owner matches .opaqueInfo _)
    return d.value.getUsedConstants.all fun n => (Compiler.isUnsafeRecName? n).isSome || !(env.find? n).any (·.isPartial)
  guard !(good.getD false)

/-- Whether the code names the constant `fn`. `toExpr` would also write constants that the code does not name: `cases`, and the
    ones for a literal and for what is erased. -/
def codeNames (fn : Name) (code : Lean.Compiler.LCNF.Code .pure) : Bool := Id.run <| (·.2) <$> StateT.run (s := false) do
  let names (e : Expr) := (e.find? fun | .const n _ | .proj n .. => n == fn | _ => false).isSome
  let anyArg (args : Array (Lean.Compiler.LCNF.Arg .pure)) := args.any fun | .type e _ => names e | _ => false
  code.forM fun c => modify (· || match c with
    | .let d _ => names d.type || match d.value with
      | .const n _ args _ => n == fn || anyArg args
      | .proj n .. => n == fn
      | .fvar _ args => anyArg args
      | _ => false
    | .fun d _ _ | .jp d _ => names d.type
    | .jmp _ args => anyArg args
    | .unreach type => names type
    | .cases c => c.typeName == fn || names c.resultType || c.alts.any fun | .alt n ps _ _ => n == fn || ps.any (names ·.type) | _ => false
    | _ => false)

/-- Whether code of module `m`, as `env` has it, or an `implemented_by` there names `fn`. -/
def namesInCode (env : Environment) (m fn : Name) : Bool := (env.getModuleIdx? m).any fun i =>
  (Compiler.implementedByAttr.ext.getModuleEntries env i).any (·.2 == fn) ||
  [baseExt, monoExt].any fun ext => (ext.getModuleEntries env i).any fun d => match d.value with | .code c => codeNames fn c | _ => false

/-- The modules that Lean reads for a file with these imports, by the rules of `importModulesCore`. With each, and for the file as `how`:
    0 if it reads only what the module shows, 1 for all of the module, 2 for all of it and of what it imports. -/
partial def readFor (dataOf : Name → Option ModuleData) (how : Nat) (imports : Array Import) : StateM (Std.HashMap Name Nat) Unit := do
  for i in imports do
    if how == 0 && !i.isExported then continue
    let next := if how == 2 || i.isMeta then 2 else if how == 1 && i.importAll then 1 else 0
    if (← get)[i.module]?.all (· < next) then
      modify (·.insert i.module next)
      if let some data := dataOf i.module then readFor dataOf next data.imports

/-- The environment of a file with these imports, into which `read` has the modules that are read already. -/
def environmentOf (read : ImportState) (imports : Array Import) (level := OLeanLevel.private) (loadExts := false)
    (isModule := level != .private) : IO Environment := do
  let (_, all) ← (importModulesCore imports level).run read
  finalizeImport all imports {} (leakEnv := false) (loadExts := loadExts) (level := level) (isModule := isModule)

/-- The environment of a module `m` that is compiled already, with what Lean showed it then: to a `module`, not what libraries hide. It
    does not count as a `module` itself: `emitC` would write other initializers than `BuildExe.rewriteSelfInitInEmitC` corrects. -/
def importCompiled (m : Name) : IO Environment := do
  let level := if (← readModuleData (← findOLean m)).1.isModule then .exported else .private
  withImporting <| environmentOf default #[{ module := m, importAll := true }] level (loadExts := true) (isModule := false)

/-- Whether the compiler can take the constant `fn` of one file for what another file has under this name, or makes of its own. `none`
    is the file of the program, any other a module. It can if both are one file or of one package, whose symbols have one prefix, or
    if for some file the name can mean both. For a file it can mean what a module has that Lean reads for the file, and what it means for
    a module that shows the file code with this name. -/
partial def UserCode.clash (user : UserCode) (read : ImportState) (fn : Name) (one other : Option Name) : IO Bool := do
  let at? {α} (m : Name) (get : Environment → ModuleIdx → α) : Option α := user.views.findSome? fun (v, _) => (v.getModuleIdx? m).map (get v)
  let (program, _) :: _ := user.views | return true
  let package (file : Option Name) := file.elim program.getModulePackage? fun m => (at? m (·.getModulePackageByIdx? ·)).join
  if package one == package other then return true
  let dataOf (m : Name) := at? m (·.header.moduleData[·]!)
  let modules := user.views.flatMap fun (v, toolchain) => (v.header.moduleNames.zip toolchain).toList
  let naming := (modules.filter fun (m, _) => user.views.any fun (v, _) => namesInCode v m fn).map (·.1)
  let rec means (file home : Option Name) : StateT (Std.HashMap (Option Name × Option Name) Bool) IO Bool := do
    if file == home then return true
    if let some known := (← get)[(file, home)]? then return known
    let (isModule, imports) := (file.bind dataOf).elim (user.isModule, program.header.imports) fun d => (d.isModule, d.imports)
    let (_, reads) := (readFor dataOf (if isModule then 1 else 2) imports).run {}
    -- if Lean reads for the file what `m` does not show, then also what `m` imports
    let found ← pure (home.any reads.contains) <||> naming.anyM fun m => pure (reads.contains m) <&&> means m home <&&>
      return namesInCode (← environmentOf read #[{ module := m }] .exported) m fn
    modify (·.insert (file, home) found)
    return found
  let files := none :: modules.filterMap fun (m, toolchain) => if toolchain == some false then some (some m) else none
  (files.anyM fun file => means file one <&&> means file other).run' {}

/-- For what the compiler takes the constant `info` of a file, if `clash` holds of it: the file of that, and what to say. A proof gives no
    code, so its name can stand for none of the compiler's, unless it is `extern` or `export`; Lean itself also lets two modules
    declare one such name with one type. -/
def UserCode.rivals (user : UserCode) (env : Environment) (home : Option Name) (info : ConstantInfo) : List (Option Name × String) :=
  let fn := info.name
  let found := user.views.flatMap fun (view, _) =>
    let fileOf (n : Name) := (view.getModuleIdxFor? n).map (view.header.moduleNames[·]!)
    let owner? := madeOwner? view fn
    let known := (fileOf fn).filter (some · != home) |>.map fun m =>
      (some m, s!"has a name that Lean's compiler already knows from module '{m}'{owner?.elim "" (s!", as a part of '{·}'")}")
    known.toList ++ owner?.toList.map fun f => (fileOf f, s!"has a name that Lean's compiler gives to parts that it makes of '{f}'")
  if !found.isEmpty && isCodelessProof env info then [] else found

/-- A definition that is not found counts as `unsafe`. -/
def UserCode.isUnsafe (user : UserCode) (fn : Name) : Bool :=
  let found := user.find fn
  found.isEmpty || found.any fun (env, info, _) => isUnsafeInfo env info

/-- The library `m` and those that it imports, in environments that hide nothing of them, with the modules not to read there. Two
    packages can hide constants with one name from each other, so that no environment shows both; then `m` stands in the one that
    it was compiled in. Fails if a part of a library is missing. The state holds the libraries that were met. -/
partial def libraryViews (read : ImportState) (m : Name) : StateT NameSet IO (List (Environment × Array (Option Bool))) := do
  if (← get).contains m || (← isToolchainModule m) then return []
  try
    let full ← environmentOf read #[{ module := m }]
    modify fun met => full.header.moduleNames.foldl (·.insert ·) met
    return [(full, ← full.header.moduleNames.mapM (some <$> isToolchainModule ·))]
  catch _ =>
    modify (·.insert m)
    let own ← environmentOf read #[{ module := m, importAll := true }] .exported
    let some i := own.getModuleIdx? m | return []
    let imports := own.header.moduleData[i]!.imports
    return (own, own.header.moduleNames.map (some <| · != m)) :: (← imports.toList.flatMapM (libraryViews read ·.module))

def UserCode.read (env : Environment) : IO UserCode := do
  let env := env.setExporting false
  let names := env.header.moduleNames
  let own ← names.mapM (isToolchainModule ·)
  -- `importCompiled` imports the program's own module, and it alone. The libraries can hide constants with its names.
  let program? := (compiledModule? env).map (env.header.moduleData[·]!)
  let (isModule, imports) := program?.elim (env.header.isModule, env.header.imports) fun d => (d.isModule, d.imports)
  let mut user : UserCode := { views := [(env, own.map some)], isModule }
  let mut (_, read) ← (importModulesCore #[]).run
  let mine := names.map fun m => if program?.isSome && m == env.mainModule then some false else none
  if isModule && (own.zip mine).any (· == (false, none)) then
    -- once for all environments, since each time takes as much memory as its files have
    (_, read) ← (importModulesCore ((names.zip own).filterMap fun (m, toolchain) => if toolchain then some { module := m } else none)).run
    try -- fails also if two libraries hide constants with one name
      let full ← environmentOf read imports
      user := { user with views := [(env, mine), (full, ← full.header.moduleNames.mapM (some <$> isToolchainModule ·))] }
    catch _ =>
      user := { user with refuseAll := true }
      try
        user := { user with views := (env, mine) :: (← (imports.toList.flatMapM (libraryViews read ·.module)).run' {}) }
      catch e => user := { user with taken := some (.anonymous, s!"a library cannot be checked for names of the compiler: {e}") }
  let mut found : Array (Name × Option Name × List (Option Name × String)) := #[]
  for (env, toolchain) in user.views do
    let modules := (toolchain.zipIdx.filter (·.1 == some false)).map fun (_, i) => (some env.header.moduleNames[i]!, env.header.moduleData[i]!.constants)
    for (home, constants) in modules.push (none, env.constants.map₂.toList.toArray.map (·.2)) do
      for info in constants do
        let fn := info.name
        let forged := isForgedRec env info
        let rivals := if forged then [(home, s!"stands where Lean puts the code of '{fn.getPrefix}', and nothing shows that it agrees with it")]
          else user.rivals env home info
        unless rivals.isEmpty do found := found.push (fn, home, rivals)
        user := { user with hasUnsafe := user.hasUnsafe || isUnsafeInfo env info, refuseAll := user.refuseAll || forged }
        let link (user : UserCode) (f g : Name) :=
          { user with equations := user.equations.insert f ((user.equations.getD f #[]).push g) }
        -- the compiler can take the code under such a name for a part that it made of any definition
        if isMadeName fn then user := link user .anonymous fn
        if let some (_, .const f _, .const g _) := info.type.eq? then
          user := link user (if user.isToolchain f then .anonymous else f) g
  -- the first name in their order, so that the message does not depend on that of a hash map
  for (fn, home, rivals) in found.toList.mergeSort fun a b => !b.1.lt a.1 do
    if user.taken.isSome then break
    if let some (_, why) ← rivals.findM? fun (other, _) => user.clash read fn home other then
      user := { user with taken := some (fn, s!"'{fn}'{home.elim "" (s!" of module '{·}'")} {why}; rename it") }
  return user

/-- The definitions whose code the compiler can put into code that uses `fn`: what its body names, and what takes its place. -/
def UserCode.brings (user : UserCode) (fn : Name) : IO (Array Name) := do
  let next ← IO.mkRef (user.equations.getD fn #[])
  for (env, info, _) in user.find fn do
    next.modify (· ++ (Compiler.getImplementedBy? env fn).toArray ++ (getInitFnNameFor? env fn).toArray)
    -- a recursive definition is compiled from the first of these, which `isForgedRec` has checked
    next.modify (· ++ #[Compiler.mkUnsafeRecName fn].filter env.contains ++ (Compiler.isUnsafeRecName? fn).toArray)
    if isCtorIdxImpl env info || info matches .thmInfo _ then continue
    if let .inductInfo i := info then next.modify (· ++ i.ctors.toArray)
    if let some value := info.value? (allowOpaque := true) then next.modify (· ++ value.getUsedConstants)
  next.get

/-- The definitions among `roots`, and among those that they lead to, from which an `unsafe` definition can be reached. If one can
    be reached from the toolchain, because an equation replaces one of its functions, then from every definition. -/
def UserCode.reachUnsafe (user : UserCode) (roots : Array Name) : IO (Std.HashSet Name) := do
  let mut usedBy : Std.HashMap Name (Array Name) := {}
  let mut seen : Std.HashSet Name := {}
  let mut found := if user.refuseAll then #[.anonymous] else #[]
  let mut todo := roots
  while !todo.isEmpty do
    let fn := todo.back!
    todo := todo.pop
    if seen.contains fn then continue
    seen := seen.insert fn
    if !fn.isAnonymous && user.isUnsafe fn then found := found.push fn
    for n in (← user.brings fn).push .anonymous do
      let toolchain := user.isToolchain n
      if toolchain && user.isUnsafe n then found := found.push fn
      let n := if toolchain then .anonymous else n
      usedBy := usedBy.insert n ((usedBy.getD n #[]).push fn)
      todo := todo.push n
  let mut all : Std.HashSet Name := {}
  todo := found
  while !todo.isEmpty do
    let fn := todo.back!
    todo := todo.pop
    if all.contains fn then continue
    all := all.insert fn
    todo := todo ++ usedBy.getD fn #[]
  return all

/-- The nearest definition in whose name the name `fn` begins. -/
def nameOwner? (env : Environment) : Name → Option Name
  | .str p _ | .num p _ => if env.contains p then some p else nameOwner? env p
  | .anonymous => none

/-- The local declarations as ingest and its validator read them, where every one that can hold code of an `unsafe` definition of
    the program or of a library is marked `unsafe`. Nothing changes if there is no such definition and no other leads by one step
    to one of the toolchain's, every library can be read, and `isForgedRec` holds of no constant. Otherwise a definition is accepted if
    `reachUnsafe` does not give it and its name is none that the compiler makes. A part that the compiler made has no definition: it
    is accepted if accepted code calls it and the definition in whose name it begins is not refused, or if it is the `_boxed` part
    of an accepted function and calls no other. -/
def policyDecls (read? : Option UserCode := none) : CoreM (List (Lean.Compiler.LCNF.Decl .impure)) := do
  let env := (← getEnv).setExporting false
  let decls := ConstFold.localImpureDecls env
  let user ← match read? with | some user => pure user | none => UserCode.read env
  let (defined, made) := decls.partition (env.contains ·.name)
  let bad ← user.reachUnsafe (defined.map (·.name)).toArray
  if !user.hasUnsafe && bad.isEmpty then return decls
  let refused (fn : Name) := isMadeName fn || bad.contains fn
  let calls (d : Lean.Compiler.LCNF.Decl .impure) :=
    match d.value with | .code code => collectCalleeNames 16384 code | _ => []
  let table : Std.HashMap Name _ := .ofList (made.map fun d => (d.name, d))
  let accepted := defined.filter (!refused ·.name)
  let mut ok : NameSet := .ofList (accepted.map (·.name))
  let mut todo := accepted.flatMap calls
  while !todo.isEmpty do
    let fn := todo.head!
    todo := todo.tail
    let some d := table[fn]? | continue
    if ok.contains fn || (nameOwner? env fn).any refused then continue
    ok := ok.insert fn
    todo := calls d ++ todo
  return decls.map fun d =>
    let wrapper := table.contains d.name && d.name matches .str _ "_boxed" && ok.contains d.name.getPrefix &&
      calls d == [d.name.getPrefix]
    { d with safe := d.safe && (ok.contains d.name || wrapper) }

/-- Extract and lower all local impure LCNF declarations in the current `CoreM` environment,
    recording both accepted `LNIR0.Decl`s and explicit per-declaration fallback reasons. Unsafe declarations, as
    `policyDecls` marks them, are refused unless they are in `loops`. -/
def ingestLocalImpureModule (moduleName : String := "LeanNative.Ingested")
    (pkgPfx : String := "") (loops : List Lean.Name := []) (read? : Option UserCode := none) :
    Lean.CoreM (LNIR0.Module × List (String × String)) := do
  let env ← getEnv
  let impureDecls ← policyDecls read?
  let localNames := impureDecls.map (·.name)
  let mut calleeNames : List Lean.Name := []
  for d in impureDecls do
    if let .code code := d.value then
      for n in collectCalleeNames 16384 code do
        if !calleeNames.contains n && (matchScalarPrimOp? n).isNone then
          calleeNames := calleeNames ++ [n]
  let mut callees : List (Lean.Name × CalleeInfo) := []
  for n in calleeNames do
    if let some info ← calleeInfo? pkgPfx localNames n loops then
      callees := callees ++ [(n, info)]
  let mut accepted : List LNIR0.Decl := []
  let mut fallbacks : List (String × String) := []
  for d in impureDecls do
    let sym := mangleDeclName pkgPfx d.name
    -- `@[extern]` declarations have no Lean body to compile.
    if let .extern _ := d.value then continue
    if d.params.isEmpty then
      -- Compiler-synthesized ground values and closed terms are data cells, not functions;
      -- native code reads them through `constReads`, so they are not fallbacks. Stock computes every other constant at
      -- start-up. Its name does not matter: a user can write `my_closed_set`.
      let synthesized := Lean.Compiler.LCNF.isSimpleGroundDecl env d.name || isCompilerConst env d.name
      if !synthesized then
        fallbacks := fallbacks ++ [(sym, "nullary_or_closed_const")]
    else
      match lowerImpureDecl d pkgPfx (callees := callees) with
      | .ok lnDecl => accepted := accepted ++ [lnDecl]
      | .error reason => fallbacks := fallbacks ++ [(sym, reason)]
  -- Nullary callees are data in `EmitC` output (their `constReadSym` wrapper). An exported function has only its export name there.
  let externSigs := callees.filterMap fun (n, info) =>
    if info.stockOnly then none
    else if info.isExtern then
      if info.directExtern then some (info.sym, info.params, info.retTy) else none
    else if info.arity == 0 then
      if info.constRead?.isSome then some (constReadSym info.sym, [], info.retTy) else none
    else if localNames.contains n && (Lean.getExportNameFor? env n).any (· != .mkSimple info.sym) then none else some (info.sym, info.params, info.retTy)
  let constReads := callees.filterMap fun (_, info) =>
    info.constRead?.map fun (cTy, cExpr) => (constReadSym info.sym, cTy, cExpr)
  return ({ moduleName := moduleName, decls := accepted, externSigs := externSigs,
            constReads := constReads }, fallbacks)

end LeanNative.IR.LCNFIngest
