import Lean
import Lean.Compiler.LCNF.Basic
import Lean.Compiler.ExternAttr
import LeanNative.IR.LNIR0
import LeanNative.IR.LCNFIngest

/-! # Stage-1 GPU Bytecode Instruction Set & `LNIR0`/LCNF Lowering (`LeanNative.GPU.Meta.IngestBytecode`)
Stage-1 bytecode (`FlatOp`, `FlatOpTag`, `PackedFlatOp`, `BytecodeModule`),
header pack/decode, and deterministic lowering from `LNIR0.Module` and impure `LCNF`. -/

namespace LeanNative.GPU.Meta.IngestBytecode
open LeanNative.IR LeanNative.IR.LNIR0

inductive TransparencyMode where | reducible | instances | default | all deriving Repr, DecidableEq, Inhabited, BEq
namespace TransparencyMode
def toUInt8 : TransparencyMode → UInt8 | .reducible => 1 | .instances => 2 | .default => 3 | .all => 4
def ofUInt8? : UInt8 → Option TransparencyMode | 1 => some .reducible | 2 => some .instances | 3 => some .default | 4 => some .all | _ => none
end TransparencyMode
inductive RpcKind where | propSatCnf | uint64DecideEq | natArithCert | forbiddenHostIO (sym : String) deriving Repr, DecidableEq, Inhabited, BEq
inductive MetaTrapOp where
  | metaWhnf | metaInferType | metaIsDefEq | metaSynthInstance (strict : Bool) | metaMVarGetType | metaMVarAssign
  | metaMVarIsAssigned | metaSaveState | metaRestoreState | metaMkFreshMVar | exprApp | exprConst | exprMVarId
  deriving Repr, DecidableEq, Inhabited, BEq
inductive VmYieldKind where
  | running | whnf | isDefEq | discrMatch32 | hostRpc | metaTrap (op : MetaTrapOp) | haltOk | haltErr (msg : String)
  deriving Repr, DecidableEq, Inhabited, BEq
inductive FlatOpTag where
  | letLit | primOp | allocObj | reuseObj | rcNoop | callFn | applyDyn | branchCases | moveParallel
  | guardBranch | trapWhnf | trapIsDefEq | trapDiscr32 | trapHostRpc | trapMetaM | readRpcWord | ret | unreachable
  deriving Repr, DecidableEq, Inhabited, BEq
namespace FlatOpTag
def toUInt8 : FlatOpTag → UInt8
  | .letLit => 0 | .primOp => 1 | .allocObj => 2 | .reuseObj => 3 | .rcNoop => 4 | .callFn => 5
  | .applyDyn => 6 | .branchCases => 7 | .moveParallel => 8 | .guardBranch => 9 | .trapWhnf => 10 | .trapIsDefEq => 11
  | .trapDiscr32 => 12 | .trapHostRpc => 13 | .trapMetaM => 14 | .readRpcWord => 15 | .ret => 16 | .unreachable => 17
def ofUInt8? : UInt8 → Option FlatOpTag
  | 0 => some .letLit | 1 => some .primOp | 2 => some .allocObj | 3 => some .reuseObj | 4 => some .rcNoop | 5 => some .callFn
  | 6 => some .applyDyn | 7 => some .branchCases | 8 => some .moveParallel | 9 => some .guardBranch | 10 => some .trapWhnf
  | 11 => some .trapIsDefEq | 12 => some .trapDiscr32 | 13 => some .trapHostRpc | 14 => some .trapMetaM
  | 15 => some .readRpcWord | 16 => some .ret | 17 => some .unreachable | _ => none
end FlatOpTag
structure PackedFlatOp where
  lo : UInt64 := 0
  hi : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited, BEq
namespace PackedFlatOp
def pack (opcode subOp : UInt8) (dst a0 a1 : UInt16) (w0 w1 : UInt32) : PackedFlatOp :=
  { lo := opcode.toUInt64 ||| (subOp.toUInt64 <<< 8) ||| (dst.toUInt64 <<< 16) ||| (a0.toUInt64 <<< 32) ||| (a1.toUInt64 <<< 48)
    hi := w0.toUInt64 ||| (w1.toUInt64 <<< 32) }
def opcode (p : PackedFlatOp) : UInt8 := (p.lo &&& 0xFF).toUInt8
def subOp (p : PackedFlatOp) : UInt8 := ((p.lo >>> 8) &&& 0xFF).toUInt8
def dst (p : PackedFlatOp) : UInt16 := ((p.lo >>> 16) &&& 0xFFFF).toUInt16
def a0 (p : PackedFlatOp) : UInt16 := ((p.lo >>> 32) &&& 0xFFFF).toUInt16
def a1 (p : PackedFlatOp) : UInt16 := ((p.lo >>> 48) &&& 0xFFFF).toUInt16
def w0 (p : PackedFlatOp) : UInt32 := (p.hi &&& 0xFFFFFFFF).toUInt32
def w1 (p : PackedFlatOp) : UInt32 := (p.hi >>> 32).toUInt32
end PackedFlatOp
inductive FlatOp where
  | letLit       (dst : UInt16) (ty : LNIRType) (lit : LNIR0.Lit)
  | primOp       (dst : UInt16) (ty : LNIRType) (op : LNIR0.PrimOp) (args : Array UInt16)
  | allocObj     (dst tag : UInt16) (args : Array UInt16)
  | reuseObj     (dst slot tag : UInt16) (args : Array UInt16)
  | rcNoop       (src : UInt16)
  | callFn       (dst : UInt16) (fnIdx : UInt32) (args : Array UInt16)
  | applyDyn     (dst fnReg : UInt16) (args : Array UInt16)
  | branchCases  (scrut : UInt16) (tableOff tableLen defaultPc : UInt32)
  | moveParallel (movesOff movesLen targetPc : UInt32)
  | guardBranch  (cond : LNIR0.GuardCond) (failPc : UInt32)
  | trapWhnf     (dst exprReg : UInt16) (mode : TransparencyMode)
  | trapIsDefEq  (dst lhsReg rhsReg : UInt16) (mode : TransparencyMode)
  | trapDiscr32  (dst exprReg : UInt16)
  | trapHostRpc  (dst : UInt16) (kind : RpcKind) (argRegs : Array UInt16)
  | trapMetaM    (dst : UInt16) (op : MetaTrapOp) (argRegs : Array UInt16)
  | readRpcWord  (dst idxReg : UInt16)
  | ret          (src : UInt16)
  | unreachable
  deriving Repr, Inhabited
def FlatOp.tag : FlatOp → FlatOpTag
  | .letLit .. => .letLit | .primOp .. => .primOp | .allocObj .. => .allocObj | .reuseObj .. => .reuseObj
  | .rcNoop .. => .rcNoop | .callFn .. => .callFn | .applyDyn .. => .applyDyn | .branchCases .. => .branchCases
  | .moveParallel .. => .moveParallel | .guardBranch .. => .guardBranch | .trapWhnf .. => .trapWhnf
  | .trapIsDefEq .. => .trapIsDefEq | .trapDiscr32 .. => .trapDiscr32 | .trapHostRpc .. => .trapHostRpc
  | .trapMetaM .. => .trapMetaM | .readRpcWord .. => .readRpcWord | .ret .. => .ret | .unreachable => .unreachable
def encodeFlatOpHeader (op : FlatOp) : PackedFlatOp :=
  match op with
  | .letLit dst _ _ => PackedFlatOp.pack FlatOpTag.letLit.toUInt8 0 dst 0 0 0 0
  | .primOp dst _ _ args => PackedFlatOp.pack FlatOpTag.primOp.toUInt8 0 dst args.size.toUInt16 0 0 0
  | .allocObj dst tag args => PackedFlatOp.pack FlatOpTag.allocObj.toUInt8 0 dst tag args.size.toUInt16 0 0
  | .reuseObj dst slot tag args => PackedFlatOp.pack FlatOpTag.reuseObj.toUInt8 0 dst slot tag args.size.toUInt32 0
  | .rcNoop src => PackedFlatOp.pack FlatOpTag.rcNoop.toUInt8 0 0 src 0 0 0
  | .callFn dst fnIdx args => PackedFlatOp.pack FlatOpTag.callFn.toUInt8 0 dst args.size.toUInt16 0 fnIdx 0
  | .applyDyn dst fnReg args => PackedFlatOp.pack FlatOpTag.applyDyn.toUInt8 0 dst fnReg args.size.toUInt16 0 0
  | .branchCases scrut off len defPc => PackedFlatOp.pack FlatOpTag.branchCases.toUInt8 0 scrut len.toUInt16 0 off defPc
  | .moveParallel off len tgt => PackedFlatOp.pack FlatOpTag.moveParallel.toUInt8 0 0 len.toUInt16 0 off tgt
  | .guardBranch _ failPc => PackedFlatOp.pack FlatOpTag.guardBranch.toUInt8 0 0 0 0 failPc 0
  | .trapWhnf dst e m => PackedFlatOp.pack FlatOpTag.trapWhnf.toUInt8 m.toUInt8 dst e 0 0 0
  | .trapIsDefEq dst l r m => PackedFlatOp.pack FlatOpTag.trapIsDefEq.toUInt8 m.toUInt8 dst l r 0 0
  | .trapDiscr32 dst e => PackedFlatOp.pack FlatOpTag.trapDiscr32.toUInt8 0 dst e 0 0 0
  | .trapHostRpc dst _ args => PackedFlatOp.pack FlatOpTag.trapHostRpc.toUInt8 0 dst args.size.toUInt16 0 0 0
  | .trapMetaM dst _ args => PackedFlatOp.pack FlatOpTag.trapMetaM.toUInt8 0 dst args.size.toUInt16 0 0 0
  | .readRpcWord dst i => PackedFlatOp.pack FlatOpTag.readRpcWord.toUInt8 0 dst i 0 0 0
  | .ret src => PackedFlatOp.pack FlatOpTag.ret.toUInt8 0 0 src 0 0 0
  | .unreachable => PackedFlatOp.pack FlatOpTag.unreachable.toUInt8 0 0 0 0 0 0
def decodeFixedOp? (p : PackedFlatOp) : Option FlatOp :=
  match FlatOpTag.ofUInt8? p.opcode with
  | some .rcNoop => some (.rcNoop p.a0)
  | some .trapWhnf => (TransparencyMode.ofUInt8? p.subOp).map fun m => .trapWhnf p.dst p.a0 m
  | some .trapIsDefEq => (TransparencyMode.ofUInt8? p.subOp).map fun m => .trapIsDefEq p.dst p.a0 p.a1 m
  | some .trapDiscr32 => some (.trapDiscr32 p.dst p.a0)
  | some .readRpcWord => some (.readRpcWord p.dst p.a0)
  | some .ret => some (.ret p.a0)
  | some .unreachable => some .unreachable
  | _ => none
structure BytecodeFn where
  name : String
  arity : UInt16
  numRegs : UInt16
  entryPc : UInt32
  codeLen : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq
structure CaseBranchEntry where
  tagOrLit : UInt64
  isLit : Bool := false
  bindsOff : UInt32 := 0
  bindsLen : UInt16 := 0
  targetPc : UInt32 := 0
  deriving Repr, DecidableEq, Inhabited, BEq
structure BytecodeModule where
  fns : Array BytecodeFn := #[]
  fnByName : List (String × UInt32) := []
  code : Array FlatOp := #[]
  caseTables : Array CaseBranchEntry := #[]
  bindRegs : Array UInt16 := #[]
  jpMoves : Array (UInt16 × UInt16) := #[]
  deriving Inhabited
private structure CompileState where
  fnName : String := ""
  code : Array FlatOp := #[]
  caseTables : Array CaseBranchEntry := #[]
  bindRegs : Array UInt16 := #[]
  jpMoves : Array (UInt16 × UInt16) := #[]
  regMap : List (Nat × UInt16) := []
  nextReg : Nat := 0
  nextJpToken : Nat := 0
  pendingJps : List (Nat × Array Nat) := []
  deriving Inhabited
private def toU16 (label : String) (n : Nat) : Except String UInt16 := if n < 65536 then .ok n.toUInt16 else .error s!"u16:{label}"
private def toU32 (label : String) (n : Nat) : Except String UInt32 := if n < 4294967296 then .ok n.toUInt32 else .error s!"u32:{label}"
private def internReg (st : CompileState) (v : VarId) : Except String (UInt16 × CompileState) :=
  match st.regMap.lookup v with
  | some r => .ok (r, st)
  | none => do let r ← toU16 s!"reg:{st.fnName}" st.nextReg; .ok (r, { st with regMap := (v, r) :: st.regMap, nextReg := st.nextReg + 1 })
private def internRegs (st : CompileState) : List VarId → Array UInt16 → Except String (Array UInt16 × CompileState)
  | [], acc => .ok (acc, st)
  | v :: rest, acc => do let (r, st') ← internReg st v; internRegs st' rest (acc.push r)
private def pushOp (st : CompileState) (op : FlatOp) : CompileState := { st with code := st.code.push op }
private def patchOpAt (st : CompileState) (pc : Nat) (op : FlatOp) : Except String CompileState :=
  if h : pc < st.code.size then .ok { st with code := st.code.set pc op h } else .error s!"patch_oob:{st.fnName}:{pc}"
private def patchMovesLoop (code : Array FlatOp) (pcs : Array Nat) (i : Nat) (tgt : UInt32) : Except String (Array FlatOp) :=
  if hi : i < pcs.size then
    let pc := pcs[i]
    if hpc : pc < code.size then match code[pc] with
      | .moveParallel off len _ => patchMovesLoop (code.set pc (.moveParallel off len tgt) hpc) pcs (i + 1) tgt
      | _ => .error s!"patch_not_move:{pc}"
    else .error s!"patch_oob:{pc}"
  else .ok code
termination_by pcs.size - i
private def renameGuard (st : CompileState) (g : LNIR0.GuardCond) : Except String (LNIR0.GuardCond × CompileState) := do
  let (_, st') ← internRegs st g.readVars #[]; .ok (g.renameVars (fun v => (st'.regMap.lookup v).map (·.toNat) |>.getD 0), st')
private def lowerIntrinsic (callee : String) (kind : VmYieldKind) (d : UInt16) (as : Array UInt16) : Except String FlatOp :=
  match kind with
  | .whnf => match as[0]? with | some e => .ok (.trapWhnf d e .default) | none => .error s!"arity:{callee}"
  | .isDefEq => match as[0]?, as[1]? with | some l, some r => .ok (.trapIsDefEq d l r .default) | _, _ => .error s!"arity:{callee}"
  | .discrMatch32 => match as[0]? with | some e => .ok (.trapDiscr32 d e) | none => .error s!"arity:{callee}"
  | .hostRpc => .ok (.trapHostRpc d .uint64DecideEq as) | .metaTrap op => .ok (.trapMetaM d op as)
  | .running | .haltOk | .haltErr _ => .error s!"bad_intrinsic:{callee}"
mutual
private def lowerCode (fnByName : List (String × UInt32)) (intrinsics : List (String × VmYieldKind))
    (jpEnv : List (Nat × Nat × Array UInt16 × Option UInt32)) (st : CompileState) (code : LNIR0.Code) : Except String CompileState :=
  match code with
  | .letLit dst ty lit k => do let (d, st) ← internReg st dst; lowerCode fnByName intrinsics jpEnv (pushOp st (.letLit d ty lit)) k
  | .letOp dst ty op args k => do
    let (as, st) ← internRegs st args #[]; let (d, st) ← internReg st dst; lowerCode fnByName intrinsics jpEnv (pushOp st (.primOp d ty op as)) k
  | .alloc dst tag objs scalars k => do
    let tg ← toU16 s!"alloc:{st.fnName}" tag; let (fs, st) ← internRegs st (objs ++ scalars.map (·.1)) #[]
    let (d, st) ← internReg st dst; lowerCode fnByName intrinsics jpEnv (pushOp st (.allocObj d tg fs)) k
  | .reuse dst slot tag objs scalars k => do
    let tg ← toU16 s!"reuse:{st.fnName}" tag; let (sr, st) ← internReg st slot; let (fs, st) ← internRegs st (objs ++ scalars.map (·.1)) #[]
    let (d, st) ← internReg st dst; lowerCode fnByName intrinsics jpEnv (pushOp st (.reuseObj d sr tg fs)) k
  | .rcInc src _ k | .rcDec src _ k => do let (s, st) ← internReg st src; lowerCode fnByName intrinsics jpEnv (pushOp st (.rcNoop s)) k
  | .call dst _ callee args k => do
    let (as, st) ← internRegs st args #[]; let (d, st) ← internReg st dst
    let op ← match intrinsics.lookup callee with
      | some kind => lowerIntrinsic callee kind d as
      | none => match fnByName.lookup callee with | some idx => .ok (.callFn d idx as) | none => .error s!"unresolved_callee:{callee}"
    lowerCode fnByName intrinsics jpEnv (pushOp st op) k
  | .cases scrut alts default? => do
    let (sr, st) ← internReg st scrut; let branchPc := st.code.size
    let (entries, st) ← lowerAlts fnByName intrinsics jpEnv (pushOp st (.branchCases sr 0 0 0)) alts #[]
    let defPc ← toU32 s!"case_def:{st.fnName}" st.code.size
    let st ← match default? with | some body => lowerCode fnByName intrinsics jpEnv st body | none => .ok (pushOp st .unreachable)
    let tOff ← toU32 s!"case_off:{st.fnName}" st.caseTables.size; let tLen ← toU32 s!"case_len:{st.fnName}" entries.size
    patchOpAt { st with caseTables := st.caseTables ++ entries } branchPc (.branchCases sr tOff tLen defPc)
  | .jp jpId params body k => do
    let (paramRegs, st) ← internRegs st (params.map (·.id)) #[]; let tok := st.nextJpToken; let st := { st with nextJpToken := tok + 1 }
    let st ← lowerCode fnByName intrinsics ((jpId, tok, paramRegs, none) :: jpEnv) st k
    let bodyPc ← toU32 s!"jp_pc:{st.fnName}" st.code.size
    let st ← lowerCode fnByName intrinsics ((jpId, tok, paramRegs, some bodyPc) :: jpEnv) st body
    let c' ← patchMovesLoop st.code ((st.pendingJps.lookup tok).getD #[]) 0 bodyPc
    .ok { st with code := c', pendingJps := st.pendingJps.filter (·.1 != tok) }
  | .jmp jpId args => do
    let some (tok, paramRegs, targetPc?) := jpEnv.lookup jpId | .error s!"unresolved_jp:{jpId}"
    if args.length != paramRegs.size then .error s!"jmp_arity:{jpId}"
    else do
      let (as, st) ← internRegs st args #[]; let off ← toU32 s!"jp_off:{st.fnName}" st.jpMoves.size
      let len ← toU32 s!"jp_len:{st.fnName}" paramRegs.size
      let st := { st with jpMoves := st.jpMoves ++ (paramRegs.mapIdx fun i r => (r, as.getD i 0)) }
      let jmpPc := st.code.size
      match targetPc? with
      | some pc => .ok (pushOp st (.moveParallel off len pc))
      | none =>
        let st1 := pushOp st (.moveParallel off len 0)
        let cur : Array Nat := (st1.pendingJps.lookup tok).getD #[]
        .ok { st1 with pendingJps := (tok, cur.push jmpPc) :: st1.pendingJps.filter (·.1 != tok) }
  | .guard cond fast refFallback => do
    let (rc, st) ← renameGuard st cond; let gPc := st.code.size
    let st ← lowerCode fnByName intrinsics jpEnv (pushOp st (.guardBranch rc 0)) fast
    let fPc ← toU32 s!"guard_fail:{st.fnName}" st.code.size
    let st ← patchOpAt st gPc (.guardBranch rc fPc); lowerCode fnByName intrinsics jpEnv st refFallback
  | .ret src => do let (s, st) ← internReg st src; .ok (pushOp st (.ret s))
  | .unreachable => .ok (pushOp st .unreachable)
private def lowerAlts (fnByName : List (String × UInt32)) (intrinsics : List (String × VmYieldKind))
    (jpEnv : List (Nat × Nat × Array UInt16 × Option UInt32)) (st : CompileState) (alts : List (LNIR0.Alt LNIR0.Code))
    (entries : Array CaseBranchEntry) : Except String (Array CaseBranchEntry × CompileState) :=
  match alts with
  | [] => .ok (entries, st)
  | .ctorAlt tag obs sbs body :: rest => do
    let targetPc ← toU32 s!"case_pc:{st.fnName}" st.code.size; let bindsOff ← toU32 s!"case_boff:{st.fnName}" st.bindRegs.size
    let (bs, st) ← internRegs st (obs ++ sbs.map (·.1)) #[]; let bindsLen ← toU16 s!"case_blen:{st.fnName}" bs.size
    let st ← lowerCode fnByName intrinsics jpEnv { st with bindRegs := st.bindRegs ++ bs } body
    lowerAlts fnByName intrinsics jpEnv st rest (entries.push { tagOrLit := tag.toUInt64, isLit := false, bindsOff, bindsLen, targetPc })
  | .litAlt lit body :: rest => do
    let targetPc ← toU32 s!"case_pc:{st.fnName}" st.code.size; let bindsOff ← toU32 s!"case_boff:{st.fnName}" st.bindRegs.size
    let tagOrLit : UInt64 := match lit with | .word ty bits => (ty.clamp bits).toNat.toUInt64 | .imm t => t.toUInt64 | .unit => 0
    let st ← lowerCode fnByName intrinsics jpEnv st body
    lowerAlts fnByName intrinsics jpEnv st rest (entries.push { tagOrLit, isLit := true, bindsOff, bindsLen := 0, targetPc })
end
private def buildFnIndex (idx : Nat) (acc : List (String × UInt32)) : List LNIR0.Decl → Except String (List (String × UInt32))
  | [] => .ok acc.reverse
  | d :: rest => if (acc.lookup d.name).isSome then .error s!"dup_decl:{d.name}"
    else do let u ← toU32 s!"fn:{d.name}" idx; buildFnIndex (idx + 1) ((d.name, u) :: acc) rest
private def allocParams (st : CompileState) : List LNIR0.Param → Except String CompileState
  | [] => .ok st
  | p :: rest => if (st.regMap.lookup p.id).isSome then .error s!"dup_param:{st.fnName}:{p.id}"
    else do let (_, st') ← internReg st p.id; allocParams st' rest
private def compileDecls (fnByName : List (String × UInt32)) (intrinsics : List (String × VmYieldKind)) :
    List LNIR0.Decl → Array BytecodeFn → CompileState → Except String (Array BytecodeFn × CompileState)
  | [], fns, st => .ok (fns, st)
  | d :: rest, fns, st => do
    let arity ← toU16 s!"arity:{d.name}" d.params.length; let entryPcNat := st.code.size; let entryPc ← toU32 s!"entry:{d.name}" entryPcNat
    let stFn ← allocParams { st with fnName := d.name, regMap := [], nextReg := 0, nextJpToken := 0, pendingJps := [] } d.params
    let stFn ← lowerCode fnByName intrinsics [] stFn d.body
    if !stFn.pendingJps.isEmpty then throw s!"unpatched_jps:{d.name}"
    let numRegs ← toU16 s!"regs:{d.name}" stFn.nextReg; let codeLen ← toU32 s!"len:{d.name}" (stFn.code.size - entryPcNat)
    compileDecls fnByName intrinsics rest (fns.push { name := d.name, arity, numRegs, entryPc, codeLen }) stFn
def compileLNIR0Module (m : LNIR0.Module) (intrinsicMap : List (String × VmYieldKind)) : Except String BytecodeModule := do
  let fnByName ← buildFnIndex 0 [] m.decls; let (fns, st) ← compileDecls fnByName intrinsicMap m.decls #[] {}
  .ok { fns, fnByName, code := st.code, caseTables := st.caseTables, bindRegs := st.bindRegs, jpMoves := st.jpMoves }
def ingestLeanDeclsToBytecode (decls : Array (Lean.Compiler.LCNF.Decl .impure)) (intrinsicMap : List (String × VmYieldKind)) : Except String BytecodeModule := do
  let mut extCallees : List (Lean.Name × LeanNative.IR.LCNFIngest.CalleeInfo) := []
  for d in decls do
    if let .extern extData := d.value then
      let sym := match Lean.getExternEntryFor extData `c with | some (.standard _ cName) => cName | _ => d.name.toString
      let keep := d.params.toList.map fun p => !(p.type.isVoid || p.type.isErased)
      let params := ((d.params.toList.zip keep).filterMap fun (p, k) => if k then some p.type else none).mapM LeanNative.IR.LCNFIngest.classifyImpureType? |>.toOption.getD []
      let retTy := (LeanNative.IR.LCNFIngest.returnTypeOfExpr? (d.params.size + 4) d.type).toOption.getD .obj
      extCallees := (d.name, { sym, keep, params, retTy, arity := d.params.size, isExtern := true, directExtern := true }) :: extCallees
  let mut lnDecls : List LNIR0.Decl := []
  for d in decls do match d.value with
    | .extern _ => pure ()
    | .code _ => match LeanNative.IR.LCNFIngest.lowerImpureDecl d (callees := extCallees) with
      | .ok lnDecl => lnDecls := lnDecls ++ [lnDecl] | .error err => throw s!"lcnf_lower:{d.name}:{err}"
  compileLNIR0Module { moduleName := "MetaGPU.LCNF", decls := lnDecls } intrinsicMap
private def witnessIntrinsics : List (String × VmYieldKind) := [("meta_whnf", .whnf), ("meta_rpc", .hostRpc)]
private def witnessTrapMod : LNIR0.Module :=
  { moduleName := "TrapWitness"
    decls := [{ name := "entry", params := [{ id := 10, name := "x", ty := .obj }], retTy := .obj, body := .call 11 .obj "meta_whnf" [10] (.call 12 .obj "meta_rpc" [11] (.ret 12)) }] }

private theorem packedFlatOp_extract (op sub : UInt8) (rd ra0 ra1 : UInt16) (rw0 rw1 : UInt32) :
    let p := PackedFlatOp.pack op sub rd ra0 ra1 rw0 rw1
    p.opcode = op ∧ p.subOp = sub ∧ p.dst = rd ∧ p.a0 = ra0 ∧ p.a1 = ra1 ∧ p.w0 = rw0 ∧ p.w1 = rw1 := by
  intro p
  have hlo : p.lo.toBitVec = BitVec.setWidth 64 op.toBitVec ||| (BitVec.setWidth 64 sub.toBitVec <<< 8) |||
      (BitVec.setWidth 64 rd.toBitVec <<< 16) ||| (BitVec.setWidth 64 ra0.toBitVec <<< 32) ||| (BitVec.setWidth 64 ra1.toBitVec <<< 48) := by
    simp [p, PackedFlatOp.pack, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, UInt16.toBitVec_toUInt64]
  have hhi : p.hi.toBitVec = BitVec.setWidth 64 rw0.toBitVec ||| (BitVec.setWidth 64 rw1.toBitVec <<< 32) := by
    simp [p, PackedFlatOp.pack, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64]
  have hm8 : ∀ i (hi : i < 8), (255#8 : BitVec 8)[i] = true := fun i hi => by have h : (255#8 : BitVec 8) = BitVec.allOnes 8 := rfl; rw [h]; exact BitVec.getElem_allOnes ..
  have hm16 : ∀ i (hi : i < 16), (65535#16 : BitVec 16)[i] = true := fun i hi => by have h : (65535#16 : BitVec 16) = BitVec.allOnes 16 := rfl; rw [h]; exact BitVec.getElem_allOnes ..
  have hm32 : ∀ i (hi : i < 32), (4294967295#32 : BitVec 32)[i] = true := fun i hi => by have h : (4294967295#32 : BitVec 32) = BitVec.allOnes 32 := rfl; rw [h]; exact BitVec.getElem_allOnes ..
  have hge8 : ∀ (x : UInt8) (k : Nat), 8 ≤ k → x.toBitVec.getLsbD k = false := fun x k hk => BitVec.getLsbD_of_ge _ _ hk
  have hge16 : ∀ (x : UInt16) (k : Nat), 16 ≤ k → x.toBitVec.getLsbD k = false := fun x k hk => BitVec.getLsbD_of_ge _ _ hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt8.toBitVec_inj.mp; ext i hi'; simp [PackedFlatOp.opcode, UInt64.toBitVec_toUInt8, hlo, hm8 i hi']
  · apply UInt8.toBitVec_inj.mp; ext i hi'; simp [PackedFlatOp.subOp, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, hlo, hm8 i hi', show 8 + i < 16 by omega, show 8 + i < 32 by omega, show 8 + i < 48 by omega, show 8 + i < 64 by omega, show ¬(8 + i < 8) by omega, BitVec.getLsbD_eq_getElem, hi']
  · apply UInt16.toBitVec_inj.mp; ext i hi'; simp [PackedFlatOp.dst, UInt64.toBitVec_toUInt16, UInt64.toBitVec_shiftRight, hlo, hm16 i hi', hge8 op (16 + i) (by omega), hge8 sub (16 + i - 8) (by omega), show 16 + i < 32 by omega, show 16 + i < 48 by omega, show 16 + i < 64 by omega, show ¬(16 + i < 16) by omega, BitVec.getLsbD_eq_getElem, hi']
  · apply UInt16.toBitVec_inj.mp; ext i hi'; simp [PackedFlatOp.a0, UInt64.toBitVec_toUInt16, UInt64.toBitVec_shiftRight, hlo, hm16 i hi', hge8 op (32 + i) (by omega), hge8 sub (32 + i - 8) (by omega), hge16 rd (32 + i - 16) (by omega), show 32 + i < 48 by omega, show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega, BitVec.getLsbD_eq_getElem, hi']
  · apply UInt16.toBitVec_inj.mp; ext i hi'; simp [PackedFlatOp.a1, UInt64.toBitVec_toUInt16, UInt64.toBitVec_shiftRight, hlo, hm16 i hi', hge8 op (48 + i) (by omega), hge8 sub (48 + i - 8) (by omega), hge16 rd (48 + i - 16) (by omega), hge16 ra0 (48 + i - 32) (by omega), show 48 + i < 64 by omega, show ¬(48 + i < 48) by omega, BitVec.getLsbD_eq_getElem, hi']
  · apply UInt32.toBitVec_inj.mp; ext i hi'; simp [PackedFlatOp.w0, UInt64.toBitVec_toUInt32, hhi, hm32 i hi']
  · apply UInt32.toBitVec_inj.mp; ext i hi'; simp [PackedFlatOp.w1, UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, hhi, show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega, BitVec.getLsbD_eq_getElem, hi']

theorem flatOpTag_and_packedFlatOp_roundtrip :
    (∀ t : FlatOpTag, FlatOpTag.ofUInt8? t.toUInt8 = some t) ∧
    FlatOpTag.ofUInt8? 18 = none ∧ FlatOpTag.ofUInt8? 255 = none ∧
    (∀ m : TransparencyMode, TransparencyMode.ofUInt8? m.toUInt8 = some m) ∧
    (∀ (op sub : UInt8) (dst a0 a1 : UInt16) (w0 w1 : UInt32),
      let p := PackedFlatOp.pack op sub dst a0 a1 w0 w1
      p.opcode = op ∧ p.subOp = sub ∧ p.dst = dst ∧ p.a0 = a0 ∧ p.a1 = a1 ∧ p.w0 = w0 ∧ p.w1 = w1) :=
  ⟨fun t => by cases t <;> rfl, rfl, rfl, fun m => by cases m <;> rfl, packedFlatOp_extract⟩

theorem flatOp_header_tag_and_fixed_decode_roundtrip (op : FlatOp) (rd ra0 ra1 : UInt16) (m : TransparencyMode) :
    FlatOpTag.ofUInt8? (encodeFlatOpHeader op).opcode = some op.tag ∧
    decodeFixedOp? (encodeFlatOpHeader (.rcNoop ra0)) = some (.rcNoop ra0) ∧
    decodeFixedOp? (encodeFlatOpHeader (.trapWhnf rd ra0 m)) = some (.trapWhnf rd ra0 m) ∧
    decodeFixedOp? (encodeFlatOpHeader (.trapIsDefEq rd ra0 ra1 m)) = some (.trapIsDefEq rd ra0 ra1 m) ∧
    decodeFixedOp? (encodeFlatOpHeader (.trapDiscr32 rd ra0)) = some (.trapDiscr32 rd ra0) ∧
    decodeFixedOp? (encodeFlatOpHeader (.readRpcWord rd ra0)) = some (.readRpcWord rd ra0) ∧
    decodeFixedOp? (encodeFlatOpHeader (.ret ra0)) = some (.ret ra0) ∧
    decodeFixedOp? (encodeFlatOpHeader .unreachable) = some .unreachable := by
  have hex := packedFlatOp_extract
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases op <;> simp [encodeFlatOpHeader, hex, FlatOp.tag, FlatOpTag.toUInt8, FlatOpTag.ofUInt8?]
  all_goals (try cases m) <;> simp [decodeFixedOp?, encodeFlatOpHeader, hex, FlatOpTag.toUInt8, FlatOpTag.ofUInt8?, TransparencyMode.toUInt8, TransparencyMode.ofUInt8?]

theorem compileLNIR0Module_trap_and_return_lowered :
    (match compileLNIR0Module witnessTrapMod witnessIntrinsics with
     | .ok bm => bm.fns.size == 1 && bm.code.size == 3 &&
       (match bm.code.toList with
        | [.trapWhnf 1 0 .default, .trapHostRpc 2 .uint64DecideEq rpcArgs, .ret 2] => rpcArgs.toList == [1]
        | _ => false)
     | .error _ => false) = true := by decide

theorem compileLNIR0Module_unknown_fn_or_invalid_jump_rejected :
    (compileLNIR0Module { moduleName := "BadCall", decls := [{ name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj, body := .call 1 .obj "missing" [0] (.ret 1) }] } witnessIntrinsics).isOk = false ∧
    (compileLNIR0Module { moduleName := "BadJp", decls := [{ name := "f", params := [], retTy := .obj, body := .jmp 99 [] }] } witnessIntrinsics).isOk = false := by decide
end LeanNative.GPU.Meta.IngestBytecode
