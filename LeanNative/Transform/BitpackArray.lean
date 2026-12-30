import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# Finite-Domain Bitset Packing (`LeanNative.Transform.BitpackArray`)

Live Consumer 2 of `LeanNative.Semantics.RepIso` (`RepIso.bitpackIso`):
Refines local non-escaping bounded finite-domain arrays (`Array Bool` and `Array` of `b`-bit
immediate tags `< 2^b` for `b ∈ {1, 2, 4}` with `1 ≤ n` and `n * b ≤ 64`) allocated via
`lean_native_rt_mk_array [len, init]` into a single unboxed `ScalarTy.i64` machine register
encoding `RepIso.bitpackEncode n b elems`:
- Supports **dynamic runtime `ScalarTy.usize` indices** (`lean_native_rt_array_uget_borrowed`,
  `lean_native_rt_array_uget`, `lean_native_rt_array_uset`) as well as constant immediate indices
  (`lean_native_rt_array_fget_borrowed`, `lean_native_rt_array_fget`, `lean_native_rt_array_fset`),
  plus `lean_native_rt_array_size` (`ScalarTy.usize`) and `lean_native_rt_array_get_size`.
- Supports **cyclic `.jp` / `.jmp` loops** carrying the active linear array as a loop-state
  parameter, lowering that join-point parameter from `LNIRType.obj` to `LNIRType.scalar .i64`.
- Eliminates 100% of heap allocations, array runtime calls, and reference-count increments/drops
  for the packed region.
-/

namespace LeanNative.Transform.BitpackArray

open LeanNative.IR
open LeanNative.IR.LNIR0

/-- Closed set of `lean_native_rt_*` symbols interpreted by `BitpackArray`. -/
def bitpackSyms : List String :=
  [ "lean_native_rt_mk_array"
  , "lean_native_rt_array_uget_borrowed"
  , "lean_native_rt_array_uget"
  , "lean_native_rt_array_uset"
  , "lean_native_rt_array_fget_borrowed"
  , "lean_native_rt_array_fget"
  , "lean_native_rt_array_fset"
  , "lean_native_rt_array_size"
  , "lean_native_rt_array_get_size" ]

/-- True when no internal declaration in `decls` shadows an interpreted runtime shim. -/
def shimsClear (decls : List Decl) : Bool :=
  !decls.any (fun d => bitpackSyms.contains d.name)

/-- Reason why a `lean_native_rt_mk_array` site was not bit-packed into a `ScalarTy.i64` word. -/
inductive Reason where
  | shadowed
  | badInit
  | domainTooWide
  | regionUnsupported
  deriving Repr, DecidableEq, Inhabited

/-- Compute `1 + max VarId` across parameters and code so generated temporaries never alias source bindings. -/
def maxList (xs : List VarId) : Nat :=
  xs.foldl Nat.max 0

mutual
def maxCodeAlt : Alt Code → Nat
  | .ctorAlt _ ob sb body => Nat.max (Nat.max (maxList ob) (maxList (sb.map Prod.fst))) (maxCode body)
  | .litAlt _ body => maxCode body

def maxCodeAlts : List (Alt Code) → Nat
  | [] => 0
  | a :: rest => Nat.max (maxCodeAlt a) (maxCodeAlts rest)

def maxCodeOpt : Option Code → Nat
  | none => 0
  | some c => maxCode c

def maxCode : Code → Nat
  | .letLit d _ _ k => Nat.max d (maxCode k)
  | .letOp d _ _ args k | .call d _ _ args k => Nat.max d (Nat.max (maxList args) (maxCode k))
  | .alloc d _ os ss k =>
    Nat.max d (Nat.max (maxList os) (Nat.max (maxList (ss.map Prod.fst)) (maxCode k)))
  | .reuse d s _ os ss k =>
    Nat.max d (Nat.max s (Nat.max (maxList os) (Nat.max (maxList (ss.map Prod.fst)) (maxCode k))))
  | .rcInc x _ k | .rcDec x _ k => Nat.max x (maxCode k)
  | .cases x alts def? => Nat.max x (Nat.max (maxCodeAlts alts) (maxCodeOpt def?))
  | .jp _ ps body k => Nat.max (maxList (ps.map (·.id))) (Nat.max (maxCode body) (maxCode k))
  | .jmp _ args => maxList args
  | .guard cond a b => Nat.max (maxList cond.readVars) (Nat.max (maxCode a) (maxCode b))
  | .ret x => x
  | .unreachable => 0
end

def freshStart (d : Decl) : VarId :=
  Nat.max (maxList (d.params.map (·.id))) (maxCode d.body) + 1

/-- Known immediate values (`VarId ↦ Nat`), constant scalar words (`≤ 32` bits), and known
    single-bit / masked `.i8` boxes. -/
structure PackOuterEnv where
  imms       : List (VarId × Nat) := []
  boolI8     : List VarId := []
  boxedBool  : List (VarId × VarId) := []
  constWords : List (VarId × ScalarTy × Nat) := []
  deriving Repr, DecidableEq, Inhabited

def PackOuterEnv.erase (u : PackOuterEnv) (x : VarId) : PackOuterEnv :=
  { imms := u.imms.filter (·.1 != x)
    boolI8 := u.boolI8.filter (· != x)
    boxedBool := u.boxedBool.filter (fun (b, src) => b != x && src != x)
    constWords := u.constWords.filter (·.1 != x) }

def PackOuterEnv.lookupImm? (u : PackOuterEnv) (x : VarId) : Option Nat :=
  (u.imms.find? (·.1 == x)).map Prod.snd

def PackOuterEnv.lookupBoxedBool? (u : PackOuterEnv) (x : VarId) : Option VarId :=
  (u.boxedBool.find? (·.1 == x)).map Prod.snd

def PackOuterEnv.lookupConstWord? (u : PackOuterEnv) (x : VarId) (s : ScalarTy) : Option Nat :=
  (u.constWords.find? (fun (y, s', _) => y == x && s' == s)).map (·.2.2)

def PackOuterEnv.isKnownImm (u : PackOuterEnv) (x : VarId) : Bool :=
  (u.lookupImm? x).isSome || (u.lookupBoxedBool? x).isSome

def PackOuterEnv.stepLit (u : PackOuterEnv) (d : VarId) (ty : LNIRType) (lit : Lit) : PackOuterEnv :=
  let u1 := u.erase d
  match ty, lit with
  | .obj, .imm n => { u1 with imms := (d, n) :: u1.imms }
  | .scalar s, .word s' bv =>
    if s == s' && s.bits ≤ 32 then
      let n := (s.clamp bv).toNat
      let u2 := { u1 with constWords := (d, s, n) :: u1.constWords }
      if s == .i8 && n < 2 then { u2 with boolI8 := d :: u2.boolI8 } else u2
    else u1
  | _, _ => u1

def PackOuterEnv.stepOp (u : PackOuterEnv) (d : VarId) (ty : LNIRType) (op : PrimOp)
    (args : List VarId) : PackOuterEnv :=
  let u1 := u.erase d
  match ty, op, args with
  | .scalar .i8, .zext .i1 .i8, [_] => { u1 with boolI8 := d :: u1.boolI8 }
  | .obj, .box s, [src] =>
    let u2 :=
      match u.lookupConstWord? src s with
      | some n => if s.bits ≤ 32 then { u1 with imms := (d, n) :: u1.imms } else u1
      | none => u1
    if s == .i8 && d != src && u1.boolI8.contains src then
      { u2 with boxedBool := (d, src) :: u2.boxedBool }
    else u2
  | _, _, _ => u1

/-- Shift exponent `log2(b)` for `b ∈ {1, 2, 4}` (`idx * b = idx <<< log2Bits b`). -/
def log2Bits (b : Nat) : BitVec 64 :=
  if b == 1 then 0#64 else if b == 2 then 1#64 else 2#64

/-- Emit pure `LNIR0` bit-extraction matching `RepIso.bitpackGet b packed idx.toNat` for dynamic
    `idxWord : ScalarTy.usize`, binding `dst : .obj` to `Val.imm lane` via `PrimOp.box .i8`. -/
def emitDynamicRead (b : Nat) (packed idxWord dst : VarId) (fresh : VarId) (k' : Code) :
    Code × VarId :=
  let tIdx := fresh
  let t0 := fresh + 1
  let t1 := fresh + 2
  let t2 := fresh + 3
  let t3 := fresh + 4
  let t4 := fresh + 5
  let t5 := fresh + 6
  let mask := BitVec.ofNat 64 (2 ^ b - 1)
  let code :=
    .letOp tIdx (.scalar .i64) (.zext .usize .i64) [idxWord] <|
    .letLit t0 (.scalar .i64) (.word .i64 (log2Bits b)) <|
    .letOp t1 (.scalar .i64) (.shl .i64) [tIdx, t0] <|
    .letOp t2 (.scalar .i64) (.lshr .i64) [packed, t1] <|
    .letLit t3 (.scalar .i64) (.word .i64 mask) <|
    .letOp t4 (.scalar .i64) (.band .i64) [t2, t3] <|
    .letOp t5 (.scalar .i8) (.trunc .i64 .i8) [t4] <|
    .letOp dst .obj (.box .i8) [t5] k'
  (code, fresh + 7)

/-- Emit pure `LNIR0` bit-extraction at constant offset `idx * b`. -/
def emitConstRead (b idx : Nat) (packed dst : VarId) (fresh : VarId) (k' : Code) :
    Code × VarId :=
  let t0 := fresh
  let t1 := fresh + 1
  let t2 := fresh + 2
  let t3 := fresh + 3
  let t4 := fresh + 4
  let mask := BitVec.ofNat 64 (2 ^ b - 1)
  let code :=
    .letLit t0 (.scalar .i64) (.word .i64 (BitVec.ofNat 64 (idx * b))) <|
    .letOp t1 (.scalar .i64) (.lshr .i64) [packed, t0] <|
    .letLit t2 (.scalar .i64) (.word .i64 mask) <|
    .letOp t3 (.scalar .i64) (.band .i64) [t1, t2] <|
    .letOp t4 (.scalar .i8) (.trunc .i64 .i8) [t3] <|
    .letOp dst .obj (.box .i8) [t4] k'
  (code, fresh + 5)

/-- Emit pure `LNIR0` bit-update matching `RepIso.bitpackSet b packed idx.toNat v` for dynamic
    `idxWord : ScalarTy.usize` and constant value `v < 2^b`. -/
def emitDynamicWriteImm (b : Nat) (packed idxWord : VarId) (v : Nat) (dst : VarId)
    (fresh : VarId) (k' : Code) : Code × VarId :=
  let tIdx := fresh
  let t0 := fresh + 1
  let t1 := fresh + 2
  let t2 := fresh + 3
  let t3 := fresh + 4
  let t4 := fresh + 5
  let t5 := fresh + 6
  let t6 := fresh + 7
  let t7 := fresh + 8
  let mask := BitVec.ofNat 64 (2 ^ b - 1)
  let code :=
    .letOp tIdx (.scalar .i64) (.zext .usize .i64) [idxWord] <|
    .letLit t0 (.scalar .i64) (.word .i64 (log2Bits b)) <|
    .letOp t1 (.scalar .i64) (.shl .i64) [tIdx, t0] <|
    .letLit t2 (.scalar .i64) (.word .i64 mask) <|
    .letOp t3 (.scalar .i64) (.shl .i64) [t2, t1] <|
    .letOp t4 (.scalar .i64) (.not .i64) [t3] <|
    .letOp t5 (.scalar .i64) (.band .i64) [packed, t4] <|
    .letLit t6 (.scalar .i64) (.word .i64 (BitVec.ofNat 64 v)) <|
    .letOp t7 (.scalar .i64) (.shl .i64) [t6, t1] <|
    .letOp dst (.scalar .i64) (.bor .i64) [t5, t7] k'
  (code, fresh + 9)

/-- Emit pure `LNIR0` bit-update matching `RepIso.bitpackSet b packed idx.toNat val` for dynamic
    `idxWord : ScalarTy.usize` and a 1-bit `rawBool : .i8` (`< 2`). -/
def emitDynamicWriteBool (b : Nat) (packed idxWord rawBool dst : VarId)
    (fresh : VarId) (k' : Code) : Code × VarId :=
  let tIdx := fresh
  let t0 := fresh + 1
  let t1 := fresh + 2
  let t2 := fresh + 3
  let t3 := fresh + 4
  let t4 := fresh + 5
  let t5 := fresh + 6
  let t6 := fresh + 7
  let t7 := fresh + 8
  let t8 := fresh + 9
  let t9 := fresh + 10
  let mask := BitVec.ofNat 64 (2 ^ b - 1)
  let code :=
    .letOp tIdx (.scalar .i64) (.zext .usize .i64) [idxWord] <|
    .letLit t0 (.scalar .i64) (.word .i64 (log2Bits b)) <|
    .letOp t1 (.scalar .i64) (.shl .i64) [tIdx, t0] <|
    .letLit t2 (.scalar .i64) (.word .i64 mask) <|
    .letOp t3 (.scalar .i64) (.shl .i64) [t2, t1] <|
    .letOp t4 (.scalar .i64) (.not .i64) [t3] <|
    .letOp t5 (.scalar .i64) (.band .i64) [packed, t4] <|
    .letOp t6 (.scalar .i64) (.zext .i8 .i64) [rawBool] <|
    .letLit t7 (.scalar .i64) (.word .i64 1#64) <|
    .letOp t8 (.scalar .i64) (.band .i64) [t6, t7] <|
    .letOp t9 (.scalar .i64) (.shl .i64) [t8, t1] <|
    .letOp dst (.scalar .i64) (.bor .i64) [t5, t9] k'
  (code, fresh + 11)

/-- SSA-unique constant-index bit-update for constant value `v < 2^b`. -/
def emitConstWriteImmSSA (b idx : Nat) (packed : VarId) (v : Nat) (dst : VarId)
    (fresh : VarId) (k' : Code) : Code × VarId :=
  let t0 := fresh
  let t1 := fresh + 1
  let t2 := fresh + 2
  let clearMask := ~~~(BitVec.ofNat 64 (2 ^ b - 1) <<< (idx * b))
  let setBits := BitVec.ofNat 64 v <<< (idx * b)
  let code :=
    .letLit t0 (.scalar .i64) (.word .i64 clearMask) <|
    .letOp t1 (.scalar .i64) (.band .i64) [packed, t0] <|
    .letLit t2 (.scalar .i64) (.word .i64 setBits) <|
    .letOp dst (.scalar .i64) (.bor .i64) [t1, t2] k'
  (code, fresh + 3)

/-- Exact SSA-unique constant-index bit-update for `rawBool : .i8` (`< 2`). -/
def emitConstWriteBool (b idx : Nat) (packed rawBool dst : VarId)
    (fresh : VarId) (k' : Code) : Code × VarId :=
  let t0 := fresh
  let t1 := fresh + 1
  let t2 := fresh + 2
  let t3 := fresh + 3
  let t4 := fresh + 4
  let t5 := fresh + 5
  let t6 := fresh + 6
  let clearMask := ~~~(BitVec.ofNat 64 (2 ^ b - 1) <<< (idx * b))
  let code :=
    .letLit t0 (.scalar .i64) (.word .i64 clearMask) <|
    .letOp t1 (.scalar .i64) (.band .i64) [packed, t0] <|
    .letOp t2 (.scalar .i64) (.zext .i8 .i64) [rawBool] <|
    .letLit t3 (.scalar .i64) (.word .i64 1#64) <|
    .letOp t4 (.scalar .i64) (.band .i64) [t2, t3] <|
    .letLit t5 (.scalar .i64) (.word .i64 (BitVec.ofNat 64 (idx * b))) <|
    .letOp t6 (.scalar .i64) (.shl .i64) [t4, t5] <|
    .letOp dst (.scalar .i64) (.bor .i64) [t1, t6] k'
  (code, fresh + 7)

/-! Check that `code` does NOT jump to any join point in `packedJps`. -/
mutual
def jumpsToAnyAlt (jps : List JoinPointId) : Alt Code → Bool
  | .ctorAlt _ _ _ body | .litAlt _ body => jumpsToAny jps body

def jumpsToAnyAlts (jps : List JoinPointId) : List (Alt Code) → Bool
  | [] => false
  | a :: rest => jumpsToAnyAlt jps a || jumpsToAnyAlts jps rest

def jumpsToAnyOpt (jps : List JoinPointId) : Option Code → Bool
  | none => false
  | some c => jumpsToAny jps c

def jumpsToAny (jps : List JoinPointId) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => jumpsToAny jps k
  | .cases _ alts def? => jumpsToAnyAlts jps alts || jumpsToAnyOpt jps def?
  | .jp j _ body k =>
    let jps' := jps.filter (· != j)
    jumpsToAny jps' body || jumpsToAny jps' k
  | .jmp j _ => jps.contains j
  | .guard _ a b => jumpsToAny jps a || jumpsToAny jps b
  | .ret _ | .unreachable => false
end

/-- Find the unique parameter index in a `.jp j params` where `k` passes `cur` in every `.jmp j args`. -/
def findUniqueArgIdx? (cur : VarId) (args : List VarId) : Option Nat :=
  let hits := args.zipIdx.filter (fun (a, _) => a == cur)
  match hits with
  | [(_, idx)] => some idx
  | _ => none

/-! Discover which parameter index (if any) of `.jp j params` receives `cur` from `k`. -/
mutual
def findJpSlotAlt? (j : JoinPointId) (cur : VarId) : Alt Code → Option Nat
  | .ctorAlt _ ob sb body =>
    if ob.contains cur || sb.any (·.1 == cur) then none else findJpSlot? j cur body
  | .litAlt _ body => findJpSlot? j cur body

def findJpSlotAlts? (j : JoinPointId) (cur : VarId) : List (Alt Code) → Option Nat
  | [] => none
  | a :: rest => (findJpSlotAlt? j cur a).orElse (fun _ => findJpSlotAlts? j cur rest)

def findJpSlotOpt? (j : JoinPointId) (cur : VarId) : Option Code → Option Nat
  | none => none
  | some c => findJpSlot? j cur c

def findJpSlot? (j : JoinPointId) (cur : VarId) : Code → Option Nat
  | .letLit d _ _ k | .letOp d _ _ _ k | .alloc d _ _ _ k | .reuse d _ _ _ _ k
  | .call d _ _ _ k => if d == cur then none else findJpSlot? j cur k
  | .rcInc _ _ k | .rcDec _ _ k => findJpSlot? j cur k
  | .cases _ alts def? =>
    (findJpSlotAlts? j cur alts).orElse (fun _ => findJpSlotOpt? j cur def?)
  | .jp j' ps body k =>
    if j' == j then none
    else
      let body? := if ps.any (·.id == cur) then none else findJpSlot? j cur body
      body?.orElse (fun _ => findJpSlot? j cur k)
  | .jmp j' args =>
    if j' == j then findUniqueArgIdx? cur args else none
  | .guard _ a b => (findJpSlot? j cur a).orElse (fun _ => findJpSlot? j cur b)
  | .ret _ | .unreachable => none
end

/-- Active join points whose `slotIdx`-th parameter has been lowered from `.obj` array to `.scalar .i64` packed word. -/
abbrev PackedJPs := List (JoinPointId × Nat)

/-! Lower a bounded finite-domain array region carrying linear array variable `cur` (`n` elements of `b` bits each). -/
mutual
def packAlt (n b : Nat) (cur : VarId) (u : PackOuterEnv) (jps : PackedJPs)
    (fwdImms : List VarId) (fresh : VarId) : Alt Code → Option (Alt Code × VarId)
  | .ctorAlt tag ob sb body =>
    if ob.contains cur || sb.any (·.1 == cur) then none
    else
      let binders := ob ++ sb.map Prod.fst
      let u' := binders.foldl PackOuterEnv.erase u
      let fwd' := fwdImms.filter (!binders.contains ·)
      match packRegion n b cur u' jps fwd' fresh body with
      | some (body', fresh') => some (.ctorAlt tag ob sb body', fresh')
      | none => none
  | .litAlt lit body =>
    match packRegion n b cur u jps fwdImms fresh body with
    | some (body', fresh') => some (.litAlt lit body', fresh')
    | none => none

def packAlts (n b : Nat) (cur : VarId) (u : PackOuterEnv) (jps : PackedJPs)
    (fwdImms : List VarId) (fresh : VarId) : List (Alt Code) → Option (List (Alt Code) × VarId)
  | [] => some ([], fresh)
  | a :: rest => do
    let (a', f1) ← packAlt n b cur u jps fwdImms fresh a
    let (rest', f2) ← packAlts n b cur u jps fwdImms f1 rest
    some (a' :: rest', f2)

def packOpt (n b : Nat) (cur : VarId) (u : PackOuterEnv) (jps : PackedJPs)
    (fwdImms : List VarId) (fresh : VarId) : Option Code → Option (Option Code × VarId)
  | none => some (none, fresh)
  | some c => do
    let (c', f1) ← packRegion n b cur u jps fwdImms fresh c
    some (some c', f1)

def packRegion (n b : Nat) (cur : VarId) (u : PackOuterEnv) (jps : PackedJPs)
    (fwdImms : List VarId) (fresh : VarId) : Code → Option (Code × VarId)
  | .letLit d ty lit k =>
    if d == cur then none
    else do
      let (k', f1) ← packRegion n b cur (u.stepLit d ty lit) jps (fwdImms.filter (· != d)) fresh k
      some (.letLit d ty lit k', f1)
  | .letOp d ty op args k =>
    if d == cur || args.contains cur || op == .isShared then none
    else do
      let (k', f1) ← packRegion n b cur (u.stepOp d ty op args) jps (fwdImms.filter (· != d)) fresh k
      some (.letOp d ty op args k', f1)
  | .alloc _ _ _ _ _ => none
  | .reuse _ _ _ _ _ _ => none
  | .rcInc src _ k =>
    if src != cur && (u.isKnownImm src || fwdImms.contains src) then
      packRegion n b cur u jps fwdImms fresh k
    else none
  | .rcDec src cnt k =>
    if src == cur then
      if cnt == 1 && !k.usesVar cur && !jumpsToAny (jps.map Prod.fst) k then
        some (k, fresh)
      else none
    else if u.isKnownImm src || fwdImms.contains src then
      packRegion n b cur u jps fwdImms fresh k
    else none
  | .call d ty fn args k =>
    if d == cur then none
    else if (fn == "lean_native_rt_array_uget_borrowed" || fn == "lean_native_rt_array_uget") then
      match ty, args with
      | .obj, [aArg, idxWord] =>
        if aArg == cur && idxWord != cur && d != idxWord then do
          let (k', f1) ← packRegion n b cur (u.erase d) jps (d :: fwdImms.filter (· != d)) (fresh + 7) k
          some (emitDynamicRead b cur idxWord d fresh k').1 |> Option.map (·, f1)
        else none
      | _, _ => none
    else if (fn == "lean_native_rt_array_fget_borrowed" || fn == "lean_native_rt_array_fget") then
      match ty, args with
      | .obj, [aArg, idxVar] =>
        if aArg == cur && idxVar != cur then
          match u.lookupImm? idxVar with
          | some idx =>
            if idx < n then do
              let (k', f1) ← packRegion n b cur (u.erase d) jps (d :: fwdImms.filter (· != d)) (fresh + 5) k
              some ((emitConstRead b idx cur d fresh k').1, f1)
            else none
          | none => none
        else none
      | _, _ => none
    else if fn == "lean_native_rt_array_size" then
      match ty, args with
      | .scalar .usize, [aArg] =>
        if aArg == cur then do
          let (k', f1) ← packRegion n b cur (u.erase d) jps (fwdImms.filter (· != d)) fresh k
          some (.letLit d (.scalar .usize) (.word .usize (BitVec.ofNat 64 n)) k', f1)
        else none
      | _, _ => none
    else if fn == "lean_native_rt_array_get_size" then
      match ty, args with
      | .obj, [aArg] =>
        if aArg == cur then do
          let u' := { u.erase d with imms := (d, n) :: (u.erase d).imms }
          let (k', f1) ← packRegion n b cur u' jps (d :: fwdImms.filter (· != d)) fresh k
          some (.letLit d .obj (.imm n) k', f1)
        else none
      | _, _ => none
    else if fn == "lean_native_rt_array_uset" then
      match ty, args with
      | .obj, [aArg, idxWord, valVar] =>
        if aArg == cur && idxWord != cur && valVar != cur && !k.usesVar cur then
          match u.lookupImm? valVar with
          | some v =>
            if v < 2 ^ b then do
              let (k', f1) ← packRegion n b d (u.erase d) jps (fwdImms.filter (· != d)) (fresh + 9) k
              some ((emitDynamicWriteImm b cur idxWord v d fresh k').1, f1)
            else none
          | none =>
            match u.lookupBoxedBool? valVar with
            | some rawBool => do
              let (k', f1) ← packRegion n b d (u.erase d) jps (fwdImms.filter (· != d)) (fresh + 11) k
              some ((emitDynamicWriteBool b cur idxWord rawBool d fresh k').1, f1)
            | none => none
        else none
      | _, _ => none
    else if fn == "lean_native_rt_array_fset" then
      match ty, args with
      | .obj, [aArg, idxVar, valVar] =>
        if aArg == cur && idxVar != cur && valVar != cur && !k.usesVar cur then
          match u.lookupImm? idxVar with
          | some idx =>
            if idx < n then
              match u.lookupImm? valVar with
              | some v =>
                if v < 2 ^ b then do
                  let (k', f1) ← packRegion n b d (u.erase d) jps (fwdImms.filter (· != d)) (fresh + 3) k
                  some ((emitConstWriteImmSSA b idx cur v d fresh k').1, f1)
                else none
              | none =>
                match u.lookupBoxedBool? valVar with
                | some rawBool => do
                  let (k', f1) ← packRegion n b d (u.erase d) jps (fwdImms.filter (· != d)) (fresh + 7) k
                  some ((emitConstWriteBool b idx cur rawBool d fresh k').1, f1)
                | none => none
            else none
          | none => none
        else none
      | _, _ => none
    else none
  | .cases scrut alts def? =>
    if scrut == cur then none
    else do
      let (alts', f1) ← packAlts n b cur u jps fwdImms fresh alts
      let (def', f2) ← packOpt n b cur u jps fwdImms f1 def?
      some (.cases scrut alts' def', f2)
  | .jp j params body k =>
    let jps1 := jps.filter (·.1 != j)
    match findJpSlot? j cur k with
    | some slotIdx =>
      match params[slotIdx]? with
      | some p =>
        if p.ty == .obj && (params.filter (·.id == p.id)).length == 1 &&
            (params.any (·.id == cur) || !body.usesVar cur) then
          let params' := params.set slotIdx { p with ty := .scalar .i64 }
          let jps' := (j, slotIdx) :: jps1
          let pIds := params.map (·.id)
          let uBody := pIds.foldl PackOuterEnv.erase u
          let fwdBody := fwdImms.filter (!pIds.contains ·)
          do
            let (body', f1) ← packRegion n b p.id uBody jps' fwdBody fresh body
            let (k', f2) ← packRegion n b cur u jps' fwdImms f1 k
            some (.jp j params' body' k', f2)
        else none
      | none => none
    | none =>
      if !body.usesVar cur && !jumpsToAny (jps1.map Prod.fst) body then do
        let (k', f1) ← packRegion n b cur u jps1 fwdImms fresh k
        some (.jp j params body k', f1)
      else none
  | .jmp j args =>
    match jps.find? (·.1 == j) with
    | some (_, slotIdx) =>
      if findUniqueArgIdx? cur args == some slotIdx then some (.jmp j args, fresh)
      else none
    | none => none
  | .guard _ _ _ | .ret _ | .unreachable => none
end

/-- Candidate bit widths tried in ascending order (`1`, `2`, `4` bits per slot). -/
def candidateWidths : List Nat := [1, 2, 4]

/-- Mask of the lowest `b` bits of a 64-bit word (`2^b - 1`). -/
private def initMask64 (b : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (2 ^ b - 1)

/-- Update `b`-bit lane `i` in `w` to `v % 2^b`. -/
private def initSet64 (b : Nat) (w : BitVec 64) (i v : Nat) : BitVec 64 :=
  let m := initMask64 b
  let clear := ~~~(m <<< (i * b))
  let field := ((BitVec.ofNat 64 v) &&& m) <<< (i * b)
  (w &&& clear) ||| field

/-- Pack a list of `b`-bit lanes `xs` into a 64-bit machine word (`xs[i]` at bit offset `i * b`). -/
private def encodeInitWord (b : Nat) (xs : List Nat) : BitVec 64 :=
  (List.range xs.length).foldl (fun acc i => initSet64 b acc i (xs.getD i 0)) 0#64

/-- Try packing `dst := mk_array [lenVar, initVar] k` across `b ∈ [1, 2, 4]`. -/
def tryWidths (n v0 : Nat) (dst : VarId) (u : PackOuterEnv) (fresh : VarId) (k : Code) :
    List Nat → Except Reason (Code × VarId)
  | [] =>
    if n * 1 > 64 || v0 ≥ 16 then .error .domainTooWide else .error .regionUnsupported
  | b :: bs =>
    if v0 < 2 ^ b && n * b ≤ 64 then
      let uInner := u.erase dst
      match packRegion n b dst uInner [] [] fresh k with
      | some (kPacked, fresh') =>
        let initWord := encodeInitWord b (List.replicate n v0)
        .ok (.letLit dst (.scalar .i64) (.word .i64 initWord) kPacked, fresh')
      | none =>
        match tryWidths n v0 dst u fresh k bs with
        | .ok res => .ok res
        | .error _ => .error .regionUnsupported
    else tryWidths n v0 dst u fresh k bs

/-- Evaluate one `mk_array` candidate site for both `rewrite` and `Decision.trace`. -/
def evalMkArraySite (u : PackOuterEnv) (dst : VarId) (ty : LNIRType) (args : List VarId)
    (fresh : VarId) (k : Code) : Except Reason (Code × VarId) :=
  match ty, args with
  | .obj, [lenVar, initVar] =>
    match u.lookupImm? lenVar, u.lookupImm? initVar with
    | some n, some v0 =>
      if 1 ≤ n then
        if n > 64 || v0 ≥ 16 then .error .domainTooWide
        else tryWidths n v0 dst u fresh k candidateWidths
      else .error .badInit
    | _, _ => .error .badInit
  | _, _ => .error .badInit

mutual
def rewriteAlt (u : PackOuterEnv) (fresh : VarId) : Alt Code → Alt Code × VarId
  | .ctorAlt tag ob sb body =>
    let u' := (ob ++ sb.map Prod.fst).foldl PackOuterEnv.erase u
    let (body', f1) := rewrite u' fresh body
    (.ctorAlt tag ob sb body', f1)
  | .litAlt lit body =>
    let (body', f1) := rewrite u fresh body
    (.litAlt lit body', f1)

def rewriteAlts (u : PackOuterEnv) (fresh : VarId) : List (Alt Code) → List (Alt Code) × VarId
  | [] => ([], fresh)
  | a :: rest =>
    let (a', f1) := rewriteAlt u fresh a
    let (rest', f2) := rewriteAlts u f1 rest
    (a' :: rest', f2)

def rewriteOpt (u : PackOuterEnv) (fresh : VarId) : Option Code → Option Code × VarId
  | none => (none, fresh)
  | some c =>
    let (c', f1) := rewrite u fresh c
    (some c', f1)

def rewrite (u : PackOuterEnv) (fresh : VarId) : Code → Code × VarId
  | .letLit d ty lit k =>
    let (k', f1) := rewrite (u.stepLit d ty lit) fresh k
    (.letLit d ty lit k', f1)
  | .letOp d ty op args k =>
    let (k', f1) := rewrite (u.stepOp d ty op args) fresh k
    (.letOp d ty op args k', f1)
  | .alloc d tag objs scs k =>
    let (k', f1) := rewrite (u.erase d) fresh k
    (.alloc d tag objs scs k', f1)
  | .reuse d slot tag objs scs k =>
    let (k', f1) := rewrite (u.erase d) fresh k
    (.reuse d slot tag objs scs k', f1)
  | .rcInc src cnt k =>
    let (k', f1) := rewrite u fresh k
    (.rcInc src cnt k', f1)
  | .rcDec src cnt k =>
    let (k', f1) := rewrite u fresh k
    (.rcDec src cnt k', f1)
  | .call dst ty fn args k =>
    if fn == "lean_native_rt_mk_array" then
      let (k', f1) := rewrite (u.erase dst) fresh k
      match evalMkArraySite u dst ty args f1 k' with
      | .ok (packedCode, f2) => (packedCode, f2)
      | .error _ => (.call dst ty fn args k', f1)
    else
      let (k', f1) := rewrite (u.erase dst) fresh k
      (.call dst ty fn args k', f1)
  | .cases scrut alts def? =>
    let (alts', f1) := rewriteAlts u fresh alts
    let (def', f2) := rewriteOpt u f1 def?
    (.cases scrut alts' def', f2)
  | .jp j params body k =>
    let uBody := (params.map (·.id)).foldl PackOuterEnv.erase u
    let (body', f1) := rewrite uBody fresh body
    let (k', f2) := rewrite u f1 k
    (.jp j params body' k', f2)
  | .jmp j args => (.jmp j args, fresh)
  | .guard cond fast slow =>
    let (fast', f1) := rewrite u fresh fast
    let (slow', f2) := rewrite u f1 slow
    (.guard cond fast' slow', f2)
  | .ret src => (.ret src, fresh)
  | .unreachable => (.unreachable, fresh)
end

def runDecl (clear : Bool) (d : Decl) : Decl :=
  if clear then { d with body := (rewrite {} (freshStart d) d.body).1 } else d

def runModule (m : Module) : Module :=
  let clear := shimsClear m.decls
  { m with decls := m.decls.map (runDecl clear) }

end LeanNative.Transform.BitpackArray
