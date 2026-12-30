import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# Homogeneous Scalar `Array` Unboxing & Store-to-Load Forwarding (`LeanNative.Transform.UnboxScalarArray`)

Live Consumer 1 of `LeanNative.Semantics.RepIso`:
1. **Store-to-load scalar forwarding**: forwards `lean_native_rt_array_fget_borrowed` and
   `lean_native_rt_array_fget` at known constant indices of homogeneous `≤ 32`-bit boxed scalar
   arrays (`UInt8`, `UInt16`, `UInt32`, `Int8`, `Int16`, `Int32`, `Bool`) directly to
   `PrimOp.box s [rawVar]` (and strips balanced `rcInc`/`rcDec` on the forwarded immediate),
   so the following `UnboxScalarTuple` + `CopyForward` round fuses `unbox s (box s rawVar) → rawVar`
   and drops dead boxes. Also forwards `lean_native_rt_array_size` and
   `lean_native_rt_array_get_size` when the exact array length is known.
2. **Exclusive overwritten-store coalescing**: when an exclusive array handle (`rc == 1` from an
   earlier `mk_array`, `mk_empty_array_with_capacity`, `array_push`, or `array_fset`) already holds
   an immediate scalar at index `i`, and a linear chain of immediate `array_fset`s overwrites index
   `i` again before any other observation of the intermediate handle, drops the dead earlier store.
3. **Complete local non-escaping scalar `Array` elimination (`RepIso` data refinement)**: when a
   local scalar array (`mk_empty_array_with_capacity` + `array_push`* or `mk_array K (box s init)`)
   has all reads/sizes forwarded and ends at `.rcDec lastArr 1 k` with zero escaping uses, drops
   the entire heap allocation, pushes, stores, and final drop (`0` heap allocations, `0` calls).
-/

namespace LeanNative.Transform.UnboxScalarArray

open LeanNative.IR
open LeanNative.IR.LNIR0

/-- Maximum tracked element count for local non-escaping scalar array unboxing. -/
def maxElems : Nat := 64

/-- Maximum instruction lookahead for local array chain elimination and store coalescing. -/
def searchFuel : Nat := 128

/-- Closed set of `lean_native_rt_*` array symbols interpreted by `UnboxScalarArray`. -/
def arraySyms : List String :=
  [ "lean_native_rt_mk_empty_array_with_capacity"
  , "lean_native_rt_mk_array"
  , "lean_native_rt_array_push"
  , "lean_native_rt_array_fget_borrowed"
  , "lean_native_rt_array_fget"
  , "lean_native_rt_array_fset"
  , "lean_native_rt_array_size"
  , "lean_native_rt_array_get_size" ]

/-- Decision-recorded array call sites (allocation, read, size, and store). -/
def recordedSyms : List String :=
  [ "lean_native_rt_mk_empty_array_with_capacity"
  , "lean_native_rt_mk_array"
  , "lean_native_rt_array_fget_borrowed"
  , "lean_native_rt_array_fget"
  , "lean_native_rt_array_fset"
  , "lean_native_rt_array_size"
  , "lean_native_rt_array_get_size" ]

/-- True when no internal declaration in `decls` shadows an interpreted array runtime shim. -/
def shimsClear (decls : List Decl) : Bool :=
  !decls.any (fun d => arraySyms.contains d.name)

/-- Reason why an array call site was kept rather than rewritten or eliminated. -/
inductive Reason where
  | shadowed
  | badArgs
  | unknownSlot
  | arrayLive
  deriving Repr, DecidableEq, Inhabited

/-- Static facts known about a live SSA array variable `id`:
    - `exclusive`: `true` when `id` is guaranteed to hold an exclusive (`rc = 1`) array cell,
    - `len?`: exact element count when statically known,
    - `slots`: known in-bounds immediate scalar slots `(idx, s, rawVar)` (`s.bits ≤ 32`). -/
structure ArrInfo where
  id        : VarId
  exclusive : Bool
  len?      : Option Nat
  slots     : List (Nat × ScalarTy × VarId)
  deriving Repr, DecidableEq, Inhabited

/-- Environment threaded top-down through `Code`. -/
structure ArrEnv where
  imms          : List (VarId × Nat) := []
  boxes         : List (VarId × ScalarTy × VarId) := []
  forwardedImms : List VarId := []
  arrays        : List ArrInfo := []
  deriving Repr, DecidableEq, Inhabited

def lookupImmList? (imms : List (VarId × Nat)) (x : VarId) : Option Nat :=
  (imms.find? (·.1 == x)).map Prod.snd

def lookupBoxList? (boxes : List (VarId × ScalarTy × VarId)) (x : VarId) :
    Option (ScalarTy × VarId) :=
  (boxes.find? (fun (b, _, _) => b == x)).map (fun (_, s, src) => (s, src))

def eraseImms (imms : List (VarId × Nat)) (x : VarId) : List (VarId × Nat) :=
  imms.filter (·.1 != x)

def eraseBoxes (boxes : List (VarId × ScalarTy × VarId)) (x : VarId) :
    List (VarId × ScalarTy × VarId) :=
  boxes.filter (fun (b, _, src) => b != x && src != x)

def bindLitImms (imms : List (VarId × Nat)) (d : VarId) (ty : LNIRType) (lit : Lit) :
    List (VarId × Nat) :=
  let imms1 := eraseImms imms d
  match ty, lit with
  | .obj, .imm n => (d, n) :: imms1
  | _, _ => imms1

def bindOpBoxes (boxes : List (VarId × ScalarTy × VarId)) (d : VarId) (ty : LNIRType)
    (op : PrimOp) (args : List VarId) : List (VarId × ScalarTy × VarId) :=
  let boxes1 := eraseBoxes boxes d
  match ty, op, args with
  | .obj, .box s, [src] =>
    if s.bits ≤ 32 && d != src then (d, s, src) :: boxes1 else boxes1
  | _, _, _ => boxes1

def ArrEnv.erase (u : ArrEnv) (x : VarId) : ArrEnv :=
  { imms := eraseImms u.imms x
    boxes := eraseBoxes u.boxes x
    forwardedImms := u.forwardedImms.filter (· != x)
    arrays := (u.arrays.filter (·.id != x)).map fun a =>
      { a with slots := a.slots.filter (fun (_, _, v) => v != x) } }

def ArrEnv.clearArrays (u : ArrEnv) : ArrEnv :=
  { u with arrays := [] }

def ArrEnv.demoteExclusive (u : ArrEnv) : ArrEnv :=
  { u with arrays := u.arrays.map ({ · with exclusive := false }) }

def ArrEnv.dropArray (u : ArrEnv) (arr : VarId) : ArrEnv :=
  { u with arrays := u.arrays.filter (·.id != arr) }

def ArrEnv.bindArray (u : ArrEnv) (info : ArrInfo) : ArrEnv :=
  { u with arrays := info :: u.arrays.filter (·.id != info.id) }

def ArrEnv.lookupImm? (u : ArrEnv) (x : VarId) : Option Nat :=
  lookupImmList? u.imms x

def ArrEnv.lookupBox? (u : ArrEnv) (x : VarId) : Option (ScalarTy × VarId) :=
  lookupBoxList? u.boxes x

def ArrEnv.lookupArray? (u : ArrEnv) (arr : VarId) : Option ArrInfo :=
  u.arrays.find? (·.id == arr)

def ArrEnv.lookupLen? (u : ArrEnv) (arr : VarId) : Option Nat :=
  (u.lookupArray? arr).bind (·.len?)

def ArrEnv.lookupSlot? (u : ArrEnv) (arr : VarId) (idx : Nat) : Option (ScalarTy × VarId) := do
  let info ← u.lookupArray? arr
  let (_, s, raw) ← info.slots.find? (fun (i, _, _) => i == idx)
  some (s, raw)

def ArrEnv.hasExclusiveImmSlot (u : ArrEnv) (arr : VarId) (idx : Nat) : Bool :=
  match u.lookupArray? arr with
  | some info => info.exclusive && info.slots.any (fun (i, _, _) => i == idx)
  | none => false

/-- True when `op` inspects heap cell contents (`lookup?`), rather than only variable values or liveness. -/
def opReadsHeapCell : PrimOp → Bool
  | .projObj _ | .projScalar _ _ | .ctorTag | .isShared => true
  | _ => false

/-- Check whether a linear `array_fset` spine starting from `cur` (over known immediate slots
    `immSlots`) overwrites `targetIdx` within `fuel` steps without `cur` escaping. -/
def laterOverwrites (cur : VarId) (targetIdx : Nat) (immSlots : List Nat) :
    Nat → List (VarId × Nat) → List (VarId × ScalarTy × VarId) → Code → Bool
  | 0, _, _, _ => false
  | fuel + 1, imms, boxes, .letLit d ty lit rest =>
    if d == cur then false
    else laterOverwrites cur targetIdx immSlots fuel
      (bindLitImms imms d ty lit) (eraseBoxes boxes d) rest
  | fuel + 1, imms, boxes, .letOp d ty op args rest =>
    if d == cur || args.contains cur || opReadsHeapCell op then false
    else laterOverwrites cur targetIdx immSlots fuel
      (eraseImms imms d) (bindOpBoxes boxes d ty op args) rest
  | fuel + 1, imms, boxes, .call d .obj "lean_native_rt_array_fset" [aArg, idxArg, boxArg] rest =>
    if aArg != cur || d == cur || idxArg == cur || boxArg == cur || rest.usesVar cur then false
    else
      match lookupImmList? imms idxArg, lookupBoxList? boxes boxArg with
      | some j, some _ =>
        if !immSlots.contains j then false
        else if j == targetIdx then true
        else laterOverwrites d targetIdx immSlots fuel (eraseImms imms d) (eraseBoxes boxes d) rest
      | _, _ => false
  | _, _, _, _ => false

/-- Coalesce `dst := array_fset [origArr, targetIdx, _]` into `k'` when `dst` flows only into a
    linear `array_fset` spine over already-known immediate slots `immSlots` (preceded only by pure
    `letLit`/`letOp` bindings that neither touch `dst` nor rebind `origArr`) that overwrites
    `targetIdx`. -/
def coalesceOverwrite (dst origArr : VarId) (targetIdx : Nat) (immSlots : List Nat) :
    Nat → List (VarId × Nat) → List (VarId × ScalarTy × VarId) → Code → Option Code
  | 0, _, _, _ => none
  | fuel + 1, imms, boxes, .letLit d ty lit rest =>
    if d == dst || d == origArr then none
    else
      (.letLit d ty lit ·) <$> coalesceOverwrite dst origArr targetIdx immSlots fuel
        (bindLitImms imms d ty lit) (eraseBoxes boxes d) rest
  | fuel + 1, imms, boxes, .letOp d ty op args rest =>
    if d == dst || d == origArr || args.contains dst || opReadsHeapCell op then none
    else
      (.letOp d ty op args ·) <$> coalesceOverwrite dst origArr targetIdx immSlots fuel
        (eraseImms imms d) (bindOpBoxes boxes d ty op args) rest
  | fuel + 1, imms, boxes, .call d .obj "lean_native_rt_array_fset" [aArg, idxArg, boxArg] rest =>
    if aArg != dst || d == dst || d == origArr || idxArg == dst || boxArg == dst ||
        rest.usesVar dst then none
    else
      match lookupImmList? imms idxArg, lookupBoxList? boxes boxArg with
      | some j, some _ =>
        if immSlots.contains j &&
            (j == targetIdx ||
             laterOverwrites d targetIdx immSlots fuel (eraseImms imms d) (eraseBoxes boxes d) rest) then
          some (.call d .obj "lean_native_rt_array_fset" [origArr, idxArg, boxArg] rest)
        else none
      | _, _ => none
  | _, _, _, _ => none

/-- Eliminate a non-escaping local scalar array chain starting at `cur` (of current length `len`),
    consisting of pure `letLit`/`letOp` bindings, `array_push` of `≤ 32`-bit boxed scalars
    (`len < maxElems`), and in-bounds `array_fset` (`idx < len`) of `≤ 32`-bit boxed scalars,
    terminating in `.rcDec cur 1 rest` with `!rest.usesVar cur`. -/
def dropLocalChain (cur : VarId) (len : Nat) :
    Nat → List (VarId × Nat) → List (VarId × ScalarTy × VarId) → Code → Option Code
  | 0, _, _, _ => none
  | fuel + 1, imms, boxes, .letLit d ty lit rest =>
    if d == cur then none
    else
      (.letLit d ty lit ·) <$> dropLocalChain cur len fuel
        (bindLitImms imms d ty lit) (eraseBoxes boxes d) rest
  | fuel + 1, imms, boxes, .letOp d ty op args rest =>
    if d == cur || args.contains cur || opReadsHeapCell op then none
    else
      (.letOp d ty op args ·) <$> dropLocalChain cur len fuel
        (eraseImms imms d) (bindOpBoxes boxes d ty op args) rest
  | _ + 1, _, _, .rcDec y cnt rest =>
    if y == cur && cnt == 1 && !rest.usesVar cur then some rest else none
  | fuel + 1, imms, boxes, .call d .obj "lean_native_rt_array_push" [aArg, boxArg] rest =>
    if aArg != cur || d == cur || boxArg == cur || rest.usesVar cur || !(len < maxElems) then none
    else
      match lookupBoxList? boxes boxArg with
      | some _ => dropLocalChain d (len + 1) fuel (eraseImms imms d) (eraseBoxes boxes d) rest
      | none => none
  | fuel + 1, imms, boxes, .call d .obj "lean_native_rt_array_fset" [aArg, idxArg, boxArg] rest =>
    if aArg != cur || d == cur || idxArg == cur || boxArg == cur || rest.usesVar cur then none
    else
      match lookupImmList? imms idxArg, lookupBoxList? boxes boxArg with
      | some idx, some _ =>
        if idx < len then dropLocalChain d len fuel (eraseImms imms d) (eraseBoxes boxes d) rest
        else none
      | _, _ => none
  | _, _, _, _ => none

/-- Step Environment update after `.letLit dst ty lit`. -/
def stepLit (u : ArrEnv) (dst : VarId) (ty : LNIRType) (lit : Lit) : ArrEnv :=
  let u1 := u.erase dst
  match ty, lit with
  | .obj, .imm n => { u1 with imms := (dst, n) :: u1.imms }
  | _, _ => u1

/-- Step Environment update after `.letOp dst ty op args`. -/
def stepOp (u : ArrEnv) (dst : VarId) (ty : LNIRType) (op : PrimOp) (args : List VarId) : ArrEnv :=
  let u1 := u.erase dst
  match ty, op, args with
  | .obj, .box s, [src] =>
    if s.bits ≤ 32 && dst != src then { u1 with boxes := (dst, s, src) :: u1.boxes } else u1
  | _, _, _ => u1

/-- Step Environment update after forwarding `dst := box s [rawVar]`. -/
def stepForwardedBox (u : ArrEnv) (dst : VarId) (s : ScalarTy) (rawVar : VarId) : ArrEnv :=
  let u1 := u.erase dst
  let boxes' := if dst != rawVar then (dst, s, rawVar) :: u1.boxes else u1.boxes
  { u1 with boxes := boxes', forwardedImms := dst :: u1.forwardedImms }

/-- Step Environment update after forwarding `dst := Lit.imm len`. -/
def stepForwardedImm (u : ArrEnv) (dst : VarId) (len : Nat) : ArrEnv :=
  let u1 := u.erase dst
  { u1 with imms := (dst, len) :: u1.imms, forwardedImms := dst :: u1.forwardedImms }

/-- Classify a `.call dst ty fn args k` site once for both `rewrite` and `Decision.trace`:
    returns `(uNext, finish)` where `finish k'` produces `(code', decision?)` (`none` = unrecorded
    call, `some none` = recorded & applied, `some (some why)` = recorded & refused). -/
def classifyCall (u : ArrEnv) (dst : VarId) (ty : LNIRType) (fn : String) (args : List VarId) :
    ArrEnv × (Code → Code × Option (Option Reason)) :=
  if fn == "lean_native_rt_array_fget_borrowed" || fn == "lean_native_rt_array_fget" then
    let uRefused :=
      if fn == "lean_native_rt_array_fget_borrowed" then u.erase dst else (u.erase dst).clearArrays
    match ty, args with
    | .obj, [arr, idxVar] =>
      match u.lookupImm? idxVar with
      | some idx =>
        match u.lookupSlot? arr idx with
        | some (s, rawVar) =>
          (stepForwardedBox u dst s rawVar,
            fun k' => (.letOp dst .obj (.box s) [rawVar] k', some none))
        | none =>
          (uRefused, fun k' => (.call dst .obj fn [arr, idxVar] k', some (some .unknownSlot)))
      | none =>
        (uRefused, fun k' => (.call dst .obj fn [arr, idxVar] k', some (some .badArgs)))
    | _, _ =>
      ((u.erase dst).clearArrays, fun k' => (.call dst ty fn args k', some (some .badArgs)))
  else if fn == "lean_native_rt_array_size" then
    match ty, args with
    | .scalar .usize, [arr] =>
      match u.lookupLen? arr with
      | some len =>
        (u.erase dst,
          fun k' => (.letLit dst (.scalar .usize) (.word .usize (BitVec.ofNat 64 len)) k', some none))
      | none =>
        (u.erase dst, fun k' => (.call dst (.scalar .usize) fn [arr] k', some (some .unknownSlot)))
    | _, _ =>
      ((u.erase dst).clearArrays, fun k' => (.call dst ty fn args k', some (some .badArgs)))
  else if fn == "lean_native_rt_array_get_size" then
    match ty, args with
    | .obj, [arr] =>
      match u.lookupLen? arr with
      | some len =>
        (stepForwardedImm u dst len,
          fun k' => (.letLit dst .obj (.imm len) k', some none))
      | none =>
        (u.erase dst, fun k' => (.call dst .obj fn [arr] k', some (some .unknownSlot)))
    | _, _ =>
      ((u.erase dst).clearArrays, fun k' => (.call dst ty fn args k', some (some .badArgs)))
  else if fn == "lean_native_rt_mk_empty_array_with_capacity" then
    match ty, args with
    | .obj, [capVar] =>
      match u.lookupImm? capVar with
      | some _ =>
        let uNext := (u.erase dst).bindArray
          { id := dst, exclusive := true, len? := some 0, slots := [] }
        (uNext, fun k' =>
          match dropLocalChain dst 0 searchFuel uNext.imms uNext.boxes k' with
          | some kDrop => (kDrop, some none)
          | none => (.call dst .obj fn [capVar] k', some (some .arrayLive)))
      | none =>
        ((u.erase dst).clearArrays,
          fun k' => (.call dst .obj fn [capVar] k', some (some .badArgs)))
    | _, _ =>
      ((u.erase dst).clearArrays, fun k' => (.call dst ty fn args k', some (some .badArgs)))
  else if fn == "lean_native_rt_mk_array" then
    match ty, args with
    | .obj, [lenVar, initBox] =>
      match u.lookupImm? lenVar, u.lookupBox? initBox with
      | some len, some (s, rawVar) =>
        if len ≤ maxElems then
          let initSlots :=
            if dst == rawVar then [] else (List.range len).map (fun i => (i, s, rawVar))
          let uNext := (u.erase dst).bindArray
            { id := dst, exclusive := true, len? := some len, slots := initSlots }
          (uNext, fun k' =>
            match dropLocalChain dst len searchFuel uNext.imms uNext.boxes k' with
            | some kDrop => (kDrop, some none)
            | none => (.call dst .obj fn [lenVar, initBox] k', some (some .arrayLive)))
        else
          ((u.erase dst).clearArrays,
            fun k' => (.call dst .obj fn [lenVar, initBox] k', some (some .badArgs)))
      | _, _ =>
        ((u.erase dst).clearArrays,
          fun k' => (.call dst .obj fn [lenVar, initBox] k', some (some .badArgs)))
    | _, _ =>
      ((u.erase dst).clearArrays, fun k' => (.call dst ty fn args k', some (some .badArgs)))
  else if fn == "lean_native_rt_array_push" then
    match ty, args with
    | .obj, [arr, boxVar] =>
      match u.lookupArray? arr, u.lookupBox? boxVar with
      | some info, some (s, rawVar) =>
        match info.len? with
        | some len =>
          if info.exclusive && len < maxElems then
            let u1 := u.clearArrays.erase dst
            let kept := info.slots.filter (fun (_, _, v) => v != dst)
            let newSlots := if dst == rawVar then kept else (len, s, rawVar) :: kept
            let uNext := u1.bindArray
              { id := dst, exclusive := true, len? := some (len + 1), slots := newSlots }
            (uNext, fun k' => (.call dst .obj fn [arr, boxVar] k', none))
          else
            ((u.erase dst).clearArrays, fun k' => (.call dst .obj fn [arr, boxVar] k', none))
        | none =>
          ((u.erase dst).clearArrays, fun k' => (.call dst .obj fn [arr, boxVar] k', none))
      | _, _ =>
        ((u.erase dst).clearArrays, fun k' => (.call dst .obj fn [arr, boxVar] k', none))
    | _, _ =>
      ((u.erase dst).clearArrays, fun k' => (.call dst ty fn args k', none))
  else if fn == "lean_native_rt_array_fset" then
    match ty, args with
    | .obj, [arr, idxVar, boxVar] =>
      match u.lookupImm? idxVar, u.lookupBox? boxVar with
      | some idx, some (s, rawVar) =>
        let prev? := u.lookupArray? arr
        let prevLen? := prev?.bind (·.len?)
        let inBounds : Bool := (prevLen?.map (fun len => decide (idx < len))).getD true
        if inBounds then
          let canCoalesce := dst != arr && u.hasExclusiveImmSlot arr idx
          let prevSlots := (prev?.map (·.slots)).getD []
          let prevImmSlots := prevSlots.map (·.1)
          let u1 := u.clearArrays.erase dst
          let kept := prevSlots.filter (fun (j, _, v) => j != idx && v != dst)
          let newSlots := if dst == rawVar then kept else (idx, s, rawVar) :: kept
          let uNext := u1.bindArray
            { id := dst, exclusive := true, len? := prevLen?, slots := newSlots }
          (uNext, fun k' =>
            match if canCoalesce then
                coalesceOverwrite dst arr idx prevImmSlots searchFuel uNext.imms uNext.boxes k'
              else none with
            | some kCoal => (kCoal, some none)
            | none => (.call dst .obj fn [arr, idxVar, boxVar] k', some (some .arrayLive)))
        else
          ((u.erase dst).clearArrays,
            fun k' => (.call dst .obj fn [arr, idxVar, boxVar] k', some (some .badArgs)))
      | _, _ =>
        ((u.erase dst).clearArrays,
          fun k' => (.call dst .obj fn [arr, idxVar, boxVar] k', some (some .badArgs)))
    | _, _ =>
      ((u.erase dst).clearArrays, fun k' => (.call dst ty fn args k', some (some .badArgs)))
  else
    ((u.erase dst).clearArrays, fun k' => (.call dst ty fn args k', none))

mutual
def rewriteAlt (u : ArrEnv) : Alt Code → Alt Code
  | .ctorAlt tag ob sb body =>
    let u' := (ob ++ sb.map Prod.fst).foldl ArrEnv.erase u
    .ctorAlt tag ob sb (rewrite u' body)
  | .litAlt lit body =>
    .litAlt lit (rewrite u body)

def rewriteAlts (u : ArrEnv) : List (Alt Code) → List (Alt Code)
  | [] => []
  | a :: rest => rewriteAlt u a :: rewriteAlts u rest

def rewriteOpt (u : ArrEnv) : Option Code → Option Code
  | none => none
  | some c => some (rewrite u c)

def rewrite (u : ArrEnv) : Code → Code
  | .letLit dst ty lit k =>
    .letLit dst ty lit (rewrite (stepLit u dst ty lit) k)
  | .letOp dst ty op args k =>
    .letOp dst ty op args (rewrite (stepOp u dst ty op args) k)
  | .alloc dst tag objs scs k =>
    .alloc dst tag objs scs (rewrite (u.erase dst) k)
  | .reuse dst slot tag objs scs k =>
    .reuse dst slot tag objs scs (rewrite (u.erase dst).clearArrays k)
  | .rcInc src n k =>
    if u.forwardedImms.contains src then rewrite u k
    else .rcInc src n (rewrite u.demoteExclusive k)
  | .rcDec src n k =>
    if u.forwardedImms.contains src then rewrite u k
    else .rcDec src n (rewrite u.clearArrays k)
  | .call dst ty fn args k =>
    let c := classifyCall u dst ty fn args
    (c.2 (rewrite c.1 k)).1
  | .cases scrut alts def? =>
    .cases scrut (rewriteAlts u alts) (rewriteOpt u def?)
  | .jp j params body k =>
    let uBody := (params.foldl (fun acc p => acc.erase p.id) u).clearArrays
    .jp j params (rewrite uBody body) (rewrite u k)
  | .jmp j args => .jmp j args
  | .guard cond fast slow =>
    .guard cond (rewrite u fast) (rewrite u slow)
  | .ret src => .ret src
  | .unreachable => .unreachable
end

def runDecl (clear : Bool) (d : Decl) : Decl :=
  if clear then { d with body := rewrite {} d.body } else d

def runModule (m : Module) : Module :=
  let clear := shimsClear m.decls
  { m with decls := m.decls.map (runDecl clear) }

end LeanNative.Transform.UnboxScalarArray
