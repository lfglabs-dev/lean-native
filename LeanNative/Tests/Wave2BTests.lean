import LeanNative
import LeanNative.Transform.InlineGuard
import LeanNative.Transform.FoldScalarInit
import LeanNative.Transform.ScalarJoinArgs
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole
import LeanNative.Backend.VeIRValidator
import LeanNative.Driver.BuildExe
import LeanNative.Driver.Optimize
import LeanNative.Semantics.HeapAndPrim

/-!
# Wave 2B Executable Regression Suite (`LeanNative.Tests.Wave2BTests`)

Exercises at compile time via `#guard`:
1. Default passes including `InlineCases`, `CopyForward`, `FoldScalarInit`, `ScalarJoinArgs`,
   `UnboxScalarTuple`,
   `PerceusReuse` and `WordPeephole`,
   including adversarial regression pins for `.reuse` alias invalidation, self-shadowing bindings,
   `.isShared` borrow-cancellation exclusion, and type-checked `.obj`-only `.reuse` fusion.
2. `VeIRValidator` explicit `VeIRWord` (`.poison` vs `.bits`) leaf `LLVMFn` evaluation (positive algebraic XOR
   equivalence, overshift-poison detection, and poison-operand shift propagation).
3. `BuildExe.stripOverriddenCDefs` C definition body stripping (preventing intra-TU C inlining and
   macOS duplicate symbols) and fail-closed `--lto` validation.
4. Offline `Optimize` fail-closed `<1 ms` `FastCheck` filter, call-expanding Stage-1 `@[csimp]` pure-Lean
   renderer, Stage-2/3 `private theorem` certificate renderer, and fail-closed `parseBenchStdout`.
-/

namespace LeanNative.Tests.Wave2B

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.VeIRValidator
open LeanNative.Driver
open LeanNative.Driver.BuildExe
open LeanNative.Driver.Optimize

-- 1. Pass 1 (`InlineCases`): inlines `leaf_inc`, folds `cases`-of-`ctor` tag 1,
--    and NEVER folds stale `cases` after in-place `.reuse` of an uncounted `copy` alias!
def leafIncDecl : Decl := {
  name := "leaf_inc"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letLit 1 (.scalar .i64) (.word .i64 0#64)
      (.letOp 2 (.scalar .i64) (.add .i64) [0, 1]
        (.ret 2))
}

def callerBoxCasesDecl : Decl := {
  name := "caller_box_cases"
  params := [{ id := 0, name := "a", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .call 1 (.scalar .i64) "leaf_inc" [0]
      (.alloc 2 1 [] [(1, .i64)]
        (.cases 2
          [ .ctorAlt 0 [] [(3, .i64)] (.ret 3)
          , .ctorAlt 1 [] [(4, .i64)] (.rcDec 2 1 (.ret 4)) ]
          none))
}

def sampleMod : Module := {
  moduleName := "Wave2BSample"
  decls := [leafIncDecl, callerBoxCasesDecl]
}

#guard
  let m1 := InlineCases.runModule sampleMod
  match m1.findDecl? "caller_box_cases" with
  | some d => d.body.isCallFree
  | none => false

-- The pipeline checks the result of `InlineCases` and keeps a module that fails the check as it is.
-- `keepsCall` is false if `InlineCases` runs without the check: alone it inlines the call in each module.
def keepsCall (m : Module) : Bool :=
  let calls (m' : Module) := (m'.findDecl? "caller_box_cases").any (!·.body.isCallFree)
  calls m && !calls (InlineCases.runModule m) && calls (Transform.optimizeModuleCore m)

#guard !keepsCall sampleMod && InlineGuard.inlineForwardOK sampleMod
-- a double name
#guard keepsCall { sampleMod with decls := sampleMod.decls ++ [leafIncDecl] }
-- a parameter whose type is not the one of the argument
#guard keepsCall { sampleMod with decls :=
  [{ leafIncDecl with params := [{ id := 0, name := "x", ty := .scalar .i32 }] }, callerBoxCasesDecl] }
-- `reuse` before inlining
#guard keepsCall { sampleMod with decls := sampleMod.decls ++
  [{ name := "reuser", params := [{ id := 0, name := "x", ty := .obj }], retTy := .obj,
     body := .reuse 1 0 0 [] [] (.ret 1) }] }

-- Regression pin (Grok P0): `alloc y; copy x := y; reuse z x ...; cases y` must NOT fold `cases y` to `y`'s pre-reuse payload!
def aliasReuseCasesCode : Code :=
  .letLit 0 (.scalar .i64) (.word .i64 42#64)
    (.letLit 1 (.scalar .i64) (.word .i64 99#64)
      (.alloc 2 0 [] [(0, .i64)]
        (.letOp 3 .obj .copy [2]
          (.reuse 4 3 0 [] [(1, .i64)]
            (.cases 2 [ .ctorAlt 0 [] [(5, .i64)] (.ret 5) ] none)))))

#guard Code.exactEq (InlineCases.foldCasesCode [] aliasReuseCasesCode) aliasReuseCasesCode

-- 2. Pass 2 (`UnboxScalarTuple`): immediate `.i32` `box`->`unbox`, 64-bit `HeapObj` `alloc`->`projScalar 0`->`rcDec`,
--    and byte-offset `projScalar` on mixed tuples!
def boxUnboxI32Decl : Decl := {
  name := "box_unbox_roundtrip_i32"
  params := [{ id := 0, name := "x", ty := .scalar .i32 }]
  retTy := .scalar .i32
  body :=
    .letOp 1 .obj (.box .i32) [0]
      (.letOp 2 (.scalar .i32) (.unbox .i32) [1]
        (.ret 2))
}

#guard
  let d' := UnboxScalarTuple.runDecl boxUnboxI32Decl
  Code.exactEq d'.body (.letOp 2 (.scalar .i32) .copy [0] (.ret 2))

def boxUnboxI64Decl : Decl := {
  name := "box_unbox_roundtrip_i64"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .alloc 1 0 [] [(0, .i64)]
      (.letOp 2 (.scalar .i64) (.projScalar 0 .i64) [1]
        (.rcDec 1 1 (.ret 2)))
}

#guard
  let d' := UnboxScalarTuple.runDecl boxUnboxI64Decl
  Code.exactEq d'.body (.letOp 2 (.scalar .i64) .copy [0] (.ret 2))

def mixedTupleProjDecl : Decl := {
  name := "mixed_tuple_byte_offset"
  params := [
    { id := 0, name := "o", ty := .obj },
    { id := 1, name := "b", ty := .scalar .i8 },
    { id := 2, name := "w", ty := .scalar .i64 }
  ]
  retTy := .scalar .i64
  body :=
    .alloc 3 0 [0] [(1, .i8), (2, .i64)]
      (.letOp 4 (.scalar .i64) (.projScalar 9 .i64) [3]
        (.rcDec 3 1 (.ret 4)))
}

#guard
  let d' := UnboxScalarTuple.runDecl mixedTupleProjDecl
  Code.exactEq d'.body (.letOp 4 (.scalar .i64) .copy [2] (.rcDec 0 1 (.ret 4)))

-- 3. Pass 3 (`PerceusReuse`): cancels read-only RC borrow pair, blocks borrow cancel across `.isShared`,
--    fuses `rcDec 1 + alloc` on slots known to hold a layout-compatible heap constructor cell (`CellHint`).
def borrowAcrossIsSharedCode : Code :=
  .rcInc 0 1
    (.letOp 1 (.scalar .i8) .isShared [0]
      (.rcDec 0 1
        (.ret 1)))

#guard Code.exactEq (PerceusReuse.perceusCode [0] borrowAcrossIsSharedCode) borrowAcrossIsSharedCode

def borrowAndReuseCode : Code :=
  .rcInc 0 1
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 0 1
        (.rcDec 2 1
          (.alloc 3 0 [] [(1, .i64)]
            (.ret 3)))))

#guard
  let c' := PerceusReuse.perceusCode [0, 2] borrowAndReuseCode
  Code.exactEq c'
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.reuse 3 2 0 [] [(1, .i64)]
        (.ret 3)))

-- Slot `2` is not known to be a box (`boxes = [0]`), so it must NOT fuse into `.reuse`.
#guard
  let cScalar := PerceusReuse.perceusCode [0] borrowAndReuseCode
  Code.exactEq cScalar
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 2 1
        (.alloc 3 0 [] [(1, .i64)]
          (.ret 3))))

-- Moving the drop of a box to the next box allocation (`SinkBoxDrop`), then fusing.
/-- `mid` stands between the drop of `x0` and an allocation of shape `objs`, `scs`. -/
def unboxThen (off : Nat) (ty : ScalarTy) (mid : Code → Code) (objs : List VarId)
    (scs : List (VarId × ScalarTy)) : Module :=
  { moduleName := "box", decls := [{
      name := "f", params := [{ id := 0, ty := .obj }, { id := 9, ty := .obj }], retTy := .obj
      body := .letOp 1 (.scalar ty) (.projScalar off ty) [0] <| .rcDec 0 1 <|
        mid (.alloc 3 0 objs scs (.ret 3)) }] }

def addOne (k : Code) : Code :=
  .letLit 4 (.scalar .i64) (.word .i64 1) (.letOp 2 (.scalar .i64) (.add .i64) [1, 4] k)

def bodyIs (m : Module) (c : Code) : Bool := m.decls.all fun d => Code.exactEq d.body c

def unchanged (m : Module) : Bool :=
  (PerceusReuse.runModule m).decls.zip m.decls |>.all fun (a, b) => Code.exactEq a.body b.body

-- `box (unbox x + 1)` writes into the cell of `x`.
#guard bodyIs (PerceusReuse.runModule (unboxThen 0 .i64 addOne [] [(2, .i64)]))
  (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
    (addOne (.reuse 3 0 0 [] [(2, .i64)] (.ret 3))))
-- Not after a read elsewhere in the cell, or of another width: the cell's size is not known.
#guard unchanged (unboxThen 8 .i64 addOne [] [(2, .i64)])
#guard unchanged (unboxThen 0 .i32 addOne [] [(2, .i64)])
-- Not for an allocation of another size.
#guard unchanged (unboxThen 0 .i64 addOne [] [(2, .i32)])
#guard unchanged (unboxThen 0 .i64 addOne [] [(2, .i64), (4, .i64)])
#guard unchanged (unboxThen 0 .i64 addOne [9] [(2, .i64)])
-- Not over a reference-count test, a call, or a new binding of the slot.
#guard unchanged (unboxThen 0 .i64 (fun k => .letOp 5 (.scalar .i8) .isShared [9] (addOne k)) [] [(2, .i64)])
#guard unchanged (unboxThen 0 .i64 (fun k => addOne (.call 5 .obj "g" [9] k)) [] [(2, .i64)])
#guard unchanged (unboxThen 0 .i64 (fun k => .letLit 0 .obj (.word .i64 0) (addOne k)) [] [(2, .i64)])
#guard unchanged (unboxThen 0 .i64 (fun k => .letOp 0 (.scalar .i64) (.add .i64) [1, 1] (addOne k)) [] [(2, .i64)])
-- A new binding forgets the read: this `x0` is not the box that was read.
#guard Code.exactEq
  (PerceusReuse.perceusCode [0] (.letLit 0 .obj (.word .i64 0) (.rcDec 0 1 (.alloc 3 0 [] [(1, .i64)] (.ret 3)))))
  (.letLit 0 .obj (.word .i64 0) (.rcDec 0 1 (.alloc 3 0 [] [(1, .i64)] (.ret 3))))

-- The list of known boxes stays short, also when one box is read again and again.
#guard (List.range 100).foldl (fun bs i => SinkBoxDrop.noteOp bs (10 + i) (.projScalar 0 .i64) [0]) [] == [0]
#guard ((List.range 100).foldl (fun bs i => SinkBoxDrop.noteAlloc bs i [] [(200, .i64)]) []).length == SinkBoxDrop.maxBoxes
#guard ((List.range 100).foldl (fun bs i => SinkBoxDrop.noteOp bs (100 + i) (.projScalar 0 .i64) [i]) []).length == SinkBoxDrop.maxBoxes

-- 4. Pass 4 (`WordPeephole`): folds `x * 8 -> x <<< 3`, and NEVER folds self-shadowed `v0 := bxor v0 v1; v2 := bxor v0 v1`!
def mul8PeepholeDecl : Decl := {
  name := "mul8_kernel"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letLit 1 (.scalar .i64) (.word .i64 8#64)
      (.letOp 2 (.scalar .i64) (.mul .i64) [0, 1]
        (.ret 2))
}

#guard
  let dOpt := WordPeephole.runDecl mul8PeepholeDecl
  let fc := fastCheckDeclPair mul8PeepholeDecl dOpt
  fc.passed && fc.samplesTested > 0 && !Decl.exactEq mul8PeepholeDecl dOpt

def selfShadowXorDecl : Decl := {
  name := "self_shadow_xor"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }, { id := 1, name := "y", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letOp 0 (.scalar .i64) (.bxor .i64) [0, 1]
      (.letOp 2 (.scalar .i64) (.bxor .i64) [0, 1]
        (.ret 2))
}

#guard
  let dOpt := WordPeephole.runDecl selfShadowXorDecl
  let fc := fastCheckDeclPair selfShadowXorDecl dOpt
  fc.passed && fc.samplesTested > 0 && Code.exactEq dOpt.body selfShadowXorDecl.body

-- Opt-in ClosureUnbox: PAP arity includes both fixed arguments. Exercise the ordered set chain
-- and the escape, shadow, linkage, type, and saturation barriers.
private def papTarget : Decl := {
  name := "local", retTy := .obj, body := .ret 2
  params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i32 }, { id := 2, ty := .obj }] }

private def papCaller (idx : BitVec 64 := 1) (after : Code := .ret 11)
    (arity : BitVec 64 := 3) (f : VarId := 6) : Decl := {
  name := "caller", params := papTarget.params, retTy := .obj
  body := .letOp 3 .obj (.fnAddr "local") [] <|
    .letLit 4 (.scalar .i32) (.word .i32 arity) <|
    .letLit 5 (.scalar .i32) (.word .i32 2) <|
    .call 6 .obj "lean_native_rt_alloc_closure" [3,4,5] <|
    .letLit 7 (.scalar .i32) (.word .i32 0) <|
    .call 8 .unit "lean_native_rt_closure_set" [6,7,0] <|
    .letLit 9 (.scalar .i32) (.word .i32 idx) <|
    .call 10 .unit "lean_native_rt_closure_set" [6,9,1] <|
    .call 11 .obj "lean_native_rt_apply_1" [f,2] after }

private def papMod (d : Decl) (target : Decl := papTarget) : Module :=
  { moduleName := "pap", decls := [d, target] }

private def refused (m : Module) : Bool :=
  (ClosureUnbox.runModule m).decls == m.decls

#guard (ClosureUnbox.runModule (papMod (papCaller 1))).decls.head!.body.exactEq
  (.call 11 .obj "local" [0,1,2] (.ret 11))
#guard refused (papMod (papCaller 0))
#guard refused (papMod (papCaller 1 (.ret 6)))
#guard refused (papMod (papCaller 1 (.letOp 12 (.scalar .i8) .isShared [6] (.ret 11))))
#guard refused (papMod (papCaller 1 (.ret 11) 2))
#guard refused (papMod (papCaller 1 (.ret 11) 3 2))
#guard refused (papMod (papCaller 1) { papTarget with recursive := true })
#guard refused { papMod (papCaller 1) with externSigs := [("local", [], .obj)] }
#guard refused { papMod (papCaller 1) with decls := [papCaller 1] }
#guard refused (papMod { papCaller 1 with params := [{ id := 0, ty := .obj }] ++ papTarget.params.tail })

namespace ScalarInit

-- A nonzero constructor tag and mixed widths exercise byte offsets independently
-- of the benchmark. The dead offset and unit bindings must survive the fold.
private def zeros (k : Code) (v : BitVec 64 := 0) : Code :=
  .letLit 2 (.scalar .i64) (.word .i64 v) <| .letLit 3 (.scalar .i8) (.word .i8 0) k

private def fixture (k : Code) (v : BitVec 64 := 0) : Module :=
  { moduleName := "MixedRecord", decls := [{
      name := "readRecord", retTy := .scalar .i64
      params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i8 }]
      body := zeros (.alloc 4 7 [] [(2,.i64), (3,.i8)] k) v }] }

private def first (k : Code) (src : VarId := 0) : Code :=
  .letLit 5 (.scalar .i32) (.word .i32 0) <|
    .call 6 .unit "lean_native_rt_ctor_set_uint64" [4,5,src] k

private def second (k : Code) (off : BitVec 64 := 8)
    (fn : String := "lean_native_rt_ctor_set_uint8") (r : VarId := 8) (src : VarId := 1) : Code :=
  .letLit 7 (.scalar .i32) (.word .i32 off) <| .call r .unit fn [4,7,src] k

private def reads (k : Code) : Code :=
  .letOp 9 (.scalar .i8) (.projScalar 8 .i8) [4] <|
    .letOp 10 (.scalar .i64) (.projScalar 0 .i64) [4] k

private def consume := reads (.rcDec 4 1 (.ret 10))

private def bindings (k : Code) : Code :=
  .letLit 5 (.scalar .i32) (.word .i32 0) <| .letLit 6 .unit .unit <|
    .letLit 7 (.scalar .i32) (.word .i32 8) <| .letLit 8 .unit .unit k

#guard
  let m := fixture (first (second consume))
  (FoldScalarInit.runModule m).decls.head!.body.exactEq
    (zeros (.alloc 4 7 [] [(0,.i64), (1,.i8)] (bindings consume))) &&
  (optimizeModuleCore m).decls.head!.body.exactEq (zeros (bindings (.ret 0)))

-- A single narrow slot supplied by a local scalar rather than a parameter.
#guard
  let body := fun (k : Code) =>
    Code.letLit 2 (.scalar .i16) (.word .i16 0) <| .letLit 3 (.scalar .i16) (.word .i16 42) k
  let k := Code.letOp 7 (.scalar .i16) (.projScalar 0 .i16) [4] (.rcDec 4 1 (.ret 7))
  let m : Module := { moduleName := "Narrow", decls := [{
    name := "small", params := [], retTy := .scalar .i16
    body := body (.alloc 4 1 [] [(2,.i16)] <| .letLit 5 (.scalar .i32) (.word .i32 0) <|
      .call 6 .unit "lean_native_rt_ctor_set_uint16" [4,5,3] k) }] }
  (FoldScalarInit.runModule m).decls.head!.body.exactEq
    (body (.alloc 4 1 [] [(3,.i16)] <| .letLit 5 (.scalar .i32) (.word .i32 0) <|
      .letLit 6 .unit .unit k))

private def unchanged (k : Code) : Bool :=
  let m := fixture k
  (FoldScalarInit.runModule m).decls == m.decls

/-- The fields of the object after the pass. A setter call that stays is an error. -/
private def folded : Code → Option (List (VarId × ScalarTy))
  | .letLit _ _ _ k | .letOp _ _ _ _ k => folded k
  | .alloc 4 7 [] ss k => if k.callees.isEmpty then some ss else none
  | _ => none
-- Writes may come in any order and may leave a field at zero.
#guard [(first consume, [(0,.i64), (3,.i8)]), (second consume, [(2,.i64), (1,.i8)]),
    (second (first consume), [(0,.i64), (1,.i8)])].all fun (k, fields) =>
  folded (FoldScalarInit.runModule (fixture k)).decls.head!.body == some fields
-- A malformed second write must not permit even a partial fold of the first.
#guard unchanged (first (second consume 7))
#guard unchanged (first (second consume 0x100000008)) -- high bits outside i32
#guard unchanged (first (second consume 8 "lean_native_rt_ctor_set_usize"))
#guard unchanged (first (second consume 8 "lean_native_rt_ctor_set_uint16"))
#guard unchanged (first (second (.letOp 11 .obj .copy [4] consume)))
#guard unchanged (first (second (.call 11 .unit "escape" [4] consume)))
#guard unchanged (first (second (reads (.rcDec 4 2 (.ret 10)))))
#guard unchanged (first (second (reads (.ret 10))))

#guard unchanged (first (.rcInc 4 1 (second consume)))
#guard
  let m := fixture (first (second consume))
  let localSetter : Decl := {
    name := "lean_native_rt_ctor_set_uint8", params := [],
    retTy := .unit, body := .unreachable }
  let shadow := { m with decls := m.decls ++ [localSetter] }
  (FoldScalarInit.runModule shadow).decls == shadow.decls

end ScalarInit

namespace ScalarJoin

/-! The fixtures run in the reference semantics before and after the pass; the reads of a wrong width
and the tests of limits and step counts only look at the code. Results, the state of
the caller's object and the number of live cells must agree, and the pass must save exactly the
stated allocations. A planted fault must fail for its own reason and for no other. -/
open LeanNative.Semantics

/-- A setter writes as `ScalarSetter.SetterSpec` says: the bytes of one field of an object with one reference,
at an offset that counts 8 bytes for each object field. Anything else is stuck. -/
private def store (fn : String) (h : Heap) : List Val → Option Heap
  | [.ptr a, .word .i32 off, .word s w] => do
    let o ← h.lookup? a
    let rec put : Nat → List (ScalarTy × BitVec 64) → Option (List (ScalarTy × BitVec 64))
      | _, [] => none
      | at_, (t, old) :: fs =>
        let new := slotBytes (s, s.clamp w)
        if at_ == off.toNat then
          if (((t, old) :: fs).take new.length).map (·.1) == new.map (·.1) then some (new ++ ((t, old) :: fs).drop new.length)
          else none
        else (put (at_ + t.byteSize) fs).map ((t, old) :: ·)
    if o.rc == 1 && FoldScalarInit.shim s == some fn && off.toNat % s.byteSize == 0 then
      some (h.writeCell a { o with scalars := ← put (8 * o.objs.length) o.scalars })
    else none
  | _ => none

/-- Result, heap and number of allocations; `none` when the program is stuck. `peek` borrows its
argument, `keep` takes one reference and never gives it back. -/
private def exec : Nat → VarEnv → JPEnv → Heap → Nat → Code → Option (Val × Heap × Nat)
  | 0, _, _, _, _, _ => none
  | n+1, e, js, h, c, .letLit d _ l k => exec n (e.bind d (evalLit l)) js h c k
  | n+1, e, js, h, c, .letOp d _ op args k => do
    exec n (e.bind d (← evalPrimOp op (← args.mapM e.lookup?) h)) js h c k
  | n+1, e, js, h, c, .alloc d tag os ss k => do
    let fields ← ss.mapM fun (x, s) => do
      match ← e.lookup? x with
      | .word t w => if s == t then some (s, s.clamp w) else none
      | _ => none
    let (v, h) ← heapAlloc h tag (← os.mapM e.lookup?) (layoutScalars fields)
    exec n (e.bind d v) js h (c+1) k
  | n+1, e, js, h, c, .rcInc x m k => do exec n e js (← heapRcInc h (← e.lookup? x) m) c k
  | n+1, e, js, h, c, .rcDec x m k => do exec n e js (← heapRcDec h (← e.lookup? x) m) c k
  | n+1, e, js, h, c, .call d _ fn args k => do
    let vs ← args.mapM e.lookup?
    if fn.startsWith "lean_native_rt_ctor_set_" then exec n (e.bind d .unit) js (← store fn h vs) c k
    else if vs.all (valWellFormed h) then exec n (e.bind d .unit) js h c k else none
  | n+1, e, js, h, c, .cases x as df => do
    let (e, b) ← matchCases (← e.lookup? x) h e as df
    exec n e js h c b
  | n+1, e, js, h, c, .jp i ps b k => exec n e (.mk i ps e js b :: js.filter (·.id != i)) h c k
  | n+1, e, js, h, c, .jmp i args => do
    let .mk _ ps e' js' b ← js.find? (·.id == i)
    let e ← bindParamList ps (← args.mapM e.lookup?) e'
    exec n e (.mk i ps e' js' b :: js'.filter (·.id != i)) h c b
  | _, e, _, h, c, .ret x => do
    let v ← e.lookup? x
    if valWellFormed h v then some (v, h, c) else none
  | _, _, _, _, _, _ => none

/-- A value with its counts and fields, without addresses. -/
private def render (h : Heap) : Nat → Val → String
  | n+1, .ptr a => match h.lookup? a with
    | some o => s!"({o.rc},{o.tag},{o.objs.map (render h n)},{reprStr o.scalars})"
    | none => "dead"
  | _, v => reprStr v

/-- What a caller can see, for the arm `sel` and an object argument with `rc` references. -/
private def observe (m : Module) (sel : BitVec 64) (rc : Nat) : Option (String × Nat × Nat) := do
  let d ← m.decls.head?
  let inner : HeapObj := { rc := 1, tag := 3, objs := [], scalars := layoutScalars [(.i64, 77)] }
  let arg : HeapObj := { rc, tag := 0, objs := [.ptr 100], scalars := layoutScalars [(.i64, 5), (.i32, 6)] }
  let h : Heap := { cells := [(100, inner), (101, arg)], nextAddr := 102 }
  let e ← bindParamList d.params [.word .i8 sel, .word .i64 0x123456789, .word .i32 9, .ptr 101] []
  let (v, h, c) ← exec 200 e [] h 0 d.body
  pure (render h 5 v ++ render h 5 (.ptr 101), (h.cells.filter (·.2.rc ≥ 1)).length, c)

private def runs : List (BitVec 64 × Nat) := [(0,1), (1,1), (0,2), (1,2)]

private def fixture (body k : Code) (borrow : Bool := false) : Module :=
  { moduleName := "Join", decls := [{
      name := "choose", retTy := .obj
      params := [{ id := 0, ty := .scalar .i8 }, { id := 1, ty := .scalar .i64 },
                 { id := 2, ty := .scalar .i32 }, { id := 3, ty := .obj }]
      body := .jp 9 [{ id := 10, ty := .obj, borrow }] body k }] }

/-- Every way in which `out` differs from `m`, when it should save `left` and `right` allocations. -/
private def faults (m out : Module) (left right : Nat) : List String :=
  List.eraseDups <| runs.flatMap fun (sel, rc) =>
    match observe m sel rc, observe out sel rc with
    | none, _ => ["reference is stuck"]
    | _, none => ["output is stuck"]
    | some (v, live, c), some (v', live', c') =>
      (if v == v' then [] else ["values"]) ++ (if live == live' then [] else ["live cells"]) ++
        if c' + (if sel == 0 then left else right) == c then [] else ["allocations"]

/-- The pass keeps the behaviour, and saves exactly these allocations in the two arms. -/
private def saves (m : Module) (left right : Nat) : Bool :=
  faults m (ScalarJoinArgs.runModule m) left right == []

private def arms (left right : Code) : Code :=
  .cases 0 [.litAlt (.word .i8 0) left,
    .litAlt (.word .i8 1) (.letLit 5 (.scalar .i64) (.word .i64 8) right)] none

private def slots : List (VarId × ScalarTy) := [(1,.i64),(2,.i32)]
private def left : Code := .alloc 6 0 [3] slots (.jmp 9 [6])
private def right (tag : Nat := 0) : Code := .alloc 7 tag [3] [(5,.i64),(2,.i32)] (.jmp 9 [7])
/-- The result keeps every field, so a wrong word or a lost reference shows. -/
private def answer : Code := .alloc 14 1 [11] [(12,.i64),(13,.i32)] (.ret 14)
private def reads (k : Code) (drop : Code → Code := .rcDec 10 1) : Code :=
  .letOp 11 .obj (.projObj 0) [10] <| .rcInc 11 1 <| .letOp 12 (.scalar .i64) (.projScalar 8 .i64) [10] <|
    .letOp 13 (.scalar .i32) (.projScalar 16 .i32) [10] <| drop k

-- An object field and two widths. Neither the tag nor the number of fields matters.
#guard saves (fixture (reads answer) (arms left right)) 1 1
#guard saves (fixture (reads answer) (arms left (right 5))) 1 1
#guard saves (fixture (.letOp 11 .obj (.projObj 0) [10] <| .rcInc 11 1 <| .rcDec 10 1 (.ret 11))
  (arms (.alloc 6 0 [3] [] (.jmp 9 [6])) (.alloc 7 2 [3] [(5,.i64),(1,.i64),(2,.i32),(0,.i8)] (.jmp 9 [7])))) 1 1
-- The field that nothing reads is dropped once, and a field read twice keeps both references.
#guard saves (fixture (.letOp 12 (.scalar .i64) (.projScalar 8 .i64) [10] <| .rcDec 10 1 <|
  .alloc 14 1 [] [(12,.i64)] (.ret 14)) (arms (.rcInc 3 1 left) (.rcInc 3 1 right))) 1 1
#guard saves (fixture (.letOp 11 .obj (.projObj 0) [10] <| .rcInc 11 1 <| .letOp 15 .obj (.projObj 0) [10] <|
  .rcInc 15 1 <| .rcDec 10 1 <| .alloc 14 1 [11,15] [] (.ret 14)) (arms left right)) 1 1

-- A jump from the body of join 8 to join 9, which stands outside it. `runs` takes both arms, each
-- with the object 3 unshared and shared.
private def inner (body arms : Code) : Module :=
  fixture (reads answer) (.jp 8 [{ id := 30, ty := .obj }] body arms)
private def remake (word : VarId := 32) : Code :=
  .letOp 31 .obj (.projObj 0) [30] <| .rcInc 31 1 <| .letOp 32 (.scalar .i64) (.projScalar 8 .i64) [30] <|
    .letOp 33 (.scalar .i32) (.projScalar 16 .i32) [30] <| .rcDec 30 1 <| .alloc 34 0 [31] [(word,.i64),(33,.i32)] (.jmp 9 [34])
private def toInner (share : Code → Code := id) : Code :=
  arms (.alloc 6 0 [3] slots (share (.jmp 8 [6]))) (.alloc 7 0 [3] [(5,.i64),(2,.i32)] (.jmp 8 [7]))
-- The reference returns a value in all four runs, with one more allocation than the direct jump.
#guard runs.all fun (sel, rc) => match observe (inner (remake) toInner) sel rc, observe (fixture (reads answer) (arms left right)) sel rc with
  | some (v, live, c), some (v', live', c') => v == v' && live == live' && c == c' + 1
  | _, _ => false
-- The body makes a new object from the fields, or passes its own object on: no object is left.
#guard saves (inner (remake) toInner) 2 2
#guard saves (inner (.jmp 9 [30]) toInner) 1 1
-- One arm jumps to the outer join directly.
#guard saves (inner (remake) (arms left (.alloc 7 0 [3] [(5,.i64),(2,.i32)] (.jmp 8 [7])))) 1 2
-- The object that reaches the inner join is itself shared: another object holds it.
#guard saves (inner (remake) (toInner fun k => .rcInc 6 1 <| .alloc 22 0 [6] [] k)) 1 2
-- Planted: the inner body passes on the word of the other arm.
#guard faults (inner (remake) toInner) (ScalarJoinArgs.runModule (inner (remake 1) toInner)) 2 2 == ["values"]

-- Fields written after the allocation, in either order.
private def setters (reordered : Bool) (off : BitVec 64 := 16) : Code :=
  let high := fun (k : Code) => Code.letLit 18 (.scalar .i32) (.word .i32 off) <|
    .call 19 .unit "lean_native_rt_ctor_set_uint32" [7,18,2] k
  let low := fun (k : Code) => Code.letLit 20 (.scalar .i32) (.word .i32 8) <|
    .call 21 .unit "lean_native_rt_ctor_set_uint64" [7,20,1] k
  .letLit 16 (.scalar .i64) (.word .i64 0) <| .letLit 17 (.scalar .i32) (.word .i32 0) <|
    .alloc 7 0 [3] [(16,.i64),(17,.i32)] <|
      if reordered then low (high (.jmp 9 [7])) else high (low (.jmp 9 [7]))
-- The reference itself: the writes give the same object as an allocation with these fields.
#guard [false, true].all fun r =>
  faults (fixture (reads answer) (arms left (setters r))) (fixture (reads answer) (arms left (.alloc 7 0 [3] slots (.jmp 9 [7])))) 0 0 == []
#guard [false, true].all fun r => saves (fixture (reads answer) (arms left (setters r))) 1 1
-- In the object field, unaligned, and past the end: this interpreter has no such run, and the object stays.
private def allocs : Code → Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => allocs k
  | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k => allocs k + 1
  | .jp _ _ b k => allocs b + allocs k
  | .cases _ [.litAlt _ a, .litAlt _ b] none => allocs a + allocs b
  | _ => 0
#guard [4, 14, 20].all fun off =>
  let m := fixture (reads answer) (arms left (setters false off))
  observe m 1 1 == none && allocs (ScalarJoinArgs.runModule m).decls.head!.body == 2
-- Four bytes of the eight of another field: a possible run, since the cell holds bytes. The pass knows no such field and
-- leaves the object.
#guard [12, 8].all fun off =>
  let m := fixture (reads answer) (arms left (setters false off))
  (observe m 1 1).isSome && allocs (ScalarJoinArgs.runModule m).decls.head!.body == 2 &&
    saves m 1 0

-- Two fields of one type, so that a write to the wrong one is still a possible run.
private def words (off off' : BitVec 64) (x y : VarId) : Code :=
  .letLit 16 (.scalar .i64) (.word .i64 0) <| .alloc 7 0 [3] [(16,.i64),(16,.i64)] <|
    .letLit 18 (.scalar .i32) (.word .i32 off) <| .call 19 .unit "lean_native_rt_ctor_set_uint64" [7,18,x] <|
    .letLit 20 (.scalar .i32) (.word .i32 off') <| .call 21 .unit "lean_native_rt_ctor_set_uint64" [7,20,y] <| .jmp 9 [7]
private def twoWords (k : Code) : Module :=
  fixture (.letOp 12 (.scalar .i64) (.projScalar 8 .i64) [10] <| .letOp 13 (.scalar .i64) (.projScalar 16 .i64) [10] <|
    .rcDec 10 1 <| .alloc 14 1 [] [(12,.i64),(13,.i64)] (.ret 14)) (arms (.alloc 6 0 [3] [(1,.i64),(1,.i64)] (.jmp 9 [6])) k)
#guard saves (twoWords (words 8 16 1 5)) 1 1
#guard saves (twoWords (words 16 8 5 1)) 1 1
-- Planted: a pass that swaps the two values.
#guard [words 8 16 5 1, words 16 8 1 5].all fun wrong =>
  faults (twoWords (words 8 16 1 5)) (ScalarJoinArgs.runModule (twoWords wrong)) 1 1 == ["values"]
-- Planted: a pass that folds the only write into the wrong field.
private def oneWord (off : BitVec 64) : Code :=
  .letLit 16 (.scalar .i64) (.word .i64 0) <| .alloc 7 0 [3] [(16,.i64),(16,.i64)] <|
    .letLit 18 (.scalar .i32) (.word .i32 off) <| .call 19 .unit "lean_native_rt_ctor_set_uint64" [7,18,1] (.jmp 9 [7])
#guard [8, 16].all fun off => saves (twoWords (oneWord off)) 1 1
#guard faults (twoWords (oneWord 8)) (ScalarJoinArgs.runModule (twoWords (oneWord 16))) 1 1 == ["values"]

-- The object escapes on one path only: that path keeps it, the other one loses it.
#guard saves (fixture (reads answer) (arms left
  (.alloc 7 0 [3] slots <| .rcInc 7 1 <| .alloc 22 0 [7] [] <| .jmp 9 [7]))) 1 0
#guard saves (fixture (reads answer) (arms left
  (.alloc 7 0 [3] slots <| .call 22 .unit "peek" [7] <| .jmp 9 [7]))) 1 0
-- It is stored in another object or in an array, and a closure captures it.
#guard saves (fixture (reads (.rcInc 11 1 <| .alloc 14 1 [10,11] [] (.ret 14)) id) (arms left right)) 0 0
#guard saves (fixture (reads (.call 23 .obj "lean_native_rt_array_push" [3,10] answer) id) (arms left right)) 0 0
#guard saves (fixture (reads (.call 23 .unit "lean_native_rt_closure_set" [10,12,10] <| .rcDec 10 1 answer) id)
  (arms left right)) 0 0
-- Read again after a drop that leaves it alive, and with a count above one at the end.
#guard saves (fixture (.rcInc 10 1 <| .rcDec 10 1 <| reads answer) (arms left right)) 1 1
#guard saves (fixture (.rcInc 10 1 <| reads answer) (arms left right)) 0 0
-- The body looks at the tag: both arms keep their object.
#guard saves (fixture (.cases 10 [.ctorAlt 0 [11] [(12,.i64),(13,.i32)] (.rcInc 11 1 <| .rcDec 10 1 answer),
  .ctorAlt 5 [11] [(12,.i64),(13,.i32)] (.rcInc 11 1 <| .rcDec 10 1 <| .ret 11)] none) (arms left (right 5))) 0 0
-- One arm passes the caller's own object, shared or not: only the other arm changes.
#guard saves (fixture (reads answer) (arms left (.jmp 9 [3]))) 1 0
-- The join borrows its parameter.
#guard saves (fixture (reads answer) (arms left right) true) 0 0

/-- The transformed `m` still reads the object. -/
private def keepsRead (off : Nat) (s : ScalarTy) (m : Module) : Bool :=
  (reprStr (ScalarJoinArgs.runModule m).decls.head!.body).contains (reprStr (PrimOp.projScalar off s))
-- A read wider than the operand of the `alloc` there, one that starts inside an operand, and one of another width.
#guard [(16, ScalarTy.i64), (12, .i32), (8, .i32)].all fun (off, s) => keepsRead off s <|
  fixture (.letOp 12 (.scalar s) (.projScalar off s) [10] <| .rcDec 10 1 (.ret 12)) (arms left right)

-- Planted faults: the comparison must see each of them, for the stated reasons only.
private def mutate (f : Code → Code) : Code → Code
  | .letLit d t l k => f (.letLit d t l (mutate f k))
  | .letOp d t o as k => f (.letOp d t o as (mutate f k))
  | .alloc d t os ss k => f (.alloc d t os ss (mutate f k))
  | .rcInc x n k => f (.rcInc x n (mutate f k))
  | .rcDec x n k => f (.rcDec x n (mutate f k))
  | .jp i ps b k => .jp i ps (mutate f b) (mutate f k)
  | .cases x [.litAlt l a, .litAlt l' b] none => .cases x [.litAlt l (mutate f a), .litAlt l' (mutate f b)] none
  | c => f c
private def planted (m : Module) (f : Code → Code) : List String :=
  let out := ScalarJoinArgs.runModule m
  if faults m out 1 1 == [] then
    faults m { out with decls := out.decls.map fun d => { d with body := mutate f d.body } } 1 1
  else ["the pass itself"]
private def twice : Code := .letOp 11 .obj (.projObj 0) [10] <| .rcInc 11 1 <| .letOp 15 .obj (.projObj 0) [10] <|
  .rcInc 15 1 <| .rcDec 10 1 <| .alloc 14 1 [11,15] [] (.ret 14)
private def word : Code := .letOp 12 (.scalar .i64) (.projScalar 8 .i64) [10] <| .rcDec 10 1 <|
  .alloc 14 1 [] [(12,.i64)] (.ret 14)
private def plain : Module := fixture (reads answer) (arms left right)
-- One lost increment of two: the count of the field is one too low.
#guard planted (fixture twice (arms left right))
  (fun | .rcInc _ _ (.rcDec 3 1 k) => .rcDec 3 1 k | c => c) == ["values"]
-- A lost drop.
#guard planted (fixture word (arms (.rcInc 3 1 left) (.rcInc 3 1 right))) (fun | .rcDec _ _ k => k | c => c) == ["values"]
-- The two words of a jump change places, and nothing else.
#guard planted (twoWords (words 8 16 1 5)) (fun | .jmp 9 [a, b] => .jmp 9 [b, a] | c => c) == ["values"]
-- One more allocation, freed again: only the count shows it. Without the drop it is also a leak.
#guard planted plain (fun | .ret x => .alloc 30 0 [] [] (.rcDec 30 1 (.ret x)) | c => c) == ["allocations"]
#guard planted plain (fun | .ret x => .alloc 30 0 [] [] (.ret x) | c => c) == ["live cells", "allocations"]

/-- A drop frees a field while its tuple is held; the read may only become a copy of that
field when a later step needs the field alive. -/
private def held (k : Code) : Code :=
  .letLit 24 (.scalar .i64) (.word .i64 1) <| .alloc 6 0 [] [(24,.i64)] <| .alloc 7 0 [6] [] <|
    .rcDec 6 1 <| .letOp 11 .obj (.projObj 0) [7] k
private def heldCopy : Code → Bool
  | .letLit _ _ _ k | .alloc _ _ _ _ k | .rcDec _ _ k | .rcInc _ _ k => heldCopy k
  | .letOp _ _ op _ _ => op == .copy
  | _ => false
private def straight (k : Code) : Module :=
  { fixture .unreachable .unreachable with decls := (fixture .unreachable .unreachable).decls.map ({ · with body := k }) }
private def unboxed (k : Code) : Code := (UnboxScalarTuple.runModule (straight k)).decls.head!.body
#guard !heldCopy (unboxed (held (.ret 1)))
#guard faults (straight (held (.ret 1))) (straight (unboxed (held (.ret 1)))) 0 0 == []
-- The fault that the witness prevents: the copy reads a dead object.
#guard faults (straight (held (.ret 1))) (straight (.letLit 24 (.scalar .i64) (.word .i64 1) <|
  .alloc 6 0 [] [(24,.i64)] <| .alloc 7 0 [6] [] <| .rcDec 6 1 <| .letOp 11 .obj .copy [6] (.ret 1))) 0 0 == ["output is stuck"]
-- With a witness the read becomes a copy: the drop of 6 leaves the field 3 of the held tuple alive.
private def kept : Code :=
  .letLit 24 (.scalar .i64) (.word .i64 1) <| .alloc 6 0 [] [(24,.i64)] <| .alloc 7 0 [3] [] <|
    .rcDec 6 1 <| .letOp 11 .obj (.projObj 0) [7] <| .rcInc 11 1 <| .rcDec 7 1 (.ret 11)
#guard heldCopy (unboxed kept)
#guard faults (straight kept) (straight (unboxed kept)) 2 2 == []

-- The fold needs no look at the code after the drop, at the old value of a field or at the type of a
-- source. Below, `r` binds the result of the write and `src` is the written name.
private def written (src r : VarId) (k : Code) : Code :=
  .letLit 24 (.scalar .i64) (.word .i64 7) <| .alloc 7 0 [3] [(24,.i64)] <|
    .letLit 18 (.scalar .i32) (.word .i32 8) <| .call r .unit "lean_native_rt_ctor_set_uint64" [7,18,src] <|
    .letOp 12 (.scalar .i64) (.projScalar 8 .i64) [7] <| .rcInc 3 1 <| .rcDec 7 1 k
private def result : Code := .alloc 14 1 [3] [(12,.i64)] (.ret 14)
private def refold (c : Code) : Module := FoldScalarInit.runModule (straight c)
private def folds (c : Code) : Bool := (refold c).decls.head!.body.callees.all (· == "peek") && refold c != straight c
-- The old value is not zero; the result of the write is read later; it hides an older name; the
-- source is bound again.
#guard [written 1 19 result, written 1 19 (.call 20 .unit "peek" [19] result), written 1 2 result,
    written 1 19 (.letLit 1 .unit .unit result)].all fun c => folds c && faults (straight c) (refold c) 0 0 == []
-- A source of the wrong type, an unbound source and a read after the last drop: the reference has no
-- such run, so nothing is claimed for the result.
#guard [written 2 19 result, written 12 19 result, written 1 19 (.call 20 .unit "peek" [7] result)].all fun c =>
  folds c && runs.all fun (sel, rc) => (observe (straight c) sel rc).isNone
-- Planted: the fold keeps the old value.
#guard faults (straight (written 1 19 result)) (refold (written 24 19 result)) 0 0 == ["values"]
-- One object takes at most `maxFields` writes, and none when it has more fields.
private def rewrites (n fields : Nat) : Code :=
  .alloc 7 0 [3] (List.replicate fields (1,.i64)) <| (List.range n).foldr (fun i k =>
    .letLit (30+2*i) (.scalar .i32) (.word .i32 8) <|
      .call (31+2*i) .unit "lean_native_rt_ctor_set_uint64" [7,30+2*i,1] k) (.rcDec 7 1 (.ret 1))
#guard [(256, 1), (1, 256), (257, 1), (1, 257)].map (fun (n, f) => folds (rewrites n f)) == [true, true, false, false]

/-! ### Work of the pass
The bounds count steps, so they do not depend on the machine. -/
open UnboxScalarTuple in
/-- The pass on straight code, with the steps that `incStep` counts. `again` is what follows each
increment. -/
private def counted (again : Code → Code × Nat) (fuel : Nat) : Code → Code × Nat
  | .alloc d tag os ss k =>
    let r := counted again fuel k
    let s := dropTuple? d os fuel r.1
    (s.1.getD (.alloc d tag os ss r.1), r.2 + (fuel - s.2) + 1)
  | .rcInc x n k =>
    let r := counted again fuel k
    let s := incStep x n r.1
    let t := again s.1
    (t.1, r.2 + s.2 + t.2 + 1)
  | .rcDec x n k => let r := counted again fuel k; (.rcDec x n r.1, r.2 + 1)
  | .letLit d t l k => let r := counted again fuel k; (.letLit d t l r.1, r.2 + 1)
  | k => (k, 1)
private def many (n : Nat) (f : Nat → Code → Code) (k : Code) : Code := (List.range n).foldr f k
private def owners (n : Nat) : List VarId := (List.range n).map (10 + ·)
/-- `n` increments before one drop; `n` pairs in the least favourable order; `n` pairs with a far use. -/
private def longRuns (n : Nat) : List Code := [
  many n (fun _ => .rcInc 3 1) (.rcDec 3 n (.ret 3)),
  many n (fun i => .rcInc (10+i) 1) <| many n (fun i => .rcDec (10+i) 1) <| .alloc 5 0 (owners n) [] (.ret 5),
  many n (fun i k => .rcInc 3 1 <| .letLit (10+i) .unit .unit <| .rcDec 3 1 k) (.ret 3)]
private def linear (again : Code → Code × Nat) (n : Nat) : List Bool :=
  (longRuns n).map fun c => (counted again 0 c).2 ≤ 40 * n
#guard [100, 200, 400, 800].all fun n => linear (·, 0) n == [true, true, true]
-- The counted code is the code of the pass.
#guard (longRuns 100).all fun c => (counted (·, 0) (UnboxScalarTuple.dropFuel c) c).1.exactEq (unboxed c)
-- Planted: settling the unchanged suffix again after each increment is over the bound.
#guard linear (UnboxScalarTuple.settle 400) 400 == [false, false, true]

/-- `n` dead tuples, each with an increment before its drop: every search has the rest in front of it. -/
private def deadTuples (n : Nat) : Code :=
  many n (fun i k => .alloc (10+i) 0 [] [(1,.i64)] <| .rcInc 3 1 <| .rcDec (10+i) 1 k) (.rcDec 3 n (.ret 3))
private def searches (n : Nat) (fuel : Nat := UnboxScalarTuple.dropFuel (deadTuples n)) : Nat :=
  (counted (·, 0) fuel (deadTuples n)).2
#guard [1000, 4000].all fun n => searches n ≤ 400 * n
-- Planted: with no limit each search walks to the end, and the bound does not hold.
#guard 400 * 4000 < searches 4000 (fuel := 100000)
-- The counted code is the code of the pass. A small function loses all its tuples.
#guard (counted (·, 0) (UnboxScalarTuple.dropFuel (deadTuples 200)) (deadTuples 200)).1.exactEq (unboxed (deadTuples 200)) &&
  allocs (unboxed (deadTuples 200)) == 0
-- A search that runs out of steps does not call a name unused; one that sees the end, or a new binding, does.
#guard [(3, false), (4, true)].all fun (w, ok) =>
  (UnboxScalarTuple.dropTuple? 5 [] w (.rcDec 5 1 (.rcInc 3 1 (.ret 3)))).1.isSome == ok
#guard (UnboxScalarTuple.dropTuple? 5 [] 4 (.rcDec 5 1 (.letLit 5 .unit .unit (many 9 (fun _ => .rcInc 5 1) (.ret 5))))).1.isSome
#guard (UnboxScalarTuple.dropTuple? 5 [] 4 (.rcDec 5 1 (.call 5 .unit "f" [1,2,5] (.ret 5)))).1.isNone
-- A witness is one of the next `w` steps, the last one included.
#guard [(2, false), (3, true)].all fun (w, ok) => [Code.ret 5, .alloc 6 0 [5] [] .unreachable].all fun k =>
  UnboxScalarTuple.witnessed 5 w (many 2 (fun _ => .rcInc 3 1) k) == ok

/-- A conjunction of `n + 1` conditions, nested to the left. -/
private def leftNested (n : Nat) (last : VarId := 4) : GuardCond :=
  (List.range n).foldl (fun g _ => .conj g (.varTrue 4)) (.varTrue last)
-- The search takes one step for each node, and stops where its steps end.
#guard [1600, 6400].all fun n =>
  let steps := fun w => w - (UnboxScalarTuple.seekCond 3 w (leftNested n)).2
  steps (10 * n) == 2 * n + 1 && steps UnboxScalarTuple.reach == UnboxScalarTuple.reach
#guard (UnboxScalarTuple.seekCond 3 100 (leftNested 20 3)).1 && !(UnboxScalarTuple.seekCond 3 100 (leftNested 20)).1
-- Without steps left a search does not look into any part of the code: these hold for unknown parts.
section
variable (x d n : Nat) (t : LNIRType) (as os : List VarId) (ss : List (VarId × ScalarTy)) (ps : List Param)
  (c : GuardCond) (alts : List (Alt Code)) (df : Option Code) (f k : Code)
example : UnboxScalarTuple.seek x 0 (.guard c f k) = (false, 0) := by simp [UnboxScalarTuple.seek_eqs]
example : UnboxScalarTuple.seek x 0 (.jp d ps f k) = (false, 0) := by simp [UnboxScalarTuple.seek_eqs]
example : UnboxScalarTuple.seek x 0 (.cases d alts df) = (false, 0) := by simp [UnboxScalarTuple.seek_eqs]
example : UnboxScalarTuple.seek x 0 (.call d t "f" as k) = (false, 0) := by simp [UnboxScalarTuple.seek_eqs]
example : UnboxScalarTuple.seek x 0 (.alloc d n os ss k) = (false, 0) := by simp [UnboxScalarTuple.seek_eqs]
example : UnboxScalarTuple.seek x 0 (.reuse d n n os ss k) = (false, 0) := by simp [UnboxScalarTuple.seek_eqs]
example : UnboxScalarTuple.seek x 0 (.rcInc d n k) = (false, 0) := by simp [UnboxScalarTuple.seek_eqs]
example : UnboxScalarTuple.seek x 0 (.rcDec d n k) = (false, 0) := by simp [UnboxScalarTuple.seek_eqs]
end
-- The list of all variables costs more than linear time: `work` counts its real cost.
#guard [1600, 6400].all fun n => n * n / 2 < (ScalarJoinArgs.condCost (leftNested n)).2
#guard (straight (.guard (leftNested 6400) (.jp 0 [{ id := 10, ty := .obj }] (.rcDec 10 1 (.ret 3)) (.jmp 0 [3])) (.ret 3))).decls.all fun d =>
  ScalarJoinArgs.maxWork < ScalarJoinArgs.work d

-- Later bindings look at a fixed number of held tuples.
#guard ((List.range 200).foldl (fun u i => (u.bindTuple (10+i) 0 [3] []).drop)
  ({} : UnboxScalarTuple.UnboxEnv)).heldTuples.length == UnboxScalarTuple.reach
/-- `n` reads of one tuple, held or not, that all become copies when nothing limits them. -/
private def readsOf (held : Bool) (n : Nat) : Code :=
  .alloc 9 0 [3] [(1,.i64)] <| (if held then .rcDec 2 1 else id) <|
    many n (fun i => .letOp (10+i) (.scalar .i64) (.projScalar 8 .i64) [9]) (.call 8 .unit "f" [9] (.ret 3))
private def copies : Code → Nat
  | .letOp _ _ .copy _ k => copies k + 1
  | .alloc _ _ _ _ k | .rcDec _ _ k | .letOp _ _ _ _ k | .call _ _ _ _ k => copies k
  | _ => 0
-- `CopyForward` walks through the rest of the code twice for each copy. The number of copies on one
-- path has a limit, for new records too, so these walks stay linear together.
#guard [1000, 4000].all fun n => [true, false].all fun held => copies (unboxed (readsOf held n)) == 128
#guard [true, false].all fun held => copies (unboxed (readsOf held 100)) == 100
#guard copies (unboxed (many 1000 (fun i k => .alloc (10+2*i) 0 [3] [(1,.i64)] <|
  .letOp (11+2*i) (.scalar .i64) (.projScalar 8 .i64) [10+2*i] <| .call 8 .unit "f" [11+2*i] k) (.ret 3))) == 128
-- Each join hands its object on to the next one. Above the limit the pass leaves the code alone.
private def relay (n : Nat) : Code :=
  many n (fun i k => .jp i [{ id := 10+3*i, ty := .obj }]
    (.letOp (11+3*i) (.scalar .i64) (.projScalar 0 .i64) [10+3*i] <| .rcDec (10+3*i) 1 <|
      if i = 0 then .ret 3 else .alloc (12+3*i) 0 [] [(11+3*i,.i64)] (.jmp (i-1) [12+3*i])) k)
    (.alloc 5 0 [] [(1,.i64)] (.jmp (n-1) [5]))
private def joins (n : Nat) : Module := straight (relay n)
#guard (joins 20).decls.all fun d => ScalarJoinArgs.work d ≤ ScalarJoinArgs.maxWork && ScalarJoinArgs.sinkDecl d != d
#guard (joins 1500).decls.all fun d => ScalarJoinArgs.maxWork < ScalarJoinArgs.work d && ScalarJoinArgs.freshNames d == 0
open ScalarJoinArgs in
/-- Candidate joins, and the steps of their splits: two walks for the binders and one walk for each
name that is looked for. `candidate` itself reads at most `maxSteps` steps of each join. -/
private def splitSteps (fresh : VarId → Bool) : Code → Nat × Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => splitSteps fresh k
  | .jp _ ps b k =>
    let size := fun c => (weigh (0, 0) c).1
    let r := splitSteps fresh b
    let q := splitSteps fresh k
    match candidate fresh ps b with
    | none => (r.1 + q.1, r.2 + q.2 + maxSteps)
    | some (steps, rest) =>
      let names := ps.length + (steps.flatMap Step.binds).length + (steps.flatMap Step.reads).length
      (r.1 + q.1 + 1, r.2 + q.2 + maxSteps + size b + size k + names * (size rest + size b + size k))
  | _ => (0, 0)
private def splits (m : Module) : Nat × Nat :=
  let d := m.decls.head!
  splitSteps (ScalarJoinArgs.freshNames d).testBit d.body
-- With many joins the splits cost candidates times size. `work` bounds that, and `maxWork` bounds `work`.
#guard [100, 200, 400].all fun n =>
  let s := splits (joins n)
  s.1 == n && s.2 ≤ 3 * ScalarJoinArgs.work (joins n).decls.head! && ScalarJoinArgs.work (joins n).decls.head! ≤ ScalarJoinArgs.maxWork
-- So a bound that is linear in the number of joins does not hold: the limit is needed.
#guard (splits (joins 400)).2 > 3 * (splits (joins 200)).2
-- Above the limit no join is a candidate, and only the look at each prefix remains.
#guard splits (joins 1500) == (0, 1500 * ScalarJoinArgs.maxSteps)

end ScalarJoin

-- The first unbox exposes aliases of the two boxes. Only the second round
-- can forward their payloads and delete all three allocations.
private def nestedPair : Decl := {
  name := "nestedPair", params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .alloc 2 0 [] [(0,.i64)] <| .alloc 3 0 [] [(1,.i64)] <|
    .alloc 4 0 [2,3] [] <| .letOp 5 .obj .copy [4] <| .letOp 6 .obj .copy [5] <|
    .letOp 7 .obj (.projObj 0) [6] <| .letOp 8 .obj (.projObj 1) [6] <|
    .letOp 9 (.scalar .i64) (.projScalar 0 .i64) [7] <|
    .letOp 10 (.scalar .i64) (.projScalar 0 .i64) [8] <|
    .rcDec 6 1 <| .letOp 11 (.scalar .i64) (.add .i64) [9,10] (.ret 11) }

#guard
  let first := UnboxScalarTuple.runDecl (CopyForward.runDecl nestedPair)
  let out := optimizeModuleCore { moduleName := "pair", decls := [nestedPair] }
  (match first.body with | .alloc 2 _ _ _ (.alloc 3 ..) => true | _ => false) &&
    out.decls.head!.body.exactEq
    (.letOp 9 (.scalar .i64) .copy [0] <| .letOp 10 (.scalar .i64) .copy [1] <|
      .letOp 11 (.scalar .i64) (.add .i64) [9,10] (.ret 11))

-- 5. Full pipeline + `stripOverriddenCDefs` + `--lto` validation:
#guard
  let (mOpt, receipts) := Transform.optimizeModule sampleMod
  receipts.map (·.passName) == (["inline-cases", "copy-forward", "fold-scalar-init",
    "scalar-join-args", "unbox-scalar-tuple", "unbox-scalar-array", "bitpack-array",
    "copy-forward", "unbox-scalar-tuple", "perceus-reuse",
    "kway-loop-reassoc", "simd-loop-specialize", "select-convert", "word-peephole",
    "range-spec", "signed-div-branch"].flatMap fun n => [n,n]) &&
  match mOpt.findDecl? "caller_box_cases" with
  | some d =>
    d.body.isCallFree &&
    (LeanNative.Backend.LLVMLower.lowerDeclChecked d .x86_64).isSome
  | none => false

#guard
  let sampleC := "LEAN_EXPORT uint64_t l_keep(uint64_t a){\nreturn a;\n}\nLEAN_EXPORT uint64_t l_drop(uint64_t a){\nif (a){\nreturn a + 1;\n}\nreturn 0;\n}\n"
  let stripped := stripOverriddenCDefs sampleC ["l_drop"]
  (stripped.splitOn "LEAN_EXPORT uint64_t l_drop(uint64_t a);").length == 2 &&
  (stripped.splitOn "return a + 1;").length == 1 &&
  (stripped.splitOn "return a;").length == 2

#guard (planBackendDispatch .hybrid "M" [] "bogus_lto").isOk == false

-- 6. `VeIRValidator` explicit `VeIRWord` (`.poison` vs `.bits`) leaf `LLVMFn` checks:
def veirSafeFn : LLVMFn := {
  name := "safe_shl"
  retTy := .int .i64
  params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  blocks := [{
    label := "entry"
    body := [
      .and_ "m" .i64 (.reg "b") (.constInt .i64 63#64),
      .shl "r" .none .i64 (.reg "a") (.reg "m")
    ]
    term := .ret (some (.int .i64, .reg "r"))
  }]
}

def veirOvershiftFn : LLVMFn := {
  name := "overshift_shl"
  retTy := .int .i64
  params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  blocks := [{
    label := "entry"
    body := [.shl "r" .none .i64 (.reg "a") (.reg "b")]
    term := .ret (some (.int .i64, .reg "r"))
  }]
}

#guard evalVeIRLeafFn veirSafeFn [5#64, 64#64] == .ok (.bits .i64 5#64)
#guard evalVeIRLeafFn veirOvershiftFn [5#64, 64#64] == .ok .poison
#guard stepVeIRInstr [("a", .poison), ("b", .bits .i64 1#64)] (.shl "r" .none .i64 (.reg "a") (.reg "b")) ==
  some [("r", .poison), ("a", .poison), ("b", .bits .i64 1#64)]

-- 7. Offline `Optimize` call-expanding Stage-1/2 renderers & fail-closed `parseBenchStdout`:
def callerWithCallDecl : Decl := {
  name := "l_caller_with_call"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .call 1 (.scalar .i64) "mul8_kernel" [0] (.letOp 2 (.scalar .i64) (.not .i64) [1] (.ret 2))
}

#guard
  (renderPureLeanBody? callerWithCallDecl.body [mul8PeepholeDecl]).isSome &&
  (renderBitVecCertBody? callerWithCallDecl.body [mul8PeepholeDecl]).isSome &&
  medianNat [50, 10, 30, 20, 40] == 30 &&
  parseBenchStdout "1000000 0 98765\n" == (1000000, 0, 98765) &&
  (parseBenchStdout "unparseable\n").2.1 == 1 &&
  (parseBenchStdout "").2.1 == 1

end LeanNative.Tests.Wave2B
