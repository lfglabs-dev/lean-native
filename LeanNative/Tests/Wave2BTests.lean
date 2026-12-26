import LeanNative
import LeanNative.Transform.InlineCases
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
--    fuses `rcDec 1 + alloc` on `.obj` slots, and refuses `.reuse` on scalar slots!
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

-- Scalar slot `2` (not in `objVars = [0]`) must NOT fuse into `.reuse`!
#guard
  let cScalar := PerceusReuse.perceusCode [0] borrowAndReuseCode
  Code.exactEq cScalar
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 2 1
        (.alloc 3 0 [] [(1, .i64)]
          (.ret 3))))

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

private def unchanged (k : Code) (v : BitVec 64 := 0) : Bool :=
  let m := fixture k v
  (FoldScalarInit.runModule m).decls == m.decls

-- Writes may come in any order and may leave a field at zero.
#guard [first consume, second consume, second (first consume)].all fun k => !unchanged k
-- A malformed second write must not permit even a partial fold of the first.
#guard unchanged (first (second consume 7))
#guard unchanged (first (second consume 0x100000008)) -- high bits outside i32
#guard unchanged (first (second consume 8 "lean_native_rt_ctor_set_usize"))
#guard unchanged (first (second consume 8 "lean_native_rt_ctor_set_uint16"))
#guard unchanged (first (second consume)) 1
#guard unchanged (first (second consume) (src := 1))  -- wrong source type
#guard unchanged (first (second consume) (src := 12)) -- unbound source
#guard unchanged (first (second consume (src := 0)))  -- wrong source type
#guard unchanged (first (second consume (src := 12))) -- unbound source
#guard unchanged (first (second consume (r := 0))) -- shadows a source
#guard unchanged (first (second (.letOp 11 .obj .copy [4] consume)))
#guard unchanged (first (second (.call 11 .unit "escape" [4] consume)))
#guard unchanged (first (second (reads (.rcDec 4 1 (.call 11 .unit "use" [8] (.ret 10))))))
#guard unchanged (first (second (reads (.rcDec 4 1 (.call 11 .unit "use" [4] (.ret 10))))))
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

/-! Every fixture runs in the reference semantics before and after the pass. Results, the state of
the caller's object and the number of live cells must agree; the count of allocations shows
whether the pass fired. -/
open LeanNative.Semantics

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
    let (v, h) ← heapAlloc h tag (← os.mapM e.lookup?) fields
    exec n (e.bind d v) js h (c+1) k
  | n+1, e, js, h, c, .rcInc x m k => do exec n e js (← heapRcInc h (← e.lookup? x) m) c k
  | n+1, e, js, h, c, .rcDec x m k => do exec n e js (← heapRcDec h (← e.lookup? x) m) c k
  | n+1, e, js, h, c, .call d _ _ args k => do
    let vs ← args.mapM e.lookup?
    if vs.all (valWellFormed h) then exec n (e.bind d .unit) js h c k else none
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
  let inner : HeapObj := { rc := 1, tag := 3, objs := [], scalars := [(.i64, 77)] }
  let arg : HeapObj := { rc, tag := 0, objs := [.ptr 100], scalars := [(.i64, 5), (.i32, 6)] }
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

/-- `out` behaves like `m`, which is never stuck, and never allocates more. -/
private def agrees (m out : Module) : Bool :=
  runs.all fun (sel, rc) => match observe m sel rc, observe out sel rc with
    | some (v, live, c), some (v', live', c') => v == v' && live == live' && c' ≤ c
    | _, _ => false

/-- The pass agrees, and saves exactly these allocations in the two arms. -/
private def saves (m : Module) (left right : Nat) : Bool :=
  let out := ScalarJoinArgs.runModule m
  agrees m out && runs.all fun (sel, rc) => match observe m sel rc, observe out sel rc with
    | some (_, _, c), some (_, _, c') => c - c' == if sel == 0 then left else right
    | _, _ => false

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

-- Fields written after the allocation, in either order.
private def setters (reordered : Bool) (off : BitVec 64 := 16) : Code :=
  let high := fun (k : Code) => Code.letLit 18 (.scalar .i32) (.word .i32 off) <|
    .call 19 .unit "lean_native_rt_ctor_set_uint32" [7,18,2] k
  let low := fun (k : Code) => Code.letLit 20 (.scalar .i32) (.word .i32 8) <|
    .call 21 .unit "lean_native_rt_ctor_set_uint64" [7,20,1] k
  .letLit 16 (.scalar .i64) (.word .i64 0) <| .letLit 17 (.scalar .i32) (.word .i32 0) <|
    .alloc 7 0 [3] [(16,.i64),(17,.i32)] <|
      if reordered then low (high (.jmp 9 [7])) else high (low (.jmp 9 [7]))
private def cells : Code → Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => cells k
  | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k => cells k + 1
  | .jp _ _ b k => cells b + cells k
  | .cases _ [.litAlt _ a, .litAlt _ b] none => cells a + cells b
  | _ => 0
private def sites (m : Module) : Nat := cells (ScalarJoinArgs.runModule m).decls.head!.body
#guard [false, true].all fun r => sites (fixture (reads answer) (arms left (setters r))) == 1
#guard sites (fixture (reads answer) (arms left (setters false 12))) == 2 -- not a field offset
#guard sites (fixture (reads answer) (arms left (setters false 8))) == 2 -- wrong width for the slot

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
#guard agrees (fixture (.rcInc 10 1 <| reads answer) (arms left right))
  (ScalarJoinArgs.runModule (fixture (.rcInc 10 1 <| reads answer) (arms left right)))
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
-- A field wider than its slot, one that starts inside a slot, and one of another width.
#guard [(16, ScalarTy.i64), (12, .i32), (8, .i32)].all fun (off, s) => keepsRead off s <|
  fixture (.letOp 12 (.scalar s) (.projScalar off s) [10] <| .rcDec 10 1 (.ret 12)) (arms left right)

-- Planted faults: the comparison must see each of them.
private def mutate (f : Code → Code) : Code → Code
  | .letLit d t l k => f (.letLit d t l (mutate f k))
  | .letOp d t o as k => f (.letOp d t o as (mutate f k))
  | .alloc d t os ss k => f (.alloc d t os ss (mutate f k))
  | .rcInc x n k => f (.rcInc x n (mutate f k))
  | .rcDec x n k => f (.rcDec x n (mutate f k))
  | .jp i ps b k => .jp i ps (mutate f b) (mutate f k)
  | .cases x [.litAlt l a, .litAlt l' b] none => .cases x [.litAlt l (mutate f a), .litAlt l' (mutate f b)] none
  | c => f c
private def caught (body k : Code) (f : Code → Code) : Bool :=
  let m := fixture body k
  let out := ScalarJoinArgs.runModule m
  agrees m out && !agrees m { out with decls := out.decls.map fun d => { d with body := mutate f d.body } }
private def twice : Code := .letOp 11 .obj (.projObj 0) [10] <| .rcInc 11 1 <| .letOp 15 .obj (.projObj 0) [10] <|
  .rcInc 15 1 <| .rcDec 10 1 <| .alloc 14 1 [11,15] [] (.ret 14)
#guard caught twice (arms left right) fun | .rcInc _ _ k => k | c => c -- lost increment
#guard caught (.letOp 12 (.scalar .i64) (.projScalar 8 .i64) [10] <| .rcDec 10 1 <| .alloc 14 1 [] [(12,.i64)] (.ret 14))
  (arms (.rcInc 3 1 left) (.rcInc 3 1 right)) fun | .rcDec _ _ k => k | c => c -- leaked field
#guard caught (reads answer) (arms left right) fun
  | .letOp d t .copy [1] k => .letOp d t .copy [5] k | .jmp 9 as => .jmp 9 as.reverse | c => c -- swapped fields
#guard caught (reads answer) (arms left right) fun | .ret x => .alloc 30 0 [] [] (.ret x) | c => c -- one more cell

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
#guard !heldCopy (UnboxScalarTuple.runModule (straight (held (.ret 1)))).decls.head!.body
#guard agrees (straight (held (.ret 1))) (UnboxScalarTuple.runModule (straight (held (.ret 1))))
-- The fault that the witness prevents: the copy reads a dead object and is stuck.
#guard !agrees (straight (held (.ret 1))) (straight (.letLit 24 (.scalar .i64) (.word .i64 1) <|
  .alloc 6 0 [] [(24,.i64)] <| .alloc 7 0 [6] [] <| .rcDec 6 1 <| .letOp 11 .obj .copy [6] (.ret 1)))
#guard heldCopy (UnboxScalarTuple.runModule (straight
  (.letLit 24 (.scalar .i64) (.word .i64 1) <| .alloc 7 0 [3] [] <| .rcDec 6 1 <|
    .letOp 11 .obj (.projObj 0) [7] <| .rcInc 11 1 <| .rcDec 7 1 (.ret 11)))).decls.head!.body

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
    "scalar-join-args", "unbox-scalar-tuple", "copy-forward", "unbox-scalar-tuple", "perceus-reuse", "word-peephole",
    "nat-countdown-spec"].flatMap fun n => [n,n]) &&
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
