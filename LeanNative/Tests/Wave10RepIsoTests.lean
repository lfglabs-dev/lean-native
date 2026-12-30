import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Driver.BuildExe
import LeanNative.Semantics.RepIso
import LeanNative.Transform.Pipeline
import LeanNative.Transform.Eligible.Pipeline
import LeanNative.Transform.Decision.Pipeline
import LeanNative.Transform.UnboxScalarArray
import LeanNative.Transform.BitpackArray
import LeanNative.Proofs.Passes.UnboxScalarArrayProofs
import LeanNative.Proofs.Passes.BitpackArrayProofs
import LeanNative.Proofs.Passes.PipelineRefines
import LeanNative.Proofs.Passes.PipelineUp

/-!
# Wave 10: Certified Representation Isomorphisms (`RepIso`), `UnboxScalarArray`, & `BitpackArray` Tests
(`LeanNative.Tests.Wave10RepIsoTests`)
-/

namespace LeanNative.Tests.Wave10RepIsoTests

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Semantics.RepIso
open LeanNative.Transform
open LeanNative.Driver.BuildExe

-- 1. 16-stage default pipeline composition: Round 1 -> `unbox-scalar-array` -> `bitpack-array` -> Round 2
--    ensures `box`/`unbox` pairs emitted by `UnboxScalarArray` and `BitpackArray` are completely folded
--    by Round 2 `copy-forward` + `unbox-scalar-tuple` into pure register operations (`0` calls, `0` allocs, `0` box/unbox).
private def round2FoldingDecl : Decl :=
  { name := "foldVecRead"
    params := [{ id := 0, ty := .scalar .i32 }, { id := 1, ty := .scalar .i32 }]
    retTy := .scalar .i32
    body :=
      .letLit 2 .obj (.imm 2) <|
      .letOp 3 .obj (.box .i32) [0] <|
      .letOp 4 .obj (.box .i32) [1] <|
      .call 5 .obj "lean_native_rt_mk_empty_array_with_capacity" [2] <|
      .call 6 .obj "lean_native_rt_array_push" [5, 3] <|
      .call 7 .obj "lean_native_rt_array_push" [6, 4] <|
      .letLit 8 .obj (.imm 0) <|
      .letLit 9 .obj (.imm 1) <|
      .call 10 .obj "lean_native_rt_array_fget_borrowed" [7, 8] <|
      .letOp 11 (.scalar .i32) (.unbox .i32) [10] <|
      .call 12 .obj "lean_native_rt_array_fget_borrowed" [7, 9] <|
      .letOp 13 (.scalar .i32) (.unbox .i32) [12] <|
      .rcDec 7 1 <|
      .letOp 14 (.scalar .i32) (.add .i32) [11, 13] (.ret 14) }

#guard
  let mOpt := optimizeModuleCore { moduleName := "W10Vec", decls := [round2FoldingDecl] }
  let body' := mOpt.decls.head!.body
  body'.isCallFree &&
  !Eligible.hit (fun | .letOp _ _ (.box _) _ _ | .letOp _ _ (.unbox _) _ _ | .alloc .. => true | _ => false) body'

-- 1b. Mixed heap-pointer + immediate array `coalesceOverwrite` witness with per-declaration `Decision` check:
--     slot `0` holds a live heap `.alloc` cell (`ptrCell`) while slot `1` is overwritten three times
--     with boxed `.i32` scalars (`x -> y -> z`): Write 1 establishes exclusivity + `immSlots = [1]`,
--     Write 2 (`a2 := fset a1 1 (box y)`) is coalesced (`why? == none`) into Write 3 (`a3 := fset a1 1 (box z)`),
--     and slot `0`'s live pointer is preserved untouched.
private def mixedPtrSlotCoalesceDecl : Decl :=
  { name := "mixedPtrSlotCoalesce"
    params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i32 },
               { id := 2, ty := .scalar .i32 }, { id := 3, ty := .scalar .i32 }]
    retTy := .obj
    body :=
      .letLit 4 .obj (.imm 2) <|
      .letLit 5 .obj (.imm 0) <|
      .letLit 6 .obj (.imm 1) <|
      .alloc 7 0 [] [(0, .i64)] <|
      .call 8 .obj "lean_native_rt_mk_empty_array_with_capacity" [4] <|
      .call 9 .obj "lean_native_rt_array_push" [8, 7] <|
      .letOp 10 .obj (.box .i32) [1] <|
      .letOp 11 .obj (.box .i32) [2] <|
      .letOp 12 .obj (.box .i32) [3] <|
      .call 13 .obj "lean_native_rt_array_push" [9, 10] <|
      .call 14 .obj "lean_native_rt_array_fset" [13, 6, 10] <|
      .call 15 .obj "lean_native_rt_array_fset" [14, 6, 11] <|
      .call 16 .obj "lean_native_rt_array_fset" [15, 6, 12] <|
      .ret 16 }

#guard
  let (mOpt, stages) := Decision.optimizeWith true { moduleName := "W10MixedCoal", decls := [mixedPtrSlotCoalesceDecl] }
  let fsetsLeft := (mOpt.decls.head!.body.callees.filter (· == "lean_native_rt_array_fset")).length
  let uaSites := (stages.find? (·.pass == "unbox-scalar-array")).map (·.sites) |>.getD []
  let appliedOnDecl := uaSites.filter (fun r => r.decl == "mixedPtrSlotCoalesce" && r.why?.isNone)
  fsetsLeft == 2 && appliedOnDecl.length == 1

-- 2. Cyclic `.jp`/`.jmp` dynamic-index 2-bit finite-domain array loop lowered by full `optimizeModuleCore`
--    into zero runtime `.call` nodes and zero `.box`/`.unbox` pairs when consumer unboxes `.i8`.
private def cyclicBitpackUnboxedDecl : Decl :=
  { name := "cyclicBitpackUnboxed"
    params := [{ id := 0, ty := .scalar .usize }]
    retTy := .scalar .i8
    body :=
      .letLit 1 .obj (.imm 8) <|
      .letLit 2 .obj (.imm 1) <|
      .letLit 3 .obj (.imm 3) <|
      .call 4 .obj "lean_native_rt_mk_array" [1, 2] <|
      .jp 0 [{ id := 5, ty := .obj }, { id := 6, ty := .scalar .i64 }]
        (.cases 6
          [ .litAlt (.word .i64 0)
              (.call 7 .obj "lean_native_rt_array_uset" [5, 0, 3]
                (.letLit 8 (.scalar .i64) (.word .i64 1) (.jmp 0 [7, 8]))) ]
          (some (.call 9 .obj "lean_native_rt_array_uget_borrowed" [5, 0]
            (.letOp 11 (.scalar .i8) (.unbox .i8) [9]
              (.rcDec 5 1 (.ret 11))))))
        (.letLit 10 (.scalar .i64) (.word .i64 0) (.jmp 0 [4, 10])) }

#guard
  let mOpt := optimizeModuleCore { moduleName := "W10Bitpack", decls := [cyclicBitpackUnboxedDecl] }
  let body' := mOpt.decls.head!.body
  body'.isCallFree &&
  !Eligible.hit (fun | .letOp _ _ (.box _) _ _ | .letOp _ _ (.unbox _) _ _ | .alloc .. => true | _ => false) body'

-- 3. Bit-sliced 4-plane Carry-Save Adder (`bitSlicedSum8` / `lifeStepMask64`) executable sanity check
#guard
  let m0 : BitVec 64 := 0x0123456789abcdef#64
  let m1 : BitVec 64 := 0xfedcba9876543210#64
  let m2 : BitVec 64 := 0x0f0f0f0f0f0f0f0f#64
  let m3 : BitVec 64 := 0x3333333333333333#64
  let m4 : BitVec 64 := 0x5555555555555555#64
  let m5 : BitVec 64 := 0xaaaaaaaaaaaaaaaa#64
  let m6 : BitVec 64 := 0xffff0000ffff0000#64
  let m7 : BitVec 64 := 0x0000ffff0000ffff#64
  let (s0, s1, s2, s3) := bitSlicedSum8 m0 m1 m2 m3 m4 m5 m6 m7
  let life := lifeStepMask64 m0 m0 m1 m2 m3 m4 m5 m6 m7
  (List.range 64).all fun i =>
    let sumI :=
      (if m0.getLsbD i then 1 else 0) + (if m1.getLsbD i then 1 else 0) +
      (if m2.getLsbD i then 1 else 0) + (if m3.getLsbD i then 1 else 0) +
      (if m4.getLsbD i then 1 else 0) + (if m5.getLsbD i then 1 else 0) +
      (if m6.getLsbD i then 1 else 0) + (if m7.getLsbD i then 1 else 0)
    let gotSum :=
      (if s0.getLsbD i then 1 else 0) + 2 * (if s1.getLsbD i then 1 else 0) +
      4 * (if s2.getLsbD i then 1 else 0) + 8 * (if s3.getLsbD i then 1 else 0)
    let wantLife := decide (sumI = 3 ∨ (m0.getLsbD i = true ∧ sumI = 2))
    gotSum == sumI && life.getLsbD i == wantLife

-- 4. Live LCNF ingestion & 16-stage optimization test on real Lean `Vector UInt32 4` overwrite/literal round
run_cmd do
  let src := "
def localQuadRound (a b c d : UInt32) : UInt32 :=
  let st : Vector UInt32 4 := #v[a, b, c, d]
  let a1 := st[0] + st[1]
  let d1 := (st[3] ^^^ a1)
  let st := st.set 0 a1
  let st := st.set 3 d1
  let c1 := st[2] + st[3]
  let st := st.set 2 c1
  let a2 := st[0] + st[1]
  let st := st.set 0 a2
  st[0] ^^^ st[2] ^^^ st[3]
"
  let dir ← IO.FS.createTempDir
  try
    let file := dir / "Wave10Probe.lean"
    IO.FS.writeFile file src
    withElaboratedFile file.toString `Wave10Probe do
      let accepted ← acceptedCopies
      let (m, _, rej) ← IngestValidate.ingestValidatedModule (loops := accepted)
      unless rej.isEmpty do
        throwError s!"unexpected validator rejections: {rej}"
      let (mOpt, stages) := Decision.optimizeWith true m
      unless stages.length == 16 do
        throwError s!"expected 16 recorded stages, got {stages.length}"
      for sym in ["l_localQuadRound", "l_localQuadRound___boxed"] do
        match mOpt.findDecl? sym with
        | some d =>
          unless d.body.isCallFree do
            throwError s!"expected {sym} to eliminate 100% of array runtime calls, got callees={d.body.callees}"
        | none =>
          throwError s!"expected {sym} in native module, got {mOpt.decls.map (·.name)}"
  finally
    IO.FS.removeDirAll dir

-- 5. End-to-end `buildExecutable` + native binary execution tests across:
--    (a) real ingested `USize` dynamic `Array.uget`/`Array.uset`/`Array.usize` packed by `BitpackArray`,
--    (b) zero-capacity `Array.mkEmpty 0` + `.push` relocation (both dropped local and escaping),
--    (c) mixed pointer+immediate `Array (Option UInt64)` overwrite safety.
run_cmd do
  let execSrc := "
set_option compiler.extract_closed false in
@[noinline] def dynBitpackProbe (i j : USize) (flag : UInt64) : UInt64 :=
  if h1 : i < (16 : USize) then
    if h2 : j < (16 : USize) then
      let a0 : Array Bool := Array.replicate 16 false
      let n0 : USize := a0.usize
      have hi : i.toNat < a0.size := by
        simpa [a0] using (USize.lt_iff_toNat_lt.mp h1)
      have hj : j.toNat < a0.size := by
        simpa [a0] using (USize.lt_iff_toNat_lt.mp h2)
      let b : Bool := flag == 1
      let a1 := a0.uset i true hi
      let a2 := a1.uset j b (by simp [a1, hj])
      let r1 := a2.uget i (by simp [a2, a1, hi])
      let r2 := a2.uget j (by simp [a2, a1, hj])
      n0.toUInt64 + a2.usize.toUInt64 - 16 + (if r1 then 100 else 0) + (if r2 then 10 else 0)
    else 0
  else 0

set_option compiler.extract_closed false in
@[noinline] def zeroCapDrop (x y : UInt32) : UInt32 :=
  let a0 : Array UInt32 := Array.mkEmpty 0
  let a1 := a0.push x
  let a2 := a1.push y
  a2[0]'(by simp [a2, a1, a0]) + a2[1]'(by simp [a2, a1, a0])

set_option compiler.extract_closed false in
@[noinline] def zeroCapEscape (x y : UInt32) : Array UInt32 × UInt32 :=
  let a0 : Array UInt32 := Array.mkEmpty 0
  let a1 := a0.push x
  let a2 := a1.push y
  (a2, a2[1]'(by simp [a2, a1, a0]))

set_option compiler.extract_closed false in
@[noinline] def mixedOptionOverwrite (arr : Array (Option UInt64)) (v1 v2 : Option UInt64) : Array (Option UInt64) :=
  if h0 : 0 < arr.size then
    if h1 : 1 < arr.size then
      let a1 := arr.set 0 none h0
      let a2 := a1.set 0 none (by simp [a1, h0])
      let a3 := a2.set 1 v1 (by simp [a2, a1, h1])
      a3.set 0 v2 (by simp [a3, a2, a1, h0])
    else arr
  else arr

set_option compiler.extract_closed false in
@[noinline] def paramOverwriteCoalesce (arr : Array UInt32) (w x y z : UInt32) : Array UInt32 :=
  if h0 : 0 < arr.size then
    if h1 : 1 < arr.size then
      let a1 := arr.set 0 w h0
      let a2 := a1.set 0 x (by simp [a1, h0])
      let a3 := a2.set 0 y (by simp [a2, a1, h0])
      a3.set 1 z (by simp [a3, a2, a1, h1])
    else arr
  else arr

def main : IO Unit := do
  let p1 := dynBitpackProbe 3 11 1
  let p2 := dynBitpackProbe 5 5 0
  let d1 := zeroCapDrop 17 25
  let (escArr, escLast) := zeroCapEscape 17 25
  let mOut := mixedOptionOverwrite #[some 777, some 888] (some 999) none
  let pOut := paramOverwriteCoalesce #[10, 20, 30] 111 222 333 444
  IO.println s!\"{p1},{p2},{d1},{escArr.size},{escArr[0]!},{escLast},{mOut[0]!},{mOut[1]!},{pOut[0]!},{pOut[1]!},{pOut[2]!}\"
"
  let dir ← IO.FS.createTempDir
  try
    let file := dir / "Wave10ExecProbe.lean"
    let bin := dir / "wave10_exec_probe"
    IO.FS.writeFile file execSrc
    withElaboratedFile file.toString `Wave10ExecProbe do
      let accepted ← acceptedCopies
      let (mRaw, _, _) ← IngestValidate.ingestValidatedModule (loops := accepted)
      let (mOpt, stages) := Decision.optimizeWith true mRaw
      let some bpDecl := mOpt.findDecl? "l_dynBitpackProbe"
        | throwError s!"missing l_dynBitpackProbe in {mOpt.decls.map (·.name)}"
      unless bpDecl.body.isCallFree do
        throwError s!"expected l_dynBitpackProbe to be 100% call-free via BitpackArray, got callees={bpDecl.body.callees}"
      let some zdDecl := mOpt.findDecl? "l_zeroCapDrop"
        | throwError s!"missing l_zeroCapDrop in {mOpt.decls.map (·.name)}"
      unless zdDecl.body.isCallFree do
        throwError s!"expected l_zeroCapDrop to be call-free after UnboxScalarArray, got callees={zdDecl.body.callees}"
      let bpSites := (stages.find? (·.pass == "bitpack-array")).map (·.sites) |>.getD []
      let uaSites := (stages.find? (·.pass == "unbox-scalar-array")).map (·.sites) |>.getD []
      unless bpSites.any (fun r => r.decl == "l_dynBitpackProbe" && r.why?.isNone) do
        throwError s!"expected bitpack-array Applied Decision on l_dynBitpackProbe, got {bpSites.map (·.decl)}"
      unless uaSites.any (fun r => r.decl == "l_zeroCapDrop" && r.why?.isNone) do
        throwError s!"expected unbox-scalar-array Applied Decision on l_zeroCapDrop, got {uaSites.map (·.decl)}"
      unless uaSites.any (fun r => r.decl == "l_paramOverwriteCoalesce" && r.why?.isNone) do
        throwError s!"expected unbox-scalar-array coalesceOverwrite Applied Decision on l_paramOverwriteCoalesce, got {uaSites.map (·.decl)}"
    let (nativeMod, _, _) ← buildExecutable file.toString bin.toString .hybrid (ltoMode := "off")
    for sym in ["l_dynBitpackProbe", "l_zeroCapDrop", "l_zeroCapEscape", "l_mixedOptionOverwrite", "l_paramOverwriteCoalesce"] do
      unless (nativeMod.findDecl? sym).isSome do
        throwError s!"expected {sym} to compile natively, got {nativeMod.decls.map (·.name)}"
    let out ← IO.Process.output { cmd := bin.toString }
    unless out.exitCode == 0 do
      throwError s!"wave10_exec_probe exited with {out.exitCode}: {out.stderr}"
    let want := "126,16,42,2,17,25,none,(some 999),333,444,30\n"
    unless out.stdout == want do
      throwError s!"unexpected wave10_exec_probe stdout: got {repr out.stdout}, want {repr want}"
  finally
    IO.FS.removeDirAll dir

-- 6. Pure-kernel axiom cone verification on Wave 10 root theorems
private def wave10AuditedRoots : List Name :=
  [ ``LeanNative.Semantics.refinesOn_of_repIso
  , ``LeanNative.Semantics.equivOn_of_repIso
  , ``LeanNative.Semantics.aliased_escape_breaks_rep_iso
  , ``LeanNative.Semantics.leBytes_get_sim
  , ``LeanNative.Semantics.leBytes_set_sim
  , ``LeanNative.Semantics.bitpack_get_sim
  , ``LeanNative.Semantics.bitpack_set_sim
  , ``LeanNative.Semantics.bitpack_unmasked_write_corrupts_neighbor
  , ``LeanNative.Semantics.bitpack_overflow_write_corrupts_neighbor
  , ``LeanNative.Semantics.lifeStepMask64_lane_eq
  , ``LeanNative.Semantics.threePlane_sum8_collides_zero_and_eight
  , ``LeanNative.Proofs.Passes.UnboxScalarArrayProofs.slotRepOK_of_write
  , ``LeanNative.Proofs.Passes.UnboxScalarArrayProofs.slotRepOK_read
  , ``LeanNative.Proofs.Passes.UnboxScalarArrayProofs.unboxScalarArray_contractFrom
  , ``LeanNative.Proofs.Passes.UnboxScalarArrayProofs.leBytesIso_lnir_refinesOn
  , ``LeanNative.Proofs.Passes.UnboxScalarArrayProofs.witness_mixedSlot_preserves_unknown_slot_fset
  , ``LeanNative.Proofs.Passes.UnboxScalarArrayProofs.cFsetMixedExt_spec
  , ``LeanNative.Proofs.Passes.UnboxScalarArrayProofs.cFsetMixedExt_displaced_ptr_frees_child
  , ``LeanNative.Proofs.Passes.UnboxScalarArrayProofs.witness_localVec2_eliminates_all_calls
  , ``LeanNative.Proofs.Passes.UnboxScalarArrayProofs.witness_overwriteSlot_coalesces
  , ``LeanNative.Proofs.Passes.UnboxScalarArrayProofs.buggySlot0_not_modRefines
  , ``LeanNative.Proofs.Passes.BitpackArrayProofs.bitpackArray_contractFrom
  , ``LeanNative.Proofs.Passes.BitpackArrayProofs.witness_cyclic_bitpack_eliminates_all_calls
  , ``LeanNative.Proofs.Passes.BitpackArrayProofs.buggyUnmaskedSet_not_modRefines
  , ``LeanNative.Proofs.Passes.PipelineRefines.optimizeModule_refines
  , ``LeanNative.Proofs.Passes.PipelineUp.optimizeModule_refinesUpFrom ]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let vs := LeanNative.Proofs.auditCone env wave10AuditedRoots
  unless vs.isEmpty do
    throwError "[Wave10RepIsoTests] transitive axiom/flag cone violation: {vs}"

end LeanNative.Tests.Wave10RepIsoTests
