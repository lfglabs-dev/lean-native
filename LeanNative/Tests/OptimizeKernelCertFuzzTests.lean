import LeanNative.Tests.OptimizeKernelCertTests

/-!
# Kernel-Checked Certificates: Replay Fallback and Random Cones (`LeanNative.Tests.OptimizeKernelCertFuzzTests`)

The second part of `LeanNative.Tests.OptimizeKernelCertTests`, a module of its own so that each part stays within the time
limit of one module on slow machines. It checks that `runOptimizeWith` drops only the cones whose certificate fails, and that
random cones are all certified.
-/

namespace LeanNative.Tests.OptimizeKernelCert

open Lean Elab
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Backend.FastCheck
open LeanNative.Driver.Optimize

/-- Per-cone replay fallback in `runOptimizeWith`:
    1. Independent unrenderable (`.sdiv` + MBA DAG) cone alongside `add_zero`: `.sdiv` drops cleanly
       (`certified = false, dag_landed = false`) while `add_zero` certifies.
    2. `cleanNameOf` collision (`l_A.B` vs `l_A_B`, both with MBA DAG rewrites): `l_A_B` drops and rolls
       back its DAG landing without causing a duplicate-declaration batch crash, while `l_A.B` and
       `l_good_add0` certify.
    3. Multi-step caller/callee rollback cascade: `l_bad_callee` fails Stage-2 replay while `l_caller`
       (which calls `l_bad_callee(2^60, v1)` and has its own MBA DAG rewrite) passes Stage-2 replay
       before `l_bad_callee` is rolled back; rolling back `l_bad_callee` causes `l_caller`'s inlined
       body to drift from `dOpt`, and the fixed-point loop rolls back `l_caller`'s own DAG landing too
       (`certified = false, dag_landed = false`) while `l_good_mba` certifies (`certified = true, dag_landed = true`). -/
private def checkPerConeReplayFallback (root : System.FilePath) : IO Unit := do
  let fakeWinBench : LNIR0.Module → List (String × String) → String → Nat → IO BenchOutcome :=
    fun _ _ _ runs => do
      let aa := (List.range runs).map fun _ => (1000, 1000)
      let ab := (List.range runs).map fun r =>
        { round := r, refNs := 1000, optNs := 500, workUnitsRef := 7, workUnitsOpt := 7,
          digestRef := 42, digestOpt := 42, errorCount := 0 : BenchSample }
      return (aa, 0, ab)
  let mbaCone (nm : String) : Decl :=
    cone nm (op 2 (.bor .i64) [0, 1] (op 3 (.band .i64) [0, 1] (op 4 (.add .i64) [2, 3] (.ret 4))))

  -- 1. Independent unrenderable `.sdiv` + trailing MBA sub-cone alongside `l_good_add0`.
  let goodDecl := cone "l_good_add0" (lit 2 0 (op 3 (.add .i64) [0, 2] (.ret 3)))
  let badDecl := cone "l_unrenderable_sdiv"
    (lit 2 1 (op 3 (.sdiv .i64) [0, 2]
      (op 4 (.bor .i64) [0, 1] (op 5 (.band .i64) [0, 1] (op 6 (.add .i64) [4, 5] (.ret 6))))))
  let mixedMod : LNIR0.Module := { moduleName := "MixedFallback", decls := [badDecl, goodDecl] }
  let outMixed := root / "mixed_fallback"
  let recp ← runOptimizeWith (outMixed / "MixedFallback.lean").toString outMixed 11
    (pure (mixedMod, [], "")) fakeWinBench
  check "mixed fallback gatePassed" recp.gatePassed
  check "mixed fallback certifiedConeCount == 1" (recp.certifiedConeCount == 1 && recp.certsEmitted)
  check "mixed fallback good certified"
    (recp.cones.any fun c => c.declName == "l_good_add0" && c.certified && c.certCandidate)
  check "mixed fallback bad dropped & dag rolled back"
    (recp.cones.any fun c =>
      c.declName == "l_unrenderable_sdiv" && c.certCandidate && c.dagProposed && !c.certified && !c.dagLanded)
  check "mixed fallback Stage-1 exists" (← (outMixed / "MixedFallbackOptimized.lean").pathExists)
  check "mixed fallback Stage-2 exists" (← (outMixed / "certs" / "Certs" / "MixedFallbackCert.lean").pathExists)

  -- 2. `cleanNameOf` collision (`l_A.B` vs `l_A_B`) + caller cascade under default `DagLand.produce`.
  let collFirst := mbaCone "l_A.B"
  let collSecond := mbaCone "l_A_B"
  let collCaller := cone "l_caller_coll"
    (.call 2 i64 "l_A_B" [0, 1]
      (op 3 (.bor .i64) [0, 1] (op 4 (.band .i64) [0, 1] (op 5 (.add .i64) [3, 4]
        (op 6 (.add .i64) [2, 5] (.ret 6))))))
  let collMod : LNIR0.Module :=
    { moduleName := "CollisionFallback", decls := [collFirst, goodDecl, collSecond, collCaller] }
  let outColl := root / "collision_fallback"
  let recpColl ← runOptimizeWith (outColl / "CollisionFallback.lean").toString outColl 11
    (pure (collMod, [], "")) fakeWinBench
  check "collision fallback gatePassed" recpColl.gatePassed
  check "collision fallback certifiedConeCount == 2"
    (recpColl.certifiedConeCount == 2 && recpColl.certsEmitted)
  check "collision fallback l_A.B certified & landed"
    (recpColl.cones.any fun c => c.declName == "l_A.B" && c.certified && c.dagLanded)
  check "collision fallback l_good_add0 certified"
    (recpColl.cones.any fun c => c.declName == "l_good_add0" && c.certified)
  check "collision fallback l_A_B dropped & dag rolled back"
    (recpColl.cones.any fun c =>
      c.declName == "l_A_B" && c.certCandidate && c.dagProposed && !c.certified && !c.dagLanded)
  check "collision fallback l_caller_coll dropped & dag rolled back"
    (recpColl.cones.any fun c =>
      c.declName == "l_caller_coll" && c.certCandidate && c.dagProposed && !c.certified && !c.dagLanded)
  check "collision fallback sweep invariant"
    (recpColl.cones.all fun c => !(c.certCandidate && !c.certified && c.dagLanded))

  -- 3. True Stage-2 replay-failure caller/callee cascade (`l_bad_callee` fails Stage-2 with unsolved
  --    goals, `l_caller_replay` passes Stage-2 before rollback, then drifts after `l_bad_callee` rolls
  --    back and must have its own MBA DAG landing rolled back on the second fixed-point step).
  let shiftDisjointTestProducer : DagEmbed.Embedded → DagLand.Candidate := fun e =>
    match e.dag.nodes[e.root]? with
    | some ⟨.add, pIdx, oIdx⟩ =>
      match e.dag.nodes[pIdx]?, e.dag.nodes[oIdx]? with
      | some ⟨.add, l1, r1⟩, some ⟨.bor, l2, r2⟩ =>
        if l1 == l2 && r1 == r2 &&
            (CongruenceDag.dagTnum e.dag l1).andDisjoint (CongruenceDag.dagTnum e.dag r1) &&
            (DagLand.produce e).tgt == e.root then
          let newRoot := e.dag.nodes.size
          { extra := #[⟨.add, oIdx, oIdx⟩]
            steps := [.mba .disjointAddOr pIdx oIdx, .refl oIdx, .cong .eqExact e.root newRoot 0 1]
            tgt := newRoot }
        else DagLand.produce e
      | _, _ => DagLand.produce e
    | _ => DagLand.produce e
  let badCallee := cone "l_bad_callee"
    (lit 2 60 (op 3 (.lshr .i64) [0, 2] (lit 4 0xF0 (op 5 (.band .i64) [1, 4]
      (op 6 (.add .i64) [3, 5] (op 7 (.bor .i64) [3, 5] (op 8 (.add .i64) [6, 7] (.ret 8))))))))
  let replayCaller := cone "l_caller_replay"
    (lit 2 (2 ^ 60) (.call 3 i64 "l_bad_callee" [2, 1]
      (op 4 (.bor .i64) [0, 1] (op 5 (.band .i64) [0, 1] (op 6 (.add .i64) [4, 5]
        (op 7 (.add .i64) [3, 6] (.ret 7)))))))
  let goodMba := mbaCone "l_good_mba"
  let cascadeMod : LNIR0.Module :=
    { moduleName := "CascadeFallback", decls := [badCallee, replayCaller, goodMba] }
  let outCasc := root / "cascade_fallback"
  let recpCasc ← runOptimizeWith (outCasc / "CascadeFallback.lean").toString outCasc 11
    (pure (cascadeMod, [], "")) fakeWinBench shiftDisjointTestProducer
  check "cascade fallback gatePassed" recpCasc.gatePassed
  check "cascade fallback certifiedConeCount == 1"
    (recpCasc.certifiedConeCount == 1 && recpCasc.certsEmitted)
  check "cascade fallback l_bad_callee dropped & dag rolled back"
    (recpCasc.cones.any fun c =>
      c.declName == "l_bad_callee" && c.certCandidate && c.dagProposed && !c.certified && !c.dagLanded)
  check "cascade fallback l_caller_replay dropped & dag rolled back"
    (recpCasc.cones.any fun c =>
      c.declName == "l_caller_replay" && c.certCandidate && c.dagProposed && !c.certified && !c.dagLanded)
  check "cascade fallback l_good_mba certified & landed"
    (recpCasc.cones.any fun c =>
      c.declName == "l_good_mba" && c.certified && c.dagLanded)
  check "cascade fallback sweep invariant"
    (recpCasc.cones.all fun c => !(c.certCandidate && !c.certified && c.dagLanded))

/-- Deterministic SplitMix64 multi-seed 5-hop fuzz generator over `{add, sub, mul, udiv, urem,
    band, bor, bxor, shl, lshr, not, neg, eq, ne, select}`: every eligible optimized cone must
    replay cleanly through both Stage-1 and Stage-2 `emitSplitArtifacts` (`0` unsolved goals). -/
private def genRandomFuzzCones (count : Nat) (seed0 : UInt64 := 0x7F4A7C159E3779B9)
    (tag : String := "r5") : List Decl := Id.run do
  let constPool : Array Nat :=
    #[0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 31, 32, 60, 63, 64, 0xF0, 0xFF, 256, 0xFF0, 0xFF00,
      2 ^ 60, 2 ^ 64 - 256, 2 ^ 64 - 16, 2 ^ 64 - 1]
  let shiftPool : Array Nat := #[0, 1, 2, 3, 4, 8, 16, 32, 56, 60, 63]
  let mut seed : UInt64 := seed0
  let mut out : Array Decl := #[]
  for idx in [0:count] do
    let mut avail : Array Nat := #[0, 1, 2]
    let mut nextDst : Nat := 3
    let mut steps : Array (Code → Code) := #[]
    for _step in [0:5] do
      let (r1, s1) := splitMix64 seed; seed := s1
      let (r2, s2) := splitMix64 seed; seed := s2
      let (r3, s3) := splitMix64 seed; seed := s3
      let a := avail[(r1.toNat) % avail.size]!
      let b := avail[(r2.toNat) % avail.size]!
      let kind := r3.toNat % 16
      if kind == 0 then
        let c := constPool[(r1.toNat / 17) % constPool.size]!
        let cVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit cVar c (op d (.band .i64) [a, cVar] k))
        avail := avail.push d
      else if kind == 1 then
        let c := constPool[(r1.toNat / 17) % constPool.size]!
        let cVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit cVar c (op d (.bor .i64) [a, cVar] k))
        avail := avail.push d
      else if kind == 2 then
        let sh := shiftPool[(r1.toNat / 19) % shiftPool.size]!
        let sVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit sVar sh (op d (.shl .i64) [a, sVar] k))
        avail := avail.push d
      else if kind == 3 then
        let sh := shiftPool[(r1.toNat / 19) % shiftPool.size]!
        let sVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit sVar sh (op d (.lshr .i64) [a, sVar] k))
        avail := avail.push d
      else if kind == 4 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.band .i64) [a, b] k)
        avail := avail.push d
      else if kind == 5 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.bor .i64) [a, b] k)
        avail := avail.push d
      else if kind == 6 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.bxor .i64) [a, b] k)
        avail := avail.push d
      else if kind == 7 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.not .i64) [a] k)
        avail := avail.push d
      else if kind == 8 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.add .i64) [a, b] k)
        avail := avail.push d
      else if kind == 9 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.sub .i64) [a, b] k)
        avail := avail.push d
      else if kind == 10 then
        let sh := shiftPool[(r1.toNat / 23) % shiftPool.size]!
        let p2 := if sh < 63 then 2 ^ sh else 1
        let cVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit cVar p2 (op d (.mul .i64) [a, cVar] k))
        avail := avail.push d
      else if kind == 11 then
        let sh := shiftPool[(r1.toNat / 23) % shiftPool.size]!
        let p2 := if sh < 63 then 2 ^ sh else 1
        let cVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit cVar p2 (op d (.udiv .i64) [a, cVar] k))
        avail := avail.push d
      else if kind == 12 then
        let oddPool : Array Nat := #[3, 5, 7, 9, 11, 13, 15, 8, 16, 256]
        let dv := oddPool[(r1.toNat / 29) % oddPool.size]!
        let dVar := nextDst; let rVar := nextDst + 1; let zVar := nextDst + 2
        let cmpVar := nextDst + 3; let selVar := nextDst + 4; nextDst := nextDst + 5
        steps := steps.push (fun k =>
          lit dVar dv (op rVar (.urem .i64) [a, dVar]
            (lit zVar 0 (.letOp cmpVar (.scalar .i1) (.eq .i64) [rVar, zVar]
              (op selVar (.select .i64) [cmpVar, a, b] k)))))
        avail := avail.push selVar
      else if kind == 13 then
        let c := avail[(r3.toNat / 31) % avail.size]!
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.select .i64) [c, a, b] k)
        avail := avail.push d
      else if kind == 14 then
        -- MBA `(a ||| b) + (a &&& b)` or `(a ^^^ b) + ((a &&& b) <<< 1)`
        let o1 := nextDst; let o2 := nextDst + 1; let sVar := nextDst + 2
        let shVar := nextDst + 3; let d := nextDst + 4; nextDst := nextDst + 5
        if r1.toNat % 2 == 0 then
          steps := steps.push (fun k =>
            op o1 (.bor .i64) [a, b] (op o2 (.band .i64) [a, b] (op d (.add .i64) [o1, o2] k)))
        else
          steps := steps.push (fun k =>
            op o1 (.bxor .i64) [a, b] (op o2 (.band .i64) [a, b]
              (lit sVar 1 (op shVar (.shl .i64) [o2, sVar] (op d (.add .i64) [o1, shVar] k)))))
        avail := avail.push d
      else
        let zVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit zVar 0 (op d (.add .i64) [a, zVar] k))
        avail := avail.push d
    let retVar := avail.back!
    let body := steps.foldr (fun f k => f k) (.ret retVar)
    out := out.push (cone s!"fuzz_{tag}_{idx}" body 3)
  return out.toList

private def checkRandomConesFuzz (root : System.FilePath) : IO Unit := do
  let fuzzDecls :=
    genRandomFuzzCones 300 0x7F4A7C159E3779B9 "s0" ++
    genRandomFuzzCones 300 2222 "s2222"
  let fuzzMod : LNIR0.Module := { moduleName := "FuzzCertFixture", decls := fuzzDecls }
  let fuzzOptMod := optimizeModuleCore (proposeDagModule DagLand.produce [] fuzzMod)
  let fuzzTriples := fuzzDecls.filterMap fun dRef =>
    (fuzzOptMod.findDecl? dRef.name).bind fun dOpt =>
      let fc := fastCheckDeclPair dRef dOpt fuzzDecls fuzzOptMod.decls
      if coneCertEligible dRef dOpt fc then some (dRef, dOpt, fc) else none
  check s!"fuzz generated >= 300 eligible cones (got {fuzzTriples.length})" (fuzzTriples.length ≥ 300)
  let (_, _, names) ← emitSplitArtifacts (root / "fuzz") "FuzzCertFixture"
    fuzzDecls fuzzOptMod.decls fuzzTriples
  check s!"all {fuzzTriples.length} random fuzz cones certified ({names.length})"
    (names.length == fuzzTriples.length)

def kernelCertFuzz : IO Unit := do
  let root ← IO.FS.createTempDir
  try
    checkPerConeReplayFallback root
    checkRandomConesFuzz root
  finally
    IO.FS.removeDirAll root

#eval kernelCertFuzz

end LeanNative.Tests.OptimizeKernelCert
