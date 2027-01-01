import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Driver.BuildExe
import LeanNative.Transform.Pipeline
import LeanNative.Transform.Decision.RangeSpec
import LeanNative.Proofs.Ingest.LCNFEvalWit
import LeanNative.Proofs.Continuity.IngestEmitContinuity
import LeanNative.Proofs.Passes.PipelineRefines

/-!
# Wave 9: `LCNF del` Ingestion, Stdlib `Array`/`ByteArray` Loop Provenance, Generalized `RangePlan` & `NatCountdownSpec` Retirement Tests
(`LeanNative.Tests.Wave9CoverageTests`)
-/

namespace LeanNative.Tests.Wave9CoverageTests

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Analysis
open LeanNative.Transform
open LeanNative.Driver.BuildExe
open LeanNative.Proofs.Passes

private def countCallsTo (sym : String) (c : Code) : Nat :=
  (c.callees.filter (· == sym)).length

-- 1. Pipeline retirement check: 16 stages (`unbox-scalar-array` & `bitpack-array` added in Wave 10),
--    `nat-countdown-spec` retired from `defaultPasses`, and `RangeSpec` itself specializes `NatCountdownSpecProofs.ref`!
#guard defaultPasses.length == 16
#guard !(defaultPasses.any (·.name == "nat-countdown-spec"))
#guard ((optimizeModuleCore LeanNative.Proofs.Passes.NatCountdownSpecProofs.ref).decls.map (·.body) !=
  LeanNative.Proofs.Passes.NatCountdownSpecProofs.ref.decls.map (·.body))

-- 2a. `RangePlan` allocating-round unlock: a self-tail-calling `Nat` loop that allocates a pair
--     in each round (`r.allocs == true`, `r.applies == false`) receives a certified `RangeSpec.Plan`
--     eliminating `lean_native_rt_nat_dec_lt` and `lean_native_rt_nat_add` on the fast loop path.
private def allocLoop (step : String) : LNIR0.Decl :=
  { name := "allocLoop"
    params := [⟨0, "i", .obj, false⟩, ⟨1, "n", .obj, false⟩, ⟨2, "acc", .obj, false⟩]
    retTy := .obj
    recursive := true
    body :=
      .letLit 9 .obj (.imm 1) <|
      .call 3 (.scalar .i8) "lean_native_rt_nat_dec_lt" [0, 1] <|
      .cases 3
        [ .litAlt (.word .i8 0) (.ret 2)
        , .litAlt (.word .i8 1) (
            .call 5 .obj step [0, 9] <|
            .call 7 .obj "lean_native_rt_nat_add" [5, 0] <|
            .alloc 6 0 [7, 2] [] <|
            .call 8 .obj "allocLoop" [5, 1, 6] (.ret 8)) ]
        none }
private def allocLoopDecl : LNIR0.Decl := allocLoop "lean_native_rt_nat_add"

#guard match RangePlan.plan allocLoopDecl with
  | some p => (RangeSpec.trDecl p allocLoopDecl).isOk
  | none => false

-- The one returned call of itself is a jump in both arms.
#guard countCallsTo "allocLoop" allocLoopDecl.body == 1
#guard match RangePlan.plan allocLoopDecl with
  | some p => match RangeSpec.trDecl p allocLoopDecl with
    | .ok c => countCallsTo "allocLoop" c == 0
    | .error _ => false
  | none => false

-- After each round the slow arm goes back to the tests, by a jump, with one exception: a test that has failed will fail
-- in every later round. By `RangeSpecBack.trDecl_back` code that starts with the shared fast loop has the slow arm `slow`
-- below in the loop `L.outer` around the tests; a loop that the body had before does not count.
private def backToTests (d : LNIR0.Decl) : Option Bool :=
  (RangePlan.plan d).bind fun p => p.cfg.loop.bind fun L =>
    match RangeSpec.trDecl p d, RangeSpec.tr (p.cfg.slow L) false [] [] d.body with
    | .ok (.jp i _ _ k), .ok slow =>
      some (i == L.shared.id && countCallsTo d.name k == 0 && RangePlan.reachesJp L.outer.id [] slow)
    | .ok _, .ok _ => some false
    | _, _ => none
-- This loop counts up to a bound that it passes on, so a counter or a bound that is too large stays too large.
#guard backToTests allocLoopDecl == some false
-- A countdown may come below the limit. That it then ends soon is tested by programs in the self-test of the driver.
#guard backToTests (RangeSpecWitness.countdown id) == some true
#guard backToTests (allocLoop "lean_native_rt_nat_sub") == some true
#guard backToTests (allocLoop "lean_native_rt_nat_div") == some true

-- **The fast loop has one way in, where that helps.** A caller that passes literals for all that the loop reads up to its first choice
-- lets LLVM count the rounds, if the loop it copies has no second way in. So there the loop is two functions. The first is the
-- tests, one loop, and one call of the second. The second is the loop around the tests, and calls neither of the two: the
-- stack does not grow with the rounds.
private def calledWith (x : Code → Code) (d : LNIR0.Decl) (acc : Code → Code := (.letLit 1 (.scalar .i64) (.word .i64 7) ·)) : LNIR0.Module :=
  let caller := { name := "g", params := [⟨2, "n", .obj, false⟩, ⟨3, "w", .scalar .i64, false⟩], retTy := .scalar .i64
                  body := x <| acc <| .call 9 (.scalar .i64) d.name [0, 1] (.ret 9) }
  { RangeSpecWitness.alone d with decls := [d, caller] }
private def rounds (x : Nat) : Code → Code := (.letLit 0 .obj (.imm x) ·)
private def ranged (m : LNIR0.Module) : List LNIR0.Decl := (RangeSpec.runModule RangePlan.plan m).decls
mutual
-- The loops made of join points.
private def loops : Code → Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => loops k
  | .cases _ as df => loopsAlts as + loopsOpt df
  | .jp i _ b k => (if RangePlan.reachesJp i [] b then 1 else 0) + loops b + loops k
  | .guard _ a b => loops a + loops b
  | .ret _ | .jmp .. | .unreachable => 0
private def loopsAlts : List (Alt Code) → Nat
  | [] => 0
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => loops b + loopsAlts as
private def loopsOpt : Option Code → Nat
  | none => 0
  | some c => loops c
end
private def splits (d : LNIR0.Decl) (ds : List LNIR0.Decl) : Bool :=
  match ds with
  | [f, _, slow] =>
    f.name == d.name && slow.name == d.name ++ "._slow" && slow.params == d.params && slow.retTy == d.retTy &&
    loops f.body == loops d.body + 1 && countCallsTo slow.name f.body == 1 && countCallsTo f.name f.body == 0 &&
    loops slow.body == 2 * loops d.body + 2 && countCallsTo slow.name slow.body == 0 && countCallsTo f.name slow.body == 0
  | _ => false
-- One function, in which the fast loop has two ways in: from the first tests, and from the loop around the second ones.
private def together (d : LNIR0.Decl) (ds : List LNIR0.Decl) : Bool :=
  (ds.find? (·.name == d.name)).any (fun f => loops f.body == 2 * loops d.body + 2 && countCallsTo f.name f.body == 0) &&
  !ds.any (isCold ·.name)
private def counted : LNIR0.Module := calledWith (rounds 8) (RangeSpecWitness.countdown id)
#guard splits (RangeSpecWitness.countdown id) (ranged counted)
-- The form before, which is what `rewrite` alone gives, does not pass.
#guard !splits (RangeSpecWitness.countdown id) (RangeSpec.rewrite RangePlan.plan counted).decls
#guard together (RangeSpecWitness.countdown id) (RangeSpec.rewrite RangePlan.plan counted).decls
-- The accumulator is not read before the first choice, so it may be anything.
#guard splits (RangeSpecWitness.countdown id) (ranged (calledWith (rounds 8) (RangeSpecWitness.countdown id) (.letOp 1 (.scalar .i64) (.add .i64) [3, 3] ·)))
-- Where no caller says how many rounds follow, the second function would only cost a call: no caller at all, a number from
-- elsewhere, a literal for the accumulator only. A call of the loop by itself does not count.
#guard together (RangeSpecWitness.countdown id) (ranged (RangeSpecWitness.alone (RangeSpecWitness.countdown id)))
#guard together (RangeSpecWitness.countdown id) (ranged (calledWith (.call 0 .obj "lean_native_rt_nat_add" [2, 2] ·) (RangeSpecWitness.countdown id)))
#guard (RangeSpec.outerCalls (RangeSpecWitness.alone (RangeSpecWitness.countdown id))).filter (·.1 == "f") == []
#guard (RangeSpec.outerCalls counted).filter (·.1 == "f") == [("f", [true, true])]
-- A loop without a way back has no loop around its tests, and nothing to move.
#guard (ranged { RangeSpecWitness.alone allocLoopDecl with
    decls := [allocLoopDecl, { RangeSpecWitness.countdown id with
      name := "g", body := .letLit 2 .obj (.imm 8) <| .call 3 .obj "allocLoop" [2, 2, 2] (.ret 1) }] }).map (·.name) == ["allocLoop", "g"]
-- The second function may not call the first one, or the stack would grow.
private def onMiss (b : Code) : LNIR0.Decl :=
  { RangeSpecWitness.countdown id with body := .cases 1 [.litAlt (.word .i64 0) (.ret 1)] (some (.jp 7 [⟨20, "x", .obj, false⟩, ⟨21, "w", .scalar .i64, false⟩] b (.jmp 7 [0, 1]))) }
#guard (Outline.cut 7 (onMiss (.call 9 (.scalar .i64) "h" [20, 21] (.ret 9)))).isSome
#guard (Outline.cut 7 (onMiss (.call 9 (.scalar .i64) "f" [20, 21] (.ret 9)))).isNone
-- LLVM is told that the second function seldom runs, as a hint not to copy it back, and only that one. The parser reads the mark.
#guard match Backend.LLVMLower.emitModuleLLVM? (RangeSpec.runModule RangePlan.plan counted) with
  | some t =>
    let heads := (t.splitOn "\n").filter (·.startsWith "define ")
    heads.map (fun l => ((l.splitOn "@f._slow(").length, l.endsWith ") cold {")) == [(1, false), (1, false), (2, true)] &&
    (Backend.LLVMAst.parseModule t).map Backend.LLVMAst.PP.ppModule == some t
  | none => false
-- The printer goes by the name alone: a user's function with such a name is marked too, and the parser reads it.
#guard match Backend.LLVMLower.emitModuleLLVM? { counted with decls := [{ RangeSpecWitness.countdown id with name := "g._slow", body := .ret 1 }] } with
  | some t =>
    (t.splitOn "\n").any (fun l => l.startsWith "define " && (l.splitOn "@g._slow(").length == 2 && l.endsWith ") cold {") &&
    (Backend.LLVMAst.parseModule t).map Backend.LLVMAst.PP.ppModule == some t
  | none => false
-- Where the name is taken, by a function or by a call, the loop stays in one piece.
#guard (ranged { counted with decls := counted.decls ++ [{ RangeSpecWitness.countdown id with name := "f._slow", body := .ret 1 }] }).map
  (fun d => (d.name, loops d.body)) == [("f", 2), ("g", 0), ("f._slow", 0)]
#guard together (RangeSpecWitness.countdown id) (ranged { counted with externSigs := [("g._slow", [], .obj)] })
-- A call of a name that nothing declares stops the whole pass before that (`typed`); `Outline.run` refuses it by itself too.
#guard Outline.unused counted && !Outline.unused { counted with decls := counted.decls ++ [{ RangeSpecWitness.countdown id with
    name := "h", body := .call 3 (.scalar .i64) "f._slow" [0, 1] (.ret 3) }] }
-- The new function gets the parameters and nothing else.
#guard (Outline.cut 7 (onMiss (.call 9 (.scalar .i64) "h" [20, 1] (.ret 9)))).isSome
#guard (Outline.cut 7 (let d := onMiss (.call 9 (.scalar .i64) "h" [30, 21] (.ret 9)); { d with body := .letLit 30 .obj (.imm 1) d.body })).isNone

-- `f x acc = if x == 0 then acc else f (g (f1 x 2) 1) x.toUInt64`
private def shrinking (f1 g : String) : LNIR0.Decl :=
  { RangeSpecWitness.countdown id with
    body :=
      .letLit 2 .obj (.imm 0) <| .call 3 (.scalar .i8) "lean_native_rt_nat_dec_eq" [0, 2] <|
      .cases 3 [.litAlt (.word .i8 1) (.ret 1), .litAlt (.word .i8 0) <|
        .letLit 4 .obj (.imm 1) <| .letLit 6 .obj (.imm 2) <| .call 5 .obj f1 [0, 6] <| .call 7 .obj g [5, 4] <|
        .call 8 (.scalar .i64) "lean_native_rt_uint64_of_nat" [0] <|
        .call 9 (.scalar .i64) "f" [7, 8] (.ret 9)] none }
#guard backToTests (shrinking "lean_native_rt_nat_sub" "lean_native_rt_nat_add") == some true
#guard backToTests (shrinking "lean_native_rt_nat_shiftr" "lean_native_rt_nat_add") == some true

-- `stay` alone, for the tests that `x0` and `x1` are small, that `x0 ≤ x1`, and that a field of `x2` is small.
private def three : List Param := [⟨0, "x", .obj, false⟩, ⟨1, "y", .obj, false⟩, ⟨2, "z", .obj, false⟩]
private def stays (ts : List RangeSpec.Test) (k : Code) : Bool :=
  RangeSpec.stay "f" three ts (three.map fun p => (p.id, p.id, true)) k
private def next (args : List VarId) : Code := .call 9 .obj "f" args (.ret 9)
private def grow (d a b : VarId) : Code → Code := .call d .obj "lean_native_rt_nat_add" [a, b]
#guard stays [.small 0 7, .small 1 7] (grow 5 0 8 <| grow 6 5 5 <| .letOp 7 .obj .copy [6] <| next [7, 1, 2])
#guard stays [.small 0 7, .le 0 1] (grow 5 0 8 <| next [5, 1, 2])
#guard stays [.field 2 0 7] (grow 5 0 8 <| next [5, 1, 2])
-- One test with a chance is enough, on one path.
#guard !stays [.small 0 7, .small 1 7] (grow 5 0 8 <| next [5, 5, 2])
#guard !stays [.small 0 7, .le 0 1] (grow 5 1 8 <| next [0, 5, 2])
#guard !stays [.field 2 0 7] (.alloc 5 0 [0] [] <| next [0, 1, 5])
#guard !stays [.small 0 7] (.cases 8 [.litAlt (.word .i8 0) (next [0, 1, 2])] (some (next [1, 1, 2])))
-- Any other way to a value is a chance: another function, a constant, a field, an element, a parameter of a join point, a name bound again.
#guard ["lean_native_rt_uint64_to_nat", "lean_native_rt_nat_abs", "lean_native_rt_array_get_size", "lean_native_rt_nat_mul", "g"].all fun f =>
  !stays [.small 0 7] (.call 5 .obj f [0] <| next [5, 1, 2])
#guard !stays [.small 0 7] (.letLit 5 .obj (.imm 3) <| next [5, 1, 2])
#guard !stays [.small 0 7] (.letOp 5 .obj (.projObj 0) [2] <| next [5, 1, 2])
#guard !stays [.small 0 7] (.jp 3 [⟨0, "x", .obj, false⟩] (next [0, 1, 2]) (.jmp 3 [8]))
#guard !stays [.small 0 7] (.cases 8 [.ctorAlt 0 [0] [] (next [0, 1, 2])] none)
#guard !stays [.small 0 7] (grow 5 0 0 <| .call 5 .obj "g" [] <| next [5, 1, 2])
-- A call of `f` that is not returned at once does not go to the next round.
#guard stays [.small 0 7] (.call 9 .obj "f" [8, 8, 8] <| grow 5 0 9 <| next [5, 1, 2])

-- The time to look for a way back does not double with each link of a chain of sums or copies.
private def chain (n : Nat) (k : Code) : Code :=
  (List.range n).foldr (fun i k => grow (12 + i) (11 + i) (10 + i) (.letOp (1000 + i) .obj .copy [12 + i] k)) k
#guard stays [.small 0 7] (grow 10 0 0 <| grow 11 0 0 <| chain 900 <| next [1899, 1, 2])
-- The time to look at nested inner loops does not double with each level.
private def nested : Nat → Code
  | 0 => .call 9 (.scalar .i64) "f" [0, 1] (.ret 9)
  | n + 1 => .jp n [] (.cases 1 [.litAlt (.word .i64 0) (.jmp n [])] (some (nested n))) (.jmp n [])
#guard (RangePlan.round "f" [] (nested 60)).back
private def nestedCountdown (n : Nat) : LNIR0.Decl :=
  { RangeSpecWitness.countdown id with
    body :=
      .letLit 2 .obj (.imm 0) <| .call 3 (.scalar .i8) "lean_native_rt_nat_dec_eq" [0, 2] <|
      .cases 3 [.litAlt (.word .i8 1) (.ret 1), .litAlt (.word .i8 0) <|
        .letLit 4 .obj (.imm 1) <| .call 5 .obj "lean_native_rt_nat_sub" [0, 4] <| deep n] none }
where deep : Nat → Code
  | 0 => .call 9 (.scalar .i64) "f" [5, 1] (.ret 9)
  | n + 1 => .jp n [] (.cases 1 [.litAlt (.word .i64 0) (.jmp n [])] (some (deep n))) (.jmp n [])
#guard backToTests (nestedCountdown 5) == some true
#guard splits (nestedCountdown 5) (ranged (calledWith (rounds 8) (nestedCountdown 5)))
-- The ids of the loops, `L.id` and `L.id + 1`, may not be ids of join points of the body: this one has the join point 7.
-- `L.id + 2`, the shared fast loop, may be one: no jump to it is in the scope of the body.
private def joined : LNIR0.Decl :=
  { RangeSpecWitness.countdown id with
    body :=
      .letLit 2 .obj (.imm 0) <| .call 3 (.scalar .i8) "lean_native_rt_nat_dec_eq" [0, 2] <|
      .cases 3 [.litAlt (.word .i8 1) (.ret 1), .litAlt (.word .i8 0) <|
        .letLit 4 .obj (.imm 1) <| .call 5 .obj "lean_native_rt_nat_sub" [0, 4] <|
        .jp 7 [⟨20, "x", .obj, false⟩] (.call 9 (.scalar .i64) "f" [20, 1] (.ret 9)) (.jmp 7 [5])] none }
#guard (RangePlan.plan joined).map (fun p => (p.cfg.loop.map (·.id), p.cfg.loop.map (·.outer.id), p.cfg.loop.map (·.shared.id))) == some (some 8, some 9, some 10)
#guard (RangePlan.plan joined).map (fun p => [5, 6, 7, 8].map fun i =>
    (RangeSpec.trDecl { p with cfg := { p.cfg with loop := p.cfg.loop.map ({ · with id := i }) } } joined).isOk) ==
  some [true, false, false, true]
-- The heads of the loops and the second copy of the tests do not count as growth: this loop is exactly at the limit, and one more instruction is too much.
private def paddedCountdown (n : Nat) : LNIR0.Decl :=
  RangeSpecWitness.countdown fun k => (List.range n).foldr (fun _ k => .letLit 8 (.scalar .i64) (.word .i64 0) k) k
#guard (RangePlan.plan (paddedCountdown 57)).isSome
#guard (RangePlan.plan (paddedCountdown 58)).isNone

-- 2a-bis. Two-sided element-load threshold pin (`RangePlan.stores`):
-- Adding 1 extra `Nat` operation (`dec_lt` on `0` & `4`, 3 removed `Nat` ops total) + 1 opaque call `"g"`
-- to `countdown` requires `perCall = 8` without an element load/store (`isNone`), whereas adding
-- `lean_native_rt_byte_array_fget` sets `Round.store = true` (`perCall = 3` <= 3 removed ops -> `isSome`).
private def loadThresholdCountdown (withLoad : Bool) : LNIR0.Decl :=
  RangeSpecWitness.countdown fun k =>
    .call 10 (.scalar .i8) "lean_native_rt_nat_dec_lt" [0, 4] <|
    (if withLoad then .call 11 (.scalar .i8) "lean_native_rt_byte_array_fget" [4, 4] else id) <|
    .call 12 (.scalar .i64) "g" [1] k
#guard (RangePlan.plan (loadThresholdCountdown false)).isNone
#guard (RangePlan.plan (loadThresholdCountdown true)).isSome
#guard backToTests (loadThresholdCountdown true) == some true

-- The same with a `ByteArray` where one belongs: `f n acc bs = if n == 0 then acc else let _ := 0 < 1; let _ := bs[0]; g acc; f (n - 1) (acc >>> 1) bs`.
private def loadedCountdown (withLoad : Bool) : LNIR0.Decl :=
  { name := "f", params := [⟨0, "n", .obj, false⟩, ⟨1, "acc", .scalar .i64, false⟩, ⟨20, "bs", .obj, false⟩]
    retTy := .scalar .i64, recursive := true
    body :=
      .letLit 2 .obj (.imm 0) <| .call 3 (.scalar .i8) "lean_native_rt_nat_dec_eq" [0, 2] <|
      .cases 3 [.litAlt (.word .i8 1) (.ret 1), .litAlt (.word .i8 0) <|
        .letLit 4 .obj (.imm 1) <| .call 10 (.scalar .i8) "lean_native_rt_nat_dec_lt" [2, 0] <|
        (if withLoad then .call 11 (.scalar .i8) "lean_native_rt_byte_array_fget" [20, 2] else id) <|
        .call 12 (.scalar .i64) "g" [1] <|
        .call 5 .obj "lean_native_rt_nat_sub" [0, 4] <| .letLit 6 (.scalar .i64) (.word .i64 1) <|
        .letOp 7 (.scalar .i64) (.lshr .i64) [1, 6] <|
        .call 9 (.scalar .i64) "f" [5, 7, 20] (.ret 9)] none }
#guard (RangePlan.plan (loadedCountdown false)).isNone
#guard backToTests (loadedCountdown true) == some true

-- Loops with element loads from source, with the plan and the way back that the compiler gives them. `loadedCountdown` counts
-- down and loads in the last round only. In `scanBytes` the parameter `prev` can be big in the first round and is a loaded byte
-- in all later ones. `scanTo` counts up and passes its other numbers on, so what is too big stays too big, and a way back would only cost code.
run_cmd do
  let src := "
@[noinline] def mixByte (w : UInt64) (b : UInt8) : UInt64 := w ^^^ b.toUInt64
@[noinline] def loadedCountdown (a : ByteArray) (ha : 0 < a.size) (n : Nat) (w : UInt64) : UInt64 :=
  if n = 0 then w
  else if n = 1 then loadedCountdown a ha (n - 1) (mixByte w a[0])
  else loadedCountdown a ha (n - 1) w
termination_by n
@[noinline] def crc8 : Nat → UInt32 → UInt32
  | 0, crc => crc
  | k + 1, crc => crc8 k (if (crc &&& 1) == 1 then (crc >>> 1) ^^^ 0x82F63B78 else crc >>> 1)
@[noinline] def scanBytes (bs : ByteArray) (i prev : Nat) (crc : UInt32) : UInt32 :=
  if i < bs.size then
    let b := bs.get! i
    scanBytes bs (i + 1) b.toNat (if prev == b.toNat then crc else crc8 8 (crc ^^^ b.toUInt32))
  else crc
termination_by bs.size - i
@[noinline] def scanTo (bs : ByteArray) (stop skip i : Nat) (crc : UInt32) : UInt32 :=
  if i < stop then scanTo bs stop skip (i + 1) (if i == skip then crc else crc8 8 (crc ^^^ (bs.get! i).toUInt32)) else crc
termination_by stop - i
"
  let dir ← IO.FS.createTempDir
  try
    let file := dir / "LoadProbe.lean"
    IO.FS.writeFile file src
    withElaboratedFile file.toString `LoadProbe do
      let (m, _) ← IngestValidate.ingestValidatedModule (loops := ← acceptedCopies)
      let m := (defaultPasses.takeWhile (·.name != "range-spec")).foldl (fun m p => p.runModule m) (unpackLoops m)
      for (f, back) in [("l_loadedCountdown", true), ("l_scanBytes", true), ("l_scanTo", false)] do
        let ds := m.decls.filter fun d => f.isPrefixOf d.name && (RangePlan.round d.name [] d.body).back
        unless ds.length == 1 && ds.all (fun d => backToTests d == some back && (RangePlan.round d.name [] d.body).store) do
          throwError s!"{f}: expected one loop with a load, a plan and way back = {back}, got {ds.map fun d => (d.name, backToTests d)}"
  finally
    IO.FS.removeDirAll dir

-- 2b. Negative pin: closure-calling rounds (`lean_native_rt_apply_1`) remain refused with `.round`.
private def applyLoopDecl : LNIR0.Decl :=
  { allocLoopDecl with
    name := "applyLoop"
    body :=
      .letLit 9 .obj (.imm 1) <|
      .call 3 (.scalar .i8) "lean_native_rt_nat_dec_lt" [0, 1] <|
      .cases 3
        [ .litAlt (.word .i8 0) (.ret 2)
        , .litAlt (.word .i8 1) (
            .call 5 .obj "lean_native_rt_nat_add" [0, 9] <|
            .call 6 .obj "lean_native_rt_apply_1" [2, 5] <|
            .call 8 .obj "applyLoop" [5, 1, 6] (.ret 8)) ]
        none }

#guard match RangePlan.choose applyLoopDecl with
  | .error .round => true
  | _ => false

-- 3. `RangePlan` cyclic internal `.jp` unlock (`s.tails.isEmpty && hasCyclicJp d.body`):
--    Entry parameter `.small 0` test is synthesized and the cyclic `.jp` body demotes `Nat` calls to `i64`.
private def cyclicJpLoopDecl : LNIR0.Decl :=
  { name := "cyclicJpSum"
    params := [⟨0, "n", .obj, false⟩]
    retTy := .obj
    recursive := false
    body :=
      .letLit 1 .obj (.imm 0) <|
      .letLit 9 .obj (.imm 1) <|
      .jp 0 [⟨2, "i", .obj, false⟩, ⟨3, "acc", .obj, false⟩]
        (.call 4 (.scalar .i8) "lean_native_rt_nat_dec_lt" [2, 0] <|
         .cases 4
           [ .litAlt (.word .i8 0) (.ret 3)
           , .litAlt (.word .i8 1) (
               .call 5 .obj "lean_native_rt_nat_add" [2, 9] <|
               .call 6 .obj "lean_native_rt_nat_add" [3, 2] <|
               .jmp 0 [5, 6]) ]
           none)
        (.jmp 0 [1, 1]) }

#guard match RangePlan.plan cyclicJpLoopDecl with
  | some p =>
    p.cfg.loop.isNone &&
    !p.tests.isEmpty &&
    (RangeSpec.trDecl p cyclicJpLoopDecl).isOk &&
    match RangeSpec.tr p.cfg true [] (RangeSpec.testFacts p.tests) cyclicJpLoopDecl.body with
    | .ok fastArm =>
      countCallsTo "lean_native_rt_nat_dec_lt" fastArm == 0 &&
      countCallsTo "lean_native_rt_nat_add" fastArm == 1
    | .error _ => false
  | none => false

-- 3b. When the cyclic `.jp` accumulator stays range-bounded across the latch (`acc := (acc + i) % n`),
--     all 4 `Nat` operations (`dec_lt`, both `add`s, and `mod`) demote to unboxed `i64` with zero inner-loop tests.
private def cyclicJpModAccDecl : LNIR0.Decl :=
  { cyclicJpLoopDecl with
    name := "cyclicJpModAcc"
    body :=
      .letLit 1 .obj (.imm 0) <|
      .letLit 9 .obj (.imm 1) <|
      .jp 0 [⟨2, "i", .obj, false⟩, ⟨3, "acc", .obj, false⟩]
        (.call 4 (.scalar .i8) "lean_native_rt_nat_dec_lt" [2, 0] <|
         .cases 4
           [ .litAlt (.word .i8 0) (.ret 3)
           , .litAlt (.word .i8 1) (
               .call 5 .obj "lean_native_rt_nat_add" [2, 9] <|
               .call 6 .obj "lean_native_rt_nat_add" [3, 2] <|
               .call 7 .obj "lean_native_rt_nat_mod" [6, 0] <|
               .jmp 0 [5, 7]) ]
           none)
        (.jmp 0 [1, 1]) }

#guard match RangePlan.plan cyclicJpModAccDecl with
  | some p =>
    p.cfg.loop.isNone &&
    !p.tests.isEmpty &&
    (RangeSpec.trDecl p cyclicJpModAccDecl).isOk &&
    (RangePlan.effect (RangePlan.measure none {} cyclicJpModAccDecl.body) p cyclicJpModAccDecl).2 == 4 &&
    match RangeSpec.tr p.cfg true [] (RangeSpec.testFacts p.tests) cyclicJpModAccDecl.body with
    | .ok fastArm =>
      countCallsTo "lean_native_rt_nat_add" fastArm == 0 &&
      countCallsTo "lean_native_rt_nat_mod" fastArm == 0 &&
      countCallsTo "lean_native_rt_nat_dec_lt" fastArm == 0
    | .error _ => false
  | none => false

-- 4. Closed toolchain loop registry & live `Code.del` + `Array`/`ByteArray` loop ingestion test:
--    Elaborates a temporary Lean module containing:
--    (a) constructor reset/del pattern matching (`stepPair` emitting `Code.del`),
--    (b) `Array.foldl`, `for x in arr`, `Array.map`, `ByteArray.foldl`, and `for b in bytes`,
--    (c) an `unsafe` definition calling `Array.foldl` with `unsafeCast` (must stay refused!).
run_cmd Elab.Command.liftCoreM do
  unless loopTemplates.length == 8 do
    throwError s!"expected 8 loopTemplates, got {loopTemplates.length}"
  for t in loopTemplates do
    if let some r ← loopRefusal? t then
      throwError s!"toolchain loop template {t.name} unexpectedly refused: {r}"

run_cmd do
  let src := "
def stepPair (p : Nat × Nat) : Nat × Nat :=
  match p with
  | (x, y) => if x < 10 then (x + 1, y) else (0, 0)

def sumArrayFold (xs : Array UInt64) : UInt64 :=
  xs.foldl (· + ·) 0

def sumArrayFor (xs : Array UInt64) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for x in xs do
    s := s + x
  return s

def mapArrayInc (xs : Array UInt64) : Array UInt64 :=
  xs.map (· + 1)

def sumBytesFor (bs : ByteArray) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for b in bs do
    s := s + b.toUInt64
  return s

def sumBytesFold (bs : ByteArray) : UInt64 :=
  bs.foldl (fun acc b => acc + b.toUInt64) 0

unsafe def unsafeFold (xs : Array UInt64) : UInt64 :=
  xs.foldl (fun acc x => acc ^^^ (x + 7)) 0
"
  let dir ← IO.FS.createTempDir
  try
    let file := dir / "Wave9Probe.lean"
    IO.FS.writeFile file src
    withElaboratedFile file.toString `Wave9Probe do
      let copies ← whileCopies
      let accepted ← acceptedCopies
      let (m, fbs, rej) ← IngestValidate.ingestValidatedModule (loops := accepted)
      unless rej.isEmpty do
        throwError s!"unexpected validator rejections: {rej}"
      let env ← Lean.getEnv
      -- Every safe function AND its specialized stdlib loop `_at_` helpers must be accepted natively,
      -- with 0 `unsupported LCNF del`, 0 safe-cone `unsafe declaration excluded by policy`, and 0 unresolved-callee fallbacks!
      if fbs.any (fun (_, r) => (r.splitOn "unsupported LCNF del").length > 1) then
        throwError s!"unexpected LCNF del fallback: {fbs}"
      let safeFallbacks := fbs.filter fun (s, _) => !((s.splitOn "unsafeFold").length > 1)
      if safeFallbacks.any (fun (_, r) =>
          r == "unsafe declaration excluded by policy" ||
          (r.splitOn "unresolved external callee").length > 1) then
        throwError s!"unexpected safe-function or helper fallback: {safeFallbacks}"
      for sym in ["l_stepPair", "l_sumArrayFold", "l_sumArrayFor", "l_mapArrayInc", "l_sumBytesFor", "l_sumBytesFold"] do
        unless m.decls.any (·.name == sym) do
          throwError s!"expected {sym} in native module, got decls={m.decls.map (·.name)}, fbs={fbs}"
      -- Verify each specialized stdlib loop helper copy individually: accepted in `acceptedCopies`,
      -- matched to its exact `LoopTemplate` identity, and lowered as a native `LNIR0.Decl` in `m.decls`!
      for (ownerFrag, expectedTmpl) in [
        ("sumArrayFold", Lean.mkPrivateNameCore `Init.Data.Array.Basic `Array.foldlMUnsafe.fold),
        ("sumArrayFor", Lean.mkPrivateNameCore `Init.Data.Array.Basic `Array.forIn'Unsafe.loop),
        ("mapArrayInc", Lean.mkPrivateNameCore `Init.Data.Array.Basic `Array.mapMUnsafe.map),
        ("sumBytesFor", `ByteArray.forInUnsafe.loop),
        ("sumBytesFold", `ByteArray.foldlMUnsafe.fold)
      ] do
        let helperCopies := copies.filter fun (n, _) => ((toString n).splitOn ownerFrag).length > 1
        unless !helperCopies.isEmpty && helperCopies.all (fun (n, why) =>
            why.isNone && accepted.contains n &&
            (loopTemplateOfCopy? env n).map (·.name) == some expectedTmpl) do
          throwError s!"expected accepted helper copy of {expectedTmpl} for {ownerFrag}, got copies={helperCopies}"
        for (n, _) in helperCopies do
          let cSym := LCNFIngest.mangleDeclName "" n
          unless m.decls.any (·.name == cSym) do
            throwError s!"expected specialized helper {cSym} ({n}) in native module m.decls, got fbs={fbs}"
      -- Negative provenance checks: mutating a template's module origin or expected code is rejected fail-closed by `loopRefusal?`
      let forgedModTmpl : LCNFIngest.LoopTemplate :=
        { LCNFIngest.whileTemplate with modName := `Init.Data.Array.Basic }
      let forgedCodeTmpl : LCNFIngest.LoopTemplate :=
        { LCNFIngest.whileTemplate with expectedCode := Lean.mkConst `Nat }
      unless (← LCNFIngest.loopRefusal? forgedModTmpl) == some "loop: another module" do
        throwError "expected forged LoopTemplate with mismatched module to be refused by loopRefusal?"
      unless (← LCNFIngest.loopRefusal? forgedCodeTmpl) == some "loop: other code" do
        throwError "expected forged LoopTemplate with mismatched expectedCode to be refused by loopRefusal?"
      -- And the specialized `Array.foldlMUnsafe.fold` copy of `unsafeFold` MUST stay refused!
      let unsafeCopies := copies.filter fun (n, _) => ((toString n).splitOn "unsafeFold").length > 1
      unless !unsafeCopies.isEmpty && unsafeCopies.all (·.2 == some "copy: of no safe definition") do
        throwError s!"expected unsafeFold loop copy to be refused, got {unsafeCopies}"
      unless fbs.any (fun (s, r) => s == "l_unsafeFold" && r == "unsafe declaration excluded by policy") do
        throwError s!"expected l_unsafeFold refused by policy, got {fbs}"
  finally
    IO.FS.removeDirAll dir

-- 5. Pure-kernel axiom cone verification on Wave 9 root theorems
private def wave9AuditedRoots : List Name :=
  [ ``LeanNative.Proofs.Ingest.lower_del_inv
  , ``LeanNative.Proofs.Ingest.lower_fun_rejected
  , ``LeanNative.Proofs.Ingest.inFrag_del
  , ``LeanNative.Proofs.Ingest.inFrag_fun
  , ``LeanNative.Proofs.Ingest.LCNFEvalWit.del_keeps_field
  , ``LeanNative.Proofs.Ingest.LCNFEvalWit.del_as_rcDec_stuck
  , ``LeanNative.Proofs.Ingest.LCNFEvalWit.del_ingest_lowered
  , ``LeanNative.Proofs.Continuity.del_lcnf_accepted_both
  , ``LeanNative.Proofs.Continuity.strLit_lcnf_rejected_both
  , ``LeanNative.Proofs.Passes.PipelineRefines.optimizeModule_refines
  , ``LeanNative.Proofs.Passes.PipelineRefines.joint_firing
  , ``LeanNative.Proofs.Passes.PipelineUp.optimizeModule_refinesUpFrom ]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let vs := LeanNative.Proofs.auditCone env wave9AuditedRoots
  unless vs.isEmpty do
    throwError "[Wave9CoverageTests] transitive axiom/flag cone violation: {vs}"

end LeanNative.Tests.Wave9CoverageTests
