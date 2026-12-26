import LeanNative.Transform.SmallLoop

/-!
# Refusals of the loop copy (`LeanNative.Tests.SmallLoopTests`)

One module per condition of `SmallLoop`: the pass must name the reason and return the module
unchanged. The wrong transformation that the proof excludes, entering the loop without the tag test,
is `SmallLoopProofs.untested_not_modRefines`.
-/

namespace LeanNative.Tests.SmallLoop
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.SmallLoop

/-- Count `n` down until the flag is set, then `stop`. `last` is the recursive call. -/
def body (stop last : Code) : Code :=
  .cases 1 [.litAlt (.word .i8 1) stop] <| some <|
  .letLit 3 .obj (.imm 1) <| .call 4 .obj "lean_native_rt_nat_sub" [0, 3] <| .rcDec 0 1 <|
  .letLit 5 .obj (.imm 0) <| .call 6 (.scalar .i8) "lean_native_rt_nat_dec_eq" [4, 5] last

def stop : Code := .rcDec 0 1 (.ret 2)
def last : Code := .call 7 (.scalar .i64) "walk" [4, 6, 2] (.ret 7)

def walk : Decl :=
  { name := "walk", retTy := .scalar .i64, recursive := true, body := body stop last,
    params := [{ id := 0, ty := .obj }, { id := 1, ty := .scalar .i8 }, { id := 2, ty := .scalar .i64 }] }

def mod (ds : List Decl) : Module := { moduleName := "loop", decls := ds }

/-- The pass refuses `d` for the reason `r` and leaves the module alone, also next to a loop. -/
def refuses (d : Decl) (r : Refusal) : Bool :=
  let other := { walk with name := "other", body := body stop (.call 7 (.scalar .i64) "other" [4, 6, 2] (.ret 7)) }
  refusal? d == some r && runModule (mod [d]) == mod [d] &&
    (runModule (mod [d, other])).decls == [d, runDecl other] && runDecl other != other

/-! The loop is built: the natural is a word there, the flag and the accumulator stay. -/
#guard decisions (mod [walk]) == [("walk", none)]
#guard runModule (mod [walk]) == mod [{ walk with body := looped walk }]
#guard (words (bound walk) (marked walk)).map (·.ty) == [.scalar .i64, .scalar .i8, .scalar .i64]
#guard ((looped walk).callees.filter (· == "lean_native_rt_is_scalar")).length == 2

#guard refuses { walk with recursive := false } .notRecursive

/-! Without a use as a natural, and with one only for another variable. -/
#guard refuses { walk with body := .cases 1 [.litAlt (.word .i8 1) stop] (some (.call 7 (.scalar .i64) "walk" [0, 1, 2] (.ret 7))) }
  .noNatParam
#guard refuses { walk with params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i8 }, { id := 2, ty := .scalar .i64 }] }
  .noNatParam

/-! A recursive call whose result is still used is no loop, nor is one that returns another variable. -/
#guard refuses { walk with body := body stop (.call 7 (.scalar .i64) "walk" [4, 6, 2] (.letOp 8 (.scalar .i64) (.add .i64) [7, 2] (.ret 8))) }
  .noTailCall
#guard refuses { walk with body := body stop (.call 7 (.scalar .i64) "walk" [4, 6, 2] (.ret 2)) } .noTailCall
#guard refuses { walk with body := body stop (.call 7 (.scalar .i64) "elsewhere" [4, 6, 2] (.ret 7)) } .noTailCall

/-! The output of the pass is not copied again. -/
#guard refuses (runDecl walk) .specialized
#guard runModule (runModule (mod [walk])) == runModule (mod [walk])

#guard refuses { walk with params := walk.params ++ [{ id := 2, ty := .scalar .i64 }] } .repeatedParam

/-! A module that defines a runtime call of the loop is left alone as a whole. -/
#guard ["lean_native_rt_is_scalar", "lean_native_rt_unbox", "lean_native_rt_box"].all fun f =>
  let m := mod [walk, { walk with name := f, recursive := false, body := .ret 2 }]
  decisions m == [("walk", some (.definesRuntime f)), (f, some (.definesRuntime f))] && runModule m == m

/-! A tail call with another number of arguments keeps the call. -/
#guard tails (loopOf walk) (.call 7 (.scalar .i64) "walk" [4, 6] (.ret 7)) == .call 7 (.scalar .i64) "walk" [4, 6] (.ret 7)

end LeanNative.Tests.SmallLoop
