import LeanNative.Driver.BuildExe
import LeanNative.IR.LCNFIngest

/- Manual regression on trusted fixtures. Inspect production ingestion, not final LLVM or linked code. -/
open Lean LeanNative.Driver.BuildExe LeanNative.IR.LCNFIngest
open LeanNative.IR.LNIR0

private def checkCaller (m : LeanNative.IR.LNIR0.Module) (sym : String)
    (borrow : List Bool) (expected : LeanNative.IR.LNIR0.Code) : CoreM Unit := do
  let [d] := m.decls.filter (·.name == sym) | throwError "missing or duplicate caller: {sym}"
  unless d.params.map (·.borrow) == borrow && d.params.map (·.id) == List.range borrow.length &&
      d.params.all (·.ty == .obj) && d.retTy == .obj && d.body == expected do
    throwError "unexpected caller: {repr d}"
  IO.println s!"checked {sym}: {repr d.body}"

private def scan : CoreM Unit := do
  let (m, failures) ← ingestLocalImpureModule
  unless failures.isEmpty && m.decls.length == 12 do
    throwError "unexpected ingestion: {m.decls.length} accepted, fallbacks {repr failures}"
  -- Multiplication borrows both inputs, including the repeated argument.
  checkCaller m "l_product" [true, true] <| .call 2 .obj "lean_native_rt_nat_mul" [0, 1] (.ret 2)
  checkCaller m "l_squared" [true] <| .call 1 .obj "lean_native_rt_nat_mul" [0, 0] (.ret 1)
  -- The zero literal is the placeholder for the erased type, not a call argument.
  checkCaller m "l_reserve" [true] <| .letLit 1 .obj (.imm 0) <|
    .call 2 .obj "lean_native_rt_mk_empty_array_with_capacity" [0] (.ret 2)
  let push : LeanNative.IR.LNIR0.Code := .letLit 2 .obj (.imm 0) <|
    .call 3 .obj "lean_native_rt_array_push" [0, 1] (.ret 3)
  let convert : LeanNative.IR.LNIR0.Code := .letLit 1 .obj (.imm 0) <|
    .call 2 .obj "lean_native_rt_array_to_list" [0] (.ret 2)
  checkCaller m "l_appendOne" [false, false] push
  checkCaller m "l_extendView" [true, true] (.rcInc 1 1 (.rcInc 0 1 push))
  checkCaller m "l_asList" [false] convert
  checkCaller m "l_viewList" [true] (.rcInc 0 1 convert)
  -- Boxed entry points own their parameters and release them after the borrowed call.
  for sym in ["l_product", "l_extendView"] do
    checkCaller m (sym ++ "___boxed") [false, false] <|
      .call 2 .obj sym [0, 1] (.rcDec 1 1 (.rcDec 0 1 (.ret 2)))
  for sym in ["l_squared", "l_viewList", "l_reserve"] do
    checkCaller m (sym ++ "___boxed") [false] <| .call 1 .obj sym [0] (.rcDec 0 1 (.ret 1))

def main : IO Unit := withElaboratedFile "benchmarks/fusion/CallerCases.lean" `Main scan
