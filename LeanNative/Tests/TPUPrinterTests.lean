import LeanNative.TPU.Eval

/-! The StableHLO printer and parser infer the type of each result once. Before, a chain where each
op reads the previous result twice took time exponential in its length. -/

namespace LeanNative.TPU

private def addChain (n : Nat) : FuncOp :=
  let ty : TensorType := { shape := [4], elem := .f32 }
  { name := "chain", params := [("v0", ty)], result := ty,
    body := (List.range n).map (fun i => .add s!"v{i + 1}" s!"v{i}" s!"v{i}") ++
      [.returnOp s!"v{n}"] }

#guard parseFuncOp (ppFuncOp (addChain 64)) = some (addChain 64)

end LeanNative.TPU
