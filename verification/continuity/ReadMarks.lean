import LeanNative

/-!
# What the declarations of the Lean toolchain say about ownership

  lake env lean verification/continuity/ReadMarks.lean

For each shim in `RuntimeAbi` this prints the `@[extern]` declarations of the toolchain whose C name the shim forwards to, with
the signature that the compiler itself uses for calls (`getImpureSignature?`; its field `borrow` is the mark `@&`). It decides
nothing. `ownership.py` makes the table from this output, the C text of the shims and `lean.h`.
-/

open Lean LeanNative.IR.LCNFIngest

/-- The Lean type of parameter `i` as text, for the test that has to make a value of it. -/
def paramTypes (n : Name) : MetaM (Array String) := do
  Meta.forallTelescopeReducing (← getConstInfo n).type fun xs _ => xs.mapM fun x => do
    return toString (← Meta.ppExpr (← Meta.inferType x))

def declaration (n : Name) : CoreM (Option Json) := do
  let some sig ← Compiler.LCNF.getImpureSignature? n | return none
  let types ← (paramTypes n).run'
  let params := sig.params.toList.zipIdx.map fun (p, i) => Json.mkObj [
    ("type", toString p.type), ("lean", types.getD i "?"), ("borrow", p.borrow), ("void", p.type.isVoid), ("erased", p.type.isErased),
    ("object", toJson ((classifyImpureType? p.type).toOption == some LeanNative.IR.LNIRType.obj))]
  return Json.mkObj [("name", toString n), ("params", toJson params), ("result_type", toString sig.type),
    ("result_object", toJson ((classifyImpureType? sig.type).toOption == some LeanNative.IR.LNIRType.obj))]

def table : CoreM Json := do
  let env ← getEnv
  let mut found : Std.HashMap String (Array Name) := {}
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless [`Init, `Std, `Lean].contains m.getRoot do continue
    for n in data.constNames do
      let some c := getExternNameFor env `c n | continue
      let shim := externShimSym c
      if (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? shim).isSome then
        found := found.insert shim ((found.getD shim #[]).push n)
  let mut out := #[]
  for shim in LeanNative.Backend.RuntimeAbi.allRuntimeShimAbis do
    let names := (found.getD shim.symbol #[]).qsort (toString · < toString ·)
    out := out.push (Json.mkObj [("symbol", shim.symbol), ("declarations", toJson (← names.filterMapM declaration))])
  return toJson out

#eval show CoreM Unit from do IO.println (← table).pretty
