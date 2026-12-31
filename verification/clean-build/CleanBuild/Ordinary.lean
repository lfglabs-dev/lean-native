import LeanNative.Driver.KernelRoute

/-! The ordinary build of one source file, up to what `build-exe` hands to `kernel-install`: `Main.olean`, stock's C text and
the LNIR0 module. It runs the elaborator, so it runs code of the user. `order` lists what was compiled, in order, and
`entries` the extension entries of the `.olean`; both are only for the explanation of differences. With `--rewrites` the proved
rewrites of `SourceRewrite` are installed, as in a hybrid build. -/

namespace CleanBuild
open Lean LeanNative LeanNative.IR LeanNative.Driver

def ordinary (src : String) (out : System.FilePath) (rewrite : Bool) : IO Unit := do
  IO.FS.createDirAll out
  let rewrites ← IO.mkRef []
  BuildExe.withElaboratedFile src `Main (rewrites := if rewrite then some rewrites else none) do
    IO.FS.writeFile (out / "rewrites") ("\n".intercalate (← rewrites.get))
    let env ← getEnv
    writeModule env (out / "Main.olean")
    IO.FS.writeFile (out / "stock.c") (← Compiler.LCNF.emitC `Main)
    let (m, fallbacks) ← BuildExe.ingestValidatedForMode src .hybrid true id "" (← BuildExe.acceptedCopies)
    IO.FS.writeFile (out / "module.json") (toJson m).compress
    IO.FS.writeFile (out / "fallbacks.json") (toJson fallbacks).compress
    let order := (Compiler.LCNF.declOrderExt.getState env).1.toArray.reverse.map (toString ·)
    IO.FS.writeFile (out / "order") ("\n".intercalate order.toList)
    let d ← mkModuleData env
    IO.FS.writeFile (out / "entries") <| "\n".intercalate <|
      (d.entries.filter (·.2.size > 0)).toList.map fun (n, es) => s!"{n}\t{es.size}"

end CleanBuild

def main (args : List String) : IO UInt32 := do
  let src :: out :: rest := args | throw (.userError "usage: ordinary-dump <file.lean> <out> [--rewrites]")
  CleanBuild.ordinary src out (rest == ["--rewrites"])
  return 0
