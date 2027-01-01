import CleanBuild.Base
import CleanBuild.Clean

/-! `clean-build <Main.olean> <out> [name of the source]`: the name is only a label in the module. Writes `stock.c`, `module.json`, `fallbacks.json`, `order` and
`claimed`, the names of the functions that the claim at the head of `Clean.lean` is about, or refuses. -/

namespace CleanBuild
open Lean LeanNative LeanNative.Driver LeanNative.Replace.Gate LeanNative.IR

-- as in `KernelRoute.lean`, which is not imported for these lines: it brings the offer of a kernel with it
instance : ToJson (BitVec 64) := ⟨fun b => toJson b.toNat⟩
deriving instance ToJson for ScalarTy, LNIRType, LNIR0.Lit, LNIR0.PrimOp, LNIR0.GuardCond, LNIR0.Param
deriving instance ToJson for LNIR0.Alt
deriving instance ToJson for LNIR0.Code
deriving instance ToJson for LNIR0.Decl, LNIR0.Module

def toMap {α : Type} (xs : Array (Name × α)) : NameMap α := xs.foldl (fun m (n, a) => m.insert n a) {}

/-- As `IO.FS.writeFile`, which does not tell when the last bytes could not be written: the error of closing a file is lost. -/
def write (file : System.FilePath) (text : String) : IO Unit := IO.FS.withFile file .write fun h => do h.putStr text; h.flush

unsafe def clean (olean out : System.FilePath) (label : String) : G Unit := do
  let start ← IO.monoMsNow
  let time (what : String) : G Unit := do IO.eprintln s!"{(← IO.monoMsNow) - start} ms {what}"
  let (file, d, read) ← match Decode.module (← IO.FS.readBinFile olean) with
    | .ok r => pure r
    | .error e => refuse "TABLE" e
  if d.isModule then refuse "TABLE" "a file of the module system"
  let claims ← match ((readClaims tagNames d).run file).run read with
    | .ok c _ => pure c
    | .error e _ => refuse "ATTR" e
  time "file read"
  -- neither `LEAN_PATH` nor `PATH` nor the current directory is looked at
  let lib := (sysroot% : System.FilePath) / "lib" / "lean"
  searchPathRef.set [lib]
  LeanNative.IR.toolchainLibCache.set (some lib)
  let base ← Base.load d.imports
  time "toolchain imported"
  let mut consts := {}
  for c in d.constants do
    -- also a name that only the compiler knows, as `List.lengthTR._redArg`: it looks there first, and would call the code of the toolchain
    if (base.getModuleIdxFor? c.name).isSome then refuse "KERNEL" s!"{c.name} is a name of the toolchain"
    if consts.contains c.name then refuse "KERNEL" s!"{c.name} is there twice"
    consts := consts.insert c.name c
  let ctx : Ctx := {
    base, claims, consts
    compiled := claims.compiled.foldl (·.insert ·) {}
    inline := toMap claims.inline, reducibility := toMap claims.reducibility, specialize := toMap claims.specialize
    tags := claims.tags.foldl (fun m (n, t) => m.insert n ((m.find? n).getD #[] |>.push t)) {}
    instances := toMap claims.instances, implementedBy := toMap claims.implementedBy }
  let act : CoreM St := do
    let (names, s) ← (((do everything; claimed).run ctx).run {}).run'
    time' start "compiled"
    IO.FS.createDirAll out
    write (out / "stock.c") (← Compiler.LCNF.emitC `Main)
    time' start "C text"
    let (m, fallbacks) ← BuildExe.ingestValidatedForMode label .hybrid true id "" (← BuildExe.acceptedCopies)
    write (out / "module.json") (toJson m).compress
    write (out / "fallbacks.json") (toJson fallbacks).compress
    let order := (Compiler.LCNF.declOrderExt.getState (← getEnv)).1.reverse.map (toString ·)
    write (out / "order") ("\n".intercalate order)
    write (out / "claimed") (toJson (names.map (·.toString))).compress
    return s
  let coreCtx : Core.Context := { fileName := "", fileMap := "".toFileMap }
  match ← (act.toIO coreCtx { env := base.setMainModule `Main }).toBaseIO with
  | .error e =>
    IO.eprintln (toString e)
    refuse "CLEAN" (toString e)
  | .ok (s, _) =>
    time "module"
    for (what, n) in s.notes do IO.println s!"note\t{what}\t{n}"
    for (n, k) in claims.others do IO.println s!"{if madeAgain.contains n then "made again" else "without effect"}\t{k}\t{n}"
where
  time' (start : Nat) (what : String) : CoreM Unit := do IO.eprintln s!"{(← IO.monoMsNow) - start} ms {what}"

end CleanBuild

unsafe def main (args : List String) : IO UInt32 := do
  let olean :: out :: label := args | throw (.userError "usage: clean-build <Main.olean> <out> [name of the source]")
  match ← LeanNative.Replace.Gate.answer (CleanBuild.clean olean out (label.headD "Main.lean")) with
  | .ok () => IO.println "OK"; return 0
  | .error e => IO.println s!"REFUSED {e}"; return 1
