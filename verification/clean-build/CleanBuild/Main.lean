import CleanBuild.Clean

/-! `clean-build <Main.olean> <out> [name of the source]`: the name is only a label in the module. Writes `stock.c`, `module.json`, `fallbacks.json` and `order`, or refuses. -/

namespace CleanBuild
open Lean LeanNative LeanNative.Driver LeanNative.Replace.Gate

def toMap {α : Type} (xs : Array (Name × α)) : NameMap α := xs.foldl (fun m (n, a) => m.insert n a) {}

unsafe def clean (olean out : System.FilePath) (label : String) : G Unit := do
  let start ← IO.monoMsNow
  let time (what : String) : G Unit := do IO.eprintln s!"{(← IO.monoMsNow) - start} ms {what}"
  -- a copy of its own, so that nobody writes the file while it is mapped
  let bytes ← IO.FS.readBinFile olean
  let (d, _) ← IO.FS.withTempFile fun h p => do h.write bytes; h.flush; readModuleData p
  if d.isModule then refuse "TABLE" "a file of the module system"
  for i in d.imports do
    unless [`Init, `Std].contains i.module.getRoot do refuse "TABLE" s!"imports {i.module}"
  let memo ← IO.mkRef {}
  let imports ← rebuild "TABLE" "imports" memo (d.imports.mapM fun i => return { i with module := ← reName i.module : Import })
  let sysroot ← BuildExe.resolveLeanSysroot
  -- `LEAN_PATH` is not looked at
  searchPathRef.set [sysroot / "lib" / "lean"]
  enableInitializersExecution
  let base ← importModules imports {} (loadExts := true) (level := .private)
  time "toolchain imported"
  let user ← rebuildAll memo base.toKernelEnv #[{ mod := `Main, imports := imports.map (·.module), data := d }]
  if let some s := user.shadow then refuse "KERNEL" s
  checkBlocks user
  let claims ← rebuild "ATTR" "entries" memo (readClaims d)
  let ctx : Ctx := {
    base, claims, consts := user.consts
    compiled := claims.compiled.foldl (·.insert ·) {}
    inline := toMap claims.inline, reducibility := toMap claims.reducibility, specialize := toMap claims.specialize
    tags := claims.tags.foldl (fun m (n, t) => m.insert n ((m.find? n).getD #[] |>.push t)) {}
    instances := toMap claims.instances, implementedBy := toMap claims.implementedBy
    init := toMap (claims.init.map (fun (a, b) => (a, b, false)) ++ claims.builtinInit.map (fun (a, b) => (a, b, true))) }
  time "file read"
  let act : CoreM St := do
    let (_, s) ← ((everything.run ctx).run {}).run'
    time' start "compiled"
    IO.FS.createDirAll out
    IO.FS.writeFile (out / "stock.c") (← Compiler.LCNF.emitC `Main)
    time' start "C text"
    let (m, fallbacks) ← BuildExe.ingestValidatedForMode label .hybrid true id "" (← BuildExe.acceptedCopies)
    IO.FS.writeFile (out / "module.json") (toJson m).compress
    IO.FS.writeFile (out / "fallbacks.json") (toJson fallbacks).compress
    let order := (Compiler.LCNF.declOrderExt.getState (← getEnv)).1.reverse.map (toString ·)
    IO.FS.writeFile (out / "order") ("\n".intercalate order)
    return s
  let coreCtx : Core.Context := { fileName := "", fileMap := "".toFileMap }
  match ← (act.toIO coreCtx { env := base.setMainModule `Main }).toBaseIO with
  | .error e =>
    IO.eprintln (toString e)
    refuse "CLEAN" (toString e)
  | .ok (s, _) =>
    time "module"
    for (what, n) in s.notes do IO.println s!"note\t{what}\t{n}"
    for (n, k) in claims.ignored do IO.println s!"unread\t{k}\t{n}"
where
  time' (start : Nat) (what : String) : CoreM Unit := do IO.eprintln s!"{(← IO.monoMsNow) - start} ms {what}"

end CleanBuild

unsafe def main (args : List String) : IO UInt32 := do
  let olean :: out :: label := args | throw (.userError "usage: clean-build <Main.olean> <out> [name of the source]")
  match ← LeanNative.Replace.Gate.answer (CleanBuild.clean olean out (label.headD "Main.lean")) with
  | .ok () => IO.println "OK"; return 0
  | .error e => IO.println s!"REFUSED {e}"; return 1
