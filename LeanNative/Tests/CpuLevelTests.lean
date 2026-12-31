import LeanNative.Tests.StockCodegenPrograms

/-! # `build-exe --cpu`

What the command line accepts, what `clang` makes of a level, and programs built at each level against stock Lean. A level
that this machine lacks is built too: its program must be refused by the loader with a message. -/
namespace LeanNative.Tests.CpuLevel
open Lean LeanNative.IR LeanNative.Driver LeanNative.Driver.BuildExe LeanNative.Driver.CpuLevel LeanNative.Tests.StockCodegen

private def has (s part : String) : Bool := (s.splitOn part).length > 1

/-! ## The command line -/

private def read (args : List String) (arch : TargetArch := .x86_64) (mode : BackendMode := .hybrid) : String :=
  match ofArgs args mode arch with | .ok none => "default" | .ok (some l) => l | .error e => e

private def refuses (why : String) (args : List String) (arch : TargetArch := .x86_64) (mode : BackendMode := .hybrid) : Bool :=
  has (read args arch mode) why

#guard read ["a.lean", "-o", "a"] == "default"
#guard read ["a.lean", "-o", "a"] (mode := .lnir) == "default"
#guard read ["a.lean", "--cpu=x86-64"] == "default"
#guard ["x86-64-v2", "x86-64-v3", "x86-64-v4", "native"].all fun l =>
  read [s!"--cpu={l}", "a.lean"] == l && read ["a.lean", "--cpu", l] == l && read [s!"--cpu={l}"] .macosX86_64 == l
#guard [TargetArch.arm64, .macosArm64].all fun a => read [] a == "default" && read ["--cpu=native"] a == "native" &&
  ["x86-64", "x86-64-v3", "cortex-a72", ""].all fun l => refuses "expected native, or no --cpu" [s!"--cpu={l}"] a
-- unknown names, no name, another spelling
#guard ["", "v3", "haswell", "X86-64-V3", "x86-64-v5", "x86-64-v3 ", "x86-64-v3,native"].all fun l =>
  refuses s!"invalid --cpu value '{l}' (expected x86-64 or x86-64-v2 or" [s!"--cpu={l}"]
#guard refuses "invalid --cpu value ''" ["a.lean", "--cpu"]
#guard refuses "invalid --cpu value '-o'" ["--cpu", "-o", "a"]
#guard refuses "more than once" ["--cpu=x86-64-v3", "--cpu=x86-64-v3"]
#guard refuses "more than once" ["--cpu", "x86-64", "--cpu=native"]
-- the other backends and the checked threads, also for the default's name where the backend cannot take the option
#guard [BackendMode.lnir, .lakeLlvm].all fun m => ["x86-64", "x86-64-v3", "native"].all fun l =>
  refuses "needs --backend=hybrid" [s!"--cpu={l}"] (mode := m)
#guard refuses "cannot be combined with --dataflow-workers" ["--cpu=x86-64-v3", "--enable-dataflow", "--dataflow-workers=4"]
#guard refuses "cannot be combined with --dataflow-workers" ["--cpu=native", "--enable-dataflow", "--dataflow-workers", "4"]
#guard read ["--cpu=x86-64", "--enable-dataflow", "--dataflow-workers=4"] == "default"
#guard read ["--cpu=x86-64-v3", "--enable-dataflow"] == "x86-64-v3"
#guard read ["--cpu=x86-64-v3"] .riscv64 |> (has · "only the default")
-- the value is not the input file
#guard positionalInput? ["--cpu", "native", "a.lean"] == some "a.lean"
#guard positionalInput? ["--cpu=native", "a.lean"] == some "a.lean"

/-! ## Digests: those of the default are the ones that older versions made -/

private def policy (cpu : String) := ArtifactCache.computePolicyBlake3 .hybrid .x86_64 "off" "-O3" false cpu
private def oldPolicy := ArtifactCache.blake3Str
  "{\"arch\":\"x86_64-unknown-linux-gnu\",\"backend\":\"hybrid\",\"lto_mode\":\"off\",\"opt_flag\":\"-O3\",\"enable_dataflow\":false}"
private def cpu (level name : String) (features : List String) : Cpu :=
  { level, name, features, arch := .x86_64, compileFlags := flags level .x86_64 }

#guard policy "" == oldPolicy
#guard [oldPolicy, policy (cpu "x86-64-v3" "x86-64-v3" ["+avx2"]).key, policy (cpu "native" "x86-64-v3" ["+avx2"]).key,
  policy (cpu "native" "znver5" ["+avx2"]).key, policy (cpu "native" "znver5" ["-avx2"]).key].eraseDups.length == 5

/-! ## The programs -/

/-- With `n = 5` the product `(1 + e) * (1 + e)` rounds to `1 + 2 * e`; without the rounding the sum has one more bit.
Functions with a `Float` in their type stay C (`LCNFIngest`), as does `main`; `shift` is native code. -/
private def program := "
@[noinline] def mulAdd (a b c : Float) : Float := a * b + c
@[noinline] def mulAdd32 (a b c : Float32) : Float32 := a * b + c
@[noinline] def dot (xs ys : FloatArray) : Float := Id.run do
  let mut s := 0.0
  for i in [0:xs.size] do s := s + xs[i]! * ys[i]!
  return s
@[noinline] def shift (a b : UInt64) : UInt64 := (a <<< b) ^^^ (a >>> (b + 1))
def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 0
  let e := Float.scaleB 1.0 (-(25 + n))
  let e32 := Float32.scaleB 1.0 (-(8 + n))
  let xs := (Array.range 1000).foldl (fun a i => a.push (1.0 / (i.toFloat + 3.0 + e))) FloatArray.empty
  let a := 1.0 + e
  let inMain := a * a + (-1.0)
  IO.println s!\"{(mulAdd a a (-1.0)).toBits} {inMain.toBits} {(dot xs xs).toBits}\"
  IO.println s!\"{(mulAdd32 (1.0 + e32) (1.0 + e32) (-1.0)).toBits} {shift n.toUInt64 (2 * n).toUInt64}\"
"

private def host := TargetArch.hostDefault
private def onLinuxX86 : Bool := host matches .x86_64
/-- What the default of `--lto` can be here. -/
private def ltoModes : IO (List String) := return if ← canFatLto host then ["off", "thin"] else ["off"]

private def resolved (level : String) (extra : Array String := #[]) : IO Cpu := do
  let clang ← resolveClangBin (← resolveLeanSysroot)
  resolve (fun args input => runCheckedCmd clang (args ++ extra) input) level host

private def disassembly (exe : String) : IO String := runCheckedCmd "objdump" #["-d", "--no-show-raw-insn", exe]

/-- The machine code of one function. -/
private def codeOf (asm f : String) : String :=
  ((asm.splitOn s!"<{f}>:\n")[1]?.getD "").splitOn "\n\n" |>.headD ""

private def fused (asm : String) : Bool := ["vfmadd", "vfmsub", "vfnmadd", "vfnmsub"].any (has asm)

/-- Runs it, with the numbers that a refusal of the loader has. -/
private def ran (exe : String) : IO (UInt32 × String × String) := do
  let r ← IO.Process.output { cmd := exe, args := #["5"] }
  return (r.exitCode, r.stdout, r.stderr)

private def loaderRefusal := "CPU ISA level is lower than required"

/- Every level, `off` and `thin`: the results of stock Lean, the code of the level in both halves of the program, no fused
instruction, the level in both receipts; then the default again, byte for byte and with the key of a build that saw no level. -/
run_cmd withHarness fun h => do
  let src := h.path "Fma.lean"
  IO.FS.writeFile src program
  let sysroot ← resolveLeanSysroot
  let c := h.path "stock.c"
  let _ ← runCheckedCmd h.lean #["-R", h.dir.toString, "-c", c, src]
  let stockEnv := #[("LEAN_CC", none)]
  let r ← IO.Process.output { cmd := (sysroot / "bin/leanc").toString, args := #["-O3", "-DNDEBUG", c, "-o", h.path "stock"], env := stockEnv }
  unless r.exitCode == 0 do throw <| IO.userError s!"stock: {r.stderr}"
  let stock ← ran (h.path "stock")
  unless stock.1 == 0 do throw <| IO.userError s!"stock: {stock}"
  let best := (← resolved native).isa?.elim 0 (·.2)
  let levels := (valuesOn host).filter (· != baseline)
  let all := h
  -- both at once, so each with a directory and caches of its own
  forEach (← ltoModes) fun lto => do
    let dir := all.dir / lto
    let h := { all with dir, env := all.env.filter (·.1 != "LEAN_NATIVE_CACHE_DIR") |>.push ("LEAN_NATIVE_CACHE_DIR", some (dir / "cache").toString) }
    IO.FS.createDirAll dir
    IO.FS.writeFile (h.path "Cli.lean") (← IO.FS.readFile (all.path "Cli.lean"))
    let build (h : Harness) (flags : List String) : IO (ByteArray × Json × Json × String) := do
      let r ← h.build ([src, s!"--lto={lto}", "--backend-receipt", h.path "r.json", "--receipt-out", h.path "s.json"] ++ flags) "exe" false
      unless r.exitCode == 0 do throw <| IO.userError s!"{lto} {flags}: {r.stderr.take 900}"
      let json (f : String) : IO Json := do IO.ofExcept (Json.parse (← IO.FS.readFile (h.path f)))
      return (← IO.FS.readBinFile (h.path "exe"), ← json "r.json", ← json "s.json", ← IO.FS.readFile (h.path "exe.lnir.ll"))
    let key (j : Json) := (j.getObjValAs? String "receipt_key").toOption
    let cpuOf (j : Json) := (j.getObjVal? "cpu").toOption
    let (exe0, rec0, stage0, text0) ← build h []
    unless (← ran (h.path "exe")) == stock do h.fail s!"{lto}: the default differs from stock"
    unless (key stage0).isSome && cpuOf rec0 == none do h.fail s!"{lto}: receipt of the default"
    let defines (f : String) := (text0.splitOn "
").any fun l => l.startsWith "define" && has l s!"@{f}("
    unless ["l_shift", "l_mulAdd", "_lean_main"].filter defines == ["l_shift"] do h.fail s!"{lto}: another split into native code and C"
    if onLinuxX86 then
      let (exe1, rec1, stage1, _) ← build h ["--cpu=x86-64"]
      unless exe1 == exe0 && rec1 == rec0 && stage1 == stage0 do h.fail s!"{lto}: --cpu=x86-64 is not the default"
    let mut keys := [key stage0]
    -- the caches of this directory now hold the default; those of each level come next
    for level in levels do
      let (_, rec, stage, text) ← build h [s!"--cpu={level}"]
      let what := s!"{lto} {level}"
      let cpu ← resolved level
      unless text == text0 do h.fail s!"{what}: other LLVM text"
      unless cpuOf rec == some cpu.json && ((stage.getObjVal? "summary").toOption.bind cpuOf) == some cpu.json do
        h.fail s!"{what}: receipts say {rec.compress} {stage.compress}"
      keys := key stage :: keys
      let (code, out, err) ← ran (h.path "exe")
      if level == native || !onLinuxX86 || (newer.lookup level).any (· ≤ best) then
        unless (code, out, err) == stock do h.fail s!"{what}: {code} {out}{err}, stock {stock}"
      else unless code == 127 && out.isEmpty && has err loaderRefusal do h.fail s!"{what} on an older processor: {code} {out}{err}"
      if onLinuxX86 then
        let asm ← disassembly (h.path "exe")
        if fused asm then h.fail s!"{what}: a fused multiply-add"
        if level == "x86-64-v3" || level == "x86-64-v4" then
          -- native code and C, in the program that is linked: with `thin` the linker made this code, and may have inlined
          let (native, c) := (codeOf asm "l_shift", codeOf asm "l_mulAdd" ++ codeOf asm "_lean_main")
          unless has c "vmulsd" && !has c "\tmulsd" do h.fail s!"{what}: C is not of the level:\n{c.take 1500}"
          unless has native "shlx" || (lto == "thin" && has c "shlx") do h.fail s!"{what}: native code is not of the level"
    unless keys.eraseDups.length == levels.length + 1 do h.fail s!"{lto}: two levels with one stage-4 key"
    let (exe2, rec2, stage2, _) ← build h []
    unless exe2 == exe0 && rec2 == rec0 && stage2 == stage0 do h.fail s!"{lto}: the default after the levels is another"
    -- and in caches that never saw a level
    let fresh := { h with env := h.env.filter (·.1 != "LEAN_NATIVE_CACHE_DIR") |>.push ("LEAN_NATIVE_CACHE_DIR", some (h.path s!"fresh-{lto}")) }
    let (exe3, rec3, stage3, _) ← build fresh []
    unless exe3 == exe2 && rec3 == rec2 && stage3 == stage2 do h.fail s!"{lto}: the default after the levels is not that of fresh caches"

/- `--enable-dataflow` with a level, and what is refused: no program and no receipt is written then. A ready-made
runtime in the runtime's folder is not used: it does not say its level. -/
run_cmd withHarness fun h => do
  let src := h.path "Plain.lean"
  IO.FS.writeFile src (fn ++ main')
  let r ← h.build [src, "--cpu=native"] "dataflow"
  h.counted "dataflow with --cpu" r 1
  if r.exitCode != 0 then h.fail s!"dataflow with --cpu: {r.stderr.take 600}" else h.printsAs "dataflow with --cpu" "dataflow" "30\n"
  for (flags, why) in [(["--cpu=v3"], "invalid --cpu value 'v3'"), (["--cpu"], "invalid --cpu value '--backend=hybrid'"),
      (["--cpu=native", "--dataflow-workers=2"], "cannot be combined with --dataflow-workers"),
      (["--cpu=native", "--backend=lake-llvm"], "needs --backend=hybrid"), (["--cpu=native", "--backend=lnir"], "needs --backend=hybrid")] do
    let backend := if flags.any (·.startsWith "--backend=") then [] else ["--backend=hybrid"]
    let r ← IO.Process.output { cmd := h.lean, env := h.env, args := (["--run", h.path "Cli.lean", "build-exe", src,
      "--enable-dataflow", "--backend-receipt", h.path "no.json", "-o", h.path "no"] ++ flags ++ backend).toArray }
    unless r.exitCode != 0 && has r.stderr why do h.fail s!"{flags}: {r.exitCode} {r.stderr.take 300}"
    for f in ["no", "no.json", "no.lnir.ll"] do if ← System.FilePath.pathExists (h.path f) then h.fail s!"{flags}: wrote {f}"
  for command in ["emit-llvm", "optimize", "backend-plan", "lint"] do
    let r ← IO.Process.output { cmd := h.lean, env := h.env, args := #["--run", h.path "Cli.lean", command, src, "--cpu=native"] }
    unless r.exitCode != 0 && has r.stderr "an option of build-exe only" do h.fail s!"{command}: {r.exitCode} {r.stderr.take 300}"
  let rt := h.dir / "rt"
  IO.FS.createDirAll rt
  IO.FS.writeFile (rt / "lean_native_rt.c") (← IO.FS.readFile "runtime/lean_native_rt.c")
  for f in ["lean_native_rt.bc", "lean_native_rt.o"] do IO.FS.writeFile (rt / f) "ready-made"
  let planted : Harness := { h with env := h.env.push ("LEAN_NATIVE_RUNTIME_DIR", some rt.toString) }
  for lto in ← ltoModes do
    let r ← planted.build [src, s!"--lto={lto}", "--cpu=native"] "planted" false
    if r.exitCode != 0 then h.fail s!"{lto}: a ready-made runtime was used: {r.stderr.take 600}" else h.printsAs lto "planted" "30\n"

/-! ## Planted faults: the tests above can fail -/

/- With contraction the program prints other numbers, so equality with stock says something. And a program that needs a level
that no processor has is refused by the loader before it prints. -/
run_cmd withHarness fun h => do
  unless onLinuxX86 do return
  let some (_, best) := (← resolved native).isa? | return
  let src := h.path "Fma.lean"
  IO.FS.writeFile src program
  let (mod, receipt, stockC) ← classifyAndEmitSource src .hybrid host (strict := true)
  let make (cpu : Cpu) (lto : String) : IO (UInt32 × String × String) := do
    let _ ← buildExecutableFromClassified mod receipt stockC (h.path "exe") host (ltoMode := lto) (cpu? := some cpu)
    ran (h.path "exe")
  let v3 ← resolved "x86-64-v3"
  for lto in ← ltoModes do
    let unknown ← make { v3 with isa? := some ("none", 1 <<< 16) } lto
    unless unknown.1 == 127 && unknown.2.1.isEmpty && has unknown.2.2 loaderRefusal do h.fail s!"{lto}: not refused: {unknown}"
    if best < 4 then continue
    let right ← make v3 lto
    let fast ← make { v3 with compileFlags := #["-march=x86-64-v3", "-ffp-contract=fast"] } lto
    let words (r : UInt32 × String × String) := ((r.2.1.replace "\n" " ").splitOn " ")
    unless right.1 == 0 && fast.1 == 0 && fused (← disassembly (h.path "exe")) do h.fail s!"{lto}: no contraction: {fast}"
    -- those of `mulAdd` and `mulAdd32`
    for i in [0, 3] do if (words right)[i]? == (words fast)[i]? then h.fail s!"{lto}: number {i} is the same with contraction"

/- The link step of ThinLTO keeps to the features that `clang` resolved, not to those that the name promises. -/
run_cmd withHarness fun h => do
  unless onLinuxX86 && (← canFatLto host) do return
  let clang ← resolveClangBin (← resolveLeanSysroot)
  -- as on a machine that hides BMI2
  let hidden ← resolved "x86-64-v3" #["-mno-bmi2"]
  unless hidden.features.contains "-bmi2" && hidden.name == "x86-64-v3" do h.fail s!"resolved {hidden.features}"
  IO.FS.writeFile (h.path "f.ll") s!"target triple = \"{host.triple}\"\ndefine i64 @f(i64 %a, i64 %b) \{\n  %r = shl i64 %a, %b\n  ret i64 %r\n}\n"
  let linked (linkFlags : Array String) : IO Bool := do
    let _ ← runCheckedCmd clang (hidden.compileFlags ++ fatLtoFlags ++ #["-mno-bmi2", "-O3", "-c", h.path "f.ll", "-o", h.path "f.o"])
    let _ ← runCheckedCmd clang (linkFlags ++ fatLtoFlags ++ #["-O3", "-Wl,--fat-lto-objects", "-shared", "-nostdlib", "-fuse-ld=lld",
      h.path "f.o", "-o", h.path "f.so"])
    return has (codeOf (← disassembly (h.path "f.so")) "f") "shlx"
  if ← linked (hidden.linkFlags true) then h.fail "the linker used a hidden feature"
  unless ← linked (hidden.linkFlags false) do h.fail "without the features the linker does not use the hidden one: the test shows nothing"

/- The note of each level names its bit, and other systems get none. -/
run_cmd do
  for (level, bit) in newer do
    let some note := { cpu level level [] with isa? := some (level, bit) }.note? | throwError "{level}: no note"
    unless has note s!"i32 3221258242, i32 4, i32 {bit}, i32 0" do throwError "{level}: {note}"
    unless { cpu level level [] with isa? := some (level, bit), arch := .macosX86_64 }.note?.isNone do throwError "macOS"
  unless (cpu "native" "k8" []).note?.isNone do throwError "a machine of the default level"

end LeanNative.Tests.CpuLevel
