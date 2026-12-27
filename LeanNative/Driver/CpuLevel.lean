import Lean.Data.Json
import LeanNative.Driver.BackendMode

/-! # `build-exe --cpu`: machine code for a newer processor

The option changes flags of `clang` and nothing before them: the LLVM text of the program is the same at every level.
No level is chosen at run time. `Float` results stay those of the default level: `-ffp-contract=off` goes with every level,
so `clang` makes no fused multiply-add of `a * b + c`.

The link step of ThinLTO makes machine code too, and there `clang` passes on the name of the processor but not its features.
A name can promise more than the machine has: `native` on a virtual machine that hides AVX-512 is still `znver5`. So the
features that `clang` resolved are passed on as well. This also lets the linker inline between C and native code, which it
does not between functions with different features. -/

namespace LeanNative.Driver.CpuLevel
open LeanNative.IR

abbrev flagName := "--cpu"
def baseline := "x86-64"
def native := "native"
/-- The levels above the default with the bit for each in the ELF property `x86 ISA needed`. -/
def newer : List (String × Nat) := [("x86-64-v2", 2), ("x86-64-v3", 4), ("x86-64-v4", 8)]

def isX86 (arch : TargetArch) : Bool := arch matches .x86_64 | .macosX86_64
def isArm (arch : TargetArch) : Bool := arch matches .arm64 | .macosArm64

/-- The values of `--cpu` on this processor. -/
def valuesOn (arch : TargetArch) : List String :=
  if isX86 arch then baseline :: newer.map (·.1) ++ [native] else if isArm arch then [native] else []

def isFlag (tok : String) : Bool := tok == flagName || tok.startsWith (flagName ++ "=")

/-- The level that a command line of `build-exe` asks for; `none` is the default. Everything else is an error. -/
def ofArgs (args : List String) (mode : BackendMode) (arch : TargetArch) : Except String (Option String) := do
  if !args.any isFlag then return none
  let values := valuesOn arch
  let expected := if values.isEmpty then "this processor has only the default: leave the option out"
    else s!"expected {" or ".intercalate values}" ++ if isArm arch then ", or no --cpu for the default" else ""
  let level ← match args.dropWhile (!isFlag ·) with
    | tok :: rest =>
      if rest.any isFlag then throw s!"[lean-native] {flagName} given more than once"
      if tok == flagName then pure (rest.headD "") else pure (tok.drop (flagName.length + 1)).toString
    | [] => pure ""
  if !values.contains level then throw s!"[lean-native] invalid {flagName} value '{level}' ({expected})"
  if mode != .hybrid then throw s!"[lean-native] {flagName} needs --backend=hybrid"
  if level == baseline then return none
  if args.any (·.startsWith "--dataflow-workers") then
    throw s!"[lean-native] {flagName}={level} cannot be combined with --dataflow-workers, which checks machine code of the default level (--cpu={baseline} is accepted)"
  return some level

/-- A level as `clang` resolved it. -/
structure Cpu where
  level : String
  /-- What `clang` calls the processor: for `native` the one of this machine. -/
  name : String
  features : List String
  arch : TargetArch
  /-- For each run of `clang` that reads C or LLVM text, and for the link. -/
  compileFlags : Array String
  /-- The greatest entry of `newer` that the machine code can need. -/
  isa? : Option (String × Nat) := none

def flags (level : String) (arch : TargetArch) : Array String :=
  #[(if isArm arch then "-mcpu=" else "-march=") ++ level, "-ffp-contract=off"]

def Cpu.linkFlags (c : Cpu) (lto : Bool) : Array String :=
  c.compileFlags ++ if lto then
    #["-Xlinker", "-mllvm", "-Xlinker", "-mattr=" ++ ",".intercalate c.features] else #[]

/-- What a cache key holds besides the default's: two machines can share a name and differ in features. -/
def Cpu.key (c : Cpu) : String := s!"{c.level}:{c.name}:{",".intercalate c.features}"

/-- The field `cpu` of a receipt. A receipt without it is one of the default level. -/
def Cpu.json (c : Cpu) : Lean.Json :=
  .mkObj <| [("level", .str c.level), ("resolved", .str c.name)] ++
    if c.level == native then [("features", .str (",".intercalate c.features))] else []

/-- The value of a string attribute in LLVM text. -/
private def attribute? (text key : String) : Option String :=
  match text.splitOn s!"\"{key}\"=\"" with
  | _ :: rest :: _ => (rest.splitOn "\"").head?
  | _ => none

/-- Asks `clang`, run by `run` with arguments and an input, what a level stands for. -/
def resolve (run : Array String → String → IO String) (level : String) (arch : TargetArch) : IO Cpu := do
  let ask (l : String) : IO (String × List String) := do
    let text ← run (flags l arch ++ #["-S", "-emit-llvm", "-x", "c", "-", "-o", "-"]) "void f(void) {}\n"
    let some name := attribute? text "target-cpu"
      | throw <| IO.userError s!"[lean-native] {flagName}={level}: clang names no processor"
    let some features := attribute? text "target-features"
      | throw <| IO.userError s!"[lean-native] {flagName}={level}: clang names no processor features"
    return (name, features.splitOn ",")
  let (name, features) ← ask level
  let cpu : Cpu := { level, name, features, arch, compileFlags := flags level arch }
  if !isX86 arch then return cpu
  if let some e := newer.find? (·.1 == level) then return { cpu with isa? := some e }
  for (l, bit) in newer.reverse do
    let (_, needed) ← ask l
    if needed.all fun f => f.startsWith "-" || features.contains f then return { cpu with isa? := some (l, bit) }
  return cpu

/-- A module without code: the note `x86 ISA needed`. The dynamic loader of glibc 2.33 or newer reads it before anything of
    the program runs, and on an older processor ends with `CPU ISA level is lower than required`. Up to 2.36 the loader
    does not ask for BMI1 and BMI2 when it decides about v3 and v4, unless the distribution has patched it. LLD does not know the
    option `-z x86-64-v3`, with which GNU `ld` writes the same note. Only for Linux: others do not read it. -/
def Cpu.note? (c : Cpu) : Option String :=
  match c.arch, c.isa? with
  | .x86_64, some (_, bit) => some <|
    s!"source_filename = \"cpu-level\"\ntarget triple = \"{c.arch.triple}\"\n" ++
    "@needed = private constant { i32, i32, i32, [4 x i8], i32, i32, i32, i32 } " ++
    -- name size, value size, NT_GNU_PROPERTY_TYPE_0, name; GNU_PROPERTY_X86_ISA_1_NEEDED, its size, its value, padding
    s!"\{ i32 4, i32 16, i32 5, [4 x i8] c\"GNU\\00\", i32 {0xc0008002}, i32 4, i32 {bit}, i32 0 }, " ++
    "section \".note.lean_native.cpu\", align 8\n" ++
    "@llvm.used = appending global [1 x ptr] [ptr @needed], section \"llvm.metadata\"\n"
  | _, _ => none

end LeanNative.Driver.CpuLevel
