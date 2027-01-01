import LeanNative.Tests.StockCodegenPrograms

/-! # The machine code of the 4-bit shift-XOR loop, for each target

`SimdLoopSpecialize.buildF2ShiftXor4Loop` emits one form for all targets. That it is good on all of them depends on `clang`:
the loop must stay in general registers and must not have a chain of selects. This file checks both in the code of each level of
`--cpu` and of AArch64. Two other forms with the same value show that the check sees the difference. -/
namespace LeanNative.Tests.F2LoopForm
open Lean Elab Command LeanNative.IR LeanNative.Driver LeanNative.Driver.BuildExe LeanNative.Driver.CpuLevel
open LeanNative.Transform LeanNative.Backend LeanNative.Tests.StockCodegen

private def program := "
@[noinline] def crc (s : UInt32) (n : Nat) : UInt32 :=
  match n with
  | 0 => s
  | k + 1 => crc (if (s &&& 1) == 1 then (s >>> 1) ^^^ (0x82F63B78 : UInt32) else s >>> 1) k
@[noinline] def lfsr (s : UInt64) (n : Nat) : UInt64 :=
  match n with
  | 0 => s
  | k + 1 => lfsr (if (s &&& 1) == 1 then (s >>> 1) ^^^ (0xD800000000000000 : UInt64) else s >>> 1) k
def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 0
  IO.println s!\"{(List.range n).map (crc 0xDEADBEEF)} {(List.range n).map (lfsr 0xCAFEBABEDEADBEEF)}\"
  IO.println s!\"{crc 1 n} {lfsr 1 n}\"
"

/-! ## Loops in the text of an assembler or a disassembler -/

/-- An instruction with the names a jump can use for it. -/
private structure Insn where
  labels : List String
  words : List String
  deriving Inhabited

private def tokens (s : String) : List String :=
  (s.map fun c => if c.isWhitespace || "(),[]{}".contains c then ' ' else c).splitOn " " |>.filter (· != "")

/-- One function of `clang -S` (`f:` up to `.cfi_endproc`) or of `objdump -d` (`<f>:` up to an empty line). -/
private def readCode (text f : String) (disassembled : Bool) : Array Insn := Id.run do
  let mut out := #[]
  let mut labels := []
  let mut inside := false
  for line in text.splitOn "\n" do
    if disassembled then
      if line.endsWith s!"<{f}>:" then inside := true
      else if inside then
        match line.splitOn ":\t" with
        | [a, i] => out := out.push { labels := [a.trimAscii.toString], words := tokens i }
        | _ => return out
    else
      if line.startsWith s!"{f}:" || line.startsWith s!"_{f}:" then inside := true
      else if inside then
        if (line.splitOn ".cfi_endproc").length > 1 then return out
        match tokens line with
        | [] => pure ()
        | w :: ws =>
          if w.endsWith ":" then labels := (w.dropEnd 1).toString :: labels
          else if line.startsWith "\t" && !w.startsWith "." && !w.startsWith "#" && !w.startsWith ";" && !w.startsWith "//" then
            out := out.push { labels, words := w :: ws }
            labels := []
  return out

/-- The loops that hold no other loop: from the target of a jump back to the jump. -/
private def innerLoops (code : Array Insn) : List (List Insn) := Id.run do
  let mut loops : List (Nat × Nat) := []
  for h : j in [0:code.size] do
    let w := code[j].words
    if (w.headD "").startsWith "j" || (w.headD "").startsWith "b" || (w.headD "").startsWith "cb" || (w.headD "").startsWith "tb" then
      if let some i := (List.range (j + 1)).find? fun i => code[i]!.labels.any (w.tail.contains ·) then loops := (i, j) :: loops
  return loops.filter (fun (i, j) => !loops.any fun (a, b) => (a, b) != (i, j) && i ≤ a && b ≤ j)
    |>.map fun (i, j) => (code.extract i (j + 1)).toList

private def count (loop : List Insn) (ops : List String) : Nat :=
  loop.countP fun i => ops.any ((i.words.headD "").startsWith ·)

/-- `%ymm0`; `v2.4s`, `d2`, `s2`, `z2.s`. -/
private def inVector (i : Insn) : Bool := i.words.tail.any fun w =>
  (w.splitOn "mm").length > 1 && w.startsWith "%" ||
  ["v", "d", "s", "q", "z"].any fun r => w.startsWith r && ((w.drop 1).toString.toList.head?.any Char.isDigit)

/-- One name for all widths of a general register: `%eax`, `%al` and `%rax`; `w3` and `x3`. -/
private def register? (w : String) : Option String :=
  let digits := (w.drop 1).toString
  if w.startsWith "%" then
    if digits.startsWith "r" && (digits.drop 1).toString.toList.head?.any Char.isDigit then
      some s!"r{((digits.drop 1).takeWhile Char.isDigit)}"
    else
      let n := if digits.length == 3 && (digits.startsWith "e" || digits.startsWith "r") then (digits.drop 1).toString else digits
      some <| ((n.take 2).toString.replace "l" "x")
  else if (w.startsWith "w" || w.startsWith "x") && digits.isNat then some s!"x{digits}"
  else none

/-- The greatest number of selects of which each takes the result of the one before, in one trip. The flags do not count. -/
private def selectChain (loop : List Insn) : Nat := Id.run do
  let mut depth : List (String × Nat) := []
  let mut most := 0
  for i in loop do
    let op := i.words.headD ""
    unless ["cmp", "test", "tst", "j", "b.", "cb", "tb"].any (op.startsWith ·) do
      -- AT&T text writes its last operand, AArch64 its first
      let x86 := i.words.any (·.startsWith "%")
      let operands := (if x86 then i.words.tail.reverse else i.words.tail).filterMap register?
      let some target := operands.head? | continue
      let fresh := !x86 || ["mov", "lea"].any (op.startsWith ·)
      let reads := if fresh then operands.tail else operands
      let zero := x86 && op.startsWith "xor" && operands.tail == [target]
      let d := if zero then 0 else (reads.map fun r => (depth.lookup r).getD 0).foldl max 0 +
        if op.startsWith "cmov" || op.startsWith "csel" then 1 else 0
      depth := (target, d) :: depth
      most := max most d
  return most

#guard [("%eax", "ax"), ("%al", "ax"), ("%rsi", "si"), ("%sil", "si"), ("%r10d", "r10"), ("%r9", "r9"), ("w3", "x3"), ("x19", "x19")].all
  fun (w, r) => register? w == some r
#guard ["wzr", "$3", "eq", ".LBB0_1", "#1"].all fun w => (register? w).isNone

/-- What is wrong with the loop for 4 bits; one of those with at least 4 XORs must be good. `clang` unrolls the loop for the
remainder, so that one can have a chain of selects. -/
private def wrong? (code : Array Insn) : Option String :=
  let loops := innerLoops code
  let faults := loops.filter (count · ["xor", "eor"] ≥ 4) |>.map fun l =>
    if l.any inVector then "vector registers"
    else if selectChain l ≥ 3 then "a chain of selects"
    else if count l ["mul", "imul", "madd"] > 0 then "a multiplication"
    else ""
  if faults.contains "" then none else some s!"no good loop for 4 bits in {code.size} instructions: {loops.length} loops, with {faults}"

/-! ## The text for all targets -/

private def targets : List (TargetArch × List String) :=
  [(.x86_64, ["x86-64", "x86-64-v2", "x86-64-v3", "x86-64-v4", "skylake", "sapphirerapids", "znver3", "znver5"].map ("-march=" ++ ·)),
   (.arm64, ["generic", "cortex-a55", "cortex-a76", "neoverse-v2", "cortex-x925"].map ("-mcpu=" ++ ·)),
   (.macosArm64, ["-mcpu=apple-m1"])]

private def assemble (args : Array String) (lang text : String) : IO String := do
  let clang ← resolveClangBin (← resolveLeanSysroot)
  runCheckedCmd clang (#["-O3", "-w", "-S", "-o", "-", "-x", lang, "-"] ++ args) (some text)

run_cmd liftTermElabM do
  let dir ← IO.FS.createTempDir
  try
    let file := dir / "F2LoopForm.lean"
    IO.FS.writeFile file program
    withElaboratedFile file.toString `F2LoopForm do
      let (raw, _, _) ← IngestValidate.ingestValidatedModule
      let (m, _) := Decision.optimizeWith true raw
      for (arch, cpus) in targets do
        let some ll := ExtAttrs.emitModuleLLVMExtAttr? m arch | throwError "{arch.triple}: no text"
        for (f, ty) in [("l_crc", "i32"), ("l_lfsr", "i64")] do
          let body := (((ll.splitOn "\ndefine ").find? fun d => (d.splitOn s!"@{f}(").length > 1 && (d.takeWhile (· != '(')).toString.endsWith s!"@{f}").getD "")
          unless (body.splitOn s!" = mul {ty} ").length == 5 do
            throwError "{arch.triple} {f}: not four products\n{body}"
          for cpu in cpus do
            if let some e := wrong? (readCode (← assemble #[s!"--target={arch.triple}", cpu] "ir" ll) f false) then
              throwError "{arch.triple} {cpu} {f}: {e}"
  finally IO.FS.removeDirAll dir

/-- The same step with the terms `t` and the sum `sum`. -/
private def other (t sum : String) := s!"
typedef unsigned u;
u f(u s, unsigned long n) \{
  do \{ u h = s >> 4, b0 = s & 1, b1 = s >> 1 & 1, b2 = s >> 2 & 1, b3 = s >> 3 & 1, c0 = 0x105ec76f, c1 = 0x20bd8ede, c2 = 0x417b1dbc, c3 = 0x82f63b78;
    {t} s = {sum}; n -= 4; } while (n > 3);
  return s;
}"

-- The check refuses a chain of selects and packed masks.
run_cmd do
  let chain := other "h = b0 ? h ^ c0 : h; h = b1 ? h ^ c1 : h; h = b2 ? h ^ c2 : h;" "b3 ? h ^ c3 : h"
  let masks := other "" "h ^ (((-b0 & c0) ^ (-b1 & c1)) ^ ((-b2 & c2) ^ (-b3 & c3)))"
  for (triple, cpu) in [("x86_64-unknown-linux-gnu", "-march=x86-64-v3"), ("aarch64-unknown-linux-gnu", "-mcpu=neoverse-v2")] do
    for (name, text) in [("chain", chain), ("masks", masks)] do
      if (wrong? (readCode (← assemble #[s!"--target={triple}", cpu] "c" text) "f" false)).isNone then
        throwError "{triple} {cpu}: the check accepts the {name}"

/-! ## Linked programs at each level of this machine -/

run_cmd withHarness fun h => do
  let host := TargetArch.hostDefault
  let src := h.path "Main.lean"
  IO.FS.writeFile src program
  let want ← IO.Process.output { cmd := h.lean, env := h.env, args := #["--run", src, "70"] }
  unless want.exitCode == 0 do h.fail s!"stock: {want.stdout}{want.stderr}"
  let ltos := if ← canFatLto host then ["off", "thin"] else ["off"]
  for level in none :: ((valuesOn host).filter (· != baseline)).map some do
    for lto in ltos do
      let name := s!"{level.getD "default"} {lto}"
      let r ← IO.Process.output {
        cmd := h.lean, env := h.env
        args := #["--run", h.path "Cli.lean", "build-exe", src, "--backend=hybrid", s!"--lto={lto}", "--enable-dataflow", "--no-kernel",
          "-o", h.path "loop"] ++ (level.elim #[] fun l => #[s!"--cpu={l}"]) }
      unless r.exitCode == 0 do h.fail s!"{name}: {(r.stdout ++ r.stderr).take 2000}"; continue
      let out ← IO.Process.output { cmd := h.path "loop", args := #["70"] }
      -- the loader refuses a level that this machine lacks
      unless out.exitCode == 0 && out.stdout == want.stdout || (out.stderr.splitOn "CPU ISA level is lower than required").length > 1 do
        h.fail s!"{name}: {out.exitCode} {(out.stdout ++ out.stderr).take 400}"
      let asm ← runCheckedCmd "objdump" #["-d", "--no-show-raw-insn", h.path "loop"]
      for f in ["l_crc", "l_lfsr"] do
        if let some e := wrong? (readCode asm f true) then h.fail s!"{name} {f}: {e}"

end LeanNative.Tests.F2LoopForm
