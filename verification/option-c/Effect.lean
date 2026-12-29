import LeanNative.Driver.KernelBase

/-! `effect MAIN.olean FN SYMBOL STOCK.c`: the effect check in a process of its own that runs nothing of the program.

The definition of `FN`, as the kernel has it, is compiled again with the modules of the toolchain alone. The existing `Gate.loudCall?` looks at *that* code. Then the C text
of every function that this makes must be, letter for letter, in the C text that was handed over, once. So it does not matter who made that text:
code that a pass, `csimp` or `implemented_by` of the program changed differs. No last compiler phase is rebuilt from an `.olean` (`Entry/Code.lean`). -/

open Lean LeanNative LeanNative.Replace LeanNative.Driver Compiler

/-- As in `Entry/Code.lean`. For the capacity of `Array.mkEmpty` see `refusal?`. -/
def quietHere (n : Name) : Bool :=
  [``UInt32.add, ``UInt32.sub, ``UInt32.mul, ``UInt32.div, ``UInt32.mod, ``UInt32.land, ``UInt32.lor, ``UInt32.xor,
    ``UInt32.decEq, ``UInt32.decLt, ``UInt32.decLe, ``UInt32.toNat, ``Nat.mod, ``USize.ofNat, ``USize.add, ``USize.decEq,
    ``USize.decLt, ``Array.size, ``Array.usize, ``Array.ugetBorrowed, ``Array.push, ``Array.mkEmpty].contains n

/-- The functions in a C text, with the lines of each. -/
def functions (c : String) : List (String × List String) := Id.run do
  let mut out := []
  let mut cur : Option (String × List String) := none
  for l in c.splitOn "\n" do
    match cur with
    | some (s, ls) => if l == "}" then out := (s, (l :: ls).reverse) :: out; cur := none else cur := some (s, l :: ls)
    | none => if let some s := BuildExe.extractExportedDefSym? l then cur := some (s, [l])
  return out.reverse

/-- Lines outside of functions that are no prototype and no fixed text: data of the code, such as a constant that the initializer fills. -/
def data (c : String) : List String :=
  (c.splitOn "\n").filter fun l => l != "static bool _G_initialized = false;" && (l.startsWith "static " || (l.startsWith "LEAN_EXPORT " && l.endsWith ";" && !l.endsWith ");"))

/-- The text of a function with its variables `v_NAME_7_` and labels numbered from 0 in the order in which they occur: the compiler counts them through the file.
Different variables stay different. -/
def numbered (body : List String) : String := Id.run do
  let mut out := ""
  let mut tok := ""
  let mut seen : List String := []
  for c in ("\n".intercalate body ++ "\n").toList do
    if c.isAlphanum || c == '_' then tok := tok.push c else
      let parts := tok.splitOn "_"
      let var := tok.startsWith "v_" && tok.endsWith "_"
      let label := parts.length == 2 && (tok.startsWith "block_" || tok.startsWith "jp_")
      if var || label then
        let number := if var then parts.dropLast.getLast! else parts.getLast!
        if number.isNat then
          if !seen.contains number then seen := seen ++ [number]
          tok := s!"{"_".intercalate ((if var then parts.dropLast else parts).dropLast)}_{seen.idxOf number}_"
      out := out ++ tok ++ c.toString
      tok := ""
  return out

def refusal? (program : Environment) (f : Name) (symbol stockC : String) : CoreM (Option String) := do
  let some (.defnInfo d) := program.find? f | return some "no definition"
  ThreadRules.addFresh program d
  LCNF.main #[f] {}
  let some own ← LCNF.getLocalImpureDecl? f | return some "no code"
  if own.params.size != 1 then return some s!"{own.params.size} parameters"
  if let some c ← Gate.loudCall? f quietHere then return some s!"reaches {c}"
  let c ← LCNF.emitC `Main
  let given := stockC.splitOn "\n"
  for l in data c do
    -- a constant that the initializer fills would need a look at the initializer
    unless l.startsWith "static const " do return some s!"data that is not constant: {l}"
    unless given.count l == 1 do return some s!"the C text has other data: {l}"
  let mine := (functions c).filter fun (s, _) => !s.startsWith "initialize_" && !s.startsWith "runtime_initialize_"
  unless mine.any (·.1 == symbol) do return some "another symbol"
  -- an empty array with capacity 0 is data; any other `Array.mkEmpty` is a call in the text, and can end the program for lack of memory
  if mine.any (·.2.any fun l => (l.splitOn "lean_mk_empty_array_with_capacity").length > 1) then return some "an array with a capacity"
  let theirs := functions stockC
  -- no text in quotes, in which a renumbered name could hide a difference
  if mine.any (·.2.any (·.contains '"')) then return some "a string in the code"
  for (s, body) in mine do
    match theirs.filter (·.1 == s) with
    | [(_, b)] => if numbered b != numbered body then return some s!"{s} is not what the toolchain makes of the definition"
    | l => return some s!"{s}: {l.length} definitions in the C text"
  -- who frees the argument, from the code that the toolchain makes, not from the process that ran the program
  IO.println s!"{if own.params.any (·.borrow) then "borrowed" else "owned"}; compared: {mine.map (·.1)}"
  return none

unsafe def main : List String → IO UInt32
  | [main, f, symbol, stock] => do
    let t ← IO.monoMsNow
    let lib ← IO.FS.realPath ((← BuildExe.resolveLeanSysroot) / "lib" / "lean")
    searchPathRef.set [lib]
    IR.toolchainLibCache.set (some lib)
    let (module, _) ← readModuleData main
    for i in module.imports do
      unless [`Init, `Std].contains i.module.getRoot && (← IR.isToolchainModule i.module) do IO.println s!"REFUSED imports {i.module}"; return 1
    if module.isModule then IO.println "REFUSED module"; return 1
    let arts := ({} : NameMap ImportArtifacts).insert `Main (.ofArrays #[#[⟨main⟩]])
    let program ← importModules (arts := arts) (loadExts := false) #[{ module := `Main }] {}
    enableInitializersExecution
    let env ← importModules (loadExts := true) module.imports {}
    let ctx : Core.Context := { fileName := "", fileMap := "".toFileMap }
    let why ← try pure (← (refusal? program f.toName symbol (← IO.FS.readFile stock)).toIO ctx { env }).1 catch e => pure (some s!"error: {e}")
    match why with
    | none => IO.println s!"ACCEPTED ({(← IO.monoMsNow) - t} ms)"; return 0
    | some w => IO.println s!"REFUSED {w} ({(← IO.monoMsNow) - t} ms)"; return 1
  | _ => return 2
