import LeanNative.Driver.ReplaceGate

/-! # Command line around `Gate.accept`, for the attack suite only

It calls the compiled gate of `lean-native`, with the command line the suite was written for:
`--toolchain <root> --lib <dir> --manifest <file> --table <file> --fn <name> --thm <name>`, all paths absolute.
Exit 0 with one line `ACCEPTED <fn> <k>`, 1 with `REFUSED <CODE> <detail>`, 2 for bad usage, 3 for an internal
failure. No product links this file. -/

open Lean LeanNative.Replace

deriving instance Repr for Ty, Op, Cmp, Exp, K

def flags : List String := ["--toolchain", "--lib", "--manifest", "--table", "--fn", "--thm"]

def parse : List String → List (String × String) → Except String (List (String × String))
  | [], acc => .ok acc
  | f :: v :: rest, acc =>
      if !flags.contains f then .error s!"unknown argument {f}"
      else if (acc.lookup f).isSome then .error s!"{f} given twice"
      else parse rest ((f, v) :: acc)
  | [f], _ => .error s!"{f} has no value"

def gateArgs (args : List String) : Except String Gate.Args := do
  let m ← parse args []
  let get (f : String) : Except String String :=
    match m.lookup f with
    | some "" | none => .error s!"{f} is missing"
    | some v => .ok v
  let path (f : String) : Except String System.FilePath := do
    let p : System.FilePath := ← get f
    if p.isAbsolute then .ok p else .error s!"{f} must be an absolute path"
  return { toolchain := ← path "--toolchain", lib := ← path "--lib", manifest := ← path "--manifest"
           table := ← path "--table", fn := ← get "--fn", thm := ← get "--thm" }

def judge (args : List String) : IO UInt8 := do
  let a ← match gateArgs args with
    | .ok a => pure a
    | .error e => IO.eprintln s!"usage: {e}"; return 2
  let dir ← IO.FS.createTempDir
  -- 0700 whatever the umask says, as `kernel-install` does (A3.1)
  IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
  searchPathRef.set []
  let result ← try Gate.accept a dir finally IO.FS.removeDirAll dir
  match result with
  | .ok r => IO.println s!"ACCEPTED {a.fn} {Gate.oneLine (toString (repr r.k))}"; return 0
  | .error e =>
      if e.startsWith "USAGE " then IO.eprintln s!"usage: {e.drop 6}"; return 2
      IO.println s!"REFUSED {e}{if e.endsWith " " then "no detail" else ""}"
      return 1

def main (args : List String) : IO UInt32 := do
  let rc ← try judge args catch e => IO.eprintln s!"internal error: {e}"; pure 3
  (← IO.getStdout).flush
  IO.Process.exit rc
