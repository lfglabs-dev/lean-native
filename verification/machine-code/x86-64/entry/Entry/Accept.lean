import Entry.Gate
import LeanNative.Driver.KernelRoute

/-!
# The replacement gate decides

For each proof that the search has written, `accept` runs the gate of the root package (`Replace.Gate.acceptEquation`) on the module of
the program, `Entry.Spec` and the proof. The gate gives the constant on the right side of the theorem; `accept` compares it with the
specification of the plan. The gate compares `Entry.Spec` with the digest of the file that this program was compiled
with. The process that runs `accept` enables no initializer and runs nothing of the program.
-/

namespace Entry.Gate

open Lean LeanNative.Replace LeanNative.Driver

/-- The digest of the compiled `Entry.Spec`, taken when this file is compiled. A build that cannot take it accepts nothing. -/
elab "record_spec%" : term => do
  let d ← try return toExpr (← Gate.digests #[← findOLean `Entry.Spec])[0]! catch _ => pure ""
  return toExpr d

def specDigest : String := record_spec%

/-- What the gate reads: the toolchain and the root package's library, each file of which has to have the digest recorded in
`KernelBase`, the files `Entry.Spec` and `Main`, and the digest of `Main`. -/
structure Files where
  sysroot : String
  lib : String
  spec : System.FilePath
  main : String
  mainSha256 : String

/-- An accepted function: its plan, the statement of the theorem, and the digests of the three modules. -/
structure Accepted where
  plan : Plan
  statement : String
  table : List (String × String)

/-- `symbol` is the symbol of the function, `declared` are those of all functions of the module. -/
def accept (fs : Files) (f : Found) (symbol : String) (declared : List String) : IO (Except String Accepted) := do
  let some k := known.find? fun k => toString k.spec == f.spec | return .error s!"{f.spec} has no plan"
  let own ← IO.FS.createTempDir
  try
    IO.setAccessRights own { user := { read := true, write := true, execution := true } }
    -- not the recorded place of the toolchain: an installed compiler may have the same files elsewhere
    IO.FS.writeFile (own / "manifest") KernelBase.recorded.2
    let rows := [("Main", fs.main, fs.mainSha256), ("Entry.Spec", fs.spec.toString, specDigest), (toString proofModule, f.file, f.sha256)]
    IO.FS.writeFile (own / "table") (String.join (rows.map fun (m, p, d) => s!"{m}\t{p}\t{d}\n"))
    let fn := f.fn.toName
    match ← Gate.acceptEquation [`Entry.Spec]
      { toolchain := fs.sysroot, lib := fs.lib, manifest := own / "manifest", table := own / "table", fn := f.fn, thm := f.thm } own with
    | .error why => return .error s!"gate: {why}"
    | .ok a =>
      unless a.k == k.spec do return .error s!"the theorem is not about {k.spec}"
      if LeanNative.IR.LCNFIngest.mangleDeclName "" fn != symbol then return .error "name: another symbol"
      -- only the names of the declarations are looked at
      let module : LeanNative.IR.LNIR0.Module :=
        { moduleName := "", decls := declared.map fun name => { name, params := [], retTy := .obj, body := .unreachable } }
      if let some why := Gate.nameRefusal a fn symbol module then return .error why
      return .ok { plan := k.plan, statement := s!"{fn} = {k.spec}", table := rows.map fun (m, _, d) => (m, d) }
  finally IO.FS.removeDirAll own

end Entry.Gate
