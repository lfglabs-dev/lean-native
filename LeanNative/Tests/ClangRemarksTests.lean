import LeanNative.Driver.Main

/-!
# Tests of `--clang-remarks`

The format on written entries, then clang itself on three loops: one it vectorizes, one with a call and one whose stores
may overlap in a way it cannot test. The one with a call must be named with that reason.
-/

namespace LeanNative.Tests.ClangRemarks
open LeanNative.Driver LeanNative.Driver.ClangRemarks LeanNative.Transform.Decision

def entry (status pass name function : String) : String :=
  s!"--- !{status}\nPass:            {pass}\nName:            {name}\nFunction:        {function}\nArgs:\n  - String:          'Name: x'\n...\n"

def loop (status name : String) (function := "l_f") : String := entry status "loop-vectorize" name function

/-- What the records of the loops of `l_f` say: `none` for vectors, else the reason. -/
def told (entries : List String) : Option (List (Option String)) :=
  ((parse (String.join entries)).toOption.map fun rs => (stages ["l_f"] rs).headD ⟨"", [], []⟩).map fun s =>
    s.sites.map fun r => r.why?.map (·.1)

#guard told [] == some []
#guard told [loop "Analysis" "NoCFGForSelect", loop "Analysis" "CantVectorizeLibcall", loop "Missed" "MissedDetails"]
  == some [some "CantVectorizeLibcall"]
-- two loops of one function stay apart, and a call in the second is not a reason of the first
#guard told [loop "Analysis" "UnsafeDep", loop "Missed" "MissedDetails", loop "Analysis" "CantVectorizeLibcall",
  loop "Missed" "MissedDetails"] == some [some "UnsafeDep", some "CantVectorizeLibcall"]
-- vectors do not pay: one loop, not two
#guard told [loop "Missed" "VectorizationNotBeneficial", loop "Missed" "InterleavingNotBeneficial"]
  == some [some "VectorizationNotBeneficial"]
#guard told [loop "Missed" "VectorizationNotBeneficial", loop "Passed" "Interleaved"] == some [some "VectorizationNotBeneficial"]
#guard told [loop "Analysis" "InterleavingNotBeneficial", loop "Passed" "Vectorized"] == some [none]
#guard told [loop "Missed" "MissedDetails"] == some [some "MissedDetails"]
-- cut off after the reasons: still a site
#guard told [loop "Analysis" "UnsafeDep"] == some [some "UnsafeDep"]
-- a copy made by LLVM counts for its function, and the runtime does not count
#guard told [loop "Passed" "Vectorized" "l_f.llvm.12", loop "Passed" "Vectorized" "ln_pool_sumsq"] == some [none]
#guard told [loop "Passed" "Vectorized" "'l_f'"] == some [none]
#guard (parse "--- !Missed\nPass: loop-vectorize\nName: x\n...\n").toOption.isNone
#guard (parse "{\"another\": \"format\"}").toOption.isNone

def names : List String := ["CantVectorizeLibcall", "UnsafeDep", "CantVectorizeLibcall"]
#guard refusal names == ("CantVectorizeLibcall", true, [("CantVectorizeLibcall", 2), ("UnsafeDep", 1)])

#guard (OptFacts.outputOf ["a.lean", "--clang-remarks", "r.json"] flag).toOption == some "r.json"
#guard (OptFacts.outputOf ["a.lean", "--clang-remarks"] flag).toOption == none
#guard (OptFacts.outputOf ["a.lean", "--opt-facts", "f.json"] flag).toOption == some ""
#guard positionalInput? ["--clang-remarks", "r.json", "a.lean"] == some "a.lean"

def loops : String := "
unsigned other(unsigned);
unsigned l_sum(unsigned *a, int n) { unsigned s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
unsigned l_call(unsigned *a, int n) { unsigned s = 0; for (int i = 0; i < n; i++) s += other(a[i]); return s; }
void l_chain(unsigned *a, int n) { for (int i = 1; i < n; i++) a[i] = a[i - 1] * 3 + a[i]; }
int main(void) { return 0; }
"

run_cmd do
  let clang ← BuildExe.resolveClangBin (← BuildExe.resolveLeanSysroot)
  let dir ← IO.FS.createTempDir
  try
    let c := (dir / "loops.c").toString
    IO.FS.writeFile c loops
    let run (args : Array String) : IO Unit := discard <| BuildExe.runCheckedCmd clang args
    let rs ← collect run #["-c", "-O3", c, "-o", (dir / "loops.o").toString] false
    if ← (dir / "loops.o").pathExists then throwError "the second run wrote the object of the build"
    let some s := (stages ["l_sum", "l_call", "l_chain"] rs).head? | throwError "no stage"
    let say (f : String) := (s.sites.filter (·.decl == f)).map fun r => r.why?.map (·.1)
    unless say "l_sum" == [none] do throwError "l_sum: {say "l_sum"}"
    unless say "l_call" == [some "CantVectorizeLibcall"] do throwError "l_call: {say "l_call"}"
    unless (say "l_chain").all Option.isSome && !(say "l_chain").isEmpty do throwError "l_chain: {say "l_chain"}"
    let failed ← ((collect run #["-c", "-O3", c ++ ".missing"] false).toBaseIO : IO _)
    if let .ok _ := failed then throwError "a failed command was dropped"
  finally IO.FS.removeDirAll dir

end LeanNative.Tests.ClangRemarks
