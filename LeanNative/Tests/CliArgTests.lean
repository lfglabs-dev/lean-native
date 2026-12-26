import LeanNative.Driver.Main

namespace LeanNative.Tests.CliArg

open LeanNative.Driver

#guard findFlagVal ["--opt=-O2", "-o", "/tmp/bin"] "--opt" "-O3" == "-O2"
#guard findFlagVal ["--lto=thin", "-o", "/tmp/bin"] "--lto" "off" == "thin"
#guard findFlagVal ["--opt=-O2", "--lto=thin", "-o", "/tmp/bin"] "--opt" "-O3" == "-O2"
#guard findFlagVal ["--opt=-O2", "--lto=thin", "-o", "/tmp/bin"] "--lto" "off" == "thin"
#guard findFlagVal ["--opt", "-O2", "-o", "/tmp/bin"] "--opt" "-O3" == "-O2"
#guard findFlagVal ["foo.lean", "--opt=-O2"] "--opt" "-O3" == "-O2"
#guard findFlagVal ["--opt-extra=foo", "-o", "bin"] "--opt" "-O3" == "-O3"
#guard findFlagVal ["--opt-extra", "foo", "-o", "bin"] "--opt" "-O3" == "-O3"

#guard positionalInput? ["--opt=-O2", "--lto=thin", "-o", "/tmp/bin", "foo.lean"] == some "foo.lean"
#guard findFlagVal ["--out-dir=/tmp/alloc", "--runs=7", "foo.lean"] "--out-dir" ".lean-native-opt" == "/tmp/alloc"
#guard findFlagVal ["--out-dir=/tmp/alloc", "--runs=7", "foo.lean"] "--runs" "11" == "7"
#guard positionalInput? ["--out-dir=/tmp/alloc", "--runs=7", "foo.lean"] == some "foo.lean"

#guard findFlagVal ["--opt=-O2", "--opt", "-O0"] "--opt" "-O3" == "-O2"
#guard findFlagVal ["--opt", "-O0", "--opt=-O2"] "--opt" "-O3" == "-O0"
#guard findFlagVal ["--opt"] "--opt" "-O3" == "-O3"
#guard findFlagVal [] "--opt" "-O3" == "-O3"
#guard findFlagVal ["--opt="] "--opt" "-O3" == ""
#guard findFlagVal ["-o=/tmp/bin", "foo.lean"] "-o" "a.out" == "/tmp/bin"
#guard findFlagVal ["--from-olean=Foo.Bar"] "--from-olean" "" == "Foo.Bar"
#guard parseFromOleanArg? ["--from-olean=Foo.Bar"] == some (`Foo.Bar)
#guard parseFromOleanArg? ["--from-olean", "Foo.Bar"] == some (`Foo.Bar)
#guard (parseFromOleanArg? ["foo.lean"]).isNone

/-! ## The digest of the source in a receipt: of its bytes, and an error where the lookup fails -/

run_cmd do
  let dir ← IO.FS.createTempDir
  try
    let digest (p : System.FilePath) : IO String := computeTargetDigest p.toString none
    IO.FS.writeFile (dir / "a.lean") "def a := 1"
    let one ← digest (dir / "a.lean")
    unless one == ArtifactCache.blake3Hex (← IO.FS.readBinFile (dir / "a.lean")) do throwError "not the bytes"
    unless (← digest (dir / "none.lean")) != one do throwError "a missing file"
    -- a file below a file: `pathExists` says `false`, and the digest was that of the name
    if ← (dir / "a.lean" / "b.lean").pathExists then throwError "a file below a file"
    if let .ok _ ← ((digest (dir / "a.lean" / "b.lean")).toBaseIO : IO _) then throwError "a digest without the source"
  finally IO.FS.removeDirAll dir

end LeanNative.Tests.CliArg
