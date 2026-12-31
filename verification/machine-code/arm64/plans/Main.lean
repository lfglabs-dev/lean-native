import Plans.Files

/-!
# `arm64-code`: the machine code of a plan for the linker, and the check of the linked file

`arm64-code object OUT.o NAME..` writes an object file with the code of each name.
`arm64-code check FILE NAME,NAME.. FUNCTION,.. OBJECT..` looks at the linked file `FILE`; the `OBJECT`s are those with the callers, without the
one that defines the codes, and only the `FUNCTION`s may call them. It makes the code of
each name again and says where `FILE` has it and which calls reach it, in the fields of `x86-entry check`; or it prints the reason of the refusal,
and then ends with exit code 1. `Plans/Files.lean` proves what its answer means. `lean-native build-exe` does not call this program.
-/

open Lean Entry

def usage : String := "usage: arm64-code object OUT.o NAME..
       arm64-code check FILE NAME,NAME.. FUNCTION,.. OBJECT..
exit code 0: done or accepted, 1: refused, 2: wrong use"

def refused (why : String) : IO UInt32 := do IO.println s!"refused: {why}"; return 1

def main : List String → IO UInt32
  | "object" :: out :: name :: names => do
    match Files.object (name :: names) with
    | .ok o => IO.FS.writeBinFile out o; return 0
    | .error e => refused e
  | "check" :: file :: names :: allowed :: object :: objects => do
    let bytes ← IO.FS.readBinFile file
    let callers ← (object :: objects).mapM fun (o : String) => IO.FS.readBinFile o
    match Files.checked bytes ((allowed.splitOn ",").map (·.toUTF8)) callers (names.splitOn ",") with
    | .ok as =>
      IO.println (Json.mkObj [("checked", "accepted"), ("images", toJson (as.map Files.Answer.json)),
        ("executable_sha256", toJson (Sha256.hex bytes))]).compress
      return 0
    | .error e => refused e
  | _ => do IO.eprintln usage; return 2
