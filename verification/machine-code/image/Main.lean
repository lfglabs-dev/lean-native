import Image.Check

open Image

def usage : String := "usage: image object aarch64|x86_64 OUT.o NAME=BYTES..
       image check PROGRAM NAME BYTES FUNCTION,.. CALLER.o..
         FUNCTION,..: the functions that may call the kernel; CALLER.o: the objects of the link, without the one of the kernel
exit code 0: accepted, 1: refused, 2: wrong use"

def main : List String → IO UInt32
  | "object" :: arch :: out :: ks => do
    let m ← match arch with
      | "aarch64" => pure Machine.aarch64
      | "x86_64" => pure Machine.x86_64
      | _ => throw (.userError usage)
    let ks ← ks.mapM fun s => match s.splitOn "=" with
      | [name, path] => return { name, bytes := ← IO.FS.readBinFile path : Kernel }
      | _ => throw (.userError usage)
    IO.FS.writeBinFile out (object m ks)
    return 0
  | "check" :: file :: name :: code :: allowed :: callers => do
    let read := IO.FS.readBinFile
    let allowed := (allowed.splitOn ",").map String.toUTF8
    match check (← read file) name.toUTF8 (← read code) allowed (← callers.mapM fun (c : String) => read c) with
    | .ok r => do
      IO.println s!"accepted: {name} at {r.addr}, calls at {r.sites} in {r.calls.map (shown ·.caller)}"
      return 0
    | .error e => do IO.println s!"refused: {name}: {e}"; return 1
  | _ => do IO.eprintln usage; return 2
