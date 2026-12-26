import Image.Check

open Image

def usage : String := "usage: image object aarch64|x86_64 OUT.o NAME=BYTES..
       image check PROGRAM NAME BYTES CALLER.o..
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
  | "check" :: file :: name :: code :: callers => do
    let read := IO.FS.readBinFile
    match check (← read file) name.toUTF8 (← read code) (← callers.mapM fun (c : String) => read c) with
    | .ok r => do IO.println s!"accepted: {name} at {r.addr}, calls at {r.sites}"; return 0
    | .error e => do IO.println s!"refused: {name}: {e}"; return 1
  | _ => do IO.eprintln usage; return 2
