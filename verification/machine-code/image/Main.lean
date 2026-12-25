import Image.Object

open Image

def usage : String := "usage: image object aarch64|x86_64 OUT.o NAME=BYTES.."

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
  | _ => do IO.eprintln usage; return 2
