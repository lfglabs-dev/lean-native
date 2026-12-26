#!/usr/bin/env python3
"""mkreal.py LEAN_SRC LEAN_SYS OUT: makes one-file programs of two real modules, with their text unchanged.
real_leanjson: Lean/Data/Json/Parser.lean (Lean 4.37.1), only its namespace is renamed so that the copy in the Lean library is not used.
real_jsonrpc: LeanSys/{Codec,JsonRpc}.lean with the few definitions they import (lean-sys, pinned by lean-native)."""
import re, sys
from pathlib import Path

lean, sys_, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)


def cut(text, start, stop):
    i = text.index(start)
    return text[i:text.index(stop, i + 1)]


p = (lean / "Lean/Data/Json/Parser.lean").read_text()
p = p[p.index("open Std.Internal.Parsec\n"):]
p = p.replace("namespace Lean.Json.Parser", "namespace Lean.RealJson.Parser").replace("end Json.Parser", "end RealJson.Parser")
p = p.replace("namespace Json\n", "namespace RealJson\n").replace("end Json\n", "end RealJson\n").replace("Json.Parser.any s", "RealJson.Parser.any s")
driver = '''
open Lean

def text (n : Nat) : String := Id.run do
  let mut s := "["
  for i in [0:n] do
    if i > 0 then s := s ++ ", "
    s := s ++ s!"\\{\\"id\\": {i}, \\"name\\": \\"item \\\\n{i * 7919 % 1000}\\", \\"price\\": -{i % 97}.{i % 10}5, \\"tags\\": [\\"a\\", \\"b{i % 3}\\", null, true], \\"size\\": \\{\\"w\\": {i % 50}, \\"h\\": 1e{i % 5}}}"
  return s ++ "]\\n"

partial def weigh : Json → UInt64
  | .null => 1
  | .bool b => if b then 2 else 3
  | .num x => x.mantissa.natAbs.toUInt64 * 31 + x.exponent.toUInt64
  | .str s => s.utf8ByteSize.toUInt64 + 5
  | .arr a => a.foldl (fun h x => h * 33 + weigh x) 7
  | .obj m => m.foldl (fun h k v => (h * 37 + k.utf8ByteSize.toUInt64) + weigh v) 11

def main (args : List String) : IO UInt32 := do
  let [n, r] := args.filterMap String.toNat? | return 2
  let s := text n
  let mut h : UInt64 := 0
  for i in [0:r] do
    match RealJson.parse (if i % 2 == 0 then s else s ++ " ") with
    | .ok j => h := h * 31 + weigh j
    | .error e => IO.eprintln e; return 3
  IO.println s!"{h}"
  return 0
'''
(out / "real_leanjson.lean").write_text("import Lean.Data.Json.Basic\nimport Std.Internal.Parsec\n\n" + p + driver)

spec, posix, hash_, codec, rpc = ((sys_ / f"LeanSys/{f}.lean").read_text() for f in ("Spec", "Posix", "Hash", "Codec", "JsonRpc"))


def gate(name):
    return re.sub(r", export \w+", "", cut(spec[:spec.index(f"def {name}")][-200:] + spec[spec.index(f"def {name}"):], "@[inline", "\n\n") + "\n\n")


body = "namespace LeanSys.Spec\n\n" + "".join(gate(g) for g in ("verifySliceBounds", "verifyJsonlTape", "verifyJsonRpcFrame")) + "end LeanSys.Spec\n\n"
body += "namespace LeanSys.Hash\n\n" + cut(hash_, "@[inline]\ndef byteAt", "\n\n") + "\n\n" + cut(hash_, "@[inline]\ndef readWord64LE", "\n\n") + "\n\nend LeanSys.Hash\n\n"
body += "namespace LeanSys.Posix\nopen LeanSys\n\n" + cut(posix, "structure ByteSlice where", "/-! ## Typed Resource") + "end LeanSys.Posix\n\n"
body += cut(codec, "namespace LeanSys.Codec", "/-- Zero-copy SSE field span") + "end LeanSys.Codec\n\n"
body += rpc[rpc.index("namespace LeanSys.JsonRpc"):]
driver = '''
open LeanSys LeanSys.Posix LeanSys.Codec LeanSys.JsonRpc

def lines (n : Nat) : String := Id.run do
  let mut s := ""
  for i in [0:n] do
    if i % 13 == 5 then s := s ++ s!"\\{\\"jsonrpc\\": \\"1.0\\", \\"id\\": {i}}\\n"
    else s := s ++ s!"\\{\\"jsonrpc\\": \\"2.0\\", \\"id\\": {i}, \\"method\\": \\"tool/{i % 17}\\", \\"params\\": \\{\\"path\\": \\"/tmp/{i}\\", \\"limit\\": {i % 200}, \\"deep\\": [1, \\{\\"a\\": 2}], \\"dry\\": {i % 2 == 0}}}\\n"
  return s

def serve (line : ByteSlice) : UInt64 :=
  match parseRequest? line with
  | none => 1
  | some req =>
    match req.paramsTape with
    | none => 2
    | some t =>
      let limit := (JsonTape.lookupNat? t "limit").getD 0
      let dry := (JsonTape.lookupBool? t "dry").getD false
      let reply := if dry then formatSuccess req.idRaw? s!"{limit}" else formatError req.idRaw? errMethodNotFound req.method
      reply.utf8ByteSize.toUInt64 * 3 + limit.toUInt64

def main (args : List String) : IO UInt32 := do
  let [n, r] := args.filterMap String.toNat? | return 2
  let s := lines n
  let mut h : UInt64 := 0
  for i in [0:r] do
    let ls := JsonTape.splitJsonlLines (ByteSlice.ofString (if i % 2 == 0 then s else s ++ "\\n"))
    for l in ls do h := h * 31 + serve l
  IO.println s!"{h}"
  return 0
'''
(out / "real_jsonrpc.lean").write_text(body + driver)
