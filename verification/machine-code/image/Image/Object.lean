/-!
# An ELF64 relocatable object from raw bytes

Untrusted: the checker looks at the finished executable only. One section and one hidden global function
symbol per kernel, no relocations, a non-executable stack note.
-/

namespace Image

inductive Machine where
  | aarch64
  | x86_64
  deriving Repr, DecidableEq

def Machine.code : Machine → Nat
  | .aarch64 => 183
  | .x86_64 => 62

structure Kernel where
  name : String
  bytes : ByteArray
  /-- A power of two. -/
  align : Nat := 16

namespace Object

def le (n v : Nat) : ByteArray := ⟨(Array.range n).map fun i => (v >>> (8 * i)).toUInt8⟩

def cat (l : List ByteArray) : ByteArray := l.foldl (· ++ ·) .empty

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def upTo (a n : Nat) : Nat := (n + a - 1) / a * a

/-- A string table and the place of each string; place 0 is the empty string. -/
def strings (l : List String) : ByteArray × List Nat :=
  l.foldl (fun (t, is) s => (t ++ s.toUTF8 ++ zeros 1, is ++ [t.size])) (zeros 1, [])

structure Section where
  name : String
  type : Nat
  flags : Nat := 0
  data : ByteArray := .empty
  link : Nat := 0
  info : Nat := 0
  align : Nat := 1
  entry : Nat := 0

def symbol (name info other shndx size : Nat) : ByteArray :=
  cat [le 4 name, le 1 info, le 1 other, le 2 shndx, le 8 0, le 8 size]

/-- The file: header, contents of the sections, section table. -/
def file (m : Machine) (ss : List Section) : ByteArray :=
  let all := ss ++ [{ name := ".shstrtab", type := 3 : Section }]
  let (tab, places) := strings (all.map (·.name))
  let all := all.map fun s => if s.name = ".shstrtab" then { s with data := tab } else s
  let (body, heads) := (all.zip places).foldl (fun (b, hs) (s, p) =>
    let b := b ++ zeros (upTo s.align (64 + b.size) - (64 + b.size))
    let h := cat [le 4 p, le 4 s.type, le 8 s.flags, le 8 0, le 8 (64 + b.size), le 8 s.data.size,
      le 4 s.link, le 4 s.info, le 8 s.align, le 8 s.entry]
    (b ++ s.data, hs ++ h)) (.empty, zeros 64)
  let body := body ++ zeros (upTo 8 body.size - body.size)
  cat [⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0]⟩, zeros 8, le 2 1, le 2 m.code, le 4 1, le 8 0, le 8 0,
    le 8 (64 + body.size), le 4 0, le 2 64, le 2 0, le 2 0, le 2 64, le 2 (all.length + 1), le 2 all.length,
    body, heads]

end Object

open Object

/-- Section `.text.NAME` with the bytes and symbol `NAME` for each kernel. On AArch64 the ABI also asks
for a local symbol `$x` where code starts. -/
def object (m : Machine) (ks : List Kernel) : ByteArray :=
  let n := ks.length
  let (tab, places) := strings ("$x" :: ks.map (·.name))
  let marks := if m = .aarch64 then (List.range n).map fun i => symbol 1 0 0 (i + 1) 0 else []
  let funs := (ks.zip (places.drop 1)).zipIdx.map fun ((k, p), i) => symbol p 0x12 2 (i + 1) k.bytes.size
  file m (ks.map (fun k => { name := ".text." ++ k.name, type := 1, flags := 6, data := k.bytes, align := k.align }) ++
    [{ name := ".note.GNU-stack", type := 1 },
      { name := ".symtab", type := 2, data := cat (zeros 24 :: marks ++ funs), link := n + 3, info := marks.length + 1,
        align := 8, entry := 24 },
      { name := ".strtab", type := 3, data := tab }])

end Image
