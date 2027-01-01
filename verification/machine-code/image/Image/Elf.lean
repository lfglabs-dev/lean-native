import Image.Object

/-!
# Reading an ELF64 file

Little-endian numbers, the header and the two tables. Everything returns an error outside the file. `Image/Loader.lean`
builds on `header`, `segments` and `View`, so these are part of the definition of the loader.
-/

namespace Image

abbrev Read := Except String

def need (c : Bool) (e : String) : Read Unit := if c then .ok () else .error e

def byteAt (f : ByteArray) (i : Nat) : Option UInt8 := if h : i < f.size then some f[i] else none

/-- `n` bytes at `o` as a little-endian number. -/
def num (f : ByteArray) (n o : Nat) : Read Nat :=
  if o + n ≤ f.size then .ok ((List.range n).foldr (fun i a => a * 256 + (f.get! (o + i)).toNat) 0)
  else .error "a number is outside the file"

/-- `n` entries of `size` bytes, each read by `g`. -/
def table {α : Type} (n size o : Nat) (g : Nat → Read α) : Read (List α) := (List.range n).mapM fun i => g (o + i * size)

/-- A program header. -/
structure Seg where
  type : Nat
  flags : Nat
  off : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
  deriving Repr, DecidableEq

def Seg.x (s : Seg) : Bool := s.flags.testBit 0
def Seg.w (s : Seg) : Bool := s.flags.testBit 1
def Seg.r (s : Seg) : Bool := s.flags.testBit 2

/-- A section header. -/
structure Sec where
  name : Nat
  type : Nat
  flags : Nat
  addr : Nat
  off : Nat
  size : Nat
  link : Nat
  info : Nat
  entry : Nat
  deriving Repr, DecidableEq

def Sec.alloc (s : Sec) : Bool := s.flags.testBit 1

structure Header where
  machine : Machine
  /-- 1 object, 2 executable at a fixed address, 3 position-independent. -/
  type : Nat
  /-- The place of the program headers in the file. -/
  phoff : Nat
  segs : List Seg
  secs : List Sec

def machine (n : Nat) : Read Machine :=
  if n = 183 then .ok .aarch64 else if n = 62 then .ok .x86_64 else .error "unknown machine"

def segment (f : ByteArray) (o : Nat) : Read Seg := do
  return ⟨← num f 4 o, ← num f 4 (o + 4), ← num f 8 (o + 8), ← num f 8 (o + 16), ← num f 8 (o + 32), ← num f 8 (o + 40),
    ← num f 8 (o + 48)⟩

def section' (f : ByteArray) (o : Nat) : Read Sec := do
  return ⟨← num f 4 o, ← num f 4 (o + 4), ← num f 8 (o + 8), ← num f 8 (o + 16), ← num f 8 (o + 24), ← num f 8 (o + 32),
    ← num f 4 (o + 40), ← num f 4 (o + 44), ← num f 8 (o + 56)⟩

/-- The header of a little-endian 64-bit file for Linux, with both tables. Extended numbering is refused. -/
def header (f : ByteArray) : Read Header := do
  need ((← num f 4 0) = 0x464c457f) "not an ELF file"
  need ((← num f 3 4) = 0x010102) "not ELF64, little-endian, version 1"
  let abi ← num f 1 7
  need (abi = 0 || abi = 3) "unknown OS ABI"
  need ((← num f 8 8) = 0) "bytes after the OS ABI are not 0"
  let machine ← machine (← num f 2 18)
  need ((← num f 4 20) = 1) "unknown version"
  need ((← num f 4 48) = 0) "processor flags are not 0"
  need ((← num f 2 52) = 64) "unknown header size"
  let phnum ← num f 2 56
  let shnum ← num f 2 60
  need (phnum = 0 || (← num f 2 54) = 56) "unknown size of program headers"
  need ((← num f 2 58) = 64) "unknown size of section headers"
  need (phnum < 0xffff && 0 < shnum && shnum < 0xff00) "extended numbering, or no sections"
  let phoff ← num f 8 32
  return { machine, type := ← num f 2 16, phoff, segs := ← table phnum 56 phoff (segment f),
           secs := ← table shnum 64 (← num f 8 40) (section' f) }

def sameBytes (f : ByteArray) (o : Nat) (code : ByteArray) : Bool :=
  (List.range code.size).all fun i => byteAt f (o + i) = byteAt code i

/-! ## Symbols -/

structure Sym where
  /-- The place of the name in the file. -/
  name : Nat
  info : Nat
  sec : Nat
  value : Nat
  size : Nat
  deriving Repr, Inhabited

/-- A function with a local or global symbol in a section: not weak, not unique, not chosen at run time. -/
def Sym.func (s : Sym) : Bool := (s.info = 0x02 || s.info = 0x12) && 0 < s.sec && s.sec < 0xff00

def symbols (f : ByteArray) (secs : List Sec) (t : Sec) : Read (List Sym) := do
  need (t.entry = 24 && t.size % 24 = 0) "unknown symbol table"
  need (t.off + t.size ≤ f.size) "a table is outside the file"
  let some str := secs[t.link]? | .error "a symbol table without names"
  need (str.type = 3) "a symbol table without names"
  table (t.size / 24) 24 t.off fun o => do
    let n ← num f 4 o
    need (n < str.size) "a name outside the table of names"
    return { name := str.off + n, info := ← num f 1 (o + 4), sec := ← num f 2 (o + 6), value := ← num f 8 (o + 8),
             size := ← num f 8 (o + 16) }

/-- The one symbol table for linking. -/
def symtab (f : ByteArray) (secs : List Sec) : Read (List Sym) :=
  match secs.filter (·.type = 2) with
  | [t] => symbols f secs t
  | _ => .error "no unique symbol table: the file must not be stripped"

def named (f name : ByteArray) (s : Sym) : Bool := sameBytes f s.name (name.push 0)

def cstringFrom (f : ByteArray) : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, o => if f.get! o = 0 then [] else f.get! o :: cstringFrom f n (o + 1)

/-- The bytes at `o` before the next 0. -/
def cstring (f : ByteArray) (o : Nat) : ByteArray := ⟨(cstringFrom f (f.size - o) o).toArray⟩

end Image
