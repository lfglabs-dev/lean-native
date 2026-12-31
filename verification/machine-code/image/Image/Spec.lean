/-!
# Relocations of an ELF64 file, as the format defines them

A second reading of the format, for the statements in `Image/Complete.lean`: relations on the bytes, after the System V ABI
(chapters 4 and 5) and its little-endian 64-bit supplements. Nothing here uses the reader of the checker; no import.
-/

namespace Image.Spec

/-- The `n` bytes at `o` are the number `x`, lowest byte first. -/
def Num (f : ByteArray) : Nat → Nat → Nat → Prop
  | 0, _, x => x = 0
  | n + 1, o, x => ∃ b y, f.data[o]? = some b ∧ Num f n (o + 1) y ∧ x = b.toNat + 256 * y

/-- The bytes at `o`, up to the first 0, are `s`. -/
def Str (f : ByteArray) (o : Nat) (s : ByteArray) : Prop :=
  (∀ i x, s.data[i]? = some x → x ≠ 0 ∧ f.data[o + i]? = some x) ∧ f.data[o + s.size]? = some 0

structure Section where
  type : Nat
  flags : Nat
  off : Nat
  size : Nat
  link : Nat
  info : Nat
  entry : Nat

/-- The number of sections. With 0xff00 sections or more `e_shnum` is 0, and the first section header has the number; without a table
(`e_shoff` is 0) there is none. -/
def Count (f : ByteArray) (n : Nat) : Prop :=
  Num f 2 60 n ∧ n ≠ 0 ∨ Num f 2 60 0 ∧ ∃ start, Num f 8 40 start ∧ start ≠ 0 ∧ Num f 8 (start + 32) n

/-- Section `i` of the file is `s`. -/
def IsSection (f : ByteArray) (i : Nat) (s : Section) : Prop :=
  ∃ start width count, Num f 8 40 start ∧ Num f 2 58 width ∧ Count f count ∧ i < count ∧
    Num f 4 (start + i * width + 4) s.type ∧ Num f 8 (start + i * width + 8) s.flags ∧
    Num f 8 (start + i * width + 24) s.off ∧ Num f 8 (start + i * width + 32) s.size ∧
    Num f 4 (start + i * width + 40) s.link ∧ Num f 4 (start + i * width + 44) s.info ∧
    Num f 8 (start + i * width + 56) s.entry

/-- `SHF_ALLOC` and `SHF_EXECINSTR`: the section is in memory, it is code. -/
def Section.alloc (s : Section) : Prop := s.flags.testBit 1 = true
def Section.exec (s : Section) : Prop := s.flags.testBit 2 = true

structure Symbol where
  name : ByteArray
  /-- `STB_*` times 16, and `STT_*`. -/
  info : Nat
  /-- `st_shndx`, as it stands in the file; see `InSection`. -/
  shndx : Nat
  value : Nat
  size : Nat

/-- Symbol `j` of section `l`, which is a table of symbols (`SHT_SYMTAB` or `SHT_DYNSYM`), is `y`. -/
def IsSymbol (f : ByteArray) (l j : Nat) (y : Symbol) : Prop :=
  ∃ t strings n, IsSection f l t ∧ (t.type = 2 ∨ t.type = 11) ∧ (j + 1) * t.entry ≤ t.size ∧
    IsSection f t.link strings ∧ Num f 4 (t.off + j * t.entry) n ∧ Str f (strings.off + n) y.name ∧
    Num f 1 (t.off + j * t.entry + 4) y.info ∧ Num f 2 (t.off + j * t.entry + 6) y.shndx ∧
    Num f 8 (t.off + j * t.entry + 8) y.value ∧ Num f 8 (t.off + j * t.entry + 16) y.size

/-- Symbol `j` of table `l`, which is `y`, is defined in section `k`: by `st_shndx`, or if that is `SHN_XINDEX`, by the
section of type `SHT_SYMTAB_SHNDX` that belongs to the table. -/
def InSection (f : ByteArray) (l j : Nat) (y : Symbol) (k : Nat) : Prop :=
  y.shndx = k ∧ 0 < k ∧ k < 0xff00 ∨
    y.shndx = 0xffff ∧ ∃ i x, IsSection f i x ∧ x.type = 18 ∧ x.link = l ∧ Num f 4 (x.off + 4 * j) k

structure Reloc where
  /-- The section that it changes (`sh_info`), and the place there (`r_offset`). -/
  target : Nat
  off : Nat
  type : Nat
  /-- The table of symbols (`sh_link`), and the number of the symbol there. -/
  table : Nat
  sym : Nat

/-- Entry `k` of section `i`, a table with addends (`SHT_RELA`) or without (`SHT_REL`), is the relocation `r` of an object. -/
def IsReloc (f : ByteArray) (i k : Nat) (r : Reloc) : Prop :=
  ∃ s info, IsSection f i s ∧ (s.type = 4 ∨ s.type = 9) ∧ (k + 1) * s.entry ≤ s.size ∧ s.info = r.target ∧
    s.link = r.table ∧ Num f 8 (s.off + k * s.entry) r.off ∧ Num f 8 (s.off + k * s.entry + 8) info ∧
    info % 2 ^ 32 = r.type ∧ info / 2 ^ 32 = r.sym

/-- The addend of entry `k` of section `i` is `a`, if the table has addends. -/
def Addend (f : ByteArray) (i k a : Nat) : Prop :=
  ∃ s, IsSection f i s ∧ s.type = 4 ∧ Num f 8 (s.off + k * s.entry + 16) a

/-- A symbol with the name `s` in an object can stand for the symbol `name` of another object: it has this name, or the name with a
version (`name@V`, `name@@V`), or it is `__real_name`, which `--wrap` turns into `name`. The binding and the type do not matter. -/
def Names (name s : ByteArray) : Prop :=
  s = name ∨ (∃ v, s = name.push 0x40 ++ v) ∨ s = "__real_".toUTF8 ++ name

end Image.Spec
