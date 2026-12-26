import Image.Loader

/-!
# From a file to its `View`

Fails on every kind of program header, dynamic tag or relocation that is not listed here.
-/

namespace Image

/-- The place in the file of `n` bytes at address `a`. -/
def place (loads : List Seg) (a n : Nat) : Read Nat :=
  match loads.filter fun s => s.vaddr ≤ a && a + n ≤ s.vaddr + s.filesz with
  | [s] => .ok (s.off + (a - s.vaddr))
  | _ => .error "a table lies in no segment, or in two"

/-- The same for a table that must keep its bytes while the loader works: no relocation can change it. -/
def fixedPlace (loads : List Seg) (a n : Nat) : Read Nat := do
  let o ← place loads a n
  need ((place (loads.filter (!·.w)) a n).toOption = some o) "a table of the loader is writable"
  return o

/-- LOAD, DYNAMIC, INTERP, NOTE, PHDR, TLS, GNU_EH_FRAME, GNU_STACK, GNU_RELRO, GNU_PROPERTY. -/
def knownSegs : List Nat :=
  [0, 1, 2, 3, 4, 6, 7, 0x6474e550, 0x6474e551, 0x6474e552, 0x6474e553]

/-- Tags without effect on where the loader writes, or handled below. `DT_REL` (17) and `DT_TEXTREL` (22) are not here. -/
def knownTags : Machine → List Nat
  | m => (List.range 38).filter (fun t => ¬ [0, 17, 18, 19, 22, 31, 34].contains t) ++
    [0x6ffffef5, 0x6ffffff0, 0x6ffffff9, 0x6ffffffb, 0x6ffffffc, 0x6ffffffd, 0x6ffffffe, 0x6fffffff] ++
    if m = .aarch64 then [0x70000001, 0x70000003, 0x70000005] else []

/-- The relocation that copies a variable; its size is that of the symbol. `writesOf` counts at least one word: glibc writes
one without a look at the type if `DT_RELACOUNT` says so. -/
def copyReloc : Machine → Nat
  | .aarch64 => 1024
  | .x86_64 => 5

/-- `TLSDESC` writes two words, the others in `dynRelocs` one. -/
def Machine.pair : Machine → Nat
  | .aarch64 => 1031
  | .x86_64 => 36

/-- Relocations of one or two words at their place, for a finished program. -/
def dynRelocs : Machine → List Nat
  | .aarch64 => [0, 257, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032]
  | .x86_64 => [0, 1, 6, 7, 8, 16, 17, 18, 36, 37]

structure Reloc where
  off : Nat
  type : Nat
  sym : Nat
  deriving Repr

/-- A table of `size` bytes with 24 bytes for each relocation. -/
def relocs (f : ByteArray) (o size : Nat) : Read (List Reloc) := do
  need (size % 24 = 0) "a relocation table with an odd size"
  need (o + size ≤ f.size) "a table is outside the file"
  table (size / 24) 24 o fun o => return ⟨← num f 8 o, ← num f 4 (o + 8), ← num f 4 (o + 12)⟩

/-- `symtab` gives the address of the dynamic symbols. -/
def writesOf (f : ByteArray) (m : Machine) (loads : List Seg) (symtab : Option Nat) (rs : List Reloc) :
    Read (List (Nat × Nat)) := rs.mapM fun r => do
  if r.type = copyReloc m then
    let some t := symtab | .error "a copy relocation without symbols"
    return (r.off, max 8 (← num f 8 ((← fixedPlace loads (t + 24 * r.sym) 24) + 16)))
  need ((dynRelocs m).contains r.type) s!"unknown dynamic relocation {r.type}"
  return (r.off, if r.type = m.pair then 16 else 8)

/-- `DT_RELR`: an address, then bit maps for the 63 words after the last place. -/
def relr : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | next, e :: es =>
    if e % 2 = 0 then (e, 8) :: relr (e + 8) es
    else (List.range 63).filterMap (fun i => if e.testBit (i + 1) then some (next + 8 * i, 8) else none) ++ relr (next + 504) es

/-- The entries of the dynamic section before `DT_NULL`. -/
def dynamic (f : ByteArray) (s : Seg) : Read (List (Nat × Nat)) := do
  let l ← table (s.filesz / 16) 16 s.off fun o => return (← num f 8 o, ← num f 8 (o + 8))
  need (l.any (·.1 = 0)) "a dynamic section without an end"
  return l.takeWhile (·.1 ≠ 0)

/-- All symbols that the loader can find in `DT_HASH` at `a` are among the first `n`. -/
def hashInside (f : ByteArray) (loads : List Seg) (n a : Nat) : Read Unit := do
  let o ← fixedPlace loads a 8
  let buckets ← num f 4 o
  let chains ← num f 4 (o + 4)
  let l ← table (buckets + chains) 4 (← fixedPlace loads (a + 8) (4 * (buckets + chains))) (num f 4)
  need (chains ≤ n && l.all (· < chains)) "DT_HASH leads outside the dynamic symbols"

/-- The same for `DT_GNU_HASH`. The loader starts in a bucket and goes on to the first odd number, so an odd number at or
after the largest start ends every search. -/
def gnuHashInside (f : ByteArray) (loads : List Seg) (n a : Nat) : Read Unit := do
  let o ← fixedPlace loads a 16
  let buckets ← num f 4 o
  let first ← num f 4 (o + 4)
  let starts := a + 16 + 8 * (← num f 4 (o + 8))
  let last := (← table buckets 4 (← fixedPlace loads starts (4 * buckets)) (num f 4)).foldl max 0
  if last = 0 then return
  need (first ≤ last && last < n) "DT_GNU_HASH leads outside the dynamic symbols"
  let l ← table (n - last) 4 (← fixedPlace loads (starts + 4 * buckets + 4 * (last - first)) (4 * (n - last))) (num f 4)
  need (l.any (· % 2 = 1)) "DT_GNU_HASH leads outside the dynamic symbols"

/-- The symbols and names that the loader uses are those of the one section of type `SHT_DYNSYM`, in which `check` looks for
the kernel, and no library that the program needs has a path or a name without `.so`. Only an empty dynamic section may lack
these tables: any other can hold a name or a symbol. -/
def dynSymbols (f : ByteArray) (secs : List Sec) (loads : List Seg) (d : List (Nat × Nat)) : Read Unit := do
  let get (t : Nat) : Option Nat := (d.find? (·.1 = t)).map (·.2)
  let tables := secs.filter (·.type = 11)
  if d.isEmpty then
    need tables.isEmpty "dynamic symbols that PT_DYNAMIC does not name"
    return
  let [t] := tables | .error "no unique section with the dynamic symbols"
  let some str := secs[t.link]? | .error "a symbol table without names"
  need (t.alloc && get 6 = some t.addr && (← fixedPlace loads t.addr t.size) = t.off)
    "DT_SYMTAB is not the section with the dynamic symbols"
  need (str.type = 3 && str.alloc && get 5 = some str.addr && get 10 = some str.size &&
    (← fixedPlace loads str.addr str.size) = str.off) "DT_STRTAB is not the section with the dynamic names"
  let _ ← symbols f secs t
  let n := t.size / 24
  (get 4).forM (hashInside f loads n)
  (get 0x6ffffef5).forM (gnuHashInside f loads n)
  for (k, v) in d do
    -- `DT_NEEDED`, `DT_SONAME`, `DT_RPATH`, `DT_RUNPATH`
    if [1, 14, 15, 29].contains k then need (v < str.size) "a name outside the table of names"
    if k = 1 then
      let l := (cstring f (str.off + v)).data.toList
      need (!l.contains 47 && (List.range l.length).any fun i => [46, 115, 111].isPrefixOf (l.drop i))
        "a needed library has a path, or a name without .so: it could be the program itself"

/-- Everything that the dynamic section makes the loader write. -/
def dynWrites (f : ByteArray) (m : Machine) (loads : List Seg) (s : Seg) : Read (List (Nat × Nat)) := do
  let d ← dynamic f s
  for (t, _) in d do need ((knownTags m).contains t) s!"unknown dynamic tag {t}"
  need (d.map (·.1) |>.filter (· ≠ 1) |> fun l => l.eraseDups.length = l.length) "a dynamic tag twice"
  let get (t : Nat) : Option Nat := (d.find? (·.1 = t)).map (·.2)
  need (((get 30).getD 0) &&& 4 = 0) "relocations of the program text (DF_TEXTREL)"
  need ((get 9).getD 24 = 24 && (get 11).getD 24 = 24 && (get 20).getD 7 = 7 && (get 37).getD 8 = 8) "unknown entry size"
  -- without its tag musl takes 16 bytes for an entry of `DT_JMPREL`; glibc reads the other two without a look whether they exist
  need ([(8, 9), (2, 20), (35, 37)].all fun (size, entry) => (get size).getD 0 = 0 || (get entry).isSome)
    "a relocation table without DT_RELAENT, DT_PLTREL or DT_RELRENT"
  let read (t size : Nat) : Read (List (Nat × Nat)) := do
    match get t, get size with
    | none, none => return []
    | some a, some n => if n = 0 then return [] else writesOf f m loads (get 6) (← relocs f (← fixedPlace loads a n) n)
    | _, _ => .error "a dynamic table without a size or place"
  let compact ← match get 36, get 35 with
    | none, none => pure []
    | some a, some n => do
      need (n % 8 = 0) "a relocation table with an odd size"
      let l ← table (n / 8) 8 (← fixedPlace loads a n) (num f 8)
      need (l.head?.all (· % 2 = 0)) "a relocation table that starts with a bit map"
      pure (relr 0 l)
    | _, _ => .error "a dynamic table without a size or place"
  -- glibc applies the first `DT_RELACOUNT` entries without a look at the size of the table
  need (24 * (get 0x6ffffff9).getD 0 ≤ if (get 7).isSome then (get 8).getD 0 else 0) "DT_RELACOUNT leads outside the table"
  let l := (← read 7 8) ++ (← read 23 2) ++ compact ++ (get 3).toList.map (·, 24)
  need (l.all fun q => s.vaddr + s.memsz ≤ q.1 || q.1 + q.2 ≤ s.vaddr) "a relocation changes the dynamic section"
  return l ++ [(s.vaddr, s.memsz)]

/-- Relocation tables among the sections: those of the running program, and those that the linker applied and kept
(`--emit-relocs`). A table for a section that is not in memory has no effect. -/
def secWrites (f : ByteArray) (h : Header) (loads : List Seg) : Read (List (Nat × Nat)) := do
  let l ← h.secs.mapM fun s => do
    need (([0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 15, 16, 17, 19, 0x6ffffff6, 0x6ffffffd, 0x6ffffffe, 0x6fffffff, 0x70000001, 0x70000003]).contains s.type)
      s!"unknown section type {s.type}"
    if s.type ≠ 4 then return []
    let rs ← relocs f s.off s.size
    if s.alloc then
      let sym := (h.secs[s.link]?).bind fun t => if t.type = 11 then some t.addr else none
      writesOf f h.machine loads sym rs
    else
      let some t := h.secs[s.info]? | .error "a relocation table for no section"
      return if t.alloc then rs.map fun r => (r.off, 16) else []
  return l.flatten

/-- In a static program the start code of glibc applies the relocations between two symbols. -/
def startSymbols (f : ByteArray) (h : Header) (loads : List Seg) : Read (List (Nat × Nat)) := do
  let l ← symtab f h.secs
  match l.filter (named f "__rela_iplt_start".toUTF8), l.filter (named f "__rela_iplt_end".toUTF8) with
  | [], [] => return []
  | [a], [b] =>
    if b.value ≤ a.value then return []
    writesOf f h.machine loads none (← relocs f (← fixedPlace loads a.value (b.value - a.value)) (b.value - a.value))
  | _, _ => .error "no unique table of relocations for the start"

/-- The largest page that Linux uses on this machine. -/
def Machine.page : Machine → Nat
  | .aarch64 => 65536
  | .x86_64 => 4096

/-- Checks of one `PT_LOAD`. x86-64 can read a segment that is only executable, so its flags would not say what happens. -/
def goodLoad (m : Machine) (f : ByteArray) (s : Seg) : Bool :=
  m.page ≤ s.align && 2 ^ s.align.log2 = s.align && s.vaddr % s.align = s.off % s.align && s.filesz ≤ s.memsz &&
    s.off + s.filesz ≤ f.size && s.vaddr + s.memsz ≤ 2 ^ 63 && s.flags < 8 && !(s.w && s.x) && (!s.x || s.r)

/-- In order, and no page of memory belongs to two segments: the later one would replace the bytes of the first. -/
def ordered (A : Nat) : List Seg → Bool
  | s :: t :: l => s.vaddr + s.memsz ≤ t.vaddr && up A (s.vaddr + s.memsz) ≤ down A t.vaddr && ordered A (t :: l)
  | _ => true

/-- The dynamic linkers of glibc and musl. -/
def interpreters : Machine → List String
  | .aarch64 => ["/lib/ld-linux-aarch64.so.1", "/lib/ld-musl-aarch64.so.1"]
  | .x86_64 => ["/lib64/ld-linux-x86-64.so.2", "/lib/ld-musl-x86_64.so.1"]

/-- At most one interpreter, and it is a known one, not the program itself. -/
def goodInterp (f : ByteArray) (h : Header) (loads : List Seg) : Read Unit :=
  match h.segs.filter (·.type = 3) with
  | [] => return
  | [s] => do
    need ((interpreters h.machine).any fun p => s.filesz = p.utf8ByteSize + 1 && sameBytes f s.off (p.toUTF8.push 0))
      "unknown interpreter"
    need ((← fixedPlace loads s.vaddr s.filesz) = s.off) "the interpreter's name is not where it is loaded"
  | _ => .error "two interpreters"

/-- The sizes of a program header that says something about memory. Some readers use the size in the file, others the size in
memory; for the dynamic section, which its readers follow to `DT_NULL`, they must be equal. The start code computes the size of
the thread's memory from the alignment of `PT_TLS`. `PT_NULL` is read by nobody, and `PT_GNU_STACK` has no place. -/
def goodSizes (s : Seg) : Bool :=
  s.type = 0 || s.type = 0x6474e551 ||
    (s.filesz ≤ s.memsz && s.vaddr + s.memsz ≤ 2 ^ 63 && (s.type ≠ 2 || s.filesz = s.memsz) &&
      (s.type ≠ 7 || 2 ^ s.align.log2 = s.align && s.align ≤ 65536))

/-- Notes, `PT_TLS`, the unwinder's table and `PT_GNU_PROPERTY`: Linux reads by the place in the file, the others by address. -/
def goodPlace (loads : List Seg) (s : Seg) : Bool :=
  ![4, 7, 0x6474e550, 0x6474e553].contains s.type || s.filesz = 0 || (place loads s.vaddr s.filesz).toOption = some s.off

/-- Linux reads the program headers in the file, the dynamic linker reads them in memory and gets the load address from
`PT_PHDR`. Both must see the same: the table is in the first segment, in no other, and `PT_PHDR` tells its address.
Linux takes the address of the first segment away from the place that it chose for a position-independent program. If that
address is not 0, the load address can be negative, and `Loaded` does not speak about such a program. -/
def goodHeaders (h : Header) (loads : List Seg) : Read Unit := do
  let s :: rest := loads | .error "no segments"
  need (h.segs.all goodSizes) "a program header with impossible sizes"
  need (h.segs.all (goodPlace loads)) "a program header with another place in the file than in memory"
  need (h.type = 2 || s.vaddr = 0) "a position-independent program that does not start at address 0"
  let n := 56 * h.segs.length
  need (!s.w && s.off ≤ h.phoff && h.phoff + n ≤ s.off + s.filesz) "the program headers are not in the first segment"
  need (rest.all fun t => t.off + t.filesz ≤ h.phoff || h.phoff + n ≤ t.off) "the program headers are in two segments"
  match h.segs.filter (·.type = 6) with
  | [] => do
    need (h.type = 2 || h.segs.all (·.type ≠ 3)) "no PT_PHDR: the load address is unknown to the dynamic linker"
  | [p] => do
    -- lld leaves the size as it was before it dropped an empty segment; nobody reads it
    need (p.off = h.phoff && p.vaddr = s.vaddr + (h.phoff - s.off) && n ≤ p.filesz && p.memsz = p.filesz)
      "PT_PHDR is not where the program headers are"
  | _ => .error "two PT_PHDR"

/-- The start code of a static program finds the dynamic section by the symbol `_DYNAMIC` and its own load address by
`__ehdr_start`; the dynamic linker reads `PT_DYNAMIC` and `PT_PHDR`. Both ways must lead to the same place. The start code of
glibc that finds a dynamic section takes `__ehdr_start` for the distance from the addresses in the file, which is wrong for a
program at a fixed address: such a program may have a dynamic section only for the dynamic linker. -/
def startPlaces (f : ByteArray) (h : Header) (loads : List Seg) : Read Unit := do
  let l := (← symtab f h.secs).filter (·.sec ≠ 0)
  let dyn := (h.segs.filter (·.type = 2)).map (·.vaddr)
  let interp := h.segs.any (·.type = 3)
  need (!dyn.isEmpty || h.type = 2) "no PT_DYNAMIC in a position-independent program"
  need (dyn.isEmpty || h.type = 3 || interp) "PT_DYNAMIC in a static program at a fixed address"
  let named := (l.filter (named f "_DYNAMIC".toUTF8)).map (·.value)
  need (named = dyn || named.isEmpty && interp) "_DYNAMIC is not the address in PT_DYNAMIC"
  need ((l.filter (Image.named f "__ehdr_start".toUTF8)).all fun s => loads.head?.any fun t => t.off = 0 && s.value = t.vaddr)
    "__ehdr_start is not where the file starts"

/-- What the dynamic section makes the loader write, if there is one. -/
def startWrites (f : ByteArray) (h : Header) (loads : List Seg) : Read (List (Nat × Nat)) := do
  startPlaces f h loads
  match h.segs.filter (·.type = 2) with
  | [] => dynSymbols f h.secs loads []; return []
  | [d] => do
    need (d.filesz = 0 || (← place loads d.vaddr d.filesz) = d.off) "the dynamic section is not where it is loaded"
    dynSymbols f h.secs loads (← dynamic f d)
    dynWrites f h.machine loads d
  | _ => .error "two dynamic sections"

def view (f : ByteArray) : Read View := do
  let h ← header f
  need (h.type = 2 || h.type = 3) "not a linked program"
  need (h.segs.all fun s => knownSegs.contains s.type) "unknown program header"
  let kind (t : Nat) := h.segs.filter (·.type = t)
  let loads := kind 1
  need (loads.all (goodLoad h.machine f)) "a segment that is malformed, or writable and executable, or executable and not readable"
  need (ordered (loads.foldr (fun s g => Nat.gcd s.align g) 0) loads) "segments out of order, or overlapping, or two on one page"
  let [stack] := kind 0x6474e551 | .error "no unique statement about the stack"
  need (!stack.x) "executable stack"
  goodInterp f h loads
  goodHeaders h loads
  let writes := (← startWrites f h loads) ++ (← secWrites f h loads) ++ (← startSymbols f h loads)
  need (writes.all fun q => q.1 + q.2 ≤ 2 ^ 63) "a relocation outside the address space"
  return { machine := h.machine, fixed := h.type = 2, loads, relro := (kind 0x6474e552).map fun s => (s.vaddr, s.memsz), writes }

end Image
