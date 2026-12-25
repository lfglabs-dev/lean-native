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

/-- LOAD, DYNAMIC, INTERP, NOTE, PHDR, TLS, GNU_EH_FRAME, GNU_STACK, GNU_RELRO, GNU_PROPERTY. -/
def knownSegs : List Nat :=
  [0, 1, 2, 3, 4, 6, 7, 0x6474e550, 0x6474e551, 0x6474e552, 0x6474e553]

/-- Tags without effect on where the loader writes, or handled below. `DT_REL` (17) and `DT_TEXTREL` (22) are not here. -/
def knownTags : Machine → List Nat
  | m => (List.range 38).filter (fun t => ¬ [0, 17, 18, 19, 22, 31, 34].contains t) ++
    [0x6ffffef5, 0x6ffffff0, 0x6ffffff9, 0x6ffffffb, 0x6ffffffc, 0x6ffffffd, 0x6ffffffe, 0x6fffffff] ++
    if m = .aarch64 then [0x70000001, 0x70000003, 0x70000005] else []

/-- The relocation that copies a variable; its size is that of the symbol. -/
def copyReloc : Machine → Nat
  | .aarch64 => 1024
  | .x86_64 => 5

/-- Relocations of at most 16 bytes at their place, for a finished program. -/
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
  table (size / 24) 24 o fun o => return ⟨← num f 8 o, ← num f 4 (o + 8), ← num f 4 (o + 12)⟩

/-- `symtab` gives the address of the dynamic symbols. -/
def writesOf (f : ByteArray) (m : Machine) (loads : List Seg) (symtab : Option Nat) (rs : List Reloc) :
    Read (List (Nat × Nat)) := rs.mapM fun r => do
  if r.type = copyReloc m then
    let some t := symtab | .error "a copy relocation without symbols"
    return (r.off, ← num f 8 ((← place loads (t + 24 * r.sym) 24) + 16))
  need ((dynRelocs m).contains r.type) s!"unknown dynamic relocation {r.type}"
  return (r.off, 16)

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

/-- Everything that the dynamic section makes the loader write. -/
def dynWrites (f : ByteArray) (m : Machine) (loads : List Seg) (s : Seg) : Read (List (Nat × Nat)) := do
  let d ← dynamic f s
  for (t, _) in d do need ((knownTags m).contains t) s!"unknown dynamic tag {t}"
  need (d.map (·.1) |>.filter (· ≠ 1) |> fun l => l.eraseDups.length = l.length) "a dynamic tag twice"
  let get (t : Nat) : Option Nat := (d.find? (·.1 = t)).map (·.2)
  need (((get 30).getD 0) &&& 4 = 0) "relocations of the program text (DF_TEXTREL)"
  need ((get 9).getD 24 = 24 && (get 11).getD 24 = 24 && (get 20).getD 7 = 7 && (get 37).getD 8 = 8) "unknown entry size"
  let read (t size : Nat) : Read (List (Nat × Nat)) := do
    match get t, get size with
    | none, none => return []
    | some a, some n => if n = 0 then return [] else writesOf f m loads (get 6) (← relocs f (← place loads a n) n)
    | _, _ => .error "a dynamic table without a size or place"
  let compact ← match get 36, get 35 with
    | none, none => pure []
    | some a, some n => do
      need (n % 8 = 0) "a relocation table with an odd size"
      let l ← table (n / 8) 8 (← place loads a n) (num f 8)
      need (l.head?.all (· % 2 = 0)) "a relocation table that starts with a bit map"
      pure (relr 0 l)
    | _, _ => .error "a dynamic table without a size or place"
  return (← read 7 8) ++ (← read 23 2) ++ compact ++ (get 3).toList.map (·, 24) ++ [(s.vaddr, s.memsz)]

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

/-- Checks of one `PT_LOAD`. -/
def goodLoad (f : ByteArray) (s : Seg) : Bool :=
  4096 ≤ s.align && 2 ^ s.align.log2 = s.align && s.vaddr % s.align = s.off % s.align && s.filesz ≤ s.memsz &&
    s.off + s.filesz ≤ f.size && s.vaddr + s.memsz ≤ 2 ^ 63 && s.flags < 8 && !(s.w && s.x)

def ordered : List Seg → Bool
  | s :: t :: l => s.vaddr + s.memsz ≤ t.vaddr && ordered (t :: l)
  | _ => true

/-- What the dynamic section makes the loader write, if there is one. -/
def startWrites (f : ByteArray) (h : Header) (loads : List Seg) : Read (List (Nat × Nat)) := do
  match h.segs.filter (·.type = 2) with
  | [] => return []
  | [d] => do
    need (d.filesz = 0 || (← place loads d.vaddr d.filesz) = d.off) "the dynamic section is not where it is loaded"
    dynWrites f h.machine loads d
  | _ => .error "two dynamic sections"

def view (f : ByteArray) : Read View := do
  let h ← header f
  need (h.type = 2 || h.type = 3) "not a linked program"
  need (h.segs.all fun s => knownSegs.contains s.type) "unknown program header"
  let kind (t : Nat) := h.segs.filter (·.type = t)
  let loads := kind 1
  need (loads.all (goodLoad f)) "a segment that is malformed, or writable and executable"
  need (ordered loads) "segments out of order, or overlapping"
  let [stack] := kind 0x6474e551 | .error "no unique statement about the stack"
  need (!stack.x) "executable stack"
  return { machine := h.machine, fixed := h.type = 2, loads, relro := (kind 0x6474e552).map fun s => (s.vaddr, s.memsz),
           writes := (← startWrites f h loads) ++ (← secWrites f h loads) }

end Image
