import Image.View

/-!
# The calling functions

`uses` finds the calls of the kernel in an object. `rewrites` lists what a linker may make of an instruction with a
relocation: only the bits of the address are free, everything else is fixed. A relocation that is not listed is refused.
-/

namespace Image

/-! ## Direct branches -/

/-- Alignment of a direct branch. -/
def Machine.branchAlign : Machine → Nat
  | .aarch64 => 4
  | .x86_64 => 1

/-- Length of a direct branch. -/
def Machine.branchSize : Machine → Nat
  | .aarch64 => 4
  | .x86_64 => 5

def signed (n x : Nat) : Int := if x < 2 ^ (n - 1) then x else (x : Int) - 2 ^ n

/-- The distance of a `bl` or `b`. -/
def armBranch (w : Nat) : Option Int :=
  if w / 2 ^ 26 = 0x25 || w / 2 ^ 26 = 0x05 then some (4 * signed 26 (w % 2 ^ 26)) else none

/-- The bytes `g 0, g 1, ..` are a direct call or jump (`bl`, `b`; `call rel32`, `jmp rel32`): the distance from its first
byte to its target. -/
def branch (m : Machine) (g : Nat → UInt8) : Option Int :=
  let word (o : Nat) := (g o).toNat + 2 ^ 8 * (g (o + 1)).toNat + 2 ^ 16 * (g (o + 2)).toNat + 2 ^ 24 * (g (o + 3)).toNat
  match m with
  | .aarch64 => armBranch (word 0)
  | .x86_64 => if g 0 = 0xe8 || g 0 = 0xe9 then some (5 + signed 32 (word 1)) else none

/-- Is this direct branch a call? Otherwise it is a jump. -/
def isCall (m : Machine) (g : Nat → UInt8) : Bool :=
  match m with
  | .aarch64 => 128 ≤ (g 3).toNat
  | .x86_64 => g 0 = 0xe8

/-- The prefix `66` stands before the branch at `i`, directly or with other prefixes between: some processors then read an
address of 16 bits. -/
def shortened (g : Nat → UInt8) (i : Nat) : Bool :=
  let before := ((List.range (min i 14)).map fun j => (g (i - 1 - j)).toNat).takeWhile fun x =>
    [0x26, 0x2e, 0x36, 0x3e, 0x64, 0x65, 0x66, 0x67, 0xf0, 0xf2, 0xf3].contains x || x / 16 = 4
  before.contains 0x66

/-! ## What a relocation may change -/

/-- A relocation of the calling function; `off` counts from the start of the function. -/
structure Rel where
  off : Nat
  type : Nat
  sym : Nat
  /-- The object itself calls the symbol weak and undefined. -/
  weak : Bool
  deriving Repr

/-- Bytes from `start` on: which bits are fixed, and their value. -/
structure Patch where
  start : Nat
  bytes : List (UInt8 × UInt8)
  deriving Repr

def Patch.stop (p : Patch) : Nat := p.start + p.bytes.length

def Patch.fits (p : Patch) (g : Nat → UInt8) : Bool :=
  p.bytes.zipIdx.all fun ((mask, value), i) => g (p.start + i) &&& mask = value

/-- One form of the code at a relocation. -/
structure Form where
  patch : Patch
  /-- The form also covers the place of the next relocation. -/
  pair : Bool := false
  /-- For thread-local variables of AArch64: the methods of access to which it belongs, as a set of bits. -/
  modes : Nat := 7
  deriving Repr

def free : List (UInt8 × UInt8) := List.replicate 4 (0, 0)
def exact (l : List Nat) : List (UInt8 × UInt8) := l.map fun x => (0xff, x.toUInt8)

/-- An instruction of 4 bytes whose bits in `field` are free. -/
def word (field w : Nat) : List (UInt8 × UInt8) :=
  (List.range 4).map fun i =>
    let mask := 255 - field / 256 ^ i % 256
    (mask.toUInt8, (w / 256 ^ i % 256 &&& mask).toUInt8)

/-- AArch64. `o` is the object from the start of the function. -/
def armForms (o : Nat → UInt8) (r : Rel) (next : Option Rel) : List Form :=
  let at' (i : Nat) := (List.range 4).foldr (fun j a => a * 256 + (o (i + j)).toNat) 0
  let w := at' r.off
  let d := w % 32
  let (page, low, wide, jump) := (0x60ffffe0, 0x3ffc00, 0x1fffe0, 0x3ffffff)
  let nop := word 0 0xd503201f
  let one (l : List (UInt8 × UInt8)) (modes : Nat := 7) : Form := { patch := ⟨r.off, l⟩, modes }
  let adrp := w &&& 0x9f000000 = 0x90000000
  let load := w &&& 0xffc00000 = 0xf9400000
  let add := w &&& 0xffc00000 = 0x91000000
  let keep (field : Nat) (ok : Bool) : List Form := if ok then [one (word field w)] else []
  -- the pair `adrp d`, then `x d, [d, ..]` or `add d, d, ..` as the next instruction
  let follows (type : Nat) := next.any fun n =>
    n.type = type && n.off = r.off + 4 && n.sym = r.sym && at' n.off % 1024 = 33 * d
  let near : Form := { patch := ⟨r.off, nop ++ word page (0x10000000 + d)⟩, pair := true }
  let direct : Form := { patch := ⟨r.off, word page w ++ word low (0x91000000 + 33 * d)⟩, pair := true }
  match r.type with
  | 274 => keep page (w &&& 0x9f000000 = 0x10000000)
  | 275 | 276 => if adrp then (if follows 277 then [near] else []) ++ [one (word page w)] else []
  | 311 => if adrp then (if follows 312 then [near, direct] else []) ++ [one (word page w)] else []
  | 277 | 550 | 551 => keep low add
  | 549 => keep low (w &&& 0xffc00000 = 0x91400000)
  | 312 | 313 => keep low load
  | 278 | 284 | 285 | 286 | 299 => keep low (w &&& 0x3b000000 = 0x39000000)
  | 282 | 283 => if (armBranch w).isSome then one (word jump w) :: (if r.weak then [one nop] else []) else []
  -- thread-local, initial exec: as it is, or local exec
  | 541 => if adrp then [one (word page w) 1, one (word wide (0xd2a00000 + d)) 2] else []
  | 542 => if load then one (word low w) 1 ::
      (if w / 32 % 32 = d then [one (word wide (0xf2800000 + d)) 2] else []) else []
  -- thread-local, descriptor (address in x0, call through any register): as it is, local exec, or initial exec
  | 562 => if adrp && d = 0 then [one (word page w) 5, one (word wide 0xd2a00000) 2] else []
  | 563 => if w &&& 0xffc003e0 = 0xf9400000 then
      [one (word low w) 1, one (word wide 0xf2800000) 2, one (word low 0xf9400000) 4] else []
  | 564 => if w &&& 0xffc003ff = 0x91000000 then [one (word low w) 1, one nop 6] else []
  | 569 => if w &&& 0xfffffc1f = 0xd63f0000 then [one (word 0 w) 1, one nop 6] else []
  | _ => []

/-- x86-64. The relocation is at the 4 bytes of an address; the instruction starts before them. The unchanged instruction
comes last: its free bytes fit always, and a changed byte before them is found by `walk`. -/
def x86Forms (o : Nat → UInt8) (r : Rel) (next : Option Rel) : List Form :=
  let b (i : Nat) : Nat := if i ≤ r.off then (o (r.off - i)).toNat else 0
  let after (i : Nat) : Nat := (o (r.off + i)).toNat
  let keep : Form := { patch := ⟨r.off, free⟩ }
  -- `back` bytes before the address are replaced by `l`
  let new (back : Nat) (l : List Nat) : List Form :=
    if back ≤ r.off then [{ patch := ⟨r.off - back, exact l ++ free⟩ }] else []
  let (rex, op, mod) := (b 3, b 2, b 1)
  let reg := mod / 8 % 8
  let rip := (rex = 0x48 || rex = 0x4c) && mod % 8 = 5 && mod < 64
  -- the register moves from the first operand to the second
  let rexB := if rex = 0x4c then 0x49 else 0x48
  let call (i : Nat) := next.any fun n => [2, 4].contains n.type && n.off = r.off + i
  let callGot (i : Nat) := next.any fun n => [9, 41].contains n.type && n.off = r.off + i
  match r.type with
  | 1 => if 0xb8 ≤ b 1 && b 1 < 0xc0 && (b 2 = 0x48 || b 2 = 0x49) then [{ patch := ⟨r.off, free ++ free⟩ }] else []
  | 2 | 4 | 10 | 11 | 21 | 23 => [keep]
  -- GOTPCREL, GOTPCRELX, REX_GOTPCRELX
  | 9 | 42 =>
    let move := if rip && op = 0x8b then new 2 [0x8d, mod] ++ new 3 [rexB, 0xc7, 0xc0 + reg] else []
    let other := if !rip || r.type = 9 then [] else if op = 0x85 then new 3 [rexB, 0xf7, 0xc0 + reg]
      else if op % 8 = 3 && op < 64 then new 3 [rexB, 0x81, 0xc0 + op / 8 * 8 + reg] else []
    move ++ other ++ [keep]
  | 41 =>
    (if op = 0xff && mod = 0x15 then new 2 [0x67, 0xe8]
      else if op = 0xff && mod = 0x25 && 2 ≤ r.off then [{ patch := ⟨r.off - 2, exact [0xe9] ++ free ++ exact [0x90]⟩ }]
      else []) ++ [keep]
  -- thread-local, general dynamic: as it is, local exec, or initial exec; the call of `__tls_get_addr` disappears
  | 19 =>
    let mine := b 4 = 0x66 && rex = 0x48 && op = 0x8d && mod = 0x3d && 4 ≤ r.off &&
      (after 4 = 0x66 && after 5 = 0x66 && after 6 = 0x48 && after 7 = 0xe8 && call 8 ||
        after 4 = 0x66 && after 5 = 0x48 && after 6 = 0xff && after 7 = 0x15 && callGot 8)
    let load := [0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0]
    (if mine then
      [{ patch := ⟨r.off - 4, exact (load ++ [0x48, 0x8d, 0x80]) ++ free⟩, pair := true },
        { patch := ⟨r.off - 4, exact (load ++ [0x48, 0x03, 0x05]) ++ free⟩, pair := true }] else []) ++ [keep]
  -- local dynamic: as it is, or local exec
  | 20 =>
    let mine := rex = 0x48 && op = 0x8d && mod = 0x3d && 3 ≤ r.off
    let load := [0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0]
    (if mine && after 4 = 0xe8 && call 5 then [{ patch := ⟨r.off - 3, exact load⟩, pair := true }]
      else if mine && after 4 = 0xff && after 5 = 0x15 && callGot 6 then
        [{ patch := ⟨r.off - 3, exact (0x66 :: load)⟩, pair := true }] else []) ++ [keep]
  -- initial exec: as it is, or local exec
  | 22 =>
    (if rip && op = 0x8b then new 3 [rexB, 0xc7, 0xc0 + reg]
      else if rip && op = 0x03 && reg = 4 then new 3 [rexB, 0x81, 0xc4]
      else if rip && op = 0x03 then new 3 [if rex = 0x4c then 0x4d else 0x48, 0x8d, 0x80 + 9 * reg] else []) ++ [keep]
  | _ => []

def rewrites : Machine → (Nat → UInt8) → Rel → Option Rel → List Form
  | .aarch64 => armForms
  | .x86_64 => x86Forms

/-- For each relocation the form that the final file `n` has. A relocation inside the form of the one before gets the same
form again, as an empty piece at its end. -/
def choose (k : Machine) (o n : Nat → UInt8) : List Rel → Read (List (Nat × Patch))
  | [] => return []
  | r :: rs => do
    let some p := (rewrites k o r rs.head?).find? (·.patch.fits n)
      | .error s!"a relocation of type {r.type} in a calling function is unknown, or changed its instruction"
    if p.pair then
      match rs with
      | [] => return [(p.modes, p.patch)]
      | _ :: rs => return (p.modes, p.patch) :: (7, ⟨p.patch.stop, []⟩) :: (← choose k o n rs)
    else return (p.modes, p.patch) :: (← choose k o n rs)

/-- Kinds of relocation (AArch64) that a linker changes together for one variable. -/
def Rel.family (r : Rel) : Nat :=
  if [541, 542].contains r.type then 1 else if [562, 563, 564, 569].contains r.type then 2 else 0

/-- All accesses to one thread-local variable use one method. -/
def sameModes (l : List (Rel × Nat × Patch)) : Bool :=
  let l := l.filter (·.1.family ≠ 0)
  l.all fun (r, _) => (l.filter fun (q, _) => q.family = r.family && q.sym = r.sym).foldl (fun a (_, m, _) => a &&& m) 7 ≠ 0

/-- From `i` to `n`, all places outside the pieces are the `same`. The pieces are in order and do not overlap. -/
def walk (same : Nat → Bool) (n : Nat) : Nat → List Patch → Bool
  | i, [] => i ≤ n && (List.range (n - i)).all fun j => same (i + j)
  | i, p :: ps => i ≤ p.start && (List.range (p.start - i)).all (fun j => same (i + j)) && walk same n p.stop ps

/-! ## Uses in an object -/

/-- A name in a message. -/
def shown (name : ByteArray) : String := (String.fromUTF8? name).getD "?"

/-- The only symbol of this name, if it is a function. -/
def function (f : ByteArray) (syms : List Sym) (name : ByteArray) : Read Sym :=
  match syms.filter (named f name) with
  | [s] => do need s.func s!"{shown name} is weak, undefined or no function"; return s
  | [] => .error s!"no symbol {shown name}"
  | _ => .error s!"more than one symbol {shown name}"

/-- A call of the kernel in an object. -/
structure Caller where
  /-- The calling function. -/
  name : ByteArray
  /-- The names of all symbols whose range holds the first byte of the branch, `name` among them. -/
  holders : List ByteArray
  /-- The number of its section, its place in the file of the object, and its size. -/
  sec : Nat
  place : Nat
  size : Nat
  rels : List Rel
  /-- The branch, from the start of the function. -/
  call : Nat

/-- Byte `i` of the calling function in its object. -/
def Caller.byte (u : Caller) (c : ByteArray) (i : Nat) : UInt8 := c.get! (u.place + i)

/-- Relocation of a direct call or jump. -/
def callReloc : Machine → List Nat
  | .aarch64 => [282, 283]
  | .x86_64 => [2, 4]

/-- From the first byte of a direct branch to the place of its relocation. -/
def Machine.branchField : Machine → Nat
  | .aarch64 => 0
  | .x86_64 => 1

/-- The addend of a branch to the first byte of its target. -/
def Machine.branchAddend : Machine → Nat
  | .aarch64 => 0
  | .x86_64 => 2 ^ 64 - 4

/-- Section types that an object may have; only `SHT_RELA` (4) holds relocations. -/
def objectSecs : List Nat := [0, 1, 2, 3, 4, 7, 8, 14, 15, 16, 17, 0x6fff4c03, 0x70000001, 0x70000003]

/-- A name that is not `name`, but that a linker can resolve to it: `name@VERSION`, and `__real_name` with `--wrap`. -/
def detour (f name : ByteArray) (s : Sym) : Bool :=
  sameBytes f s.name (name.push 0x40) || named f ("__real_".toUTF8 ++ name) s

/-- Relocation `i` of the table `s` for the section `t` names the kernel; `rs` are all relocations of `t`. -/
def useAt (m : Machine) (c : ByteArray) (cs : List Sym) (s t : Sec) (rs : List Reloc) (r : Reloc) (i : Nat) :
    Read Caller := do
  need (t.flags.testBit 2 && (callReloc m).contains r.type) "a use of the kernel that is no direct call"
  need ((← num c 8 (s.off + 24 * i + 16)) = m.branchAddend) "a call into the middle of the kernel"
  need (m.branchField ≤ r.off && r.off + 4 ≤ t.size) "a call outside its section"
  let start := r.off - m.branchField
  need (branch m (fun k => c.get! (t.off + start + k)) |>.isSome) "a use of the kernel that is no direct call"
  let some g := cs.find? fun g => g.func && g.sec = s.info && g.value ≤ start && start + m.branchSize ≤ g.value + g.size
    | .error "a call outside every function"
  need (g.value + g.size ≤ t.size) "a function outside its section"
  let mine := (rs.filter fun r => g.value ≤ r.off && r.off < g.value + g.size).map fun r =>
    { off := r.off - g.value, type := r.type, sym := r.sym,
      weak := (cs[r.sym]?).any fun s => s.info / 16 = 2 && s.sec = 0 : Rel }
  let holders := cs.filter fun q => q.sec = s.info && q.value ≤ start && start < q.value + q.size
  return { name := cstring c g.name, holders := holders.map (cstring c ·.name), sec := s.info, place := t.off + g.value,
           size := g.size, call := start - g.value, rels := mine.mergeSort fun a b => a.off ≤ b.off : Caller }

/-- The uses in one section, if it is a table of relocations. `secs` and `cs` are the sections and symbols of the object. -/
def usesIn (m : Machine) (name c : ByteArray) (secs : List Sec) (cs : List Sym) (s : Sec) : Read (List Caller) := do
  need (objectSecs.contains s.type) s!"unknown section type {s.type} in the caller"
  if s.type ≠ 4 then return []
  need ((secs[s.link]?).any (·.type = 2)) "a relocation table that names no symbol table"
  need (s.entry = 24) "a relocation table with another size of its entries"
  let some t := secs[s.info]? | .error "a relocation table for no section"
  need ((secs.filter fun q => q.type = 4 && q.info = s.info).length = 1) "two relocation tables for one section"
  let rs ← relocs c s.off s.size
  need (rs.all (·.sym < cs.length)) "a relocation with a symbol that does not exist"
  let uses := rs.zipIdx.filter fun (r, _) => (cs[r.sym]?).any (named c name)
  if uses.isEmpty then return []
  need t.alloc "a use of the kernel in a section that is not loaded"
  need (t.off + t.size ≤ c.size) "a section outside the file"
  uses.mapM fun (r, i) => useAt m c cs s t rs r i

/-- Every use of `name` in the object `c`, which must not define it. A use that is no direct call is refused.
`Image/Complete.lean` proves that none is left out. -/
def uses (m : Machine) (name c : ByteArray) : Read (List Caller) := do
  let hc ← header c
  need (hc.type = 1 && hc.machine = m) "the caller is no object for this machine"
  let cs ← symtab c hc.secs
  need ((cs.filter (named c name)).all fun s => s.info = 0x10 && s.sec = 0) "the caller has its own symbol for the kernel"
  need (cs.all (!detour c name ·)) "the caller has a second name for the kernel, with a version or for --wrap"
  need (m = .x86_64 || cs.all fun s => (s.sec ≠ 0 && s.info < 16) || byteAt c s.name ≠ some 0x24)
    "the caller has a symbol that is not local and whose name starts with $"
  return (← hc.secs.mapM (usesIn m name c hc.secs cs)).flatten

end Image
