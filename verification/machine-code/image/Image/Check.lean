import Image.View

/-!
# The checker

`check` reads the final file and the objects of the callers. It finds the kernel by its symbol, compares the bytes, and
follows every call in the callers' objects to its place in the final file. `Image/Proof.lean` says what acceptance means.
-/

namespace Image

def pageGcd (v : View) : Nat := v.loads.foldr (fun s g => Nat.gcd s.align g) 0

/-- No page of size `A` holds both a part of `n` bytes at `v` and a part of `len` bytes at `a`. -/
def apart (A v n a len : Nat) : Bool := a + len ≤ down A v || up A (v + n) ≤ a

/-- The place in the file of `n` bytes at address `a`, if one read-only executable segment holds them, on pages that belong
to this segment alone, nothing writes there, and no other segment maps the same pages of the file. -/
def quiet (v : View) (a n : Nat) : Read Nat := do
  let A := pageGcd v
  need (0 < A && 0 < n) "no segments, or an empty range"
  let some i := v.loads.findIdx? fun s => s.vaddr ≤ a && a + n ≤ s.vaddr + s.filesz | .error "the range is in no segment"
  let some s := v.loads[i]? | .error "the range is in no segment"
  need (s.vaddr ≤ a && a + n ≤ s.vaddr + s.filesz) "the range is in no segment"
  need (s.filesz ≤ s.memsz) "a segment that is larger in the file than in memory"
  need s.r "the range is not readable"
  need (!s.w) "the range is writable"
  need s.x "the range is not executable"
  need ((List.range v.loads.length).all fun j => j = i || (v.loads[j]?).all fun t => apart A t.vaddr t.memsz a n)
    "a second segment is on the pages of the range"
  let o := s.off + (a - s.vaddr)
  need ((List.range v.loads.length).all fun j => j = i || (v.loads[j]?).all fun t => apart A t.off t.filesz o n)
    "a second segment maps the same page of the file (link with -z separate-loadable-segments or -z separate-code)"
  need (v.relro.all fun q => apart A q.1 q.2 a n) "RELRO touches the range"
  need (v.writes.all fun q => a + n ≤ q.1 || q.1 + q.2 ≤ a) "a relocation touches the range"
  return o

def sameBytes (f : ByteArray) (o : Nat) (code : ByteArray) : Bool :=
  (List.range code.size).all fun i => byteAt f (o + i) = byteAt code i

/-! ## Calls -/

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

/-- At `site` the final file has a branch to `target`, in a range that nothing changes. -/
def goodSite (f : ByteArray) (v : View) (target site : Nat) : Bool :=
  match quiet v site v.machine.branchSize with
  | .ok o => site % v.machine.branchAlign = 0 && branch v.machine (fun i => f.get! (o + i)) = some ((target : Int) - site)
  | .error _ => false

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
  let some str := secs[t.link]? | .error "a symbol table without names"
  need (str.type = 3) "a symbol table without names"
  table (t.size / 24) 24 t.off fun o =>
    return { name := str.off + (← num f 4 o), info := ← num f 1 (o + 4), sec := ← num f 2 (o + 6), value := ← num f 8 (o + 8),
             size := ← num f 8 (o + 16) }

/-- The one symbol table for linking. -/
def symtab (f : ByteArray) (secs : List Sec) : Read (List Sym) :=
  match secs.filter (·.type = 2) with
  | [t] => symbols f secs t
  | _ => .error "no unique symbol table: the file must not be stripped"

def named (f name : ByteArray) (s : Sym) : Bool := sameBytes f s.name (name.push 0)

def nameOf (f : ByteArray) (s : Sym) : ByteArray :=
  let rest := (List.range (min 65536 (f.size - s.name))).takeWhile fun i => f.get! (s.name + i) ≠ 0
  ⟨(rest.map fun i => f.get! (s.name + i)).toArray⟩

/-- The only symbol of this name, if it is a function. -/
def function (f : ByteArray) (syms : List Sym) (name : ByteArray) : Read Sym := do
  let shown := (String.fromUTF8? name).getD "?"
  match syms.filter (named f name) with
  | [s] => do need s.func s!"{shown} is weak, undefined or no function"; return s
  | [] => .error s!"no symbol {shown}"
  | _ => .error s!"more than one symbol {shown}"

/-- Relocation of a direct call or jump. -/
def callReloc : Machine → List Nat
  | .aarch64 => [282, 283]
  | .x86_64 => [2, 4]

/-- Every use of `name` in the object `c`, as addresses in the final file. A use that is no direct call is refused. -/
def callSites (f : ByteArray) (h : Header) (syms : List Sym) (name c : ByteArray) : Read (List Nat) := do
  let hc ← header c
  need (hc.type = 1 && hc.machine = h.machine) "the caller is no object for this machine"
  let cs ← symtab c hc.secs
  need ((cs.filter (named c name)).all fun s => s.info = 0x10 && s.sec = 0) "the caller has its own symbol for the kernel"
  let sites ← hc.secs.mapM fun s => do
    need ([0, 1, 2, 3, 4, 7, 8, 14, 15, 16, 17, 0x6fff4c03, 0x70000001, 0x70000003].contains s.type)
      s!"unknown section type {s.type} in the caller"
    if s.type ≠ 4 then return []
    let some t := hc.secs[s.info]? | .error "a relocation table for no section"
    let rs ← relocs c s.off s.size
    let uses := rs.zipIdx.filter fun (r, _) => (cs[r.sym]?).all (named c name)
    if uses.isEmpty || !t.alloc then return []
    uses.mapM fun (r, i) => do
      need (t.flags.testBit 2 && (callReloc h.machine).contains r.type) "a use of the kernel that is no direct call"
      let (back, addend) := match h.machine with
        | .aarch64 => (0, 0)
        | .x86_64 => (1, 2 ^ 64 - 4)
      need ((← num c 8 (s.off + 24 * i + 16)) = addend) "a call into the middle of the kernel"
      need (back ≤ r.off && r.off + 4 ≤ t.size) "a call outside its section"
      let start := r.off - back
      need (branch h.machine (fun k => c.get! (t.off + start + k)) |>.isSome) "a use of the kernel that is no direct call"
      let some g := cs.find? fun g => g.func && hc.secs[g.sec]? = some t && g.value ≤ start &&
        start + h.machine.branchSize ≤ g.value + g.size | .error "a call outside every function"
      let final ← function f syms (nameOf c g)
      need (final.size = g.size) "a calling function changed its size"
      return final.value + (start - g.value)
  return sites.flatten

/-! ## The whole check -/

structure Report where
  view : View
  /-- The address of the kernel, without the load base. -/
  addr : Nat
  /-- The addresses of the calls. -/
  sites : List Nat

/-- Does the final file `f` hold `code` as the function `name`, and do all calls in the objects `callers` reach it? -/
def check (f name code : ByteArray) (callers : List ByteArray) : Read Report := do
  let view ← view f
  let h ← header f
  let syms ← symtab f h.secs
  let k ← function f syms name
  need (k.size = code.size) "the symbol has another size than the code"
  for t in h.secs do
    if t.type = 11 then need (!(← symbols f h.secs t).any (named f name)) "the kernel is a dynamic symbol: it can be replaced"
  need (k.value % 16 = 0) "the kernel is not aligned"
  let o ← quiet view k.value code.size
  need (sameBytes f o code) "the bytes are not the proved bytes"
  need (h.segs.all fun s => s.type = 0 || s.type = 1 || s.type = 0x6474e551 || k.value + code.size ≤ s.vaddr ||
    s.vaddr + s.memsz ≤ k.value) "another program header touches the kernel"
  let sites := (← callers.mapM (callSites f h syms name)).flatten
  need (!sites.isEmpty) "no call of the kernel"
  need (sites.all (goodSite f view k.value)) "a call does not reach the kernel"
  return { view, addr := k.value, sites }

end Image
