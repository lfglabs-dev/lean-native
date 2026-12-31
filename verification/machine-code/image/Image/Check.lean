import Image.Caller

/-!
# The checker

`check` reads the final file and the objects of the callers. It finds the kernel by its symbol, compares the
bytes, compares every calling function with its object, and follows every call to its place in the final file.
`Image/Proof.lean` says what acceptance means.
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

/-! ## Calls -/

/-- At `site` the final file has a branch to `target`, in a range that nothing changes. -/
def goodSite (f : ByteArray) (v : View) (target site : Nat) : Bool :=
  match quiet v site v.machine.branchSize with
  | .ok o => site % v.machine.branchAlign = 0 && branch v.machine (fun i => f.get! (o + i)) = some ((target : Int) - site)
  | .error _ => false

/-- The bytes `n` of the final file are those of the object `o` in the calling function `u`: the forms that its relocations
allow, and everywhere else the same byte. The branch to the kernel is a call if it was one, and has no operand size prefix. -/
def sameFunction (k : Machine) (u : Caller) (o n : Nat → UInt8) : Read Unit := do
  need (u.call + k.branchSize ≤ u.size) "a call outside its function"
  let ps ← choose k o n u.rels
  need (sameModes (u.rels.zip ps)) "a thread-local variable is reached in two ways"
  need (walk (fun i => n i = o i) u.size 0 (ps.map (·.2))) "the calling function was changed"
  need (isCall k (fun i => n (u.call + i)) = isCall k (fun i => o (u.call + i))) "a call became a jump, or a jump a call"
  need (k = .aarch64 || !shortened n u.call && !shortened o u.call) "an operand size prefix before the call"

/-- Where the calling function `u` of the object `c` lies in the final file. -/
def callerAt (f : ByteArray) (v : View) (syms : List Sym) (c : ByteArray) (u : Caller) : Read Nat := do
  let s ← function f syms u.name
  need (s.size = u.size) "a calling function changed its size"
  let o ← quiet v s.value u.size
  sameFunction v.machine u (u.byte c) (fun i => f.get! (o + i))
  return s.value

/-- A call of the kernel in the final file. -/
structure Call where
  /-- The address of the branch, without the load base. -/
  site : Nat
  /-- The function whose range holds the branch. -/
  caller : ByteArray
  deriving DecidableEq

/-- Every use of `name` in the object `c`, in the final file. Refused: a use that is no direct call, and a call in a function
that is not `allowed`. All symbols of the object count whose range holds the call. -/
def callSites (f : ByteArray) (v : View) (syms : List Sym) (name : ByteArray) (allowed : List ByteArray) (c : ByteArray) :
    Read (List Call) := do
  (← uses v.machine name c).mapM fun u => do
    need (u.holders.all allowed.contains)
      s!"{", ".intercalate (u.holders.map shown)} may not call the kernel"
    return { site := (← callerAt f v syms c u) + u.call, caller := u.name }

/-! ## The whole check -/

structure Report where
  view : View
  /-- The address of the kernel, without the load base. -/
  addr : Nat
  calls : List Call

/-- The addresses of the calls. -/
def Report.sites (r : Report) : List Nat := r.calls.map (·.site)

/-- Does this symbol of the final file name an address from `a` to `a + n`? Not symbols of sections, files and thread-local
variables, undefined ones, and the marks `$x` and `$d` of AArch64. -/
def names (f : ByteArray) (m : Machine) (a n : Nat) (s : Sym) : Bool :=
  s.sec ≠ 0 && ![3, 4, 6].contains (s.info % 16) && a ≤ s.value && s.value < a + n &&
    !(m = .aarch64 && s.info = 0 && s.size = 0 && byteAt f s.name = some 0x24)

/-- No symbol for the dynamic linker has the name of the kernel `k` or an address in it. -/
def notDynamic (f name : ByteArray) (m : Machine) (secs : List Sec) (k : Sym) (t : Sec) : Read Unit := do
  if t.type = 11 then
    need ((← symbols f secs t).all fun s => !(named f name s || names f m k.value k.size s))
      "the kernel is a dynamic symbol: it can be replaced"

/-- Does the final file `f` hold `code` as the function `name`, do all calls in the objects `callers` reach it, each with a
branch of its own, and are they all in functions with a name in `allowed`? -/
def check (f name code : ByteArray) (allowed callers : List ByteArray) : Read Report := do
  need (name.data.all (· ≠ 0)) "a name with a zero byte"
  let view ← view f
  let h ← header f
  let syms ← symtab f h.secs
  let k ← function f syms name
  need (k.size = code.size) "the symbol has another size than the code"
  h.secs.forM (notDynamic f name view.machine h.secs k)
  need (k.value % 16 = 0) "the kernel is not aligned"
  let o ← quiet view k.value code.size
  need (sameBytes f o code) "the bytes are not the proved bytes"
  need (h.segs.all fun s => s.type = 0 || s.type = 1 || s.type = 0x6474e551 || k.value + code.size ≤ s.vaddr ||
    s.vaddr + s.memsz ≤ k.value) "another program header touches the kernel"
  need (syms.all fun s => named f name s || !names f view.machine k.value code.size s) "the kernel has a second symbol"
  let calls := (← callers.mapM (callSites f view syms name allowed)).flatten
  need (!calls.isEmpty) "no call of the kernel"
  need (calls.all fun q => goodSite f view k.value q.site) "a call does not reach the kernel"
  need (decide (calls.map (·.site)).Nodup) "two calls of the objects are one call in the file: a calling function is there twice"
  return { view, addr := k.value, calls }

end Image
