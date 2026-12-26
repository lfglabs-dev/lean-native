import Entry.Guard

/-!
# The code of an entry

`whole` is one list of instructions: the comparisons of the guard, the tests of the feature word, the versions of the
kernel with the status, and the refusal. `check` compares bytes with it; `compile` makes the bytes and calls `check`.

The arguments are those of the kernel, then the pointer and the size of the output buffer if the kernel has one, then the
CPU feature word. The result is a pair in RAX and RDX: the value of the kernel, or the pointer of the buffer, and the
status: 1 for run, 0 for not run. The stub leaves the argument registers as they are; RAX and R10 are scratch.
-/

namespace Entry

open X86 X86.User X86.Insn Kernels X86Lower LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

/-! ## The feature word -/

/-- The features that a feature word speaks of. Bit `i` is for the feature at place `i`. -/
def table : List Feature := [.sse2, .cmov, .popcnt, .avx512f, .avx512dq, .avx512vl]

/-- The bit of a feature; 0 for one that is not in the table. -/
def bit (f : Feature) : U64 := if f ∈ table then 1 <<< table.idxOf f else 0

def mask : List Feature → U64
  | [] => 0
  | f :: fs => bit f ||| mask fs

/-- The word `w` has the bit of each of the features. -/
def covers (w : U64) (fs : List Feature) : Bool := w &&& mask fs == mask fs

/-! ## The stub -/

/-- `yes`, or `no` if `c` holds. Both end with a return. -/
def choice (c : Insn.Cond) (yes no : Items) : Items := branch c (size yes) :: (yes ++ no)

/-- R10 := `g`, `w` bits of it and then zeros. -/
def widened (w : IntWidth) (g : Gpr) : Items :=
  match w with
  | .i64 => [plain (movRR .r10 g)]
  | .i32 => [plain (mov32 .r10 g)]
  | w => [plain (movRR .r10 g), plain (sh .shl .r10 (.imm (BitVec.ofNat 8 (64 - w.bits)))),
      plain (sh .shr .r10 (.imm (BitVec.ofNat 8 (64 - w.bits))))]

/-- R10 is compared with a constant. -/
def compared (v : U64) : Items :=
  if small v then [plain (cmpR .r10 (.i v))] else movI .rax v ++ [plain (cmpR .r10 (.r .rax))]

/-- `yes` if the comparison holds, else `no`. -/
def Atom.test (ps : List PTy) (a : Atom) (yes no : Items) : Items :=
  match place ps a.param 0 with
  | some (w, p) => widened w (abi p) ++ (compared a.bound ++ choice (code a.op).2 yes no)
  | none => no

def guarded (ps : List PTy) (yes no : Items) : Guard → Items
  | [] => yes
  | a :: g => a.test ps (guarded ps yes no g) no

/-- `yes` if the word in `g` has all bits of `fs`, else `no`. -/
def featured (g : Gpr) (fs : List Feature) (yes no : Items) : Items :=
  if fs.isEmpty then yes else
    plain (movRR .r10 g) :: plain (alu .and .r10 (.i (mask fs))) :: plain (cmpR .r10 (.i (mask fs))) ::
      choice .notEqual yes no

/-- Not run: RAX and RDX are 0. -/
def refuse : Items := movI .rax 0 ++ (movI .rdx 0 ++ [retItem])

/-- A kernel, then the status 1. -/
def ran (is : Items) : Items := is ++ (movI .rdx 1 ++ [retItem])

/-- The register of the feature word. -/
def Plan.feature (p : Plan) : Nat := abiArgs p.base

/-- The kernels, the one for more features first. -/
def Plan.pick (p : Plan) (base : Items) : Option (Items × List Feature) → Items
  | none => ran base
  | some (fast, fs) => featured (abi p.feature) fs (ran fast) (ran base)

def Plan.whole (p : Plan) (base : Items) (fast : Option (Items × List Feature)) : Items :=
  guarded p.base.params (featured (abi p.feature) p.needs (p.pick base fast) refuse) refuse p.guard

/-- The code of a kernel for the choices `f`, without its return, if these are right and `fs` are enough features.
`any`: the buffer need not be cleared, whatever the program does with it. -/
def kernel (any : Bool) (k : K) (fs : List Feature) (f : Found) : Option Items :=
  match assign f.at (virtual (width f.len) f.zero k f.keep f.level) f.heads [(false, .res)] with
  | some (c, L) =>
    if sup (width f.len) k && decide (abiArgs k ≤ 6) && !f.zero.any (fun r => !r.1 && isArg r.2) && f.at .res == 0 &&
        fit f.len (written c) c && entryOk (abiArgs k) f.at L && decide ((kept c).length ≤ 6) &&
        (!f.keep || any || fills k) && (needs k f).all fs.contains
    then some (body f.len (abiArgs k) c) else none
  | none => none

/-- The versions, and the hints for them. -/
def Plan.bodies (p : Plan) (f g : Found) : Option (Items × Option (Items × List Feature)) :=
  match kernel p.anyStart p.base p.needs f, p.fast with
  | some b, none => some (b, none)
  | some b, some (k, fs) => (kernel p.anyStart k fs g).map fun c => (b, some (c, fs))
  | none, _ => none

/-- The parameter exists and fits in a register. -/
def Atom.ok (ps : List PTy) (a : Atom) : Bool :=
  match place ps a.param 0 with
  | some (w, _) => decide (w.bits ≤ 64)
  | none => false

/-- The features have bits in the word, and the mask is a constant for one instruction. -/
def testable (fs : List Feature) : Bool := fs.all (· ∈ table) && small (mask fs)

/-- The additions to the arguments. -/
def adds (ms : List (Nat × U64)) : Items := ms.map fun m => plain (alu .add (abi m.1) (.i m.2))

/-- Only arguments are changed, by constants for one instruction. -/
def movable (ms : List (Nat × U64)) : Bool := ms.all fun m => decide (m.1 < 6) && small m.2 && !(plain (alu .add (abi m.1) (.i m.2))).bytes.isEmpty

/-- The checker for the code after the additions. -/
def checkRest (p : Plan) (f g : Found) (bytes : List Byte) : Bool :=
  decide (p.feature < 6) && p.guard.all (·.ok p.base.params) && testable p.needs &&
    p.fast.all (fun k => testable k.2) &&
    match p.bodies f g with
    | some (b, s) => (p.whole b s).all (fun i => !i.bytes.isEmpty) && (p.whole b s).flatMap (·.bytes) == bytes
    | none => false

/-- **The checker.** The hints `f` and `g` are not trusted, and neither is the encoder: each instruction in the list comes with the
fact that its bytes decode to it. The checker accepts one list of bytes only, see `check_unique`. -/
def check (p : Plan) (f g : Found) (bytes : List Byte) : Bool :=
  let first := (adds p.moves).flatMap (·.bytes)
  movable p.moves && bytes.take first.length == first && checkRest p f g (bytes.drop first.length)

structure Built where
  base : Found
  fast : Found
  bytes : List Byte

/-- Search registers, assemble, check. -/
def compile (p : Plan) : Option Built := do
  let f := search p.base (p.anyStart || fills p.base)
  let g := match p.fast with | some k => search k.1 (p.anyStart || fills k.1) | none => default
  let (b, s) ← p.bodies f g
  let bytes := (adds p.moves ++ p.whole b s).flatMap (·.bytes)
  if check p f g bytes then some ⟨f, g, bytes⟩ else none

theorem compile_check {p : Plan} {b : Built} (h : compile p = some b) : check p b.base b.fast b.bytes = true := by
  simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨_, _, h, rfl⟩ := h
  exact h

theorem check_split {p : Plan} {f g : Found} {bytes : List Byte} (h : check p f g bytes = true) :
    movable p.moves = true ∧ ∃ rest, bytes = (adds p.moves).flatMap (·.bytes) ++ rest ∧ checkRest p f g rest = true := by
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have h2 := beq_iff_eq.1 h2
  exact ⟨h1, _, by conv => rhs; lhs; rw [← h2]
                   exact (List.take_append_drop _ _).symm, h3⟩

/-- **One accepted string of bytes for a plan and its hints.** So the checker refuses every change of the bytes. -/
theorem check_unique {p : Plan} {f g : Found} {b1 b2 : List Byte} (h1 : check p f g b1 = true)
    (h2 : check p f g b2 = true) : b1 = b2 := by
  obtain ⟨-, r1, e1, h1⟩ := check_split h1
  obtain ⟨-, r2, e2, h2⟩ := check_split h2
  simp only [checkRest, Bool.and_eq_true] at h1 h2
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  rcases hb : p.bodies f g with _ | ⟨b, s⟩ <;> rw [hb] at h1 h2
  · cases h1
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    rw [e1, e2, ← h1.2, ← h2.2]

end Entry
