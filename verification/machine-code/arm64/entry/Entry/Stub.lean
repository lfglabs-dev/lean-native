import ArmLower.Encode
import Entry.Kernel

/-!
# The code of an entry

`Task.whole` puts code around the kernels: the comparisons of the guard, the test of the feature word, and the status. The
kernels are lists of instructions, copied as they are; only their lengths matter, for the branches over them. `accepts`
compares bytes with the result.

The arguments are those of the task, then the pointer and the size of the output buffer if there is one, then the
CPU feature word (`AT_HWCAP` of Linux). The result is a pair in x0 and x1: the value of the kernel, or the pointer of the
buffer, and the status: 1 for run, 0 for not run. x9 is scratch.
-/

namespace Entry

open Arm64 ArmLower LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.Mach

/-- `HWCAP_SVE`, bit 22. -/
def sveBit : BitVec 64 := 0x400000

def put (d : Nat) (r : Rhs Nat) : Arm := ins (.set d r)

/-- `yes` if the condition holds, else `no`. -/
def choose (c : Cond Nat) (yes no : Arm) : Arm :=
  cmp c ++ .bCond (code c.op).2 (ahead (yes.length + 2)) :: (yes ++ .b (ahead (no.length + 1)) :: no)

def Atom.test (ps : List PTy) (a : Atom) (yes no : Arm) : Arm :=
  match place ps a.param 0 with
  | some (w, p) => put 9 (.ext false w (.reg p)) ++ choose ⟨a.op, .reg 9, .imm a.bound⟩ yes no
  | none => no

def guarded (ps : List PTy) (yes no : Arm) : Guard → Arm
  | [] => yes
  | a :: g => a.test ps (guarded ps yes no g) no

/-- Not run: x0 and x1 are 0. -/
def refuse : Arm := put 0 (.opd (.imm 0)) ++ put 1 (.opd (.imm 0))

/-- A kernel, then the status 1. -/
def ran (is : Arm) : Arm := is ++ put 1 (.opd (.imm 1))

/-- The feature word is in register `f`. -/
def pick (f : Nat) (base : Arm) : Option Arm → Arm
  | none => ran base
  | some sve => put 9 (.bin .and_ (.reg f) (.imm sveBit)) ++ choose ⟨.ne, .reg 9, .imm 0⟩ (ran sve) (ran base)

/-- The register of the feature word. -/
def Task.feature (T : Task) : Nat := argCount T.params + if T.into then 2 else 0

def Task.whole (T : Task) (base : Arm) (sve : Option Arm) : Arm :=
  guarded T.params (pick T.feature base sve) refuse T.guard

def Task.instrs (T : Task) (base : Arm) (sve : Option Arm) : Arm := T.whole base sve ++ [Arm64.Instr.ret (x 30)]

/-- The parameter exists and fits in a register. -/
def Atom.ok (ps : List PTy) (a : Atom) : Bool :=
  match place ps a.param 0 with
  | some (w, _) => decide (w.bits ≤ 64)
  | none => false

/-- `bytes` are the code around these kernels. `encode` is not trusted: the proof needs that the bytes decode to
the instructions. That they are also the bytes of `encode` makes them unique, see `accepts_unique`. -/
def accepts (T : Task) (base : Arm) (sve : Option Arm) (bytes : List (BitVec 8)) : Bool :=
  decide (T.feature < 8) && T.guard.all (·.ok T.params) && base.all (!needsSve ·) &&
    match words bytes with
    | some ws => ws.map decode == (T.instrs base sve).map some && (T.instrs base sve).mapM encode == some ws
    | none => false

theorem words_flat : ∀ {bs : List (BitVec 8)} {ws : List (BitVec 32)}, words bs = some ws → bs = ws.flatMap bytesOf
  | [], _, h => by cases h; rfl
  | [_], _, h | [_, _], _, h | [_, _, _], _, h => by cases h
  | a :: b :: c :: d :: r, ws, h => by
    rw [words, Option.map_eq_some_iff] at h
    obtain ⟨vs, hv, rfl⟩ := h
    have e : bytesOf (d ++ c ++ b ++ a) = [a, b, c, d] := by
      simp only [bytesOf, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
        repeat' split
        all_goals first | omega | (congr 1; omega)
    rw [List.flatMap_cons, ← words_flat hv, e]; rfl

/-- **One accepted string of bytes for a task and its kernels.** So every change of the bytes is refused. -/
theorem accepts_unique {T : Task} {base : Arm} {sve : Option Arm} {b1 b2 : List (BitVec 8)}
    (h1 : accepts T base sve b1 = true) (h2 : accepts T base sve b2 = true) : b1 = b2 := by
  simp only [accepts, Bool.and_eq_true] at h1 h2
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  split at h1
  case h_2 => cases h1
  rename_i hw1
  split at h2
  case h_2 => cases h2
  rename_i hw2
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  have := h1.2.symm.trans h2.2
  cases this
  rw [words_flat hw1, words_flat hw2]

end Entry
