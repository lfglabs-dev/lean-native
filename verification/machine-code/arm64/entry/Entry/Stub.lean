import ArmLower.Search
import Entry.Guard

/-!
# The code of an entry

`whole` is one structured program: the comparisons of the guard, the test of the feature word, the versions of the
kernel, and the status. `check` compares bytes with it; `compile` makes the bytes and calls `check`.

The arguments are those of the kernel, then the pointer and the size of the output buffer if the kernel has one, then the
CPU feature word (`AT_HWCAP` of Linux). The result is a pair in x0 and x1: the value of the kernel, or the pointer of the
buffer, and the status: 1 for run, 0 for not run. x9 is scratch.
-/

namespace Entry

open Arm64 ArmLower LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.Mach

/-- `HWCAP_SVE`, bit 22. -/
def sveBit : BitVec 64 := 0x400000

/-- `yes` if the comparison holds, else `no`. -/
def Atom.test (ps : List PTy) (a : Atom) (yes no : Code Nat) : Code Nat :=
  match place ps a.param 0 with
  | some (w, p) => .seq (.ins (.set 9 (.ext false w (.reg p)))) (.ite ⟨a.op, .reg 9, .imm a.bound⟩ yes no)
  | none => no

def guarded (ps : List PTy) (yes no : Code Nat) : Guard → Code Nat
  | [] => yes
  | a :: g => a.test ps (guarded ps yes no g) no

/-- Not run: x0 and x1 are 0. -/
def refuse : Code Nat := .seq (.ins (.set 0 (.opd (.imm 0)))) (.ins (.set 1 (.opd (.imm 0))))

/-- A kernel, then the status 1. -/
def ran (c : Code Nat) : Code Nat := .seq c (.ins (.set 1 (.opd (.imm 1))))

/-- The feature word is in register `f`. -/
def pick (f : Nat) (base : Code Nat) : Option (Code Nat) → Code Nat
  | none => ran base
  | some sve => .seq (.ins (.set 9 (.bin .and_ (.reg f) (.imm sveBit)))) (.ite ⟨.ne, .reg 9, .imm 0⟩ (ran sve) (ran base))

/-- The register of the feature word. -/
def Plan.feature (p : Plan) : Nat := abiArgs p.base

def Plan.whole (p : Plan) (base : Code Nat) (sve : Option (Code Nat)) : Code Nat :=
  guarded p.base.params (pick p.feature base sve) refuse p.guard

/-- The code of a kernel with the registers of `f`, if these are right. -/
def body (k : K) (f : Found) : Option (Code Nat) :=
  match assign f.at (comp f.zero k) f.heads [(false, .res)] with
  | some (c, L) =>
    if sup k && !f.zero.any (fun r => !r.1 && isArg r.2) && f.at .res == 0 && fit c && entryOk f.at L then some c else none
  | none => none

/-- The versions, and the hints for them. -/
def Plan.bodies (p : Plan) (f g : Found) : Option (Code Nat × Option (Code Nat)) := do
  let b ← body p.base f
  match p.sve with
  | none => return (b, none)
  | some k => return (b, some (← body k g))

def Plan.instrs (p : Plan) (base : Code Nat) (sve : Option (Code Nat)) : Arm :=
  emit (p.whole base sve) ++ [Arm64.Instr.ret (x 30)]

/-- The parameter exists and fits in a register. -/
def Atom.ok (ps : List PTy) (a : Atom) : Bool :=
  match place ps a.param 0 with
  | some (w, _) => decide (w.bits ≤ 64)
  | none => false

/-- **The checker.** The hints `f` and `g` are not trusted, and neither is `encode`: the proof needs that the bytes decode to
the instructions. That they are also the bytes of `encode` makes them unique, see `check_unique`. -/
def check (p : Plan) (f g : Found) (bytes : List (BitVec 8)) : Bool :=
  decide (p.feature < 8) && p.guard.all (·.ok p.base.params) &&
    match p.bodies f g, words bytes with
    | some (b, s), some ws => (emit b).all (!needsSve ·) && ws.map decode == (p.instrs b s).map some &&
        (p.instrs b s).mapM encode == some ws
    | _, _ => false

structure Built where
  base : Found
  sve : Found
  bytes : List (BitVec 8)

/-- Search registers, assemble, check. -/
def compile (p : Plan) : Option Built := do
  let f := search p.base
  let g := match p.sve with | some k => search k | none => default
  let (b, s) ← p.bodies f g
  let bytes := (← (p.instrs b s).mapM encode).flatMap bytesOf
  if check p f g bytes then some ⟨f, g, bytes⟩ else none

theorem compile_check {p : Plan} {b : Built} (h : compile p = some b) : check p b.base b.sve b.bytes = true := by
  simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨_, _, _, _, h, rfl⟩ := h
  exact h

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

/-- **One accepted string of bytes for a plan and its hints.** So the checker refuses every change of the bytes. -/
theorem check_unique {p : Plan} {f g : Found} {b1 b2 : List (BitVec 8)} (h1 : check p f g b1 = true)
    (h2 : check p f g b2 = true) : b1 = b2 := by
  simp only [check, Bool.and_eq_true] at h1 h2
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  split at h1
  case h_2 => cases h1
  rename_i hb1 hw1
  rw [hb1] at h2
  split at h2
  case h_2 => cases h2
  rename_i hb2 hw2
  cases hb2
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  have := h1.2.symm.trans h2.2
  cases this
  rw [words_flat hw1, words_flat hw2]

end Entry
