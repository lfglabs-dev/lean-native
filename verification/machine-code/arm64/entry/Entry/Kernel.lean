import ArmLower.Main
import Entry.Guard

/-!
# What an entry asks of a kernel

A `Task` says what is computed. `Kernel T is` says that the instructions `is` do it: from every state with the arguments in
place, they run to their end. It says nothing about how `is` was made or what is inside, and this is all that the entry knows
about its kernels. So other instructions need a proof of `Kernel`, and nothing else in this package changes.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Backend.TargetIR LeanNative.Loop.Mach
open LeanNative.Loop hiding St

structure Task where
  params : List PTy
  guard : Guard
  /-- Is there an output buffer? Its pointer and its size are the arguments after the declared ones. -/
  into : Bool
  /-- The size of the output buffer that a run needs, in bytes. -/
  size : List Arg → Nat
  /-- True after a run: of the arguments, the address of the output buffer, x0, and the memory. -/
  post : List Arg → BitVec 64 → BitVec 64 → FlatMem → Prop

variable {rd wr : BitVec 64 → Prop} {cpu : Cpu} {prog : CpuProgram} {done : St → Prop}

/-- The instructions `is`, started in a state that corresponds to `t`, run to their end, to a state with `Q`. On the way
memory changes only in `wr`, and registers that belong to the caller do not change (`Stay`). -/
def Ends (rd wr : BitVec 64 → Prop) (cpu : Cpu) (prog : CpuProgram) (done : St → Prop) (is : Arm) (t : MSt 128 Nat)
    (Q : MSt 128 Nat → Prop) : Prop :=
  ∀ s : St, Sim [] t s → s.status = .Running → Perms rd wr s.mem → At wr s.mem s.pc is →
    (∀ u t', Q t' → Sim [] t' u → Stay wr s u → u.pc = s.pc + ahead is.length → Reaches cpu prog done u) →
    Reaches cpu prog done s

/-- **The contract of a kernel.** The guard is true, the arguments are in x0, x1, .., then comes the pointer of the output
buffer; the other registers and the flags hold anything. The code runs to its last instruction and falls through. -/
def Kernel (T : Task) (is : Arm) : Prop :=
  ∀ {rd wr : BitVec 64 → Prop} {cpu : Cpu} {prog : CpuProgram} {done : St → Prop} {xs : List Arg} {t : MSt 128 Nat},
    Typed T.params xs → T.guard.holds xs = true → Allowed cpu is → Args rd wr t.x t.m 0 T.params xs →
    Span wr (t.x (argCount T.params)) (T.size xs) →
    Ends rd wr cpu prog done is t fun t' => T.post xs (t.x (argCount T.params)) (t'.x 0) t'.m

theorem Ends.mono {is : Arm} {t : MSt 128 Nat} {P Q : MSt 128 Nat → Prop} (h : Ends rd wr cpu prog done is t P)
    (k : ∀ t', P t' → Q t') : Ends rd wr cpu prog done is t Q :=
  fun s hs hr hp ha j => h s hs hr hp ha fun u t' q => j u t' (k t' q)

theorem Ends.of_does {is : Arm} {t t' : MSt 128 Nat} {Q : MSt 128 Nat → Prop} (h : Does [] rd wr cpu prog done is t t') (q : Q t') :
    Ends rd wr cpu prog done is t Q :=
  fun s hs hr hp ha k => h s hs hr hp ha fun u => k u t' q

end Entry
