import X86Lower.InsProof
import Kernels.Lanes

/-!
# Saved registers

MOVQ between general registers and XMM registers, in the legacy form of SSE2: it keeps the bits above
the low 128, and the operating system has always enabled it.
-/

namespace X86Lower

open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem Kernels

variable {C : Ctx} {s t u : St} {Q : St → Prop}

def X (n : Nat) : VReg := BitVec.ofNat 5 n

def saveI (n : Nat) (g : Gpr) : X86.Instr := .simdMove (.movFromInt .legacy .b64 (X n) (.reg g))
def restoreI (g : Gpr) (n : Nat) : X86.Instr := .simdMove (.movToInt .legacy .b64 (.reg g) (X n))

theorem enter_legacy {h : UserConfig} {r : Regs} {env : Env} (o : Ordinary h r) :
    requireSimd .legacy env r = .ret ((), r) := by
  have e := o.system.sse
  simp only [Bool.and_eq_true] at e
  have em : r.cr0.em = false := by rw [o.system.cr0]; rfl
  have ts : r.cr0.ts = false := by rw [o.system.cr0]; rfl
  have sse : (r.cr4.osfxsr && !r.cr0.em) = true := by rw [e.1, em]; rfl
  refine bind_done rfl ?_
  dsimp only
  rw [sse]
  exact bind_done rfl (bind_done rfl (when_false ts))

/-- What a write of 64 bits makes of the register. -/
def lowSet (e : Nat) (old : Bits 512) (x : U64) : Bits 512 :=
  old.splice 0 (Bits.zext e ((Bits.zext 512 old).splice 0 (Bits.zext 128 x)))

theorem lowSet_low {e : Nat} (he : 256 ≤ e) (old : Bits 512) (x : U64) : Bits.zext 64 (lowSet e old x) = x := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [lowSet, Bits.zext, BitVec.getLsbD_setWidth, getLsbD_splice]
  simp [hi, show i < e by omega, show i < 128 by omega, show i < 512 by omega]

theorem lowSet_high {e : Nat} (old : Bits 512) (x : U64) :
    (lowSet e old x).extractLsb' 128 384 = old.extractLsb' 128 384 := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [lowSet, Bits.zext, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, getLsbD_splice]
  by_cases h : 128 + i < e <;> simp [hi, h, show ¬ 128 + i < 128 by omega, show 128 + i < 512 by omega]

/-- XMM `n` gets `g`. -/
structure Saved (n : Nat) (v : U64) (s t : St) : Prop where
  here : Bits.zext 64 (t.vec.get (X n)) = v
  gpr : t.gpr = s.gpr
  vec : ∀ w, w ≠ X n → t.vec.get w = s.vec.get w
  high : ∀ w, (t.vec.get w).extractLsb' 128 384 = (s.vec.get w).extractLsb' 128 384
  flags : t.flags = s.flags
  mem : t.mem = s.mem

theorem lowSet_spec {n : Nat} {x : U64} {e : Nat} (he : 256 ≤ e) (h : t.vec = s.vec.set (X n) (lowSet e (s.vec.get (X n)) x))
    (hg : t.gpr = s.gpr) (hf : t.flags = s.flags) (hm : t.mem = s.mem) : Saved n x s t where
  here := by rw [h, Table.get_set', ite_eq_left rfl]; exact lowSet_low he _ x
  gpr := hg
  vec w hw := by rw [h, Table.get_set', ite_eq_right hw]
  high w := by
    rw [h, Table.get_set']
    split
    · rename_i e'; rw [lowSet_high, e']
    · rfl
  flags := hf
  mem := hm

theorem save_rg {n : Nat} {g : Gpr} : Rg (saveI n g) s (Saved n (s.gpr.get g) s) := by
  intro e x next hx r o hr
  have hv : r.vec = s.vec := congrArg Vec.Registers.vec hr
  have hg : r.gpr = s.gpr := congrArg (·.int.gpr) hr
  refine .bind (.done (enter_legacy o) ?_)
  refine .done rfl ⟨rfl, { Vec.registers r.user with vec := _ }, rfl,
    ⟨s.gpr, s.flags, r.vec.set (X n) (lowSet (if r.xcr0.zmmHi256 then 512 else 256) (r.vec.get (X n)) (r.gpr.get g)),
      s.mask, s.mem⟩, ?_, hx, rfl, ?_⟩
  · rw [hr]; rfl
  · rw [← hg]
    refine lowSet_spec (e := if r.xcr0.zmmHi256 then 512 else 256) (by split <;> decide) ?_ hg rfl rfl
    rw [hv]

theorem restore_rg {n : Nat} {g : Gpr} :
    Rg (restoreI g n) s fun t => t = s.set g (Bits.zext 64 (s.vec.get (X n))) := by
  intro e x next hx r o hr
  have hv : r.vec = s.vec := congrArg Vec.Registers.vec hr
  refine .bind (.done (enter_legacy o) ?_)
  refine .done rfl ⟨rfl, { Vec.registers r.user with int.gpr := _ }, rfl, s.set g (Bits.zext 64 (s.vec.get (X n))), ?_, hx, rfl, rfl⟩
  have hg : r.gpr = s.gpr := congrArg (·.int.gpr) hr
  rw [hr, ← hv]
  dsimp only
  rw [hg]
  exact congrArg (fun v => (s.set g v).at next) (zext_self (Bits.zext 64 (r.vec.get (X n))))

end X86Lower
