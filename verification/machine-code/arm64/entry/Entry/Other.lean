import Entry.FilterProof

/-!
# Other bytes in the same entry

A trial of the contract. These kernels are not what `emit` makes for any program of the plan: each has one more instruction
at its front, so all lengths and branches over them are different. Only `Kernel` is proved for them, and `other_fits` gives
the hypothesis of `call_correct` and `multiplesOf3_correct`. Another lowering is used in the same way.
-/

namespace Entry

open Arm64 ArmLower LeanNative.Backend.TargetIR LeanNative.Loop.Mach

/-- `x9 := 7`, which no kernel needs, then the kernel. -/
def padded (is : Arm) : Arm := put 9 (.opd (.imm 7)) ++ is

theorem padded_kernel {T : Task} {is : Arm} (h : Kernel T is) (hc : argCount T.params < 9) : Kernel T (padded is) := by
  intro rd wr cpu prog done xs t ty hg hv ha ho
  refine (ends_put rfl (by trivial) (.none rfl)).seq ?_
  rintro _ rfl
  let u := Instr.exec t (.set 9 (.opd (.imm 7)))
  have hx : ∀ q, q < 9 → u.x q = t.x q := fun q hq => upd_ne _ _ (by omega)
  have ho' : u.x (argCount T.params) = t.x (argCount T.params) := hx _ hc
  have := h (prog := prog) (done := done) (t := u) ty hg (fun i hi => hv i (List.mem_append_right _ hi))
    (args_congr ha fun q hq => hx q (by omega)) (ho'.symm ▸ ho)
  exact this.mono fun _ q => ho' ▸ q

/-- The checker for these kernels. -/
def checkOther (p : Plan) (f g : Found) (bytes : List (BitVec 8)) : Bool :=
  match p.bodies f g with
  | some (b, s) => accepts p.task (padded b) (s.map padded) bytes
  | none => false

theorem other_fits {f g : Found} {bytes : List (BitVec 8)} (h : checkOther filterPlan f g bytes = true) :
    Meets filterPlan.task bytes := by
  unfold checkOther at h
  split at h
  case h_2 => cases h
  rename_i b s hb
  obtain ⟨h1, h2⟩ := bodies_kernel (r := filterRule) hb
  refine ⟨_, _, padded_kernel h1 (by decide), fun is e => ?_, h⟩
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
  exact padded_kernel (h2 c hc) (by decide)

end Entry
