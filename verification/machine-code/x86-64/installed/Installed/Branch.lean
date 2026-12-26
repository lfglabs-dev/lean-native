import X86Lower.Fast

/-!
# `call rel32` and `jmp rel32` in the CPU model

Which instruction five bytes are, for every distance, and what `call` does: it stores the address after it at RSP - 8, lowers
RSP by 8 and goes to its target.
-/

namespace Installed

open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem X86.Encode X86.Decode Kernels

/-- `call` or `jmp` with a distance from its end. -/
def branchInsn (call : Bool) (d : U64) : Instr := .branch (if call then .call .b64 d else .jmp .b64 d)

def opcode (call : Bool) : Byte := if call then 0xe8#8 else 0xe9#8

/-- The distance that four bytes mean. -/
def rel (w : BitVec 32) : U64 := w.signExtend 64

theorem signed_rel (w : BitVec 32) : signedBytes 32 (rel w) = some (Bits.toBytes (n := 32) w) := by
  have h : Bits.zext 32 (rel w) = w := by
    show (w.signExtend 64).setWidth 32 = w
    ext i hi
    rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, show i < 64 by omega]
  unfold signedBytes
  rw [h]
  have : (Bits.zext 64 (Bits.sext 64 w) == rel w) = true := by simp [Bits.zext, Bits.sext, rel]
  rw [this]; rfl

/-- The form with four bytes for the distance. -/
def form (call : Bool) (bytes : List Byte) : Form :=
  ⟨if call then 0xE8 else 0xE9, ⟨.legacy, [], .unscaled⟩, join [branchOpSize .b64, { blank with imm := bytes }]⟩

theorem form_bytes (call : Bool) (b0 b1 b2 b3 : Byte) :
    Form.bytes 0 (baseline .long64 []) (form call [b0, b1, b2, b3]) = some [opcode call, b0, b1, b2, b3] := by
  cases call <;> kernel_rfl

theorem form_valid (call : Bool) (b0 b1 b2 b3 : Byte) :
    (variations (baseline .long64 [])).all (form call [b0, b1, b2, b3]).valid = true := by
  cases call <;> kernel_rfl

theorem four (w : BitVec 32) : ∃ b0 b1 b2 b3, Bits.toBytes (n := 32) w = [b0, b1, b2, b3] := ⟨_, _, _, _, rfl⟩

theorem branch_decodes {cpu : CpuModel} (call : Bool) (w : BitVec 32) :
    Decodes cpu (opcode call :: Bits.toBytes (n := 32) w) (branchInsn call (rel w)) := by
  have hf : form call (Bits.toBytes (n := 32) w) ∈ lastingForms (branchInsn call (rel w)) := by
    refine List.mem_filter.2 ⟨?_, by cases call <;> rfl⟩
    have h : signedFor .b64 (rel w) = { blank with imm := Bits.toBytes (n := 32) w } := by
      show signed 32 (rel w) = _
      rw [signed, signed_rel]
    cases call
    · refine List.mem_append_right _ (List.mem_singleton.2 ?_)
      show _ = (⟨_, _, join [_, signedFor .b64 (rel w)]⟩ : Form)
      rw [h]; rfl
    · refine List.mem_singleton.2 ?_
      show _ = (⟨_, _, join [_, signedFor .b64 (rel w)]⟩ : Form)
      rw [h]; rfl
  intro s
  refine portableEncodingsDecode (baseline .long64 []) _ _ _ (extends_baseline rfl)
    (portable_of_valid (n := 0) (by decide) hf ?_ ?_) <;>
    obtain ⟨b0, b1, b2, b3, e⟩ := four w <;> rw [e]
  · exact form_valid ..
  · exact form_bytes ..

/-! ## `call` -/

/-- A check that passes and changes no register needs no handler. -/
theorem beforeFault_done {α : Type} {m : Sem α} {first : Sem Unit} {env : Env} {r : Regs} {a : α}
    (h : m env r = .ret (a, r)) : beforeFault m first env r = .ret (a, r) := by
  have inner : (do return (← m, ← regs) : Sem (α × Regs)) env r = .ret ((a, r), r) := bind_done h rfl
  refine bind_done (a := .inr (a, r)) (r' := r) (bind_done (a := .ret (a, r)) (r' := r) ?_ rfl) rfl
  show Prog.ret (Prog.bind ((do return (← m, ← regs) : Sem (α × Regs)) env r) fun x => .ret x.1, r) = _
  rw [inner]; rfl

variable {s : WpEnv} {x : InstrState} {a : IntRegs} {Q : IntRegs → Contents → Prop} {sp d : U64} {old : List Byte}

theorem runs_unless {c : Choice} {m : Sem Unit} {r : Regs} {P : Unit → Regs → InstrState → Prop}
    (yes : s.Runs m r x P) (no : P () r x) : s.Runs (unlessShown c m) r x P := by
  refine .bind ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact yes
  · exact no

theorem push_jump {r : Regs} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (aligned : (r.gpr.get .rsp + -8#64).toNat % 8 = 0) (low : (r.gpr.get .rsp + -8#64).toNat < 2 ^ 47)
    (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .write (r.gpr.get .rsp + -8#64).toNat old) (size : old.length = 8)
    (target : (r.rip + d).toNat < 2 ^ 47) (shadow : r.shadowActive = false)
    (k : Q { (intRegs r.user).set .rsp (r.gpr.get .rsp + -8#64) with rip := r.rip + d }
      (s.space.store x.mem (r.gpr.get .rsp + -8#64).toNat r.rip.toBytes)) :
    s.Runs (pushValue (Bits.zext Size.b64.bits r.rip)) r x fun _ r' y => s.Runs (do
      popAtFault .b64 (checkTarget (r.rip + d))
      jumpTo .b64 (Bits.zext 64 (r.rip + d))) r' y fun _ r' y =>
        y.saved = x.saved ∧ ∃ b, r' = withIntRegs r b ∧ Q b y.mem := by
  have next : Bits.zext 64 r.rip = r.rip := by simp [Bits.zext]
  have goal : Bits.zext 64 (Bits.zext 64 (r.rip + d)) = r.rip + d := by simp [Bits.zext]
  refine .bind (.bind (.done (stackOffset o) ?_))
  refine .mono (.storeSlot plain restarts aligned low o held size ?_) fun _ _ _ => .bind
  refine .done (moveStack o) ?_
  have o' : Ordinary s.config { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + -8#64) } :=
    ⟨{ o.user with }, o.system, o.hidden⟩
  refine .bind (.bind (.done rfl (.done (when_false ?_) ?_)))
  · exact Bool.and_eq_false_imp.2 fun h => absurd (h.symm.trans shadow) (by decide)
  show s.Runs (X86.Sem.jump (Bits.zext 64 (Bits.zext 64 (r.rip + d)))) _ _ _
  rw [goal]
  refine .jump o' target ⟨rfl,
    { (intRegs r.user).set .rsp (r.gpr.get .rsp + -8#64) with rip := r.rip + d }, rfl, ?_⟩
  rw [next]
  exact k

/-- RSP is `sp + 8` before the call, and the return address goes to `sp`. -/
theorem Computes.call (plain : Plain x.saved.user) (restarts : s.Restarts x) (aligned : sp.toNat % 8 = 0)
    (low : sp.toNat < 2 ^ 47) (rsp : a.gpr.get .rsp = sp + 8#64) (target : (a.rip + d).toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (k : Q { a.set .rsp sp with rip := a.rip + d } (s.space.store x.mem sp.toNat a.rip.toBytes)) :
    s.Computes (branchInsn true d) a x Q := by
  rintro r o rfl
  obtain rfl : r.gpr.get .rsp + -8#64 = sp := by
    rw [show r.gpr.get .rsp = _ from rsp, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  have shadow : r.shadowActive = false := by
    simp [Regs.shadowActive, Regs.shadowEnabled, o.enforcement, CetControl.ofBits, Bits.bit]
  have good : checkTarget (r.rip + d) s.env r = .ret ((), r) := bind_done (o.linearCode (canonical_low target)) rfl
  have early : ∀ m, beforeFault (checkTarget (r.rip + d)) m s.env r = .ret ((), r) := fun _ => beforeFault_done good
  have goal : Bits.zext 64 (Bits.zext 64 (r.rip + d)) = r.rip + d := by simp [Bits.zext]
  show s.Runs (X86.Insn.Branch.run (.call .b64 d)) _ _ _
  have e : Bits.zext Size16Up.b64.size.bits (r.rip + d) = r.rip + d := by simp [Bits.zext, Size16Up.size, Size.bits]
  refine .bind (.done rfl ?_)
  show s.Runs (callTo .b64 (Bits.zext 64 (r.rip + d)) _) _ _ _
  unfold callTo
  simp only [goal]
  refine .bind (.bind (.done rfl ?_))
  simp only [shadow, Bool.and_false, Bool.false_eq_true, ite_false]
  refine .bind (runs_unless ?_ ?_)
  · refine Runs.done (a := ()) (r' := r) (early _) ?_
    exact push_jump plain restarts aligned low o held size target shadow k
  · exact push_jump plain restarts aligned low o held size target shadow k

end Installed
