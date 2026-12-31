import Installed.Call
import Entry.Correct

/-!
# From an accepted file to a correct call of an entry

`call_correct`: at every branch that the checker of the linked file reports, the CPU model goes to the bytes of the entry, runs
them and comes back. It has no hypothesis about the sizes or the scalars of the arguments: the guard is in the bytes. Of the CPU
it asks only that the feature word is true. `call_total` is about whole machines.
-/

namespace Entry

open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem Kernels X86Lower LeanNative.Loop.Mach
open Installed (Agree Used Unpushed bits slot returnsTo isCall enter pushed)
open LeanNative.Loop hiding St

/-- What the caller has to do, as System V wants it, stated before the branch. All but the feature word, the stack and the sizes of
byte arrays is asked for only if the kernel runs. -/
structure Ready (p : Plan) (xs : List Arg) (h : UserConfig) (fp : Footprint) (v : View) (call : Bool) (back : U64)
    (a : Vec.Registers) (mem : Contents) : Prop where
  regs : Regs (argOf a.int.gpr) 0 p.base.params xs
  /-- The feature word is in the register after the arguments and the buffer. -/
  feature : FeatureWordTrue h (argOf a.int.gpr p.feature)
  /-- Inputs are readable, hold their bytes, and are changed neither by a store into the output buffer nor by the push. -/
  data : p.runs xs a.int.gpr = true →
    Args (fun q => Input p.base xs a.int.gpr fp v q ∧ Unpushed call a v q.toNat) (Buffer p.base xs a.int.gpr)
      (argOf a.int.gpr) (flat v mem) 0 p.base.params xs
  buffer : p.runs xs a.int.gpr = true → ∀ q, Buffer p.base xs a.int.gpr q → Writable fp v q
  /-- The buffer has no byte twice. -/
  once : p.runs xs a.int.gpr = true → ∀ q q' c, Buffer p.base xs a.int.gpr q →
    v.kernel.space.lookup .write q.toNat = some c → Buffer p.base xs a.int.gpr q' →
      v.kernel.space.lookup .read q'.toNat = some c → q' = q
  /-- A store into the buffer does not reach the return address. -/
  slotClear : p.runs xs a.int.gpr = true → ∀ i, i < 8 → Clear p.base xs a.int.gpr v .read ((slot call a).toNat + i)
  slotLow : (slot call a).toNat < 2 ^ 47
  slotAligned : (slot call a).toNat % 8 = 0
  /-- `call`: there is stack for the return address. -/
  push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i)
  /-- `jmp`: RSP points at a return address. -/
  tail : call = false → back.toNat < 2 ^ 47 ∧
    PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes

/-- The state after the return, compared with the state before the branch. -/
structure Done (p : Plan) (post : Res → Prop) (xs : List Arg) (v : View) (call : Bool) (site : Nat) (back : U64) (a : Vec.Registers)
    (mem : Contents) (b : Vec.Registers) (mem' : Contents) : Prop where
  rip : b.int.rip = returnsTo call site back
  /-- `call`: RSP is as before. `jmp`: RSP is 8 higher, as after the return of the caller itself. -/
  rsp : b.int.gpr.get .rsp = if call then a.int.gpr.get .rsp else a.int.gpr.get .rsp + 8#64
  /-- RDX is 1 for run and 0 for not run. -/
  status : b.int.gpr.get .rdx = if p.runs xs a.int.gpr then 1 else 0
  /-- Run: a result as `post` says: a value in RAX; or the pointer in RAX and the bytes in the buffer. -/
  run : p.runs xs a.int.gpr = true →
    ∃ r, post r ∧ Result (outPtr p.base a.int.gpr) (b.int.gpr.get .rax) (flat v mem') r
  /-- Not run: RAX is 0. -/
  notRun : p.runs xs a.int.gpr = false → b.int.gpr.get .rax = 0
  /-- Only the buffer changes, and that only if the kernel runs, and for `call` the 8 bytes below RSP. -/
  memory : ∀ c, (p.runs xs a.int.gpr = true → ∀ q, Buffer p.base xs a.int.gpr q →
    v.kernel.space.lookup .write q.toNat ≠ some c) →
    (call = true → ∀ i, i < 8 → v.kernel.space.lookup .write ((slot call a).toNat + i) ≠ some c) →
    mem'.get c = mem.get c
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.int.gpr.get g = a.int.gpr.get g
  df : b.int.flags.df = a.int.flags.df
  upper : ∀ r : VReg, r.toNat < 16 → (b.vec.get r).extractLsb' 128 384 = (a.vec.get r).extractLsb' 128 384 ∨
    (b.vec.get r).extractLsb' 128 384 = 0

variable {used : Nat → Prop} {m : Image.Memory} {fp : Footprint} {v : View} {mem : Contents} {code : ByteArray}
  {base site : Nat} {sites : List Nat} {p : Plan} {xs : List Arg} {cfg : UserConfig} {call : Bool} {back : U64}
  {a : Vec.Registers}

theorem args_enter : argOf (enter call base a).int.gpr = argOf a.int.gpr := funext Installed.argOf_enter

theorem runs_enter : p.runs xs (enter call base a).int.gpr = p.runs xs a.int.gpr := by
  rw [Plan.runs, Plan.runs, args_enter]

theorem Ready.held (h : Ready p xs cfg fp v call back a mem) (hc : call = true) :
    ∃ old, old.length = 8 ∧ PointsTo v.kernel.space fp mem .write (slot call a).toNat old := by
  refine ⟨(List.range 8).map fun i => match v.kernel.space.lookup .write ((slot call a).toNat + i) with
    | some c => mem.get c | none => 0#8, by simp, ⟨fun i b hi => ?_⟩⟩
  obtain ⟨hlt, hi⟩ := List.getElem?_eq_some_iff.1 hi
  have hlt : i < 8 := by simpa using hlt
  obtain ⟨-, c, found, st, wr⟩ := h.push hc i hlt
  rw [Installed.plus_toNat h.slotLow hlt] at found
  refine ⟨c, found, ?_, st, wr⟩
  rw [← hi]; simp [found]

/-- What the entry asks for holds after the branch. -/
theorem Ready.called (h : Ready p xs cfg fp v call back a mem)
    (inst : Image.Installed .x86_64 code m base sites) (hm : Agree used m fp v mem)
    (hu : ∀ i, i < code.size → used (base + i)) (pos : 0 < code.size) (low : site + 5 < 2 ^ 47) :
    Called p xs (bits code) cfg fp v base (returnsTo call site back) (enter call base a) (pushed call site v a mem) where
  text := (Installed.text_of_installed inst hm hu).congr fun i c hi found _ => Installed.pushed_other fun _ j _ w =>
    Installed.never_written inst hm (by rwa [Installed.bits_length] at hi) w found
  textLow := by
    rw [Installed.bits_length]
    have := hm.low _ (hu (code.size - 1) (by omega)); omega
  rip := rfl
  regs := by rw [args_enter]; exact h.regs
  feature := by rw [args_enter]; exact h.feature
  data hr := by
    rw [runs_enter] at hr
    rw [Installed.buffer_enter, args_enter]
    refine args_imp (h.data hr) (fun q hq _ => ⟨hq.1.1, by rw [Installed.clear_enter]; exact hq.1.2⟩) fun q hq => ?_
    obtain ⟨⟨⟨-, c, found, -⟩, -⟩, un⟩ := hq
    simp only [flat, shown, found]
    exact Installed.pushed_other fun e i hi w => un e i c hi w found
  buffer := by rw [Installed.buffer_enter, runs_enter]; exact h.buffer
  once := by rw [Installed.buffer_enter, runs_enter]; exact h.once
  textClear _ i hi := by
    rw [Installed.clear_enter]
    exact fun q c _ w => Installed.never_written inst hm (by rwa [Installed.bits_length] at hi) w
  slot := by
    rw [Installed.rsp_enter]
    cases call with
    | false => exact (h.tail rfl).2
    | true =>
      obtain ⟨old, size, held⟩ := h.held rfl
      have mapped := Kernels.PointsTo.mapped held
      rw [size] at mapped
      refine ⟨fun i b hi => ?_⟩
      have hlt := (List.getElem?_eq_some_iff.1 hi).1
      rw [size_toBytes] at hlt
      have hlt : i < 8 := hlt
      obtain ⟨⟨-, c, found, st⟩, c', found', -⟩ := h.push rfl i hlt
      rw [Installed.plus_toNat h.slotLow hlt] at found found'
      cases AddressSpace.address_unique found found'
      refine ⟨c, found, ?_, st⟩
      refine (store_at (by rw [size_toBytes]; exact mapped)
        (by rw [size_toBytes]; exact Installed.word_distinct h.slotAligned) i (by rw [size_toBytes]; exact hlt) c found').trans ?_
      exact congrArg (·.getD 0#8) hi
  slotClear := by rw [Installed.rsp_enter, Installed.clear_enter, runs_enter]; exact h.slotClear
  slotLow := by rw [Installed.rsp_enter]; exact h.slotLow
  slotAligned := by rw [Installed.rsp_enter]; exact h.slotAligned
  retLow := by
    cases call with
    | false => exact (h.tail rfl).1
    | true => show (site + 5) % 2 ^ 64 < _; omega

theorem done_of_returned {post : Res → Prop} {b : Vec.Registers} {mem' : Contents}
    (h : Returned p post xs v (returnsTo call site back) (enter call base a) (pushed call site v a mem) b mem') :
    Done p post xs v call site back a mem b mem' where
  rip := h.rip
  rsp := by
    rw [h.rsp, Installed.rsp_enter]
    cases call
    · rfl
    · exact BitVec.sub_add_cancel ..
  status := by have := h.status; rwa [runs_enter] at this
  run := by have := h.run; rwa [runs_enter, Installed.outPtr_enter] at this
  notRun := by have := h.notRun; rwa [runs_enter] at this
  memory c hc hp := by
    refine (h.memory c ?_).trans (Installed.pushed_other hp)
    rw [Installed.buffer_enter, runs_enter]; exact hc
  saved g hg := by
    rw [h.saved g hg]
    show (a.int.gpr.set .rsp _).get g = _
    rw [Table.get_set', ite_eq_right (by rintro rfl; exact absurd hg (by decide))]
  df := h.df
  upper := h.upper

/-! ## The additions to the arguments -/

theorem rsp_moved : (p.moved a).int.gpr.get .rsp = a.int.gpr.get .rsp := movedGpr_other (not_abi (by decide)) _ _

theorem slot_moved : slot call (p.moved a) = slot call a := by rw [slot, slot, rsp_moved]

theorem pushed_moved : pushed call site v (p.moved a) mem = pushed call site v a mem := by rw [pushed, pushed, slot_moved]

/-- The branch and the additions change different registers. -/
theorem enter_moved : enter call base (p.moved a) = p.moved (enter call base a) := by
  have : (movedGpr p.moves a.int.gpr).set .rsp (slot call (p.moved a)) = movedGpr p.moves (a.int.gpr.set .rsp (slot call a)) := by
    rw [slot_moved, movedGpr_set (not_abi (by decide))]
  exact congrArg (fun g => ({ a with int := { a.int with gpr := g, rip := Bits.ofNat 64 base } } : Vec.Registers)) this

/-- **From the file to the result, for all inputs.** Let the checker of entries accept the bytes `code` for the rule `r`, let
`Image.check` accept the linked file with `code` in it, let `m` be a memory that the loader makes of it, and let the machine
agree with `m`. If RIP is at a branch that the checker reports and the caller has done its part (`Ready`, for the registers with the additions
of the rule), then every run, on a
CPU with or without AVX-512, gets to the return. If the guard holds and the CPU has what the base version needs, the status is
1 and the result is as the rule says; if not, the status is 0 and nothing but the pushed return address was written (`Done`). -/
theorem call_correct {r : Rule} {f g : Found} {file name code : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (hc : check r.toPlan f g (bits code) = true) (hk : Image.check file name code allowed callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P b : Nat} (hl : Image.Loaded P file rep.view b m) (hs : site ∈ rep.sites)
    (hm : Agree (Used (b + rep.addr) code.size (b + site)) m fp v mem) (rip : a.int.rip = Bits.ofNat 64 (b + site))
    (ready : Ready r.toPlan xs cfg fp v (isCall m (b + site)) back (r.moved a) mem) :
    Vec.Reaches cfg fp v (Done r.toPlan (r.post xs) xs v (isCall m (b + site)) (b + site) back (r.moved a) mem) a mem := by
  have inst := (Image.check_sound hk).2.2 hl
  rw [hv] at inst
  have pos : 0 < code.size := by
    obtain ⟨_, _, ⟨o, ho, _⟩, _⟩ := Image.check_ok hk
    exact Image.quiet_pos ho
  have uk : ∀ i, i < code.size → Used (b + rep.addr) code.size (b + site) (b + rep.addr + i) := fun i hi =>
    .inl ⟨by omega, by omega⟩
  have ub : ∀ i, i < 5 → Used (b + rep.addr) code.size (b + site) (b + site + i) := fun i hi =>
    .inr ⟨by omega, by omega⟩
  obtain ⟨w, text, goes⟩ := Installed.branch_bytes (inst.calls _ (List.mem_map_of_mem hs)) hm ub
  have low : b + site + 5 < 2 ^ 47 := by have := hm.low _ (ub 0 (by omega)); omega
  have called := ready.called inst hm uk pos low
  rw [enter_moved, pushed_moved] at called
  have es : slot (isCall m (b + site)) (r.moved a) = _ := slot_moved
  refine Installed.reach_branch rip text low ?_ goes (es ▸ ready.slotLow) (es ▸ ready.slotAligned) (es ▸ ready.held) ?_
  · have := hm.low _ (uk 0 pos); omega
  · refine (check_correct hc called).trans fun _ _ q => .done (done_of_returned (base := b + rep.addr) ?_)
    rw [enter_moved, pushed_moved]; exact q

/-- **The same for whole machines**: if the caller's code ends well from every state after the return, then every fair run of the
machine from the branch ends well. Store buffers, page faults, interrupts and the other processors are part of the model. -/
theorem call_total {r : Rule} {f g : Found} {file name code : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (hc : check r.toPlan f g (bits code) = true) (hk : Image.check file name code allowed callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P b : Nat} (hl : Image.Loaded P file rep.view b m) (hs : site ∈ rep.sites)
    {X : Demo.Setting} {u : UserRegs}
    (hm : Agree (Used (b + rep.addr) code.size (b + site)) m X.footprint v v.mem)
    (rip : u.rip = Bits.ofNat 64 (b + site))
    (args : Ready r.toPlan xs X.config X.footprint v (isCall m (b + site)) back (r.moved (Vec.registers u)) v.mem)
    (caller : ∀ c mem', Done r.toPlan (r.post xs) xs v (isCall m (b + site)) (b + site) back (r.moved (Vec.registers u)) v.mem c mem' →
      Vec.Halts X c { v with mem := mem' })
    {s : UserMachine Linux.interface Linux.State} (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, (), []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    Total x86Isa X.config X.scope.linux (.reliableOutput 1#64) ⟨s, (), []⟩ fun _ => (Demo.goal X.text).post :=
  Vec.Halts.total ((call_correct hc hk hv hl hs hm rip args).halts caller) valid alone ready plain idle

end Entry
