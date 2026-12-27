import LeanNative.Proofs.Lowering.RtCode
import LeanNative.Proofs.Lowering.ObjRcEnv

/-!
# The laws that link the C runtime to the LNIR0 semantics (`RtLaws`)

The evaluator of emitted code asks an oracle for every call of a declared function. `RtLaws` says what the
oracle must answer: `ext` is one law for all functions with a declared signature, and the other fields are the
functions that lowering calls by itself. The relation `Rel` between LNIR0 heaps and memory is a parameter,
because no relation here covers strings and streams yet.

`Stops f args m` marks the calls of which nothing is asked: the C function does not return (out of memory,
a panic), or C leaves the behaviour open. Such a call may have no answer, and then the run stops there.
`Stops := fun _ _ _ => False` asks for an answer to every call.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.HeapRename

abbrev StopsAt := GlobalSym → List LLVMVal → ByteMem → Prop
abbrev MemRel := AddrMap → Heap → ByteMem → Prop

/-- The oracle answers the call with `P`, or it has no answer and the call is one that may stop. -/
def Answers (oracle : Oracle) (Stops : StopsAt) (f : GlobalSym) (lvs : List LLVMVal) (m : ByteMem)
    (P : ExtResult → Prop) : Prop :=
  (∃ er, oracle f lvs m = some er ∧ P er) ∨ (oracle f lvs m = none ∧ Stops f lvs m)

/-- Heap `h'`, value `v` and memory `m'` follow `h`: old addresses keep their pointers. -/
structure After (Rel : MemRel) (φ : AddrMap) (h : Heap) (φ' : AddrMap) (h' : Heap) (m' : ByteMem) : Prop where
  rel : Rel φ' h' m'
  next : h.nextAddr ≤ h'.nextAddr
  keep : ∀ b, b < h.nextAddr → φ' b = φ b

/-- Every pointer among `vals` is below `n`. -/
def ValsBelow (n : Nat) (vals : List Val) : Prop := ∀ v ∈ vals, ∀ a, v = .ptr a → a < n

/-- The C function `f` does what `sem` says, for all related arguments, heaps and memories. -/
def Obeys (oracle : Oracle) (Stops : StopsAt) (Rel : MemRel) (f : GlobalSym) (ltys : List LLVMType)
    (rty : LNIRType) (sem : List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  ∀ φ h m tys vals lvs Q, tys.map llvmTypeOfLNIR = ltys → Rel φ h m → TysO φ tys vals lvs →
    ValsBelow h.nextAddr vals → sem vals h Q →
    Answers oracle Stops f lvs m fun er => ∃ v h' φ', Q v h' ∧ After Rel φ h φ' h' er.mem ∧
      (∀ a, v = .ptr a → a < h'.nextAddr) ∧
      ((voidShim f rty = true ∧ v = .unit) ∨ ∃ lv, er.dst = some lv ∧ VRel φ' rty v lv)

/-- The calls in `ws`, one after the other, lead to `P`. -/
def CallsThen (oracle : Oracle) (Stops : StopsAt) :
    List (GlobalSym × List LLVMVal) → ByteMem → (ByteMem → Prop) → Prop
  | [], m, P => P m
  | (f, lvs) :: ws, m, P => Answers oracle Stops f lvs m fun er => CallsThen oracle Stops ws er.mem P

/-- The calls that store the scalar fields of a new cell at `p`, from byte offset `c`. -/
def scWrites (p : BitVec 64) : Nat → List (ScalarTy × BitVec 64) → List (GlobalSym × List LLVMVal)
  | _, [] => []
  | c, (s, bv) :: r => (match ctorSetScalarShim? s with
      | some (sym, w) => [(sym, [.ptr p, .bits .i32 (BitVec.ofNat 32 c), .bits w (BitVec.ofNat w.bits bv.toNat)])]
      | none => []) ++ scWrites p (c + s.byteSize) r

/-- The calls that fill a new cell at `p`: object fields, then scalar fields. -/
def ctorWrites (p : BitVec 64) (lvs : List LLVMVal) (scs : List (ScalarTy × BitVec 64)) :
    List (GlobalSym × List LLVMVal) :=
  (lvs.zipIdx.map fun x => ("lean_native_rt_ctor_set", [.ptr p, .bits .i32 (BitVec.ofNat 32 x.2), x.1])) ++
    scWrites p (lvs.length * 8) scs

/-- What an allocation does in LNIR0, with or without a cell to reuse. -/
def ctorSem (h : Heap) (slot? : Option Val) (tag : Nat) (objs : List Val) (scs : List (ScalarTy × BitVec 64)) :
    Option (Val × Heap) :=
  match slot? with
  | none => heapAlloc h tag objs scs
  | some s => heapReuse h s tag objs scs

/-- Name and arguments of the first call of an allocation. -/
def ctorFirst (slot? : Option LLVMVal) (tag n sz : Nat) : GlobalSym × List LLVMVal :=
  let r : List LLVMVal := [.bits .i32 (BitVec.ofNat 32 tag), .bits .i32 (BitVec.ofNat 32 n), .bits .i32 (BitVec.ofNat 32 sz)]
  match slot? with
  | none => ("lean_native_rt_alloc_ctor", r)
  | some s => ("lean_native_rt_reuse_or_alloc_ctor", s :: r)

/-- The laws of the C runtime. `sig` lists the declared functions, `ext` is their LNIR0 semantics. -/
structure RtLaws (oracle : Oracle) (Stops : StopsAt) (Rel : MemRel) (sig : String → Option (List LLVMType × LNIRType))
    (ext : String → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop where
  wf : ∀ φ h m, Rel φ h m → PtrsBelow h ∧ KeysNodup h
  /-- One law for every declared function. -/
  ext : ∀ f ltys rty, sig f = some (ltys, rty) → Obeys oracle Stops Rel f ltys rty (ext f)
  inc : Obeys oracle Stops Rel "lean_native_rt_inc" [.ptr 0] .unit fun vs h Q =>
    ∃ v h', vs = [v] ∧ heapRcInc h v 1 = some h' ∧ Q .unit h'
  dec : Obeys oracle Stops Rel "lean_native_rt_dec" [.ptr 0] .unit fun vs h Q =>
    ∃ v h', vs = [v] ∧ heapRcDec h v 1 = some h' ∧ Q .unit h'
  get : Obeys oracle Stops Rel "lean_native_rt_ctor_get" [.ptr 0, .int .i32] .obj fun vs h Q =>
    ∃ o i v, vs = [o, .word .i32 i] ∧ evalPrimOp (.projObj i.toNat) [o] h = some v ∧ Q v h
  getScalar : ∀ s sym w, ctorGetScalarShim? s = some (sym, w) →
    Obeys oracle Stops Rel sym [.ptr 0, .int .i32] (.scalar s) fun vs h Q =>
      ∃ o i v, vs = [o, .word .i32 i] ∧ evalPrimOp (.projScalar i.toNat s) [o] h = some v ∧ Q v h
  tag : Obeys oracle Stops Rel "lean_native_rt_obj_tag" [.ptr 0] (.scalar .i32) fun vs h Q =>
    ∃ v, evalPrimOp .ctorTag vs h = some v ∧ Q v h
  exclusive : Obeys oracle Stops Rel "lean_native_rt_is_exclusive_obj" [.ptr 0] (.scalar .i8) fun vs h Q =>
    ∃ v b, vs = [v] ∧ evalPrimOp .isShared [v] h = some (.word .i8 b) ∧ Q (.word .i8 (b ^^^ 1#64)) h
  isScalar : Obeys oracle Stops Rel "lean_native_rt_is_scalar" [.ptr 0] (.scalar .i8) fun vs h Q =>
    (∃ n, vs = [.imm n] ∧ Q (.word .i8 1#64) h) ∨ (∃ a, vs = [.ptr a] ∧ h.isLive a = true ∧ Q (.word .i8 0#64) h)
  box : Obeys oracle Stops Rel "lean_native_rt_box" [.int .i64] .obj fun vs h Q =>
    ∃ b, vs = [.word .i64 b] ∧ b.toNat < 2 ^ 63 ∧ Q (.imm b.toNat) h
  unbox : Obeys oracle Stops Rel "lean_native_rt_unbox" [.ptr 0] (.scalar .i64) fun vs h Q =>
    ∃ n, vs = [.imm n] ∧ Q (.word .i64 (BitVec.ofNat 64 n)) h
  box32 : Obeys oracle Stops Rel "lean_native_rt_box_uint32" [.int .i32] .obj fun vs h Q =>
    ∃ v, evalPrimOp (.box .i32) vs h = some v ∧ Q v h
  unbox32 : Obeys oracle Stops Rel "lean_native_rt_unbox_uint32" [.ptr 0] (.scalar .i32) fun vs h Q =>
    ∃ v, evalPrimOp (.unbox .i32) vs h = some v ∧ Q v h
  /-- The calls of one allocation, together, do what the LNIR0 allocation does. -/
  ctor : ∀ φ h m (slot? : Option (Val × LLVMVal)) tag objs lvs scs v h', Rel φ h m → tag < 245 →
    objs.length < 256 → scBytes scs < 1024 → (∀ x ∈ scs, (ctorSetScalarShim? x.1).isSome) →
    scAligned (objs.length * 8) (scs.map (·.1)) = true →
    TysO φ (objs.map fun _ => .obj) objs lvs → ValsBelow h.nextAddr objs →
    (∀ s ∈ slot?, ValRel φ s.1 s.2 ∧ ValsBelow h.nextAddr [s.1]) →
    ctorSem h (slot?.map (·.1)) tag objs scs = some (v, h') →
    Answers oracle Stops (ctorFirst (slot?.map (·.2)) tag objs.length (scBytes scs)).1
        (ctorFirst (slot?.map (·.2)) tag objs.length (scBytes scs)).2 m fun er =>
      ∃ p, er.dst = some (.ptr p) ∧ CallsThen oracle Stops (ctorWrites p lvs scs) er.mem fun m' =>
        ∃ φ', After Rel φ h φ' h' m' ∧ (∀ a, v = .ptr a → a < h'.nextAddr) ∧ ValRel φ' v (.ptr p)

/-! ## Runs of instructions, for all large enough call depths -/

/-- The run stopped at a call without an answer, and `Stops` holds of that call. -/
def Stuck (oracle : Oracle) (Stops : StopsAt) : Prop := ∃ f lvs m, oracle f lvs m = none ∧ Stops f lvs m

/-- Calls in the module `mod_`, by the call depth that is left. -/
abbrev Calls (mod_ : LLVMModule) (oracle : Oracle) (N : Nat) : RunCall :=
  fun s d c r g a => runCallWith mod_ N s d c r g a oracle

/-- The instructions run to one state with `P` for all large `N`, or stop. -/
def Step (RR : Nat → RunCall) (Stop : Prop) (σ : ExecState) (ins : List LLVMInstr) (P : ExecState → Prop) : Prop :=
  (∃ σ' K, (∀ N, K ≤ N → execInstrsBy (RR N) σ ins = .inr σ') ∧ P σ') ∨
  (Stop ∧ ∃ K, ∀ N, K ≤ N → execInstrsBy (RR N) σ ins = .inl (.ub "unmodeled external call"))

theorem Step.pure {RR Stop σ ins P} (σ' : ExecState) (h : ∀ R : RunCall, execInstrsBy R σ ins = .inr σ') (hP : P σ') :
    Step RR Stop σ ins P := Or.inl ⟨σ', 0, fun _ _ => h _, hP⟩

theorem Step.mono {RR Stop σ ins} {P P' : ExecState → Prop} (h : Step RR Stop σ ins P) (hP : ∀ σ', P σ' → P' σ') :
    Step RR Stop σ ins P' := by
  rcases h with ⟨σ', K, h, hp⟩ | h
  · exact Or.inl ⟨σ', K, h, hP _ hp⟩
  · exact Or.inr h

theorem execInstrsBy_append (R : RunCall) : ∀ (a b : List LLVMInstr) (σ : ExecState),
    execInstrsBy R σ (a ++ b) = match execInstrsBy R σ a with
      | .inl o => .inl o
      | .inr σ' => execInstrsBy R σ' b
  | [], _, _ => rfl
  | i :: a, b, σ => by
    simp only [List.cons_append, execInstrsBy]
    cases stepInstrBy R σ i with
    | inl _ => rfl
    | inr σ1 => exact execInstrsBy_append R a b σ1

theorem Step.append {RR Stop σ a b P} (h : Step RR Stop σ a fun σ1 => Step RR Stop σ1 b P) :
    Step RR Stop σ (a ++ b) P := by
  rcases h with ⟨σ1, K1, h1, ⟨σ2, K2, h2, hp⟩ | ⟨hs, K2, h2⟩⟩ | ⟨hs, K1, h1⟩
  · exact Or.inl ⟨σ2, K1 + K2, fun N hN => by
      rw [execInstrsBy_append, h1 N (by omega)]; exact h2 N (by omega), hp⟩
  · exact Or.inr ⟨hs, K1 + K2, fun N hN => by
      rw [execInstrsBy_append, h1 N (by omega)]; exact h2 N (by omega)⟩
  · exact Or.inr ⟨hs, K1, fun N hN => by rw [execInstrsBy_append, h1 N hN]⟩

theorem Step.cons {RR Stop σ i b P} (h : Step RR Stop σ [i] fun σ1 => Step RR Stop σ1 b P) :
    Step RR Stop σ (i :: b) P := Step.append (a := [i]) h

/-- A call with a destination of a function that the module only declares. -/
theorem call_step {mod_ : LLVMModule} {oracle : Oracle} {Stops : StopsAt} {σ : ExecState} {d : RegName} {ty : LLVMType}
    {f : String} {args : List (LLVMType × Operand)} {lvs : List LLVMVal} {P : ExtResult → Prop}
    (hf : f.startsWith "llvm." = false) (hnf : mod_.fns.find? (fun g => g.name == f) = none)
    (hev : args.map (fun p => evalTypedOperand σ p.1 p.2) = lvs)
    (hA : Answers oracle Stops f lvs σ.mem P) (hd : ∀ er, P er → ∃ lv, er.dst = some lv) :
    Step (Calls mod_ oracle) (Stuck oracle Stops) σ [.call (some d) ty f args] fun σ' =>
      ∃ er lv, P er ∧ er.dst = some lv ∧ σ' = bindReg { σ with mem := er.mem } d lv := by
  obtain ⟨hi1, hi2⟩ := intrinsic_none hf lvs
  subst hev
  rcases hA with ⟨er, ho, hp⟩ | ⟨ho, hs⟩
  · obtain ⟨lv, hlv⟩ := hd er hp
    refine Or.inl ⟨_, 1, fun N hN => ?_, er, lv, hp, hlv, rfl⟩
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp [execInstrsBy, stepInstrBy, runCallWith, hi1, hi2, hnf, ho, hlv]
  · refine Or.inr ⟨⟨_, _, _, ho, hs⟩, 1, fun N hN => ?_⟩
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp [execInstrsBy, stepInstrBy, runCallWith, hi1, hi2, hnf, ho]

/-- A call without a destination of a function that the module only declares. -/
theorem call_stepV {mod_ : LLVMModule} {oracle : Oracle} {Stops : StopsAt} {σ : ExecState} {ty : LLVMType}
    {f : String} {args : List (LLVMType × Operand)} {lvs : List LLVMVal} {P : ExtResult → Prop}
    (hf : f.startsWith "llvm." = false) (hnf : mod_.fns.find? (fun g => g.name == f) = none)
    (hev : args.map (fun p => evalTypedOperand σ p.1 p.2) = lvs) (hA : Answers oracle Stops f lvs σ.mem P) :
    Step (Calls mod_ oracle) (Stuck oracle Stops) σ [.call none ty f args] fun σ' =>
      ∃ er, P er ∧ σ' = { σ with mem := er.mem } := by
  obtain ⟨hi1, hi2⟩ := intrinsic_none hf lvs
  subst hev
  rcases hA with ⟨er, ho, hp⟩ | ⟨ho, hs⟩
  · refine Or.inl ⟨_, 1, fun N hN => ?_, er, hp, rfl⟩
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp [execInstrsBy, stepInstrBy, runCallWith, hi1, hi2, hnf, ho]
  · refine Or.inr ⟨⟨_, _, _, ho, hs⟩, 1, fun N hN => ?_⟩
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp [execInstrsBy, stepInstrBy, runCallWith, hi1, hi2, hnf, ho]

/-! ## The environment relation -/

abbrev Look := VarId → Option (LNIRType × Operand)

/-- `L` with `d` bound to `op` at type `ty`. -/
def Look.set (L : Look) (d : VarId) (ty : LNIRType) (op : Operand) : Look :=
  fun x => if x = d then some (ty, op) else L x

/-- Every variable of `L` has a value in `env` that its operand represents. Registers are below `(nt, nj)`,
pointers below `na`. -/
def EnvR (φ : AddrMap) (na nt nj : Nat) (L : Look) (env : VarEnv) (σ : ExecState) : Prop :=
  ∀ x ty op, L x = some (ty, op) → ∃ v, env.lookup? x = some v ∧ VRel φ ty v (evalOperand σ op) ∧
    OpOldJ nt nj op ∧ ∀ a, v = .ptr a → a < na

theorem vrel_agree {φ φ' : AddrMap} {na : Nat} {ty v lv} (hφ : ∀ b, b < na → φ' b = φ b)
    (hv : ∀ a, v = .ptr a → a < na) (h : VRel φ ty v lv) : VRel φ' ty v lv := by
  cases ty with
  | obj => obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, valBits_agree hφ hv hp, rfl⟩
  | scalar s => exact h
  | unit => exact h

theorem EnvR.mono {φ φ' na na' nt nt' nj nj' L env σ σ'} (h : EnvR φ na nt nj L env σ)
    (hφ : ∀ b, b < na → φ' b = φ b) (hna : na ≤ na') (hnt : nt ≤ nt') (hnj : nj ≤ nj')
    (hag : AgreeBelow nt nj σ σ') : EnvR φ' na' nt' nj' L env σ' := by
  intro x ty op hx
  obtain ⟨v, h1, h2, h3, h4⟩ := h x ty op hx
  exact ⟨v, h1, by rw [evalOperand_agreeBelow h3 hag]; exact vrel_agree hφ h4 h2, h3.mono hnt hnj,
    fun a ha => Nat.lt_of_lt_of_le (h4 a ha) hna⟩

theorem EnvR.bind {φ na nt nj L env σ d ty v op} (h : EnvR φ na nt nj L env σ)
    (hv : VRel φ ty v (evalOperand σ op)) (ho : OpOldJ nt nj op) (hp : ∀ a, v = .ptr a → a < na) :
    EnvR φ na nt nj (L.set d ty op) (env.bind d v) σ := by
  intro x ty' op' hx
  simp only [Look.set] at hx
  split at hx
  · rename_i hxd
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨v, by simp [lookup_bind, hxd], hv, ho, hp⟩
  · rename_i hxd
    obtain ⟨v', h1, h2⟩ := h x ty' op' hx
    exact ⟨v', by simp [lookup_bind, hxd, h1], h2⟩

theorem AgreeBelow.refl (nt nj σ) : AgreeBelow nt nj σ σ := fun _ _ => rfl

theorem RegBelowJ.mono {nt nt' nj nj' r} (h : RegBelowJ nt nj r) (ht : nt ≤ nt') (hj : nj ≤ nj') :
    RegBelowJ nt' nj' r := by
  rcases h with h | ⟨u, p, hu, rfl⟩
  · exact Or.inl (h.mono ht)
  · exact Or.inr ⟨u, p, by omega, rfl⟩

theorem AgreeBelow.trans {nt nt' nj nj' σ1 σ2 σ3} (h : AgreeBelow nt nj σ1 σ2) (g : AgreeBelow nt' nj' σ2 σ3)
    (ht : nt ≤ nt') (hj : nj ≤ nj') : AgreeBelow nt nj σ1 σ3 :=
  fun r hr => (g r (RegBelowJ.mono hr ht hj)).trans (h r hr)

theorem agree_bind {nt nj σ dst lv} (hd : ∀ r, RegBelowJ nt nj r → dst ≠ r) (m : ByteMem) :
    AgreeBelow nt nj σ (bindReg { σ with mem := m } dst lv) := by
  intro r hr
  have hb : (r == dst) = false := Bool.eq_false_iff.2 (fun h => hd r hr (eq_of_beq h).symm)
  simp [lookupReg, bindReg, List.lookup, hb]

theorem agree_var {nt n nj σ lv} (d : VarId) (h : nt ≤ n) (m : ByteMem) :
    AgreeBelow nt nj σ (bindReg { σ with mem := m } (varReg d n) lv) :=
  agree_bind (fun _ hr => varReg_freshJ (RegBelowJ.mono hr h (Nat.le_refl _)) d) m

theorem agree_tmp {nt n nj σ lv} (h : nt ≤ n) (m : ByteMem) :
    AgreeBelow nt nj σ (bindReg { σ with mem := m } (tmpReg n) lv) :=
  agree_bind (fun _ hr => tmpReg_freshJ (RegBelowJ.mono hr h (Nat.le_refl _))) m

@[simp] theorem eval_bindReg_self (σ : ExecState) (r : RegName) (lv : LLVMVal) :
    evalOperand (bindReg σ r lv) (.reg r) = lv := by
  simp [evalOperand, lookupReg, bindReg]

theorem opOld_var {nt n nj} (d : VarId) (h : n < nt) : OpOldJ nt nj (.reg (varReg d n)) :=
  Or.inl ⟨_, rfl, Or.inl (Or.inl ⟨d, n, h, rfl⟩)⟩

theorem opOld_tmp {nt n nj} (h : n < nt) : OpOldJ nt nj (.reg (tmpReg n)) :=
  Or.inl ⟨_, rfl, Or.inl (Or.inr ⟨n, h, rfl⟩)⟩

/-- Heap, memory and environment after a step that starts in `σ` and may write registers from `(nt, nj)` on. -/
structure Moved (Rel : MemRel) (φ : AddrMap) (h : Heap) (nt nj : Nat) (σ : ExecState)
    (φ' : AddrMap) (h' : Heap) (σ' : ExecState) : Prop extends After Rel φ h φ' h' σ'.mem where
  agree : AgreeBelow nt nj σ σ'

theorem Moved.refl {Rel φ h nt nj σ} (hr : Rel φ h σ.mem) : Moved Rel φ h nt nj σ φ h σ :=
  ⟨⟨hr, Nat.le_refl _, fun _ _ => rfl⟩, AgreeBelow.refl _ _ _⟩

theorem Moved.trans {Rel φ h nt nt' nj nj' σ φ1 h1 σ1 φ2 h2 σ2} (a : Moved Rel φ h nt nj σ φ1 h1 σ1)
    (b : Moved Rel φ1 h1 nt' nj' σ1 φ2 h2 σ2) (ht : nt ≤ nt') (hj : nj ≤ nj') : Moved Rel φ h nt nj σ φ2 h2 σ2 :=
  ⟨⟨b.rel, Nat.le_trans a.next b.next, fun x hx => (b.keep x (Nat.lt_of_lt_of_le hx a.next)).trans (a.keep x hx)⟩,
    AgreeBelow.trans a.agree b.agree ht hj⟩

theorem EnvR.moved {Rel φ h nt nt' nj nj' σ φ' h' σ' L env} (hE : EnvR φ h.nextAddr nt nj L env σ)
    (m : Moved Rel φ h nt nj σ φ' h' σ') (ht : nt ≤ nt') (hj : nj ≤ nj') : EnvR φ' h'.nextAddr nt' nj' L env σ' :=
  hE.mono m.keep m.next ht hj m.agree

end LeanNative.Proofs.Lowering.RtSim
