import LeanNative.Proofs.Lowering.RtCode
import LeanNative.Proofs.Lowering.ObjRcEnv

/-!
# The laws that link the C runtime to the LNIR0 semantics (`RtLaws`)

The evaluator of emitted code asks an oracle for every call of a declared function. `RtLaws` says what the
oracle must answer: `ext` is one law for all functions with a declared signature, and the other fields are the
functions that lowering calls by itself. The relation `Rel` between LNIR0 heaps and memory is a parameter,
because no relation here covers strings and streams yet.

`Stops f args m` means that the C function, called like this, does not return: it exits, it panics, or there is no
memory left. Such a call may have no answer, and then the run stops there. `Stops := fun _ _ _ => False` asks for an
answer to every call.

Undefined behaviour is not a stop. If C leaves a call undefined, then the LNIR0 semantics must have no rule for it:
`ext f vals h Q` is false for every `Q`, as it is in `RtWitness` for `string_append` with one exclusive string as both
arguments (`rejects_alias`). LNIR0 then has no run that makes the call,
and the theorems claim nothing. To put such a call into `Stops` would hide a wrong program behind the result "stopped".

`Safe h` means that the reference counts of LNIR0 in `h` say the same as those of C. `lean.h` never changes the count of a
persistent object, frees none and never calls one exclusive; its `m_rc` is 0. LNIR0 does the same with a cell that has the
mark `pers`, so `Rel` for `lean.h` has to relate a marked cell to an object with `m_rc = 0`, and what it points to has to be
marked too (`Heap.PersClosed`). A cell that stands for a persistent object and has no mark is counted by LNIR0, and is exclusive
after enough `rcDec`. LNIR0 counts without a limit, and C stops to count above `2 ^ 31`. The laws speak only about steps
whose heap after the step is `Safe`, and the theorem wants a run that stays in `Safe` (`Keeps`). For `lean.h`, `Safe h`
is: every count of a cell without the mark is below `2 ^ 31`, and it is at least 2 if the cell stands for a persistent object.

The laws of the field reads ask for a constructor object (`CtorObj`). LNIR0 has one kind of cell, and `projObj 0` of a cell
that stands for an array is the first element. In C, `lean_ctor_get(o, 0)` of an array is its size field. So without this
condition no relation could hold for a heap with a nonempty array. The law of the allocation asks the same of the object
to reuse. LNIR0 also reuses the cell of an exclusive array with as many elements as the new object has fields. C frees the
array and takes new memory, so the address of the cell would change its pointer. The theorem wants a run that reads fields
of constructor objects only, and reuses no others (`ReadsCtors`).

C runs other code when it frees some objects: the finalizer of an external object, and the task manager for a task or a promise.
This can happen inside `lean_dec`, for the object or for what only it holds, inside `reuse_or_alloc_ctor`, which releases the
fields of the slot, and inside a declared function that consumes an argument. LNIR0 only removes the cells. No law names
this case. The laws ask that for every heap and memory in `Rel` the memory after the call is in `Rel` with the LNIR0 heap after the
step. So for the C runtime it is `Rel` that has to exclude the case: it may relate no heap in which such a step frees an object
whose finalizer does something that `Rel` can see. This is part of the assumption `RtLaws`; nothing here proves it. The setters
free nothing: `lean_ctor_set` overwrites the field without a look at the old value, and the scalar setters write bytes.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.HeapRename

/-- The calls from which the C function does not return: exit, panic, no memory. Never a call that C leaves undefined:
for such a call `ext` has no rule. -/
abbrev StopsAt := GlobalSym → List LLVMVal → ByteMem → Prop
abbrev MemRel := AddrMap → Heap → ByteMem → Prop
/-- The heaps in which the reference counts of LNIR0 and C say the same. -/
abbrev SafeHeap := Heap → Prop

/-- The oracle answers the call with `P`, or it has no answer and the C function does not return from the call. -/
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

/-- The C function `f` does what `sem` says, for all related arguments, and for the heaps and memories in `Pre`. The heap
and memory after the call are in `Rel`. -/
def ObeysOn (oracle : Oracle) (Stops : StopsAt) (Pre Rel : MemRel) (f : GlobalSym) (ltys : List LLVMType)
    (rty : LNIRType) (sem : List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  ∀ φ h m tys vals lvs Q, tys.map llvmTypeOfLNIR = ltys → Pre φ h m → TysO φ tys vals lvs →
    ValsBelow h.nextAddr vals → sem vals h Q →
    Answers oracle Stops f lvs m fun er => ∃ v h' φ', Q v h' ∧ After Rel φ h φ' h' er.mem ∧
      (∀ a, v = .ptr a → a < h'.nextAddr) ∧
      ((voidShim f rty = true ∧ v = .unit) ∨ ∃ lv, er.dst = some lv ∧ VRel φ' rty v lv)

/-- `ObeysOn` for all heaps and memories in `Rel`. -/
abbrev Obeys (oracle : Oracle) (Stops : StopsAt) (Rel : MemRel) := ObeysOn oracle Stops Rel Rel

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

/-- What an allocation of a cell with the scalar fields `scs` does in LNIR0, with or without a cell to reuse. -/
def ctorSem (h : Heap) (slot? : Option Val) (tag : Nat) (objs : List Val) (scs : List (ScalarTy × BitVec 64)) :
    Option (Val × Heap) :=
  match slot? with
  | none => heapAlloc h tag objs (layoutScalars scs)
  | some s => heapReuse h s tag objs (layoutScalars scs)

/-- Name and arguments of the first call of an allocation. -/
def ctorFirst (slot? : Option LLVMVal) (tag n sz : Nat) : GlobalSym × List LLVMVal :=
  let r : List LLVMVal := [.bits .i32 (BitVec.ofNat 32 tag), .bits .i32 (BitVec.ofNat 32 n), .bits .i32 (BitVec.ofNat 32 sz)]
  match slot? with
  | none => ("lean_native_rt_alloc_ctor", r)
  | some s => ("lean_native_rt_reuse_or_alloc_ctor", s :: r)

/-- Two live cells never share a pointer. The pointer is the 64-bit number that C compares. -/
def LiveInj (φ : AddrMap) (h : Heap) : Prop := ∀ a b, h.isLive a = true → h.isLive b = true →
  BitVec.ofNat 64 (φ a) = BitVec.ofNat 64 (φ b) → a = b

/-- If `v` points to a live cell, then the cell is a constructor object: `LeanMaxCtorTag` of `lean.h` is 243. The tags above
are those of promises, closures, arrays, strings and so on. -/
def CtorObj (h : Heap) (v : Val) : Prop := ∀ a o, v = .ptr a → h.lookup? a = some o → o.tag < 244

/-- A field read has a constructor object as its argument. -/
def ReadsCtor (op : PrimOp) (vals : List Val) (h : Heap) : Prop :=
  match op with
  | .projObj _ | .projScalar _ _ => ∀ v ∈ vals, CtorObj h v
  | _ => True

/-- The laws of the C runtime for the calls that start in `Pre`. `sig` lists the declared functions, `ext` is their
LNIR0 semantics. -/
structure RtLawsOn (oracle : Oracle) (Stops : StopsAt) (Safe : SafeHeap) (Pre Rel : MemRel)
    (sig : String → Option (List LLVMType × LNIRType))
    (ext : String → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop where
  wf : ∀ φ h m, Pre φ h m → PtrsBelow h ∧ KeysNodup h
  /-- A pointer names one live cell. `ptrEq_answer` uses this for `ptr_eq`. -/
  inj : ∀ φ h m, Pre φ h m → LiveInj φ h
  /-- One law for every declared function. -/
  ext : ∀ f ltys rty, sig f = some (ltys, rty) → ObeysOn oracle Stops Pre Rel f ltys rty fun vs h Q =>
    ext f vs h Q ∧ ∀ v h', Q v h' → Safe h'
  inc : ObeysOn oracle Stops Pre Rel "lean_native_rt_inc" [.ptr 0] .unit fun vs h Q =>
    ∃ v h', vs = [v] ∧ heapRcInc h v 1 = some h' ∧ Safe h' ∧ Q .unit h'
  dec : ObeysOn oracle Stops Pre Rel "lean_native_rt_dec" [.ptr 0] .unit fun vs h Q =>
    ∃ v h', vs = [v] ∧ heapRcDec h v 1 = some h' ∧ Safe h' ∧ Q .unit h'
  get : ObeysOn oracle Stops Pre Rel "lean_native_rt_ctor_get" [.ptr 0, .int .i32] .obj fun vs h Q =>
    ∃ o i v, vs = [o, .word .i32 i] ∧ CtorObj h o ∧ evalPrimOp (.projObj i.toNat) [o] h = some v ∧ Q v h
  /-- `lean_ctor_get_uint16/32/64` read through a pointer of that type, so C defines them only at an offset that is a multiple
  of the width. LNIR0 also defines the other reads, if the bytes are there; the law says nothing about them. -/
  getScalar : ∀ s sym w, ctorGetScalarShim? s = some (sym, w) →
    ObeysOn oracle Stops Pre Rel sym [.ptr 0, .int .i32] (.scalar s) fun vs h Q =>
      ∃ o i v, vs = [o, .word .i32 i] ∧ CtorObj h o ∧ i.toNat % s.byteSize = 0 ∧
        evalPrimOp (.projScalar i.toNat s) [o] h = some v ∧ Q v h
  tag : ObeysOn oracle Stops Pre Rel "lean_native_rt_obj_tag" [.ptr 0] (.scalar .i32) fun vs h Q =>
    ∃ v, evalPrimOp .ctorTag vs h = some v ∧ Q v h
  /-- LNIR0 and C call an object exclusive only at count 1. For a cell with count 0 LNIR0 has no answer (`Heap.lookup?`), so
  the law says nothing about it. -/
  exclusive : ObeysOn oracle Stops Pre Rel "lean_native_rt_is_exclusive_obj" [.ptr 0] (.scalar .i8) fun vs h Q =>
    ∃ v b, vs = [v] ∧ evalPrimOp .isShared [v] h = some (.word .i8 b) ∧ Q (.word .i8 (b ^^^ 1#64)) h
  isScalar : ObeysOn oracle Stops Pre Rel "lean_native_rt_is_scalar" [.ptr 0] (.scalar .i8) fun vs h Q =>
    (∃ n, vs = [.imm n] ∧ Q (.word .i8 1#64) h) ∨ (∃ a, vs = [.ptr a] ∧ h.isLive a = true ∧ Q (.word .i8 0#64) h)
  box : ObeysOn oracle Stops Pre Rel "lean_native_rt_box" [.int .i64] .obj fun vs h Q =>
    ∃ b, vs = [.word .i64 b] ∧ b.toNat < 2 ^ 63 ∧ Q (.imm b.toNat) h
  unbox : ObeysOn oracle Stops Pre Rel "lean_native_rt_unbox" [.ptr 0] (.scalar .i64) fun vs h Q =>
    ∃ n, vs = [.imm n] ∧ Q (.word .i64 (BitVec.ofNat 64 n)) h
  box32 : ObeysOn oracle Stops Pre Rel "lean_native_rt_box_uint32" [.int .i32] .obj fun vs h Q =>
    ∃ v, evalPrimOp (.box .i32) vs h = some v ∧ Q v h
  unbox32 : ObeysOn oracle Stops Pre Rel "lean_native_rt_unbox_uint32" [.ptr 0] (.scalar .i32) fun vs h Q =>
    ∃ v, evalPrimOp (.unbox .i32) vs h = some v ∧ Q v h
  /-- The calls of one allocation, together, do what the LNIR0 allocation does. Lowering also accepts the tag 244, but for
  C an object with this tag is a promise, so `rtCode` refuses it. -/
  ctor : ∀ φ h m (slot? : Option (Val × LLVMVal)) tag objs lvs scs v h', Pre φ h m → tag < 244 →
    objs.length < 256 → scBytes scs < 1024 → (∀ x ∈ scs, (ctorSetScalarShim? x.1).isSome) →
    scAligned (objs.length * 8) (scs.map (·.1)) = true →
    TysO φ (objs.map fun _ => .obj) objs lvs → ValsBelow h.nextAddr objs →
    (∀ s ∈ slot?, ValRel φ s.1 s.2 ∧ ValsBelow h.nextAddr [s.1] ∧ CtorObj h s.1) →
    ctorSem h (slot?.map (·.1)) tag objs scs = some (v, h') → Safe h' →
    Answers oracle Stops (ctorFirst (slot?.map (·.2)) tag objs.length (scBytes scs)).1
        (ctorFirst (slot?.map (·.2)) tag objs.length (scBytes scs)).2 m fun er =>
      ∃ p, er.dst = some (.ptr p) ∧ CallsThen oracle Stops (ctorWrites p lvs scs) er.mem fun m' =>
        ∃ φ', After Rel φ h φ' h' m' ∧ (∀ a, v = .ptr a → a < h'.nextAddr) ∧ ValRel φ' v (.ptr p)

/-- The laws of the C runtime, for all heaps and memories in `Rel`. -/
abbrev RtLaws (oracle : Oracle) (Stops : StopsAt) (Safe : SafeHeap) (Rel : MemRel) := RtLawsOn oracle Stops Safe Rel Rel

/-- What C compares in `ptr_eq` is what LNIR0 compares, if both arguments are live. -/
theorem ptrEq_answer {oracle Stops Safe Pre Rel sig ext φ h m a b} (L : RtLawsOn oracle Stops Safe Pre Rel sig ext) (hR : Pre φ h m)
    (ha : h.isLive a = true) (hb : h.isLive b = true) :
    ((LLVMVal.ptr (BitVec.ofNat 64 (φ a)) = .ptr (BitVec.ofNat 64 (φ b))) ↔ a = b) :=
  ⟨fun e => L.inj φ h m hR a b ha hb (LLVMVal.ptr.inj e), fun e => by rw [e]⟩

/-! ## Runs, and the calls that they make -/

/-- A call of a declared function: its name, its arguments and the memory at the call. -/
abbrev CallAt := GlobalSym × List LLVMVal × ByteMem

/-- The answer of an oracle to a call. -/
def ask (o : Oracle) (c : CallAt) : Option ExtResult := o c.1 c.2.1 c.2.2

/-- `o` answers the calls in `T` as `oracle` does. Nothing is said about other calls. -/
def Agree (oracle o : Oracle) (T : List CallAt) : Prop := ∀ c ∈ T, ask o c = ask oracle c

/-- A run gets its oracle, the call depth that is left, and the number of blocks that it may enter. It returns the calls for which
it asked the oracle, in order, and its result. -/
abbrev Run (α : Type) := Oracle → Nat → Nat → List CallAt × α

/-- For all large fuels the run asks the oracle for exactly the calls `T`, in this order, and ends with `out`. This holds for
every oracle that answers the calls in `T` as `oracle` does. If an oracle agrees on the calls before `c` and has no answer to
`c`, then `c` is the last call that the run asks for, and the run stops. -/
def Makes {α : Type} (oracle : Oracle) (run : Run α) (stop : α) (T : List CallAt) (out : α) : Prop :=
  ∃ K, ∀ o N k, K ≤ N → K ≤ k → (Agree oracle o T → run o N k = (T, out)) ∧
    ∀ T1 c T2, T = T1 ++ c :: T2 → Agree oracle o T1 → ask o c = none → run o N k = (T1 ++ [c], stop)

def Answered (oracle : Oracle) (T : List CallAt) : Prop := ∀ c ∈ T, (ask oracle c).isSome = true

/-- The last call of `T` is the first one without an answer, and the C function does not return from it. -/
def StopsIn (oracle : Oracle) (Stops : StopsAt) (T : List CallAt) : Prop :=
  ∃ T0 c, T = T0 ++ [c] ∧ Answered oracle T0 ∧ ask oracle c = none ∧ Stops c.1 c.2.1 c.2.2

/-- The run has answers to all its calls and ends with a result in `G`, or it stops at its first call without an
answer, and the C function does not return from that call. -/
def Runs {α : Type} (oracle : Oracle) (Stops : StopsAt) (run : Run α) (stop : α) (G : α → Prop) : Prop :=
  ∃ T, (∃ out, Makes oracle run stop T out ∧ Answered oracle T ∧ G out) ∨
    (Makes oracle run stop T stop ∧ StopsIn oracle Stops T)

section Runs
variable {α β : Type} {oracle : Oracle} {Stops : StopsAt}

theorem Agree.refl (o : Oracle) (T : List CallAt) : Agree o o T := fun _ _ => rfl

/-- The same, for the one oracle of the theorems. -/
theorem Runs.result {run : Run α} {stop G} (h : Runs oracle Stops run stop G) :
    ∃ T out, ((Answered oracle T ∧ G out) ∨ (out = stop ∧ StopsIn oracle Stops T)) ∧
      ∃ K, ∀ N k, K ≤ N → K ≤ k → run oracle N k = (T, out) := by
  obtain ⟨T, ⟨out, ⟨K, h⟩, ha, hG⟩ | ⟨⟨K, h⟩, hs⟩⟩ := h
  · exact ⟨T, out, Or.inl ⟨ha, hG⟩, K, fun N k hN hk => (h _ N k hN hk).1 (.refl _ _)⟩
  · exact ⟨T, stop, Or.inr ⟨rfl, hs⟩, K, fun N k hN hk => (h _ N k hN hk).1 (.refl _ _)⟩

theorem Runs.done {run : Run α} {stop G} (out : α) (h : ∀ o N k, 1 ≤ k → run o N k = ([], out)) (hG : G out) :
    Runs oracle Stops run stop G :=
  ⟨[], Or.inl ⟨out, ⟨1, fun o N k _ hk => ⟨fun _ => h o N k hk, fun T1 _ _ e => by cases T1 <;> cases e⟩⟩,
    (fun _ h => by cases h), hG⟩⟩

/-- A run that copies another one, up to `f` and the fuel, and makes the same calls. -/
theorem Runs.map {run : Run α} {run' : Run β} {stop stop' G G'} (f : α → β) (h : Runs oracle Stops run stop G)
    (he : ∀ K, ∃ K', ∀ N k, K' ≤ N → K' ≤ k → ∃ N' k', K ≤ N' ∧ K ≤ k' ∧
      ∀ o, run' o N k = ((run o N' k').1, f (run o N' k').2))
    (hs : f stop = stop') (hG : ∀ out, G out → G' (f out)) : Runs oracle Stops run' stop' G' := by
  have key : ∀ {T out}, Makes oracle run stop T out → Makes oracle run' stop' T (f out) := by
    rintro T out ⟨K, h⟩
    obtain ⟨K', he⟩ := he K
    refine ⟨K', fun o N k hN hk => ?_⟩
    obtain ⟨N', k', hN', hk', e⟩ := he N k hN hk
    obtain ⟨h1, h2⟩ := h o N' k' hN' hk'
    exact ⟨fun ha => by rw [e, h1 ha], fun T1 c T2 ht ha hc => by rw [e, h2 T1 c T2 ht ha hc, hs]⟩
  obtain ⟨T, ⟨out, h, ha, hg⟩ | ⟨h, ht⟩⟩ := h
  · exact ⟨T, Or.inl ⟨f out, key h, ha, hG _ hg⟩⟩
  · exact ⟨T, Or.inr ⟨hs ▸ key h, ht⟩⟩

theorem Runs.mono {run : Run α} {stop} {G G' : α → Prop} (h : Runs oracle Stops run stop G) (hG : ∀ o, G o → G' o) :
    Runs oracle Stops run stop G' :=
  h.map id (fun K => ⟨K, fun N k hN hk => ⟨N, k, hN, hk, fun _ => rfl⟩⟩) rfl hG

/-- The run has one result in `G`, or it stops. -/
theorem Runs.split {run : Run α} {stop G} (h : Runs oracle Stops run stop G) :
    (∃ out, G out ∧ Runs oracle Stops run stop (· = out)) ∨ Runs oracle Stops run stop fun _ => False := by
  obtain ⟨T, ⟨out, h, ha, hg⟩ | h⟩ := h
  · exact Or.inl ⟨out, hg, T, Or.inl ⟨out, h, ha, rfl⟩⟩
  · exact Or.inr ⟨T, Or.inr h⟩

/-- One run and then another. The calls are those of the first run, then those of the second. -/
theorem Runs.bind {run1 : Run α} {run : Run β} {stop1 stop G1 G} (h : Runs oracle Stops run1 stop1 G1)
    (hs : ∀ o N k, 1 ≤ N → 1 ≤ k → (run1 o N k).2 = stop1 → run o N k = ((run1 o N k).1, stop))
    (hk : ∀ out, G1 out → ∃ run2, (∀ o N k, 1 ≤ N → 1 ≤ k → (run1 o N k).2 = out →
        run o N k = ((run1 o N k).1 ++ (run2 o N k).1, (run2 o N k).2)) ∧
      Runs oracle Stops run2 stop G) : Runs oracle Stops run stop G := by
  obtain ⟨T, ⟨out1, ⟨K1, h1⟩, ha, hg⟩ | ⟨⟨K1, h1⟩, ht⟩⟩ := h
  · obtain ⟨run2, he, h2⟩ := hk out1 hg
    have key : ∀ {T' out}, Makes oracle run2 stop T' out → Makes oracle run stop (T ++ T') out := by
      rintro T' out ⟨K2, h2⟩
      refine ⟨K1 + K2 + 1, fun o N k hN hk => ?_⟩
      obtain ⟨a1, a2⟩ := h1 o N k (by omega) (by omega)
      obtain ⟨b1, b2⟩ := h2 o N k (by omega) (by omega)
      have next (hA : Agree oracle o T) : run o N k = (T ++ (run2 o N k).1, (run2 o N k).2) := by
        have e := a1 hA
        rw [he o N k (by omega) (by omega) (by rw [e]), e]
      refine ⟨fun hA => ?_, fun S1 c S2 e hA hc => ?_⟩
      · rw [next fun c hc => hA c (List.mem_append_left _ hc), b1 fun c hc => hA c (List.mem_append_right _ hc)]
      · rcases List.append_eq_append_iff.1 e with ⟨S, rfl, e'⟩ | ⟨S, rfl, e'⟩
        · rw [next fun c hc => hA c (List.mem_append_left _ hc),
            b2 S c S2 e' (fun c hc => hA c (List.mem_append_right _ hc)) hc, List.append_assoc]
        · cases S with
          | nil =>
            simp only [List.append_nil] at next
            rw [next hA, b2 [] c S2 e'.symm (fun _ h => by cases h) hc]; rfl
          | cons d S =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj e'
            have e := a2 S1 _ S rfl hA hc
            rw [hs o N k (by omega) (by omega) (by rw [e]), e]
    obtain ⟨T', ⟨out, h2, ha', hg⟩ | ⟨h2, T0, c, rfl, ha', hc⟩⟩ := h2
    · exact ⟨T ++ T', Or.inl ⟨out, key h2, fun c hc => (List.mem_append.1 hc).elim (ha c) (ha' c), hg⟩⟩
    · exact ⟨T ++ (T0 ++ [c]), Or.inr ⟨key h2, T ++ T0, c, (List.append_assoc ..).symm,
        fun c hc => (List.mem_append.1 hc).elim (ha c) (ha' c), hc⟩⟩
  · refine ⟨T, Or.inr ⟨⟨K1 + 1, fun o N k hN hk => ?_⟩, ht⟩⟩
    obtain ⟨a1, a2⟩ := h1 o N k (by omega) (by omega)
    exact ⟨fun hA => by rw [hs o N k (by omega) (by omega) (by rw [a1 hA]), a1 hA],
      fun S1 c S2 e hA hc => by rw [hs o N k (by omega) (by omega) (by rw [a2 S1 c S2 e hA hc]), a2 S1 c S2 e hA hc]⟩

/-- A run that makes one call. -/
theorem Runs.call {run : Run α} {stop G} {f lvs m} {P : ExtResult → Prop} (hA : Answers oracle Stops f lvs m P)
    (hn : ∀ o N k, 1 ≤ N → o f lvs m = none → run o N k = ([(f, lvs, m)], stop))
    (hs : ∀ er, P er → ∃ out, G out ∧ ∀ o N k, 1 ≤ N → o f lvs m = some er → run o N k = ([(f, lvs, m)], out)) :
    Runs oracle Stops run stop G := by
  have one : ∀ {T1 c T2}, [((f, lvs, m) : CallAt)] = T1 ++ c :: T2 → T1 = [] ∧ c = (f, lvs, m) := by
    intro T1 c T2 e
    cases T1 with
    | nil => cases e; exact ⟨rfl, rfl⟩
    | cons => simp at e
  rcases hA with ⟨er, ho, hp⟩ | ⟨ho, ht⟩
  · obtain ⟨out, hg, h⟩ := hs er hp
    refine ⟨[(f, lvs, m)], Or.inl ⟨out, ⟨1, fun o N k hN _ => ⟨fun ha => ?_, fun T1 c T2 e _ hc => ?_⟩⟩, ?_, hg⟩⟩
    · exact h o N k hN ((ha (f, lvs, m) (by simp)).trans ho)
    · obtain ⟨rfl, rfl⟩ := one e; exact hn o N k hN hc
    · intro c hc; simp only [List.mem_singleton] at hc; subst hc; simp [ask, ho]
  · refine ⟨[(f, lvs, m)], Or.inr ⟨⟨1, fun o N k hN _ => ⟨fun ha => ?_, fun T1 c T2 e _ hc => ?_⟩⟩, [], _, rfl, ?_, ho, ht⟩⟩
    · exact hn o N k hN ((ha (f, lvs, m) (by simp)).trans ho)
    · obtain ⟨rfl, rfl⟩ := one e; exact hn o N k hN hc
    · intro c hc; cases hc

/-- `Makes` fixes the calls and the result: a run has only one trace. Two equal calls count twice, and a run that returns `stop`
without a call has the trace `[]`. -/
theorem Makes.unique {run : Run α} {stop : α} {T T' : List CallAt} {out out' : α} (h : Makes oracle run stop T out)
    (h' : Makes oracle run stop T' out') : T = T' ∧ out = out' := by
  obtain ⟨K, h⟩ := h
  obtain ⟨K', h'⟩ := h'
  have e := (h oracle (K + K') (K + K') (by omega) (by omega)).1 (.refl _ _)
  rw [(h' oracle (K + K') (K + K') (by omega) (by omega)).1 (.refl _ _)] at e
  cases e; exact ⟨rfl, rfl⟩

end Runs

/-- Calls in the module `mod_`, by the call depth that is left. -/
abbrev Calls (mod_ : LLVMModule) (oracle : Oracle) (N : Nat) : RunCall :=
  fun s d c r g a => runCallWith mod_ N s d c r g a oracle

/-! The functions `instrsTrace`, `blockTrace`, `callTrace` and `fnTrace` list the calls for which the evaluator asks the oracle.
They take every state from the evaluator itself (`stepInstrBy`, `execInstrsBy`), so they do not define a second semantics.
`callTrace_complete` and `fnTrace_complete` say that no call is missing on which the result depends. -/

/-- The calls of the oracle during one call. -/
abbrev CallTrace := ExecState → CallingConv → GlobalSym → List LLVMVal → List CallAt

def stepTrace (RT : CallTrace) (σ : ExecState) : LLVMInstr → List CallAt
  | .call _ _ f args cc _ _ _ => RT σ cc f (args.map fun p => evalTypedOperand σ p.1 p.2)
  | _ => []

def instrsTrace (R : RunCall) (RT : CallTrace) (σ : ExecState) : List LLVMInstr → List CallAt
  | [] => []
  | i :: rest => stepTrace RT σ i ++ match stepInstrBy R σ i with
    | .inl _ => []
    | .inr σ' => instrsTrace R RT σ' rest

/-- The label to which a terminator branches in state `σ`. -/
def nextLabel (σ : ExecState) : Terminator → Option BlockLabel
  | .br l | .brNoUnroll l => some l
  | .condBr c t e => match evalOperand σ c with
    | .bits .i1 b => some (if b == 1#1 then t else e)
    | _ => none
  | .switch w op dflt cases => match evalOperand σ op with
    | .bits ws v => if h : ws = w then
        some (((cases.find? fun p => p.1 == (h ▸ v : BitVec w.bits)).map (·.2)).getD dflt) else none
    | _ => none
  | .ret _ | .unreachable => none

def blockTrace (R : RunCall) (RT : CallTrace) (fn : LLVMFn) : Nat → ExecState → LLVMBlock → List CallAt
  | 0, _, _ => []
  | k + 1, σ, b =>
    let σ1 := commitPhis σ (evalPhis σ σ.prevBlock b.phis)
    instrsTrace R RT σ1 b.body ++ match execInstrsBy R σ1 b.body with
      | .inl _ => []
      | .inr σ2 => match (nextLabel σ2 b.term).bind (findBlock fn) with
        | none => []
        | some next => blockTrace R RT fn k { σ2 with prevBlock := some b.label } next

/-- The calls of the oracle during `runCallWith`: a call of a function that the module does not define is one, and a call of a
defined function makes those of its blocks. -/
def callTrace (mod_ : LLVMModule) (oracle : Oracle) : Nat → CallTrace
  | 0, _, _, _, _ => []
  | k + 1, σ, cc, f, lvs =>
    if f == "llvm.trap" || (intrinsicResult f lvs).isSome then [] else
      match mod_.fns.find? (fun g => g.name == f) with
      | none => [(f, lvs, σ.mem)]
      | some fn => if fn.cc != cc then [] else match fn.blocks with
        | [] => []
        | entry :: _ => match bindArgs { mem := σ.mem, globals := σ.globals } fn.params lvs with
          | none => []
          | some σ' => blockTrace (Calls mod_ oracle k) (callTrace mod_ oracle k) fn (k + 1) σ' entry

/-- The calls of the oracle during `execFn`. -/
def fnTrace (mod_ : LLVMModule) (fn : LLVMFn) (args : List LLVMVal) (fuel : Nat) (oracle : Oracle) : List CallAt :=
  match initGlobals mod_ with
  | none => []
  | some (mem, globals) => match fn.blocks with
    | [] => []
    | entry :: _ => match bindArgs { mem := mem, globals := globals } fn.params args with
      | none => []
      | some σ => blockTrace (Calls mod_ oracle fuel) (callTrace mod_ oracle fuel) fn fuel σ entry

section Complete
variable {o o' : Oracle}

theorem Agree.left {T T' : List CallAt} (h : Agree o o' (T ++ T')) : Agree o o' T := fun c hc => h c (List.mem_append_left _ hc)
theorem Agree.right {T T' : List CallAt} (h : Agree o o' (T ++ T')) : Agree o o' T' := fun c hc => h c (List.mem_append_right _ hc)

/-- `R'` and `RT'` do what `R` and `RT` do for each call whose trace has the same answers from `o` and `o'`. -/
def SameCalls (o o' : Oracle) (R R' : RunCall) (RT RT' : CallTrace) : Prop :=
  ∀ σ d cc ty f lvs, Agree o o' (RT σ cc f lvs) → R' σ d cc ty f lvs = R σ d cc ty f lvs ∧ RT' σ cc f lvs = RT σ cc f lvs

variable {R R' : RunCall} {RT RT' : CallTrace}

theorem SameCalls.step (H : SameCalls o o' R R' RT RT') (σ : ExecState) (i : LLVMInstr) (h : Agree o o' (stepTrace RT σ i)) :
    stepInstrBy R' σ i = stepInstrBy R σ i ∧ stepTrace RT' σ i = stepTrace RT σ i := by
  cases i
  case call d ty f args cc _ _ _ => exact H σ d cc ty f _ h
  all_goals exact ⟨rfl, rfl⟩

theorem SameCalls.instrs (H : SameCalls o o' R R' RT RT') : ∀ (is : List LLVMInstr) (σ : ExecState),
    Agree o o' (instrsTrace R RT σ is) →
      execInstrsBy R' σ is = execInstrsBy R σ is ∧ instrsTrace R' RT' σ is = instrsTrace R RT σ is
  | [], _, _ => ⟨rfl, rfl⟩
  | i :: is, σ, h => by
    obtain ⟨h1, h2⟩ := H.step σ i h.left
    replace h := h.right
    simp only [execInstrsBy, instrsTrace, h1, h2]
    cases hs : stepInstrBy R σ i with
    | inl _ => exact ⟨rfl, rfl⟩
    | inr σ1 =>
      rw [hs] at h
      obtain ⟨e1, e2⟩ := H.instrs is σ1 h
      exact ⟨e1, congrArg _ e2⟩

theorem SameCalls.block (H : SameCalls o o' R R' RT RT') (fn : LLVMFn) : ∀ (k : Nat) (σ : ExecState) (b : LLVMBlock),
    Agree o o' (blockTrace R RT fn k σ b) →
      execBlockBy R' fn k σ b = execBlockBy R fn k σ b ∧ blockTrace R' RT' fn k σ b = blockTrace R RT fn k σ b
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, σ, b, h => by
    obtain ⟨h1, h2⟩ := H.instrs b.body _ h.left
    replace h := h.right
    simp only [execBlockBy, blockTrace, h1, h2]
    cases hs : execInstrsBy R (commitPhis σ (evalPhis σ σ.prevBlock b.phis)) b.body with
    | inl out => exact ⟨by cases out <;> rfl, rfl⟩
    | inr σ2 =>
      rw [hs] at h
      dsimp only at h ⊢
      have next (l : BlockLabel) (hl : nextLabel σ2 b.term = some l) (msg : String) :
          (match findBlock fn l with
            | none => CalleeRes.ub msg
            | some n => execBlockBy R' fn k { σ2 with prevBlock := some b.label } n) =
          (match findBlock fn l with
            | none => CalleeRes.ub msg
            | some n => execBlockBy R fn k { σ2 with prevBlock := some b.label } n) := by
        rw [hl] at h
        cases hf : findBlock fn l with
        | none => rfl
        | some n =>
          simp only [Option.bind_some, hf] at h
          exact (H.block fn k _ n h).1
      constructor
      · cases ht : b.term with
        | ret r => cases r <;> rfl
        | unreachable => rfl
        | br l | brNoUnroll l => exact next l (by rw [ht]; rfl) _
        | condBr c l r =>
          dsimp only; split
          · rfl
          · rename_i hc; exact next _ (by rw [ht]; simp only [nextLabel, hc]) _
          · rfl
        | switch w op l cs =>
          dsimp only; split
          · rfl
          · rename_i hc
            split
            · rename_i hw; exact next _ (by rw [ht]; simp only [nextLabel, hc, hw, ↓reduceDIte]) _
            · rfl
          · rfl
      · congr 1
        cases hf : (nextLabel σ2 b.term).bind (findBlock fn) with
        | none => rfl
        | some n =>
          rw [hf] at h
          exact (H.block fn k _ n h).2

/-- **The trace is complete.** If `o'` answers the calls of the trace as `o` does, then a call has the same result and the same trace
with `o'`. So the result depends on the oracle only through the calls in the trace. -/
theorem callTrace_complete (mod_ : LLVMModule) : ∀ N,
    SameCalls o o' (Calls mod_ o N) (Calls mod_ o' N) (callTrace mod_ o N) (callTrace mod_ o' N)
  | 0 => fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
  | N + 1 => fun σ d cc ty f lvs h => by
    have H := callTrace_complete mod_ N
    by_cases ht : (f == "llvm.trap") = true
    · simp [callTrace, Calls, runCallWith, ht]
    cases hi : intrinsicResult f lvs with
    | some v => simp [callTrace, Calls, runCallWith, ht, hi]
    | none =>
      simp only [callTrace, ht, hi, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [Calls, runCallWith, ht, hi, Bool.false_eq_true, ↓reduceIte]
      cases hf : mod_.fns.find? (fun g => g.name == f) with
      | none =>
        rw [hf] at h
        have := h (f, lvs, σ.mem) (by simp)
        simp only [ask] at this
        simp only [this, and_self]
      | some fn =>
        simp only [hf] at h ⊢
        split
        · exact ⟨rfl, rfl⟩
        rename_i hcc
        rw [ite_eq_right hcc] at h
        cases hb : fn.blocks with
        | nil => exact ⟨rfl, rfl⟩
        | cons entry rest =>
          simp only [hb] at h ⊢
          cases ha : bindArgs { mem := σ.mem, globals := σ.globals } fn.params lvs with
          | none => exact ⟨rfl, rfl⟩
          | some σ' =>
            simp only [ha] at h ⊢
            obtain ⟨e1, e2⟩ := H.block fn (N + 1) σ' entry h
            exact ⟨by unfold Calls at e1; rw [e1], e2⟩

/-- The same for `execFn`. -/
theorem fnTrace_complete {mod_ : LLVMModule} {fn : LLVMFn} {args : List LLVMVal} {fuel : Nat}
    (h : Agree o o' (fnTrace mod_ fn args fuel o)) :
    execFn mod_ fn args fuel o' = execFn mod_ fn args fuel o ∧ fnTrace mod_ fn args fuel o' = fnTrace mod_ fn args fuel o := by
  unfold fnTrace at h ⊢
  unfold execFn
  cases hg : initGlobals mod_ with
  | none => exact ⟨rfl, rfl⟩
  | some g =>
    simp only [hg] at h ⊢
    cases hb : fn.blocks with
    | nil => exact ⟨rfl, rfl⟩
    | cons entry rest =>
      simp only [hb] at h ⊢
      cases ha : bindArgs { mem := g.1, globals := g.2 } fn.params args with
      | none => exact ⟨rfl, rfl⟩
      | some σ =>
        simp only [ha] at h ⊢
        obtain ⟨e1, e2⟩ := (callTrace_complete mod_ fuel).block fn fuel σ entry h
        exact ⟨congrArg calleeResToOutcome e1, e2⟩

end Complete

/-- The instructions `ins`, run from `σ`, and the calls that they make. -/
def runInstrs (mod_ : LLVMModule) (σ : ExecState) (ins : List LLVMInstr) : Run (ExecOutcome ⊕ ExecState) := fun o N _ =>
  (instrsTrace (Calls mod_ o N) (callTrace mod_ o N) σ ins, execInstrsBy (Calls mod_ o N) σ ins)

/-- The function `fn`, run from block `b` and state `σ`, and the calls that it makes. -/
def runBlock (mod_ : LLVMModule) (fn : LLVMFn) (σ : ExecState) (b : LLVMBlock) : Run CalleeRes := fun o N k =>
  (blockTrace (Calls mod_ o N) (callTrace mod_ o N) fn k σ b, execBlockBy (Calls mod_ o N) fn k σ b)

/-- The result of a run that stopped at a call without an answer. -/
abbrev stopped : CalleeRes := .ub "unmodeled external call"

/-- The instructions run to one state with `P`, or stop. -/
def Step (mod_ : LLVMModule) (oracle : Oracle) (Stops : StopsAt) (σ : ExecState) (ins : List LLVMInstr)
    (P : ExecState → Prop) : Prop :=
  Runs oracle Stops (runInstrs mod_ σ ins) (.inl (.ub "unmodeled external call")) fun r => ∃ σ', r = .inr σ' ∧ P σ'

variable {mod_ : LLVMModule} {oracle : Oracle} {Stops : StopsAt}

/-- Instructions that run to the same state whatever a call does make no call. -/
theorem instrsTrace_pure {σ' : ExecState} : ∀ {ins : List LLVMInstr} {σ : ExecState}, (∀ R : RunCall, execInstrsBy R σ ins = .inr σ') →
    ∀ R RT, instrsTrace R RT σ ins = []
  | [], _, _, _, _ => rfl
  | i :: ins, σ, h, R, RT => by
    have hc : (∃ d ty f args cc ra aa mt, i = .call d ty f args cc ra aa mt) ∨
        ((∀ R R', stepInstrBy R σ i = stepInstrBy R' σ i) ∧ stepTrace RT σ i = []) := by
      cases i
      case call => exact Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩
      all_goals exact Or.inr ⟨fun _ _ => rfl, rfl⟩
    rcases hc with ⟨d, ty, f, args, cc, ra, aa, mt, rfl⟩ | ⟨hR, ht⟩
    · have := h fun _ _ _ _ _ _ => .inl .outOfFuel
      simp [execInstrsBy, stepInstrBy] at this
    · rw [instrsTrace, ht, List.nil_append]
      cases hs : stepInstrBy R σ i with
      | inl _ => rfl
      | inr σ1 => exact instrsTrace_pure (fun R' => by have := h R'; rwa [execInstrsBy, hR R' R, hs] at this) R RT

theorem Step.pure {σ ins P} (σ' : ExecState) (h : ∀ R : RunCall, execInstrsBy R σ ins = .inr σ') (hP : P σ') :
    Step mod_ oracle Stops σ ins P :=
  Runs.done _ (fun _ _ _ _ => by rw [runInstrs, h, instrsTrace_pure h]) ⟨σ', rfl, hP⟩

theorem Step.mono {σ ins} {P P' : ExecState → Prop} (h : Step mod_ oracle Stops σ ins P) (hP : ∀ σ', P σ' → P' σ') :
    Step mod_ oracle Stops σ ins P' := Runs.mono h fun _ ⟨σ', e, hp⟩ => ⟨σ', e, hP _ hp⟩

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

theorem instrsTrace_append (R : RunCall) (RT : CallTrace) : ∀ (a b : List LLVMInstr) (σ : ExecState),
    instrsTrace R RT σ (a ++ b) = instrsTrace R RT σ a ++ match execInstrsBy R σ a with
      | .inl _ => []
      | .inr σ' => instrsTrace R RT σ' b
  | [], _, _ => rfl
  | i :: a, b, σ => by
    simp only [List.cons_append, execInstrsBy, instrsTrace, List.append_assoc]
    cases stepInstrBy R σ i with
    | inl _ => rfl
    | inr σ1 => simp only [instrsTrace_append R RT a b σ1]

theorem Step.append {σ a b P} (h : Step mod_ oracle Stops σ a fun σ1 => Step mod_ oracle Stops σ1 b P) :
    Step mod_ oracle Stops σ (a ++ b) P := by
  refine Runs.bind h (fun o N k _ _ e => ?_) ?_
  · simp only [runInstrs] at e ⊢; simp only [execInstrsBy_append, instrsTrace_append, e, List.append_nil]
  · rintro _ ⟨σ1, rfl, h⟩
    exact ⟨_, fun o N k _ _ e => by
      simp only [runInstrs] at e ⊢; simp only [execInstrsBy_append, instrsTrace_append, e], h⟩

theorem Step.cons {σ i b P} (h : Step mod_ oracle Stops σ [i] fun σ1 => Step mod_ oracle Stops σ1 b P) :
    Step mod_ oracle Stops σ (i :: b) P := Step.append (a := [i]) h

/-- A call with a destination of a function that the module only declares. -/
theorem call_step {σ : ExecState} {d : RegName} {ty : LLVMType}
    {f : String} {args : List (LLVMType × Operand)} {lvs : List LLVMVal} {P : ExtResult → Prop}
    (hf : f.startsWith "llvm." = false) (hnf : mod_.fns.find? (fun g => g.name == f) = none)
    (hev : args.map (fun p => evalTypedOperand σ p.1 p.2) = lvs)
    (hA : Answers oracle Stops f lvs σ.mem P) (hd : ∀ er, P er → ∃ lv, er.dst = some lv) :
    Step mod_ oracle Stops σ [.call (some d) ty f args] fun σ' =>
      ∃ er lv, P er ∧ er.dst = some lv ∧ σ' = bindReg { σ with mem := er.mem } d lv := by
  obtain ⟨hi1, hi2⟩ := intrinsic_none hf lvs
  subst hev
  refine Runs.call hA (fun o N _ hN ho => ?_) fun er hp => ?_
  · obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp [runInstrs, instrsTrace, stepTrace, callTrace, execInstrsBy, stepInstrBy, runCallWith, hi1, hi2, hnf, ho]
  · obtain ⟨lv, hlv⟩ := hd er hp
    refine ⟨_, ⟨_, rfl, er, lv, hp, hlv, rfl⟩, fun o N _ hN ho => ?_⟩
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp [runInstrs, instrsTrace, stepTrace, callTrace, execInstrsBy, stepInstrBy, runCallWith, hi1, hi2, hnf, ho, hlv]

/-- A call without a destination of a function that the module only declares. -/
theorem call_stepV {σ : ExecState} {ty : LLVMType}
    {f : String} {args : List (LLVMType × Operand)} {lvs : List LLVMVal} {P : ExtResult → Prop}
    (hf : f.startsWith "llvm." = false) (hnf : mod_.fns.find? (fun g => g.name == f) = none)
    (hev : args.map (fun p => evalTypedOperand σ p.1 p.2) = lvs) (hA : Answers oracle Stops f lvs σ.mem P) :
    Step mod_ oracle Stops σ [.call none ty f args] fun σ' =>
      ∃ er, P er ∧ σ' = { σ with mem := er.mem } := by
  obtain ⟨hi1, hi2⟩ := intrinsic_none hf lvs
  subst hev
  refine Runs.call hA (fun o N _ hN ho => ?_) fun er hp => ⟨_, ⟨_, rfl, er, hp, rfl⟩, fun o N _ hN ho => ?_⟩
  all_goals
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp [runInstrs, instrsTrace, stepTrace, callTrace, execInstrsBy, stepInstrBy, runCallWith, hi1, hi2, hnf, ho]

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

/-- What holds of all registers below a later bound holds of those below an earlier one. -/
theorem below_later {P : RegName → Prop} {nt nt' nj nj'} (ht : nt ≤ nt') (hj : nj ≤ nj') (H : ∀ r, RegBelowJ nt' nj' r → P r) :
    ∀ r, RegBelowJ nt nj r → P r := by
  rintro _ (h | ⟨u, p, hu, rfl⟩)
  · exact H _ (Or.inl (h.mono ht))
  · exact H _ (Or.inr ⟨u, p, by omega, rfl⟩)

theorem AgreeBelow.trans {nt nt' nj nj' σ1 σ2 σ3} (h : AgreeBelow nt nj σ1 σ2) (g : AgreeBelow nt' nj' σ2 σ3)
    (ht : nt ≤ nt') (hj : nj ≤ nj') : AgreeBelow nt nj σ1 σ3 :=
  fun r hr => (below_later ht hj g r hr).trans (h r hr)

theorem agree_bind {nt nj σ dst lv} (hd : ∀ r, RegBelowJ nt nj r → dst ≠ r) (m : ByteMem) :
    AgreeBelow nt nj σ (bindReg { σ with mem := m } dst lv) := by
  intro r hr
  have hb : (r == dst) = false := Bool.eq_false_iff.2 (fun h => hd r hr (eq_of_beq h).symm)
  simp [lookupReg, bindReg, List.lookup, hb]

theorem agree_var {nt n nj σ lv} (d : VarId) (h : nt ≤ n) (m : ByteMem) :
    AgreeBelow nt nj σ (bindReg { σ with mem := m } (varReg d n) lv) :=
  agree_bind (below_later h (Nat.le_refl _) fun _ hr => varReg_freshJ hr d) m

theorem agree_tmp {nt n nj σ lv} (h : nt ≤ n) (m : ByteMem) :
    AgreeBelow nt nj σ (bindReg { σ with mem := m } (tmpReg n) lv) :=
  agree_bind (below_later h (Nat.le_refl _) fun _ hr => tmpReg_freshJ hr) m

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
  ⟨⟨hr, Nat.le_refl _, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem Moved.trans {Rel φ h nt nt' nj nj' σ φ1 h1 σ1 φ2 h2 σ2} (a : Moved Rel φ h nt nj σ φ1 h1 σ1)
    (b : Moved Rel φ1 h1 nt' nj' σ1 φ2 h2 σ2) (ht : nt ≤ nt') (hj : nj ≤ nj') : Moved Rel φ h nt nj σ φ2 h2 σ2 :=
  ⟨⟨b.rel, Nat.le_trans a.next b.next, fun x hx => (b.keep x (Nat.lt_of_lt_of_le hx a.next)).trans (a.keep x hx)⟩,
    AgreeBelow.trans a.agree b.agree ht hj⟩

theorem EnvR.moved {Rel φ h nt nt' nj nj' σ φ' h' σ' L env} (hE : EnvR φ h.nextAddr nt nj L env σ)
    (m : Moved Rel φ h nt nj σ φ' h' σ') (ht : nt ≤ nt') (hj : nj ≤ nj') : EnvR φ' h'.nextAddr nt' nj' L env σ' :=
  hE.mono m.keep m.next ht hj m.agree

end LeanNative.Proofs.Lowering.RtSim
