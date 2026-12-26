import LeanNative.Backend.PushFast
import LeanNative.Proofs.Par.LL.Calc
import LeanNative.Semantics.Wave1Specs

namespace LeanNative.Backend.PushFast

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst ThreadRules.LL

/-! ## The function with the fast path -/

/-- `m` can be read at `p` as a `w`, which is `v`. -/
def Reads (m : ByteMem) (p : BitVec 64) (w : IntWidth) (v : BitVec w.bits) : Prop :=
  accessCheck m p w.byteSize w.byteSize false = none ∧ loadVal m p (.int w) = .bits w v

/-- The memory after a push of `v` to the array at `p` with `n` elements and room for one more. -/
def grow (k : Kind) (m : ByteMem) (p : BitVec 64) (n : BitVec 64) (v : LLVMVal) : ByteMem :=
  storeTypedVal (storeTypedVal m (p + 24 + BitVec.ofNat 64 k.size * n) k.elem v) (p + 8) (.int .i64) (.bits .i64 (n + 1#64))

/-- At `p` is an array: reference count, size and capacity can be read; if it is exclusive and has room, the size and the
next element can be written. -/
structure ArrayAt (k : Kind) (m : ByteMem) (p : BitVec 64) (rc : BitVec 32) (n cap : BitVec 64) : Prop where
  count : Reads m p .i32 rc
  size : Reads m (p + 8) .i64 n
  room : Reads m (p + 16) .i64 cap
  small : rc = 1 → n < cap → n.toNat < 2 ^ 60
  slot : rc = 1 → n < cap → accessCheck m (p + 24 + BitVec.ofNat 64 k.size * n) k.size k.size true = none
  resize : rc = 1 → n < cap → accessCheck m (p + 8) 8 8 true = none

/-- **Assumed of the runtime's push** `k` (`lean_array_push`, `lean_byte_array_push`), and only where it returns at all:
it was given an array, and if this is exclusive and has room, it stores the element, adds one to the size and returns
the same array. -/
def PushOk (O : Oracle) (k : Kind) : Prop :=
  ∀ a v m r, O k.shim [a, v] m = some r → r.dst.isSome ∧ ∃ p rc n cap, a = .ptr p ∧ ArrayAt k m p rc n cap ∧
    (rc = 1 → n < cap → r = ⟨some a, grow k m p n v⟩)

variable {M : LLVMModule} {O : Oracle} {k : Kind}

theorem accessCheck_write {m m' : ByteMem} (h : m'.allocs = m.allocs) (a : BitVec 64) (n al : Nat) (w : Bool) :
    accessCheck m' a n al w = accessCheck m a n al w := by
  cases m; cases m'; cases h; rfl

theorem step_load {rc : RunCall} {st : ExecState} {d q : RegName} {p : BitVec 64} {w : IntWidth} {v : BitVec w.bits}
    (hq : evalOperand st (.reg q) = .ptr p) (h : Reads st.mem p w v) (h0 : (w.byteSize == 0) = false) :
    stepInstrBy rc st (.load d false (.int w) (.reg q) w.byteSize) = .inr (bindReg st d (.bits w v)) := by
  have hb : (LLVMType.int w).byteSize = w.byteSize := rfl
  simp only [stepInstrBy, effectiveAlign, h0, hq, hb, h.1, h.2, Bool.false_eq_true, ite_false]

theorem step_store {rc : RunCall} {st : ExecState} {q x : RegName} {p : BitVec 64} {ty : LLVMType} {al : Nat}
    (hq : evalOperand st (.reg q) = .ptr p) (h : accessCheck st.mem p ty.byteSize al true = none) (h0 : (al == 0) = false) :
    stepInstrBy rc st (.store false ty (.reg x) (.reg q) al) =
      .inr { st with mem := storeTypedVal st.mem p ty (evalOperand st (.reg x)) } := by
  simp only [stepInstrBy, effectiveAlign, h0, hq, h, Bool.false_eq_true, ite_false, evalTypedOperand]

theorem step_field {rc : RunCall} {st : ExecState} {r q : RegName} {p : BitVec 64} {n : Nat} (hn : n < 2 ^ 63)
    (hq : evalOperand st (.reg q) = .ptr p) :
    stepInstrBy rc st (field r q n) = .inr (bindReg st r (.ptr (p + BitVec.ofNat 64 n))) := by
  have hv : (BitVec.ofNat 64 n).toNat = n := ofNat_toNat (by omega)
  refine (step_gepi rc st r hq (v := BitVec.ofNat 64 n) rfl (by omega)).trans ?_
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem step_slot {rc : RunCall} {st : ExecState} {r q i : RegName} {p n : BitVec 64} {ty : LLVMType}
    (hq : evalOperand st (.reg q) = .ptr p) (hi : evalOperand st (.reg i) = .bits .i64 n)
    (hn : n.toNat < 2 ^ 60) : stepInstrBy rc st (.getelementptr r false ty (.reg q) [(.i64, .reg i)]) =
      .inr (bindReg st r (.ptr (p + BitVec.ofNat 64 ty.byteSize * n))) := by
  have hs : bvSigned .i64 n = (n.toNat : Int) := (bvSigned_eq .i64 n).trans (toInt_small (by omega))
  simp only [stepInstrBy, hq, gepResult, List.any_cons, List.any_nil, hi, isPoison, Bool.or_false, Bool.false_eq_true,
    ite_false, List.mapM_cons, List.mapM_nil, ↓reduceDIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    gepOffset, gepIndexSigned, hs, Bool.false_and]
  have e : Int.ofNat p.toNat + Int.ofNat ty.byteSize * (n.toNat : Int) = ((p.toNat + ty.byteSize * n.toNat : Nat) : Int) := by
    simp
  rw [e, ite_eq_right (by omega)]
  have e' : BitVec.ofNat 64 (p.toNat + ty.byteSize * n.toNat) = p + BitVec.ofNat 64 ty.byteSize * n := by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
  simp only [Int.toNat_natCast, e']

/-- What the kinds in `kinds` have in common. -/
structure Good (k : Kind) : Prop where
  bytes : k.elem.byteSize = k.size
  pos : (k.size == 0) = false
  shim : k.shim ∉ intrinsics
  fast : k.fast ∉ intrinsics

theorem good_of_mem (h : k ∈ kinds) : Good k := by
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl, by decide, by decide⟩

/-- The function with the fast path, given an array: it writes if this is exclusive and has room, and else calls the
runtime. -/
theorem fast_run (hk : Good k) (hf : M.fns.find? (fun f => f.name == k.fast) = some (fastFn k)) {st : ExecState}
    {dst : Option RegName} {v : LLVMVal} {p : BitVec 64} {rc : BitVec 32} {n cap : BitVec 64}
    (A : ArrayAt k st.mem p rc n cap) {r : ExtResult}
    (hr : rc = 1 → n < cap → r = ⟨some (.ptr p), grow k st.mem p n v⟩)
    (hs : ¬ (rc = 1 ∧ n < cap) → O k.shim [.ptr p, v] st.mem = some r ∧ r.dst.isSome ∧
      M.fns.find? (fun f => f.name == k.shim) = none) :
    Calls M O st dst (.ptr 0) k.fast [.ptr p, v] (back st dst (.ptr 0) r.dst r.mem) := by
  let s0 : ExecState := bindReg (bindReg { mem := st.mem, globals := st.globals } "a" (.ptr p)) "v" v
  let s1 := bindReg (bindReg s0 "rc" (.bits .i32 rc)) "own" (.bits .i1 (if rc == 1#32 then 1#1 else 0#1))
  have slow : ¬ (rc = 1 ∧ n < cap) → ∀ s : ExecState, s.mem = st.mem → s.globals = st.globals → evalOperand s (.reg "a") = .ptr p →
      evalOperand s (.reg "v") = v → Ends M O (fastFn k) s (slowBlock k) (.returned r.dst r.mem) := by
    intro hn s hm _ ha hv
    obtain ⟨h, hd, hx⟩ := hs hn
    obtain ⟨d, m'⟩ := r
    obtain ⟨d, rfl⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨n1, n2⟩ := intrinsic_none hk.shim [.ptr p, v]
    refine Ends.ret (st' := bindReg { s with mem := m' } "r" d) rfl
      (Steps.call (vs := [.ptr p, v]) (by simp only [List.map_cons, List.map_nil, evalTypedOperand, ha, hv])
        (Calls.ext n1 n2 hx (by rw [hm]; exact h))) fun _ _ => rfl
  refine Calls.fn (fn := fastFn k) hk.fast hf rfl rfl (s := s0) rfl ?_
  refine Ends.cond (st' := s1) (x := if rc == 1#32 then 1#1 else 0#1) (t := "room") (e := "slow")
    (b' := if rc == 1#32 then roomBlock else slowBlock k) rfl
    (Steps.cons (fun _ => step_load (w := .i32) (p := p) rfl A.count rfl) (Steps.one fun _ => rfl)) rfl rfl ?_ ?_
  · cases rc == 1#32 <;> rfl
  cases e1 : rc == 1#32 with
  | false => exact slow (fun h => by rw [h.1] at e1; exact absurd e1 (by decide)) _ rfl rfl rfl rfl
  | true =>
    have e1 : rc = 1 := by simpa using e1
    let s2 := bindReg (bindReg (bindReg (bindReg { s1 with prevBlock := some "entry" } "sizep" (.ptr (p + 8))) "n" (.bits .i64 n))
      "capp" (.ptr (p + 16))) "cap" (.bits .i64 cap)
    let c : BitVec 1 := if n < cap then 1#1 else 0#1
    refine Ends.cond (st' := bindReg s2 "fits" (.bits .i1 c)) (x := c) (t := "fast") (e := "slow")
      (b' := if n < cap then fastBlock k else slowBlock k) rfl
      (Steps.cons (fun _ => step_field (p := p) (by decide) rfl) <|
        Steps.cons (fun _ => step_load (w := .i64) (p := p + 8) rfl A.size rfl) <|
        Steps.cons (fun _ => step_field (p := p) (by decide) rfl) <|
        Steps.cons (fun _ => step_load (w := .i64) (p := p + 16) rfl A.room rfl) <|
        Steps.one fun _ => ?_) rfl rfl ?_ ?_
    · have : icmpEval .ult .i64 n cap = decide (n < cap) := rfl
      show Sum.inr (bindReg s2 "fits" (.bits .i1 (if icmpEval .ult .i64 n cap then 1#1 else 0#1))) = _
      rw [this]; simp only [c, decide_eq_true_eq]; rfl
    · simp only [c]; split <;> rfl
    by_cases e2 : n < cap
    · rw [ite_eq_left e2, hr e1 e2]
      have hb := hk.bytes
      let s3 : ExecState := { bindReg s2 "fits" (.bits .i1 c) with prevBlock := some "room" }
      let q := p + 24 + BitVec.ofNat 64 k.size * n
      let s4 := bindReg (bindReg s3 "data" (.ptr (p + 24))) "slot" (.ptr q)
      let s5 : ExecState := bindReg { s4 with mem := storeTypedVal st.mem q k.elem v } "n1" (.bits .i64 (n + 1#64))
      refine Ends.ret (st' := { s5 with mem := grow k st.mem p n v }) rfl
        (Steps.cons (t := bindReg s3 "data" (.ptr (p + 24))) (fun _ => step_field (p := p) (by decide) rfl) <|
          Steps.cons (t := s4) (fun _ => ?_) <|
          Steps.cons (t := { s4 with mem := storeTypedVal st.mem q k.elem v }) (fun _ => ?_) <|
          Steps.cons (t := s5) (fun _ => rfl) <| Steps.one fun _ => ?_) fun _ _ => rfl
      · exact (step_slot (p := p + 24) (n := n) rfl rfl (A.small e1 e2)).trans (by rw [hb])
      · exact step_store (st := s4) (p := q) rfl (by rw [hb]; exact A.slot e1 e2) hk.pos
      · exact step_store (st := s5) (p := p + 8) rfl
          ((accessCheck_write (writeBytes_allocs _ _ _).1 _ _ _ _).trans (A.resize e1 e2)) rfl
    · rw [ite_eq_right e2]
      exact slow (fun h => e2 h.2) _ rfl rfl rfl rfl

/-- Where the runtime's push returns, the function returns the same and leaves the same memory. -/
theorem fast_calls (hk : Good k) (hO : PushOk O k) (hs : M.fns.find? (fun f => f.name == k.shim) = none)
    (hf : M.fns.find? (fun f => f.name == k.fast) = some (fastFn k)) {st : ExecState} {dst : Option RegName}
    {a v : LLVMVal} {r : ExtResult} (h : O k.shim [a, v] st.mem = some r) :
    Calls M O st dst (.ptr 0) k.fast [a, v] (back st dst (.ptr 0) r.dst r.mem) := by
  obtain ⟨hd, p, rc, n, cap, rfl, A, hr⟩ := hO _ _ _ _ h
  exact fast_run hk hf A hr fun _ => ⟨h, hd, hs⟩

/-! ## The module -/

/-- Not undefined, and not out of fuel. -/
def Fine {α : Type} (x : ExecOutcome ⊕ α) : Prop := x ≠ .inl .outOfFuel ∧ ∀ s, x ≠ .inl (.ub s)

def FineRes (x : CalleeRes) : Prop := x ≠ .outOfFuel ∧ ∀ s, x ≠ .ub s

/-- What `rc` answers without failure, calls in `M'` answer too, given enough fuel; for the pushes `ks` also the
functions with the fast path. -/
structure Sim (rc : RunCall) (M' : LLVMModule) (O : Oracle) (ks : List Kind) : Prop where
  keep : ∀ {st dst cc ty g args}, (∀ k ∈ ks, g ≠ k.fast) → Fine (rc st dst cc ty g args) →
    ∃ F, ∀ f, F ≤ f → runCallWith M' f st dst cc ty g args O = rc st dst cc ty g args
  fast : ∀ {k st dst a v}, k ∈ ks → Fine (rc st dst .ccc (.ptr 0) k.shim [a, v]) →
    ∃ F, ∀ f, F ≤ f → runCallWith M' f st dst .ccc (.ptr 0) k.fast [a, v] O = rc st dst .ccc (.ptr 0) k.shim [a, v]

variable {M' : LLVMModule} {ks : List Kind} {rc : RunCall}

theorem redirect_other {i : LLVMInstr} (h : ∀ dst ty g args cc re ae, i ≠ .call dst ty g args cc re ae) :
    redirect ks i = i := by
  unfold redirect
  split
  · exact (h _ _ _ _ _ _ _ rfl).elim
  · rfl

theorem step_other {i : LLVMInstr} (h : ∀ dst ty g args cc re ae, i ≠ .call dst ty g args cc re ae) (rc rc' : RunCall)
    (st : ExecState) : stepInstrBy rc st i = stepInstrBy rc' st i := by
  cases i <;> first | rfl | exact (h _ _ _ _ _ _ _ rfl).elim

theorem step_sim (S : Sim rc M' O ks) {i : LLVMInstr} (hi : ∀ k ∈ ks, calls k.fast i = false) {st : ExecState}
    (h : Fine (stepInstrBy rc st i)) :
    ∃ F, ∀ f, F ≤ f → stepInstrBy (RC M' O f) st (redirect ks i) = stepInstrBy rc st i := by
  by_cases hc : ∃ dst ty g args cc re ae, i = .call dst ty g args cc re ae
  · obtain ⟨dst, ty, g, args, cc, re, ae, rfl⟩ := hc
    unfold redirect
    cases e : ks.find? (hits · (.call dst ty g args cc re ae)) with
    | none => exact S.keep (fun k hk e => by simpa [calls, e] using hi k hk) h
    | some k =>
      have hh := List.find?_some e
      simp only [hits, Bool.and_eq_true, beq_iff_eq] at hh
      obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, rfl⟩ := hh
      match args, ha with
      | [(_, _), (_, _)], ha =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
        obtain ⟨rfl, rfl⟩ := ha
        exact S.fast (List.mem_of_find?_eq_some e) h
      | [], ha | [_], ha | _ :: _ :: _ :: _, ha => simp at ha
  · have hc : ∀ dst ty g args cc re ae, i ≠ .call dst ty g args cc re ae :=
      fun _ _ _ _ _ _ _ e => hc ⟨_, _, _, _, _, _, _, e⟩
    exact ⟨0, fun _ _ => by rw [redirect_other hc]; exact step_other hc _ _ _⟩

theorem instrs_sim (S : Sim rc M' O ks) {is : List LLVMInstr} (hi : ∀ i ∈ is, ∀ k ∈ ks, calls k.fast i = false)
    {st : ExecState} (h : Fine (execInstrsBy rc st is)) :
    ∃ F, ∀ f, F ≤ f → execInstrsBy (RC M' O f) st (is.map (redirect ks)) = execInstrsBy rc st is := by
  induction is generalizing st with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons i is ih =>
    simp only [execInstrsBy] at h
    have h1 : Fine (stepInstrBy rc st i) := by
      constructor
      · intro e; rw [e] at h; exact h.1 rfl
      · intro s e; rw [e] at h; exact h.2 s rfl
    obtain ⟨F, hF⟩ := step_sim S (hi i List.mem_cons_self) h1
    cases e : stepInstrBy rc st i with
    | inl o => exact ⟨F, fun f hf => by simp only [List.map_cons, execInstrsBy, hF f hf, e]⟩
    | inr st' =>
      rw [e] at h
      obtain ⟨F', hF'⟩ := ih (fun j hj => hi j (List.mem_cons_of_mem _ hj)) h
      exact ⟨max F F', fun f hf => by
        simp only [List.map_cons, execInstrsBy, hF f (by omega), e, hF' f (by omega)]⟩

theorem findBlock_redirect (fn : LLVMFn) (l : BlockLabel) :
    findBlock (redirectFn ks fn) l = (findBlock fn l).map (redirectBlock ks) := by
  simp only [findBlock, redirectFn, List.find?_map]; rfl

/-- No function with a fast path is called from the block. -/
def Quiet (ks : List Kind) (b : LLVMBlock) : Prop := ∀ i ∈ b.body, ∀ k ∈ ks, calls k.fast i = false

theorem block_sim (S : Sim rc M' O ks) {fn : LLVMFn} (hq : ∀ b ∈ fn.blocks, Quiet ks b) {n : Nat} {st : ExecState}
    {b : LLVMBlock} (hb : b ∈ fn.blocks) (h : FineRes (execBlockBy rc fn n st b)) :
    ∃ F, ∀ f j, F ≤ f → F ≤ j →
      execBlockBy (RC M' O f) (redirectFn ks fn) j st (redirectBlock ks b) = execBlockBy rc fn n st b := by
  induction n generalizing st b with
  | zero => exact absurd rfl h.1
  | succ n ih =>
    have next : ∀ {l : BlockLabel} {s : ExecState},
        FineRes (match findBlock fn l with | none => .ub "branch to missing block" | some b => execBlockBy rc fn n s b) →
        ∃ b, findBlock fn l = some b ∧ ∃ F, ∀ f j, F ≤ f → F ≤ j →
          execBlockBy (RC M' O f) (redirectFn ks fn) j s (redirectBlock ks b) = execBlockBy rc fn n s b := by
      intro l s h
      cases e : findBlock fn l with
      | none => rw [e] at h; exact absurd rfl (h.2 _)
      | some b' => rw [e] at h; exact ⟨b', rfl, ih (List.mem_of_find?_eq_some e) h⟩
    have h1 : Fine (execInstrsBy rc (commitPhis st (evalPhis st st.prevBlock b.phis)) b.body) := by
      constructor
      · intro e; simp only [execBlockBy, e] at h; exact h.1 rfl
      · intro s e; simp only [execBlockBy, e] at h; exact h.2 s rfl
    obtain ⟨F, hF⟩ := instrs_sim S (hq b hb) h1
    cases e : execInstrsBy rc (commitPhis st (evalPhis st st.prevBlock b.phis)) b.body with
    | inl o =>
      refine ⟨F + 1, fun f j hf hj => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ g, j = g + 1 := ⟨j - 1, by omega⟩
      have := hF f (by omega)
      simp only [execBlockBy, redirectBlock, this, e]
      cases o <;> rfl
    | inr st' =>
      rw [execBlock_eq e] at h ⊢
      suffices H : ∃ F, ∀ f j, F ≤ f → F ≤ j →
          stepTerm (RC M' O f) (redirectFn ks fn) j b.label b.term st' = stepTerm rc fn n b.label b.term st' by
        obtain ⟨F', H⟩ := H
        refine ⟨max F F' + 1, fun f j hf hj => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ g, j = g + 1 := ⟨j - 1, by omega⟩
        rw [execBlock_eq (st' := st') (blk := redirectBlock ks b) ((hF f (by omega)).trans e)]
        exact H f j (by omega) (by omega)
      generalize b.term = t at h
      cases t with
      | br l | brNoUnroll l =>
        obtain ⟨b', e, F, H⟩ := next h
        exact ⟨F, fun f j hf hj => by simp only [stepTerm, findBlock_redirect, e, Option.map_some, H f j hf hj]⟩
      | condBr c l l' =>
        simp only [stepTerm] at h ⊢
        cases e : evalOperand st' c with
        | bits w x =>
          rw [e] at h
          cases w with
          | i1 =>
            obtain ⟨b', e, F, H⟩ := next h
            exact ⟨F, fun f j hf hj => by simp only [findBlock_redirect, e, Option.map_some, H f j hf hj]⟩
          | _ => exact ⟨0, fun _ _ _ _ => rfl⟩
        | _ => exact ⟨0, fun _ _ _ _ => rfl⟩
      | switch w c l cs =>
        simp only [stepTerm] at h ⊢
        cases e : evalOperand st' c with
        | bits w' x =>
          rw [e] at h
          by_cases hw : w' = w
          · subst hw
            simp only [↓reduceDIte] at h ⊢
            cases e : findBlock fn (((cs.find? (fun pair => pair.fst == x)).map (·.snd)).getD l) with
            | none => rw [e] at h; exact absurd rfl (h.2 _)
            | some b' =>
              rw [e] at h
              obtain ⟨F, H⟩ := ih (List.mem_of_find?_eq_some e) h
              exact ⟨F, fun f j hf hj => by simp only [findBlock_redirect, e, Option.map_some, H f j hf hj]⟩
          · exact ⟨0, fun _ _ _ _ => by simp only [hw, ↓reduceDIte]⟩
        | _ => exact ⟨0, fun _ _ _ _ => rfl⟩
      | ret r =>
        cases r with
        | none => exact ⟨0, fun _ _ _ _ => rfl⟩
        | some r => exact ⟨0, fun _ _ _ _ => rfl⟩
      | unreachable => exact ⟨0, fun _ _ _ _ => rfl⟩

/-- `m` with the calls redirected and the functions added. -/
def withFast (ks : List Kind) (m : LLVMModule) : LLVMModule :=
  { m with fns := m.fns.map (redirectFn ks) ++ ks.map fastFn }

theorem pushFast_eq (m : LLVMModule) : pushFast m = m ∧ used m = [] ∨ pushFast m = withFast (used m) m := by
  unfold pushFast
  cases used m with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons => exact .inr rfl

/-- What `used` checks. -/
structure Free (m : LLVMModule) (k : Kind) : Prop where
  mem : k ∈ kinds
  shim : ∀ f ∈ m.fns, f.name ≠ k.shim
  fast : ∀ f ∈ m.fns, f.name ≠ k.fast
  quiet : ∀ f ∈ m.fns, ∀ b ∈ f.blocks, ∀ i ∈ b.body, calls k.fast i = false

theorem free_of_used {m : LLVMModule} (h : k ∈ used m) : Free m k := by
  simp only [used, free, anyInstr, List.mem_filter, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Bool.not_eq_true',
    List.any_eq_false, Bool.not_eq_true] at h
  obtain ⟨h0, _, ⟨⟨h1, _⟩, _⟩, h2⟩ := h
  exact ⟨h0, fun f hf => (h1 f hf).1, fun f hf => (h1 f hf).2, h2⟩

theorem fast_inj {k k' : Kind} (h : k ∈ kinds) (h' : k' ∈ kinds) (e : k.fast = k'.fast) : k = k' := by
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> first | rfl | exact absurd e (by decide)

section
variable (hF : ∀ k ∈ ks, Free M k)
include hF

omit hF in
theorem find_old {g : GlobalSym} (hg : ∀ k ∈ ks, g ≠ k.fast) : (withFast ks M).fns.find? (fun f => f.name == g) =
    (M.fns.find? (fun f => f.name == g)).map (redirectFn ks) := by
  have h : (ks.map fastFn).find? (fun f => f.name == g) = none := by
    simp only [List.find?_eq_none, List.mem_map]
    rintro _ ⟨k, hk, rfl⟩
    simpa [fastFn] using (hg k hk).symm
  simp only [withFast, List.find?_append, h, Option.or_none, List.find?_map]; rfl

theorem find_fast (hk : k ∈ ks) : (withFast ks M).fns.find? (fun f => f.name == k.fast) = some (fastFn k) := by
  have h : (M.fns.map (redirectFn ks)).find? (fun f => f.name == k.fast) = none := by
    simp only [List.find?_eq_none, List.mem_map]
    rintro _ ⟨f, hf, rfl⟩
    simpa [redirectFn] using (hF k hk).fast f hf
  simp only [withFast, List.find?_append, h, Option.none_or]
  cases e : (ks.map fastFn).find? (fun f => f.name == k.fast) with
  | none => exact absurd (List.find?_eq_none.mp e _ (List.mem_map_of_mem hk)) (by simp [fastFn])
  | some f =>
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    have := List.find?_some e
    rw [fast_inj (hF k' hk').mem (hF k hk).mem (by simpa [fastFn] using this)]

theorem find_shim (hk : k ∈ ks) : M.fns.find? (fun f => f.name == k.shim) = none := by
  simp only [List.find?_eq_none, beq_iff_eq]
  exact (hF k hk).shim

theorem shim_ne (hk : k ∈ ks) : ∀ k' ∈ ks, k.shim ≠ k'.fast := by
  intro k' hk'
  have h := (hF k hk).mem
  have h' := (hF k' hk').mem
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> decide

theorem calls_sim (hO : ∀ k ∈ ks, PushOk O k) (n : Nat) : Sim (RC M O n) (withFast ks M) O ks := by
  induction n with
  | zero =>
    constructor
    · intro st dst cc ty g args hg h
      refine ⟨0, fun f _ => ?_⟩
      cases f with
      | zero => rfl
      | succ f =>
        simp only [RC, runCallWith] at h ⊢
        split
        · rfl
        · rename_i e
          simp only [e, Bool.false_eq_true, ite_false] at h
          cases e : intrinsicResult g args with
          | some v => rfl
          | none => rw [e] at h; exact absurd rfl h.1
    · intro k st dst a v hk h
      obtain ⟨n1, n2⟩ := intrinsic_none (good_of_mem (hF k hk).mem).shim [a, v]
      simp only [RC, runCallWith, n1, n2, Bool.false_eq_true, ite_false] at h
      exact absurd rfl h.1
  | succ n ih =>
    constructor
    · intro st dst cc ty g args hg h
      simp only [RC, runCallWith] at h
      cases e0 : g == "llvm.trap" with
      | true => simp only [e0, ite_true] at h; exact absurd rfl (h.2 _)
      | false =>
      simp only [e0, Bool.false_eq_true, ite_false] at h
      cases e1 : intrinsicResult g args with
      | some v =>
        refine ⟨1, fun f hf => ?_⟩
        obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        simp only [RC, runCallWith, e0, e1, Bool.false_eq_true, ite_false]
      | none =>
      simp only [e1] at h
      cases e2 : M.fns.find? (fun f => f.name == g) with
      | none =>
        refine ⟨1, fun f hf => ?_⟩
        obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        simp only [RC, runCallWith, e0, e1, e2, find_old hg, Option.map_none, Bool.false_eq_true, ite_false]
      | some fn =>
      simp only [e2] at h
      have hm := List.mem_of_find?_eq_some e2
      cases e3 : fn.cc != cc with
      | true => simp only [e3, ite_true] at h; exact absurd rfl (h.2 _)
      | false =>
      simp only [e3, Bool.false_eq_true, ite_false] at h
      cases e4 : fn.blocks with
      | nil => simp only [e4] at h; exact absurd rfl (h.2 _)
      | cons b bs =>
      simp only [e4] at h
      cases e5 : bindArgs { mem := st.mem, globals := st.globals } fn.params args with
      | none => simp only [e5] at h; exact absurd rfl (h.2 _)
      | some s =>
      simp only [e5] at h
      have hb : FineRes (execBlockBy (RC M O n) fn (n + 1) s b) := by
        constructor
        · intro e; rw [e] at h; exact h.1 rfl
        · intro x e; rw [e] at h; exact h.2 _ rfl
      obtain ⟨F, H⟩ := block_sim ih (fun b hb i hi k hk => (hF k hk).quiet fn hm b hb i hi)
        (by rw [e4]; exact List.mem_cons_self) hb
      refine ⟨F + 1, fun f hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have H := H f (f + 1) (by omega) (by omega)
      have e3' : ((redirectFn ks fn).cc != cc) = false := e3
      have e4' : (redirectFn ks fn).blocks = redirectBlock ks b :: bs.map (redirectBlock ks) := by
        simp only [redirectFn, e4, List.map_cons]
      have e5' : bindArgs { mem := st.mem, globals := st.globals } (redirectFn ks fn).params args = some s := e5
      simp only [RC, runCallWith, e0, e1, e2, find_old hg, Option.map_some, e3, e3', e4, e4', e5, e5',
        Bool.false_eq_true, ite_false]
      rw [H]
    · intro k st dst a v hk h
      have hg := good_of_mem (hF k hk).mem
      obtain ⟨n1, n2⟩ := intrinsic_none hg.shim [a, v]
      simp only [RC, runCallWith, n1, n2, find_shim hF hk, Bool.false_eq_true, ite_false] at h ⊢
      cases e : O k.shim [a, v] st.mem with
      | none => rw [e] at h; exact absurd rfl (h.2 _)
      | some r =>
        have hs : (withFast ks M).fns.find? (fun f => f.name == k.shim) = none := by
          rw [find_old (shim_ne hF hk), find_shim hF hk]; rfl
        obtain ⟨F, H⟩ := fast_calls (dst := dst) hg (hO k hk) hs (find_fast hF hk) e
        refine ⟨F, fun f hf => (H f hf).trans ?_⟩
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hO k hk _ _ _ _ e).1
        cases dst with
        | none => rfl
        | some x => simp only [back, hd]

end

/-- **The pass keeps what the module does.** `O` stands for the functions of the runtime. A call that returns in `m`
returns in `pushFast m`, with enough fuel, the same value and the same memory. -/
theorem pushFast_call {m : LLVMModule} (hO : ∀ k ∈ used m, PushOk O k) {n : Nat} {st st' : ExecState}
    {dst : Option RegName} {cc : CallingConv} {ty : LLVMType} {g : GlobalSym} {args : List LLVMVal}
    (hg : ∀ k ∈ used m, g ≠ k.fast) (h : runCallWith m n st dst cc ty g args O = .inr st') :
    ∃ F, ∀ f, F ≤ f → runCallWith (pushFast m) f st dst cc ty g args O = .inr st' := by
  have S := calls_sim (M := m) (ks := used m) (fun _ => free_of_used) hO n
  obtain ⟨F, H⟩ := S.keep (st := st) (dst := dst) (cc := cc) (ty := ty) (args := args) hg
    (by simp only [RC, h]; exact ⟨nofun, nofun⟩)
  simp only [RC, h] at H
  rcases pushFast_eq m with ⟨e, e'⟩ | e
  · refine ⟨F, fun f hf => ?_⟩
    have := H f hf
    rwa [e', show withFast [] m = m by
      have : ∀ i, redirect [] i = i := fun i => by unfold redirect; rfl
      have : ∀ b, redirectBlock [] b = b := fun b => by simp [redirectBlock, funext this]
      have : ∀ f, redirectFn [] f = f := fun f => by simp [redirectFn, funext this]
      simp [withFast, funext this], ← e] at this
  · exact ⟨F, fun f hf => e ▸ H f hf⟩

/-- A module without calls of push stays as it is. -/
theorem pushFast_same {m : LLVMModule} (h : ∀ k ∈ kinds, anyInstr m (hits k) = false) : pushFast m = m := by
  have : used m = [] := by
    simp only [used, List.filter_eq_nil_iff]
    intro k hk; simp [h k hk]
  unfold pushFast; rw [this]

end LeanNative.Backend.PushFast
