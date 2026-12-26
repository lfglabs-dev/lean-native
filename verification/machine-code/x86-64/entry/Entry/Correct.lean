import Entry.AnyStart
import Entry.Stub

/-!
# The theorem of an entry

`check_correct`: at every call, the checked bytes return, having first added the numbers of `Plan.moves` to the arguments; with status 1 and the result of the rule if the guard holds and the CPU has the
features of the base version, else with status 0 and the memory as it was.
-/

namespace Entry

open X86 X86.User X86.User.WpEnv X86.Insn Kernels X86Lower LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

/-! ## Caller and result -/

/-- **The only assumption about CPU features and the operating system.** A set bit of the feature word says that every core has
the feature; the bit of AVX-512F says also that the operating system has switched on its state. Clear bits say nothing. -/
structure FeatureWordTrue (h : UserConfig) (w : U64) : Prop where
  cpu : ∀ f, w &&& bit f ≠ 0 → ∀ j, (h.cfg.cpu j).has f = true
  os : w &&& bit .avx512f ≠ 0 → Avx512 h

/-- The kernel runs: the guard holds for the arguments, and the feature word has the features of the base version. -/
def Plan.runs (p : Plan) (xs : List Arg) (g : Table Gpr U64) : Bool :=
  p.guard.holds xs && covers (argOf g p.feature) p.needs

/-- A call of the bytes at `base` with the arguments `xs`, which returns to `ret`. -/
structure Called (p : Plan) (xs : List Arg) (bytes : List Byte) (h : UserConfig) (fp : Footprint) (v : View) (base : Nat)
    (ret : U64) (a : Vec.Registers) (m : Contents) : Prop where
  text : PointsTo v.kernel.space fp m .execute base bytes
  textLow : base + bytes.length < 2 ^ 47
  rip : a.int.rip = Bits.ofNat 64 base
  /-- The arguments are in RDI, RSI, RDX, RCX, R8, R9. -/
  regs : Regs (argOf a.int.gpr) 0 p.base.params xs
  /-- The feature word is in the register after the arguments and the buffer. -/
  feature : FeatureWordTrue h (argOf a.int.gpr p.feature)
  /-- If the kernel runs: each byte array is readable, holds its bytes, and is apart from the output buffer. -/
  data : p.runs xs a.int.gpr = true →
    Args (Input p.base xs a.int.gpr fp v) (Buffer p.base xs a.int.gpr) (argOf a.int.gpr) (flat v m) 0 p.base.params xs
  /-- If the kernel runs: the output buffer of `K.outSize` bytes can be read and written, .. -/
  buffer : p.runs xs a.int.gpr = true → ∀ q, Buffer p.base xs a.int.gpr q → Writable fp v q
  /-- .. has no byte twice, .. -/
  once : p.runs xs a.int.gpr = true → ∀ q q' x, Buffer p.base xs a.int.gpr q →
    v.kernel.space.lookup .write q.toNat = some x → Buffer p.base xs a.int.gpr q' →
      v.kernel.space.lookup .read q'.toNat = some x → q' = q
  /-- .. and is apart from the code and the return address. -/
  textClear : p.runs xs a.int.gpr = true → ∀ i, i < bytes.length → Clear p.base xs a.int.gpr v .execute (base + i)
  slotClear : p.runs xs a.int.gpr = true → ∀ i, i < 8 →
    Clear p.base xs a.int.gpr v .read ((a.int.gpr.get .rsp).toNat + i)
  /-- The return address is on the stack. -/
  slot : PointsTo v.kernel.space fp m .read (a.int.gpr.get .rsp).toNat ret.toBytes
  slotLow : (a.int.gpr.get .rsp).toNat < 2 ^ 47
  slotAligned : (a.int.gpr.get .rsp).toNat % 8 = 0
  retLow : ret.toNat < 2 ^ 47

/-- The state after the return to the caller. -/
structure Returned (p : Plan) (post : Res → Prop) (xs : List Arg) (v : View) (ret : U64) (a : Vec.Registers) (m : Contents)
    (b : Vec.Registers) (m' : Contents) : Prop where
  rip : b.int.rip = ret
  /-- RSP is 8 higher: the return address is gone. -/
  rsp : b.int.gpr.get .rsp = a.int.gpr.get .rsp + 8#64
  /-- RDX is 1 for run and 0 for not run. -/
  status : b.int.gpr.get .rdx = if p.runs xs a.int.gpr then 1 else 0
  /-- Run: a result as `post` says: a value in RAX; or the pointer in RAX and the bytes in the buffer. -/
  run : p.runs xs a.int.gpr = true →
    ∃ r, post r ∧ Result (outPtr p.base a.int.gpr) (b.int.gpr.get .rax) (flat v m') r
  /-- Not run: RAX is 0. -/
  notRun : p.runs xs a.int.gpr = false → b.int.gpr.get .rax = 0
  /-- Each byte that is not in the output buffer is as before; all bytes if not run. -/
  memory : ∀ x, (p.runs xs a.int.gpr = true → ∀ q, Buffer p.base xs a.int.gpr q →
    v.kernel.space.lookup .write q.toNat ≠ some x) → m'.get x = m.get x
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.int.gpr.get g = a.int.gpr.get g
  df : b.int.flags.df = a.int.flags.df
  /-- Bits 128 to 511 of ZMM0 to ZMM15 are as before or 0, so no VZEROUPPER is needed. -/
  upper : ∀ r : VReg, r.toNat < 16 → (b.vec.get r).extractLsb' 128 384 = (a.vec.get r).extractLsb' 128 384 ∨
    (b.vec.get r).extractLsb' 128 384 = 0

/-! ## The feature word -/

theorem bit_ne : ∀ f ∈ table, bit f ≠ 0 := by decide

theorem mask_bit {f : Feature} : ∀ {fs : List Feature}, f ∈ fs → mask fs &&& bit f = bit f
  | g :: fs, h => by
    rw [mask]
    rcases List.mem_cons.1 h with rfl | h
    · ext i; simp only [BitVec.getElem_and, BitVec.getElem_or]; cases (bit f)[i] <;> simp
    · have := mask_bit h
      ext i hi
      have := congrArg (·[i]) this
      simp only [BitVec.getElem_and, BitVec.getElem_or] at this ⊢
      revert this; cases (bit f)[i] <;> simp_all

theorem covers_bit {w : U64} {fs : List Feature} {f : Feature} (h : covers w fs = true) (hf : f ∈ fs)
    (ht : f ∈ table) : w &&& bit f ≠ 0 := by
  have h : w &&& mask fs = mask fs := beq_iff_eq.1 h
  rw [← mask_bit hf, ← BitVec.and_assoc, h, mask_bit hf]
  exact bit_ne f ht

/-! ## Code that ends in the caller -/

variable {C : Ctx} {s t u : St} {P : St → Prop} {is js yes no : Items}

/-- The bytes of the items lie at `off`. Unlike `At` this does not say that the CPU can run them. -/
structure Lies (C : Ctx) (off : Nat) (is : Items) : Prop where
  bytes : ∃ rest, C.code.drop off = is.flatMap (·.bytes) ++ rest
  some : ∀ i ∈ is, i.bytes ≠ []

/-- Every core has the features that the items need. -/
def Able (C : Ctx) (is : Items) : Prop := ∀ i ∈ is, ∀ x ∈ i.need, ∀ j, (C.h.cfg.cpu j).has x = true

theorem Lies.left {off : Nat} (h : Lies C off (is ++ js)) : Lies C off is := by
  obtain ⟨⟨rest, h⟩, hs⟩ := h
  exact ⟨⟨js.flatMap (·.bytes) ++ rest, by rw [h, List.flatMap_append, List.append_assoc]⟩,
    fun i m => hs i (List.mem_append_left _ m)⟩

theorem Lies.right {off : Nat} (h : Lies C off (is ++ js)) : Lies C (off + size is) js := by
  obtain ⟨⟨rest, h⟩, hs⟩ := h
  refine ⟨⟨rest, ?_⟩, fun i m => hs i (List.mem_append_right _ m)⟩
  rw [← List.drop_drop, h, List.flatMap_append, List.append_assoc]
  exact List.drop_left

theorem Lies.at : ∀ {is : Items} {off : Nat}, Lies C off is → Able C is → At C off is
  | [], _, _, _ => trivial
  | i :: is, off, h, ha => by
    have next : Lies C (off + size [i]) is := h.right (is := [i])
    rw [show size [i] = i.bytes.length by simp [size]] at next
    obtain ⟨⟨rest, h⟩, hs⟩ := h
    have hi := hs i (.head _)
    rw [List.flatMap_cons, List.append_assoc] at h
    have len := congrArg List.length h
    rw [List.length_drop, List.length_append] at len
    have pos : 0 < i.bytes.length := List.length_pos_iff.2 hi
    refine ⟨by rw [h, List.take_left], by omega, fun j => ?_, next.at fun k m => ha k (.tail _ m)⟩
    exact decodes_of i.need (List.all_eq_true.2 fun x m => ha i (.head _) x m j) (i.valid.resolve_left hi)

/-- From `s`, the code `is` reaches the end, wherever it lies. -/
def Ends (C : Ctx) (is : Items) (s : St) : Prop := ∀ off, Lies C off is → C.Good s.mem → C.Reach s off

theorem Ends.of_do (h : Do C is s P) (ha : Able C is) (k : ∀ t, P t → Ends C js t) : Ends C (is ++ js) s :=
  fun off hl g => h off (hl.left.at ha) g fun t p gt => k t p _ hl.right gt

theorem able_plain (h : ∀ i ∈ is, i.need = []) : Able C is := fun i m x mx => by rw [h i m] at mx; cases mx

theorem ends_choice {c : Insn.Cond} (ht : c.holds s.flags = true → Ends C no s)
    (hf : c.holds s.flags = false → Ends C yes s) : Ends C (choice c yes no) s := by
  intro off hl g
  have h1 : Lies C off [branch c (size yes)] := hl.left (is := [_])
  have h2 : Lies C (off + (branch c (size yes)).bytes.length) (yes ++ no) := by
    have := hl.right (is := [_])
    rwa [show ∀ i, size [i] = i.bytes.length by intro i; simp [size]] at this
  have a1 := h1.at (able_plain (by simp [branch, plain, enc]))
  have low := a1.2.1
  refine Reach.jcc rfl a1 g (.over (n := size yes) ?_) ?_
  · obtain ⟨⟨rest, e⟩, -⟩ := h2.left
    have := congrArg List.length e
    rw [List.length_drop, List.length_append] at this
    show _ + (branch c (size yes)).bytes.length + size yes ≤ _
    have : (yes.flatMap (·.bytes)).length = size yes := rfl
    omega
  · split
    · rename_i h; exact ht h _ h2.right g
    · rename_i h; exact hf (Bool.eq_false_of_ne_true h) _ h2.left g

/-! ## The stub -/

/-- Equal but for RAX, R10 and the flags without DF. -/
abbrev Near (s t : St) : Prop := Keep [.rax, .r10] [] s t

theorem abi_out (n : Nat) : abi n ∉ [Gpr.rax, .r10] := by unfold abi; split <;> decide

theorem Near.arg (h : Near s t) (n : Nat) : argOf t.gpr n = argOf s.gpr n := h.gpr _ (abi_out n)

theorem need_movI {d : Gpr} {v : U64} : ∀ i ∈ movI d v, i.need = [] := by
  rw [movI]; split <;> simp [plain, enc]

theorem widened_sets {w : IntWidth} (hw : w.bits ≤ 64) {g : Gpr} : Sets C (widened w g) s [.r10] fun t =>
    t.gpr.get .r10 = ((s.gpr.get g).setWidth w.bits).setWidth 64 := by
  have h0 : 0 < w.bits := by cases w <;> decide
  have gen : Sets C [plain (movRR .r10 g), plain (sh .shl .r10 (.imm (BitVec.ofNat 8 (64 - w.bits)))),
      plain (sh .shr .r10 (.imm (BitVec.ofNat 8 (64 - w.bits))))] s [.r10]
      fun t => t.gpr.get .r10 = extend false w.bits (s.gpr.get g) := by
    refine .wr movRR_wr (by simp) fun t _ ht _ => ?_
    refine .wr (sh_wr (by simp)) (by simp) fun u _ hu _ => ?_
    refine .wr1 (sh_wr (by simp)) (by simp) fun v _ hv _ => hv.trans ?_
    have hk : (BitVec.ofNat 8 (64 - w.bits)).toNat % 64 = 64 - w.bits := by
      rw [BitVec.toNat_ofNat]; omega
    rw [hu, ht]
    simp only [count, hk]
    rw [shl_min _ _ (by omega)]
    exact ext_shift false _ _ h0 hw
  cases w with
  | i64 => exact .wr1 movRR_wr (by simp) fun t _ ht _ => ht.trans (by simp [IntWidth.bits])
  | i32 => exact .wr1 mov32_wr (by simp) fun t _ ht _ => ht
  | _ => exact gen

theorem need_widened {w : IntWidth} {g : Gpr} : ∀ i ∈ widened w g, i.need = [] := by
  cases w <;> simp [widened, plain, enc]

theorem compared_sets {v : U64} (op : CmpOp) : Sets C (compared v) s [.rax] fun t =>
    (code op).2.holds t.flags = !op.eval (s.gpr.get .r10) v := by
  rw [compared]
  split
  · refine .fl cmp_fl fun t _ ⟨f0, hf⟩ => .nil ?_
    rw [hf]; exact (code_holds op _ _ f0).2
  · refine (movI_sets v).after (by simp) fun t kt ⟨_, ht⟩ => ?_
    refine .fl cmp_fl fun u _ ⟨f0, hf⟩ => .nil ?_
    rw [hf, ← kt.gpr .r10 (by simp), ← ht]; exact (code_holds op _ _ f0).2

theorem need_compared {v : U64} : ∀ i ∈ compared v, i.need = [] := by
  rw [compared]
  split
  · simp [plain, enc]
  · intro i m
    rcases List.mem_append.1 m with m | m
    · exact need_movI i m
    · simp at m; subst m; rfl

theorem ends_guard {ps : List PTy} {xs : List Arg} (ha : Regs (argOf s.gpr) 0 ps xs) : ∀ {g : Guard},
    g.all (·.ok ps) = true → (Guard.holds g xs = true → ∀ u, Near s u → Ends C yes u) →
      (Guard.holds g xs = false → ∀ u, Near s u → Ends C no u) → ∀ u, Near s u → Ends C (guarded ps yes no g) u
  | [], _, h1, _, u, hu => h1 rfl u hu
  | a :: g, hg, h1, h0, u, hu => by
    simp only [List.all_cons, Bool.and_eq_true] at hg
    obtain ⟨hp, hg⟩ := hg
    simp only [Atom.ok] at hp
    split at hp
    case h_2 => cases hp
    rename_i w q hp'
    have hval := (place_value ha hp').1
    simp only [guarded, Atom.test, hp']
    have hh : Guard.holds (a :: g) xs = (a.op.eval (value xs a.param) a.bound && Guard.holds g xs) := rfl
    refine .of_do (widened_sets (of_decide_eq_true hp)) (able_plain need_widened) fun t ⟨kt, ht⟩ => ?_
    refine .of_do (compared_sets a.op) (able_plain need_compared) fun x ⟨kx, hx⟩ => ?_
    have near : Near s x := (hu.trans (kt.weaken (by simp) (by simp))).trans (kx.weaken (by simp) (by simp))
    rw [ht, show u.gpr.get (abi q) = argOf s.gpr q from hu.arg q, hval] at hx
    refine ends_choice (fun h => ?_) fun h => ?_
    · rw [hx, Bool.not_eq_true'] at h
      exact h0 (by rw [hh, h, Bool.false_and]) x near
    · rw [hx, Bool.not_eq_false'] at h
      rw [hh, h, Bool.true_and] at h1 h0
      exact ends_guard ha hg h1 h0 x near

theorem covers_nil (w : U64) : covers w [] = true := by simp [covers, mask]

theorem ends_featured {fs : List Feature} {n : Nat}
    (h1 : covers (argOf s.gpr n) fs = true → ∀ u, Near s u → Ends C yes u)
    (h0 : covers (argOf s.gpr n) fs = false → ∀ u, Near s u → Ends C no u) (u : St) (hu : Near s u) :
    Ends C (featured (abi n) fs yes no) u := by
  rw [featured]
  split
  · rename_i e
    rw [List.isEmpty_iff.1 e] at h1
    exact h1 (covers_nil _) u hu
  · refine .of_do (is := [_, _, _]) (P := fun t => Keep [.r10] [] u t ∧
      Insn.Cond.notEqual.holds t.flags = !covers (argOf s.gpr n) fs) ?_ (able_plain (by simp [plain, enc])) fun t ⟨kt, ht⟩ => ?_
    · refine Sets.wr movRR_wr (by simp) fun t _ ht _ => ?_
      refine .wr alu_wr (by simp) fun x _ hx _ => ?_
      refine .fl cmp_fl fun y _ ⟨f0, hf⟩ => .nil ?_
      rw [hf, hx, ht, show u.gpr.get (abi n) = argOf s.gpr n from hu.arg n]
      exact (code_holds .eq _ _ f0).2
    · have near : Near s t := hu.trans (kt.weaken (by simp) (by simp))
      refine ends_choice (fun h => ?_) fun h => ?_
      · rw [ht, Bool.not_eq_true'] at h; exact h0 h t near
      · rw [ht, Bool.not_eq_false'] at h; exact h1 h t near

/-! ## The kernels -/

/-- A kernel, from a state in which the argument registers are as at the call. -/
theorem ends_kernel {any : Bool} {k : K} {fs : List Feature} {f : Found} (h : kernel any k fs f = some is) {xs : List Arg}
    {post : Res → Prop} (hb : Meets any k xs post) (hcpu : ∀ x ∈ fs, ∀ j, (C.h.cfg.cpu j).has x = true) (hos : .avx512f ∈ fs → Avx512 C.h)
    {g : Table Gpr U64} (hg : ∀ p, argOf s.gpr p = argOf g p)
    (ha : Args C.rd C.wr (argOf g) (C.flat s.mem) 0 k.params xs)
    (ho : Mach.Span C.wr (outPtr k g) (k.outSize xs).toNat)
    (next : ∀ t r, (∀ b, r = .buf b → b.size = (k.outSize xs).toNat) → post r →
      Result (outPtr k g) (t.gpr.get .rax) (C.flat t.mem) r → Left s t → Ends C js t) :
    Ends C (is ++ js) s := by
  simp only [kernel] at h
  split at h
  case h_2 => cases h
  rename_i c L hasg
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
    Option.some.injEq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hn⟩, hz⟩, hres⟩, hfit⟩, hent⟩, hlen⟩, hkeep⟩, hneed⟩, rfl⟩ := h
  have full : f.keep = true → any = true ∨ fills k = true := fun e => by simpa [e] using hkeep
  have hneed : ∀ x ∈ needs k f, x ∈ fs := fun x m => by simpa using List.all_eq_true.1 hneed x m
  have hitems : items k f = body f.len (abiArgs k) c ++ [retItem] := by simp only [items, hasg]
  obtain ⟨t', hr, r, hsize, hpost, hres'⟩ := comp_meets hk f.zero full hb (fun r hr p e => by
    rw [List.any_eq_false] at hz
    exact hz r hr (by rw [e]; rfl)) ha ho
  obtain ⟨t1, hr, hx, hm1⟩ := optimize_runs false f.level (tidy_runs (fuse_runs (index_runs (E := []) hr nofun).1))
  have hA : f.len.isSome = true → Avx512 C.h := fun e => hos (hneed _ (by
    rw [needs, ite_eq_left e, List.mem_eraseDups]; simp))
  refine .of_do (P := fun t => (∃ T : MSt (width f.len) Nat, Result (outPtr k g) (T.x 0) T.m r ∧
      t.gpr.get .rax = T.x 0 ∧ T.m = C.flat t.mem) ∧ Left s t) ?_ (fun i m x mx => hcpu x (hneed x ?_))
    fun t ⟨⟨T, hT, hax, hTm⟩, hl⟩ => next t r hsize hpost (by rw [hax, ← hTm]; exact hT) hl
  · refine body_do (P := fun T => Result (outPtr k g) (T.x 0) T.m r) hn hA hfit hlen fun T hT hm => ?_
    have ha : Agree f.at L ⟨initX (argOf g), fun _ => 0, C.flat s.mem⟩ T := by
      have hent := List.all_eq_true.1 hent
      refine ⟨fun r hr => ?_, fun r hr => ?_, hm⟩
      · have := hent _ hr
        cases r <;> simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at this
        rename_i p
        show T.x (f.at (.arg p)) = argOf g p
        rw [this.1, hT p this.2, hg]
      · have := hent _ hr
        simp at this
    obtain ⟨T', hT', ha'⟩ := assign_runs hr hasg ha
    refine ⟨T', hT', ?_⟩
    have e := ha'.x .res (by simp)
    rw [hres] at e
    rw [e, ha'.m, hx, hm1]; exact hres'
  · rw [needs, List.mem_eraseDups, hitems]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_append_left _ m, mx⟩)

/-! ## The entry -/

/-- **Correctness of the code after the additions.** If the checker accepts `bytes` for the rule, with any hints, then every run from every call
returns to the caller, on a CPU with or without AVX-512. If the guard holds for the arguments and the feature word has the
features of the base version, the status is 1 and the result is as the rule says; if not, the status is 0 and no byte has changed.
`Vec.Reaches` is about each instruction decoded from memory, all answers to the model's nondeterministic questions, and
restarts after page faults. -/
theorem rest_correct {r : Rule} {f g : Found} {bytes : List Byte} (hc : checkRest r.toPlan f g bytes = true) {xs : List Arg}
    {h : UserConfig} {fp : Footprint} {v : View} {base : Nat} {ret : U64} {a : Vec.Registers} {m : Contents}
    (hs : Called r.toPlan xs bytes h fp v base ret a m) :
    Vec.Reaches h fp v (Returned r.toPlan (r.post xs) xs v ret a m) a m := by
  simp only [checkRest, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨-, hg⟩, htab⟩, htab'⟩, hc⟩ := hc
  split at hc
  case h_2 => cases hc
  rename_i b sv hbod
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hne, hbytes⟩ := hc
  let run := r.runs xs a.int.gpr
  let C : Ctx := {
    h, f := fp, v, base, code := bytes, m0 := m
    rd := fun q => run = true ∧ Input r.base xs a.int.gpr fp v q
    wr := fun q => run = true ∧ Buffer r.base xs a.int.gpr q
    Fin := Returned r.toPlan (r.post xs) xs v ret a m
    text := hs.text
    low := hs.textLow
    textClear := fun p x hp e i hi => hs.textClear hp.1 i hi p x hp.2 e
    once := fun p q x hp e hq e' => hq.elim (fun hq => absurd e' (hq.2.2 p x hp.2 e)) fun hq => hs.once hp.1 p q x hp.2 e hq.2 e'
    user := fun p hp => hp.elim (·.2.1.1) fun hp => (hs.buffer hp.1 p hp.2).1.1
    read := fun p hp => hp.elim (·.2.1.2) fun hp => (hs.buffer hp.1 p hp.2).1.2
    write := fun p hp => (hs.buffer hp.1 p hp.2).2 }
  let s : St := ⟨a.int.gpr, a.int.flags, a.vec, a.mask, m⟩
  have typed := hs.regs.typed
  -- a feature that the word covers
  have able : ∀ {fs : List Feature}, testable fs = true → covers (argOf a.int.gpr r.feature) fs = true →
      (∀ x ∈ fs, ∀ j, (h.cfg.cpu j).has x = true) ∧ (Feature.avx512f ∈ fs → Avx512 h) := by
    intro fs ht hcov
    simp only [testable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
    exact ⟨fun x mx => hs.feature.cpu x (covers_bit hcov mx (ht.1 x mx)), fun mx => hs.feature.os (covers_bit hcov mx (ht.1 _ mx))⟩
  -- the status and the return
  have back : ∀ (t : St) (w : U64), Left s t → w = (if run then 1 else 0) →
      (run = true → ∃ y, r.post xs y ∧ Result (outPtr r.base a.int.gpr) (t.gpr.get .rax) (flat v t.mem) y) →
      (run = false → t.gpr.get .rax = 0) → Ends C (movI .rdx w ++ [retItem]) t := by
    intro t w hl hw h1 h0
    refine .of_do (movI_sets w) (able_plain need_movI) fun u ⟨ku, _, hu⟩ => ?_
    intro off lies gu
    have hsp : u.gpr.get .rsp = a.int.gpr.get .rsp := (ku.gpr _ (by simp)).trans hl.rsp
    refine reach_ret (w := ret) (lies.at (able_plain (by simp [retItem, plain, enc]))) gu ?_
      (by rw [hsp]; exact hs.slotAligned) (by rw [hsp]; exact hs.slotLow) hs.retLow ?_
    · rw [hsp]
      refine hs.slot.congr fun j x within found _ => gu x fun p hp e => ?_
      rw [size_toBytes] at within
      exact hs.slotClear hp.1 j within p x hp.2 e found
    · have get : ∀ g, g ≠ .rsp → (u.gpr.set .rsp (u.gpr.get .rsp + 8#64)).get g = u.gpr.get g := fun g hg => by
        simp [Table.get_set', hg]
      have rax : (u.gpr.set .rsp (u.gpr.get .rsp + 8#64)).get .rax = t.gpr.get .rax :=
        (get _ (by decide)).trans (ku.gpr _ (by simp))
      refine ⟨rfl, ?_, ?_, fun hr => ?_, fun hr => ?_, fun x hx => gu x fun p hp => hx hp.1 p hp.2, fun g mg => ?_,
        ku.df.trans hl.df, fun r hr => ?_⟩
      · show (u.gpr.set .rsp (u.gpr.get .rsp + 8#64)).get .rsp = _
        rw [hsp]; simp [Table.get_set']
      · exact ((get _ (by decide)).trans hu).trans hw
      · show ∃ y, _ ∧ Result _ ((u.gpr.set .rsp (u.gpr.get .rsp + 8#64)).get .rax) (flat v u.mem) y
        rw [rax, ku.mem]; exact h1 hr
      · exact rax.trans (h0 hr)
      · refine ((get g ?_).trans (ku.gpr g ?_)).trans (hl.saved g mg)
        · rintro rfl; exact absurd mg (by decide)
        · intro m; rw [List.mem_singleton.1 m] at mg; exact absurd mg (by decide)
      · show (u.vec.get r).extractLsb' 128 384 = _ ∨ (u.vec.get r).extractLsb' 128 384 = 0
        rw [ku.vec r (by simp)]; exact hl.upper r hr
  have left : ∀ {u : St}, Near s u → Left s u := fun hu =>
    ⟨hu.gpr _ (by decide), fun g mg => hu.gpr g (by simp at mg; rcases mg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
      hu.df, fun r _ => .inl (by rw [hu.vec r (by simp)])⟩
  -- the versions
  have run_ : ∀ {k fs f is}, kernel r.anyStart k fs f = some is → k.params = r.base.params → k.out = r.base.out → run = true →
      Meets r.anyStart k xs (r.post xs) → testable fs = true →
      covers (argOf a.int.gpr r.feature) fs = true → ∀ u, Near s u → Ends C (ran is) u := by
    intro k fs f is hk e1 e2 hrun hib ht hcov u hu
    have ho : k.outSize xs = r.base.outSize xs := by simp only [K.outSize, e1, e2]
    have hp : outPtr k a.int.gpr = outPtr r.base a.int.gpr := by simp only [outPtr, e1]
    obtain ⟨hcpu, hos⟩ := able ht hcov
    refine ends_kernel (g := a.int.gpr) hk hib hcpu hos hu.arg ?_ (fun i hi => ⟨hrun, i, ho ▸ hi, by rw [hp]⟩)
      fun t y hsize hpost hT hl => back t 1 ?_ (by rw [hrun]; rfl) (fun _ => ?_) fun e => absurd (hrun.symm.trans e) (by decide)
    · rw [e1, hu.mem]
      have := args_imp (rd' := C.rd) (hs.data hrun) (m' := C.flat m) (fun _ h _ => ⟨hrun, h⟩)
        fun p hp => C.flat_in (.inl ⟨hrun, hp⟩)
      have ewr : C.wr = Buffer r.base xs a.int.gpr := funext fun q => propext ⟨And.right, fun h => ⟨hrun, h⟩⟩
      rw [ewr]; exact this
    · have hn := left hu
      exact ⟨hl.rsp.trans hn.rsp, fun g mg => (hl.saved g mg).trans (hn.saved g mg), hl.df.trans hn.df, fun r hr => by
        rw [← show (u.vec.get r) = s.vec.get r from hu.vec r (by simp)]; exact hl.upper r hr⟩
    · rw [hp] at hT
      refine ⟨y, hpost, ?_⟩
      cases y with
      | word w e => exact hT
      | buf o =>
        refine ⟨hT.1, fun i hi => ?_⟩
        refine (C.flat_in (.inr ⟨hrun, i, ?_, rfl⟩)).symm.trans (hT.2 i hi)
        rw [← ho, ← hsize o rfl]; exact hi
  have refused : run = false → ∀ u, Near s u → Ends C refuse u := by
    intro hrun u hu
    refine .of_do (movI_sets 0) (able_plain need_movI) fun t ⟨kt, _, ht⟩ => ?_
    exact back t 0 (left (hu.trans (kt.weaken (by simp) (by simp)))) (by rw [hrun]; rfl)
      (fun e => absurd (hrun.symm.trans e) (by decide)) fun _ => ht
  have all : ∀ u, Near s u → Ends C (r.whole b sv) u := by
    refine ends_guard hs.regs hg (fun hgd => ends_featured (fun hcov => ?_) fun hcov => refused ?_) fun hgd => refused ?_
    · have hrun : run = true := by show (_ && _) = true; rw [hgd, Bool.true_and]; exact hcov
      have hbod' : kernel r.anyStart r.base r.needs f = some b ∧ ∀ c fs, sv = some (c, fs) → ∃ k, r.fast = some (k, fs) ∧
          kernel r.anyStart k fs g = some c := by
        simp only [Plan.bodies] at hbod
        split at hbod
        · cases hbod; exact ⟨by assumption, nofun⟩
        · rename_i b' k fs hb' hk
          simp only [Option.map_eq_some_iff] at hbod
          obtain ⟨c, hc, hbod⟩ := hbod
          cases hbod
          exact ⟨hb', fun _ _ e => by cases e; exact ⟨k, hk, hc⟩⟩
        · cases hbod
      have plain := run_ hbod'.1 rfl rfl hrun (r.meets typed hgd) htab hcov
      cases sv with
      | none => exact plain
      | some c =>
        obtain ⟨c, fs⟩ := c
        obtain ⟨k, hk, hc⟩ := hbod'.2 c fs rfl
        obtain ⟨e1, e2, e3⟩ := r.same k fs hk
        rw [hk] at htab'
        exact ends_featured (fun hcov' => run_ hc e1 e2 hrun (e3 typed hgd) htab' hcov') fun _ => plain
    · show (_ && _) = false
      rw [hgd, Bool.true_and]; exact hcov
    · show (_ && _) = false
      rw [hgd, Bool.false_and]
  have start : C.Reach s 0 := by
    refine all s (.refl s) 0 ⟨⟨[], ?_⟩, fun i m => ?_⟩ fun _ _ => rfl
    · rw [hbytes, List.append_nil]; rfl
    · simpa using List.all_eq_true.1 hne i m
  have e : s.at (Bits.ofNat 64 (C.base + 0)) = a := by
    show (⟨⟨a.int.gpr, Bits.ofNat 64 base, a.int.flags⟩, a.vec, a.mask⟩ : Vec.Registers) = a
    rw [← hs.rip]
  rw [Ctx.Reach, e] at start
  exact start

/-! ## The additions -/

/-- The general registers after the additions. -/
def movedGpr : List (Nat × U64) → Table Gpr U64 → Table Gpr U64
  | [], g => g
  | m :: ms, g => movedGpr ms (g.set (abi m.1) (g.get (abi m.1) + m.2))

/-- The registers as the kernel sees them: with the additions to the arguments. -/
def Plan.moved (p : Plan) (a : Vec.Registers) : Vec.Registers :=
  { a with int := { a.int with gpr := movedGpr p.moves a.int.gpr } }

theorem movedGpr_other {r : Gpr} (hr : ∀ n, r ≠ abi n) : ∀ (ms : List (Nat × U64)) (g : Table Gpr U64),
    (movedGpr ms g).get r = g.get r
  | [], _ => rfl
  | m :: ms, g => (movedGpr_other hr ms _).trans (by rw [Table.get_set', ite_eq_right (hr _)])

theorem not_abi {r : Gpr} (h : r ∈ [Gpr.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15]) (n : Nat) : r ≠ abi n := by
  rintro rfl; revert h; unfold abi; split <;> decide

/-- A register that is not an argument can be written before or after the additions. -/
theorem movedGpr_set {r : Gpr} (hr : ∀ n, r ≠ abi n) (x : U64) : ∀ (ms : List (Nat × U64)) (g : Table Gpr U64),
    movedGpr ms (g.set r x) = (movedGpr ms g).set r x
  | [], _ => rfl
  | m :: ms, g => by
    rw [movedGpr, movedGpr, ← movedGpr_set hr x ms]
    refine congrArg _ (Table.ext _ _ fun q => ?_)
    have := hr m.1
    simp only [Table.get_set']
    split <;> split <;> simp_all

/-- The additions, step by step. -/
theorem adds_do : ∀ (ms : List (Nat × U64)) (s : St), Do C (adds ms) s fun t =>
    t.gpr = movedGpr ms s.gpr ∧ t.flags.df = s.flags.df ∧ t.vec = s.vec ∧ t.mem = s.mem
  | [], _ => .nil ⟨rfl, rfl, rfl, rfl⟩
  | m :: ms, s => by
    refine .cons (P := fun t => (Keep [abi m.1] [] s t) ∧ t.gpr.get (abi m.1) = _ ∧ _) alu_wr.ex fun t ⟨kt, ht, _⟩ => ?_
    have e : t.gpr = s.gpr.set (abi m.1) (s.gpr.get (abi m.1) + m.2) := Table.ext _ _ fun q => by
      rw [Table.get_set']
      split
      · next h => rw [h]; exact ht
      · next h => exact kt.gpr q (by simpa using h)
    refine (adds_do ms t).mono fun u ⟨h1, h2, h3, h4⟩ => ⟨?_, h2.trans kt.df, h3.trans ?_, h4.trans kt.mem⟩
    · rw [h1, e]; rfl
    · exact Table.ext _ _ fun q => kt.vec q (by simp)

/-- **Correctness of an entry.** If the checker accepts `bytes` for the rule, with any hints, then every run from every call
returns to the caller, on a CPU with or without AVX-512. `r.moved a` are the registers of the call with the additions of the rule
to the arguments; what the caller does and what it gets is said about these. If the guard holds for the arguments and the feature
word has the features of the base version, the status is 1 and the result is as the rule says; if not, the status is 0 and no
byte has changed. -/
theorem check_correct {r : Rule} {f g : Found} {bytes : List Byte} (hc : check r.toPlan f g bytes = true) {xs : List Arg}
    {h : UserConfig} {fp : Footprint} {v : View} {base : Nat} {ret : U64} {a : Vec.Registers} {m : Contents}
    (hs : Called r.toPlan xs bytes h fp v base ret (r.moved a) m) :
    Vec.Reaches h fp v (Returned r.toPlan (r.post xs) xs v ret (r.moved a) m) a m := by
  obtain ⟨hm, rest, rfl, hr⟩ := check_split hc
  let first := (adds r.moves).flatMap (·.bytes)
  let C : Ctx := {
    h, f := fp, v, base, code := first ++ rest, m0 := m
    rd := fun _ => False
    wr := fun _ => False
    Fin := Returned r.toPlan (r.post xs) xs v ret (r.moved a) m
    text := hs.text
    low := hs.textLow
    textClear := fun _ _ hp => hp.elim
    once := fun _ _ _ hp => hp.elim
    user := fun _ hp => hp.elim False.elim False.elim
    read := fun _ hp => hp.elim False.elim False.elim
    write := fun _ hp => hp.elim }
  let s : St := ⟨a.int.gpr, a.int.flags, a.vec, a.mask, m⟩
  have some : ∀ i ∈ adds r.moves, i.bytes ≠ [] := fun i hi => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    have := List.all_eq_true.1 hm x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
    exact this.2
  have lies : Lies C 0 (adds r.moves) := ⟨⟨rest, rfl⟩, some⟩
  have low : base + first.length + rest.length < 2 ^ 47 := by
    rw [Nat.add_assoc, ← List.length_append]; exact hs.textLow
  have start : C.Reach s 0 := by
    refine adds_do r.moves s 0 (lies.at (able_plain fun i hi => ?_)) (fun _ _ => rfl) fun t ⟨h1, h2, h3, h4⟩ _ => ?_
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hi; rfl
    · let b : Vec.Registers := t.at (Bits.ofNat 64 (base + (0 + size (adds r.moves))))
      have eg : b.int.gpr = (r.moved a).int.gpr := h1
      have em : t.mem = m := h4
      show Vec.Reaches h fp v _ b t.mem
      rw [em]
      refine (rest_correct (r := r) (xs := xs) (base := base + first.length) (ret := ret) hr ?_).trans fun c m' q => .done ?_
      · refine ⟨?_, low, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs.retLow⟩
        · have := hs.text.drop first.length
          rwa [List.drop_left] at this
        · show Bits.ofNat 64 (base + (0 + size (adds r.moves))) = _
          rw [Nat.zero_add]; rfl
        all_goals rw [eg]
        · exact hs.regs
        · exact hs.feature
        · exact hs.data
        · exact hs.buffer
        · exact hs.once
        · intro e i hi
          have := hs.textClear e (first.length + i) (by rw [List.length_append]; exact Nat.add_lt_add_left hi _)
          rwa [← Nat.add_assoc] at this
        · exact hs.slotClear
        · exact hs.slot
        · exact hs.slotLow
        · exact hs.slotAligned
      · obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := q
        rw [eg] at q2 q3 q4 q5 q6 q7
        exact ⟨q1, q2, q3, q4, q5, q6, q7, q8.trans h2, by rw [show b.vec = a.vec from h3] at q9; exact q9⟩
  have e : s.at (Bits.ofNat 64 (C.base + 0)) = a := by
    show (⟨⟨a.int.gpr, Bits.ofNat 64 base, a.int.flags⟩, a.vec, a.mask⟩ : Vec.Registers) = a
    rw [← show a.int.rip = _ from hs.rip]
  rw [Ctx.Reach, e] at start
  exact start

end Entry
