import LeanNative.Proofs.Par.MarkFold

/-! # Reductions over the numbers below a word: from the recognised source to the code

`sumTerm?` returns the loop `l` only if the kernel accepts the source definition and `l.source` as equal; that is a check
in each build, not a theorem. From `l.source` on everything is proved: it has a meaning `g` (`Den`), and the sequential
loop and the finished module with threads compute `g`, for every operation and term. -/

set_option autoImplicit false

namespace ThreadRules
open Lean (Expr mkApp mkConst mkNatLit)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Replace

/-! ## The word expression has the value of the syntax -/

theorem two_pow_mod (k : Nat) : (UInt64.ofNat (2 ^ (k % 64))).toNat = 2 ^ ((UInt64.ofNat k).toNat % 64) := by
  have h : 2 ^ (k % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ (by omega))
  rw [UInt64.toNat_ofNat_of_lt' h, UInt64.toNat_ofNat']
  congr 1; omega

theorem shl_mul (a : UInt64) (k : Nat) : a * UInt64.ofNat (2 ^ (k % 64)) = a <<< UInt64.ofNat k := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_mul, Nat.shiftLeft_eq, two_pow_mod]

theorem shr_div (a : UInt64) (k : Nat) : a / UInt64.ofNat (2 ^ (k % 64)) = a >>> UInt64.ofNat k := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_shiftRight, UInt64.toNat_div, Nat.shiftRight_eq_div_pow, two_pow_mod]

theorem U.exp_eval (n i acc : UInt64) (u : U) : u.exp.eval [.u64 n] i acc = u.val n i acc := by
  induction u with
  | acc | idx | n | lit => rfl
  | bin op a b iha ihb => simp only [U.exp, U.val, Exp.eval, iha, ihb]
  | shl a k ih => simp only [U.exp, U.val, Exp.eval, Op.eval, ih, shl_mul]
  | shr a k ih => simp only [U.exp, U.val, Exp.eval, Op.eval, ih, shr_div]
  | ite c a b t e iha ihb iht ihe =>
    cases c <;> simp only [U.exp, U.val, Exp.eval, Cmp.eval, Cnd.eval, iha, ihb, iht, ihe] <;>
      by_cases h : a.val n i acc = b.val n i acc <;> simp [h]

/-! ## The term of the reduction -/

theorem U.val_free (n i x y : UInt64) (u : U) (h : u.free = true) : u.val n i x = u.val n i y := by
  induction u with
  | acc => cases h
  | idx | n | lit => rfl
  | bin op a b iha ihb =>
    simp only [U.free, Bool.and_eq_true] at h
    simp only [U.val, iha h.1, ihb h.2]
  | shl a k ih | shr a k ih => simp only [U.val, ih h]
  | ite c a b t e iha ihb iht ihe =>
    simp only [U.free, Bool.and_eq_true] at h
    simp only [U.val, iha h.1.1.1, ihb h.1.1.2, iht h.1.2, ihe h.2]

theorem Red.zero_left (o : Red) (a : UInt64) : o.eval 0 a = a := (o.comm 0 a).trans (o.zero_right a)

theorem U.join_val (o : Red) (n i x : UInt64) (a b : U) : (a.join o b).val n i x = o.eval (a.val n i x) (b.val n i x) := by
  unfold U.join; split
  · exact (o.zero_left _).symm
  · cases o <;> first | rfl | simp [U.val, Red.eval, Cnd.eval]

theorem Red.op_eval {o : Red} {op : Op} (h : o.op? = some op) (a b : UInt64) : op.eval a b = o.eval a b := by
  cases o <;> cases h <;> rfl

theorem U.side_val {o : Red} (n i x y : UInt64) {a b e : U} {a' b' : Option U}
    (ha : ∀ {e : U}, a' = some e → a.val n i x = o.eval x (e.val n i y))
    (hb : ∀ {e : U}, b' = some e → b.val n i x = o.eval x (e.val n i y)) (h : U.side o a b a' b' = some e) :
    o.eval (a.val n i x) (b.val n i x) = o.eval x (e.val n i y) := by
  unfold U.side at h
  split at h
  · next f =>
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [U.join_val, ha hs, U.val_free n i x y b f, o.assoc]
  · split at h
    · next f =>
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [U.join_val, hb hs, U.val_free n i x y a f, o.comm, o.assoc]
    · cases h

/-- Both ways to write the larger of two. -/
theorem max_val {c : Cnd} (h : c = .lt ∨ c = .le) (a b : UInt64) : (if c.eval a b then b else a) = Red.max.eval a b := by
  rcases h with rfl | rfl
  · simp [Cnd.eval, Red.eval]
  · simp only [Cnd.eval, Red.eval, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    by_cases h₁ : a.toNat ≤ b.toNat <;> by_cases h₂ : a.toNat < b.toNat <;>
      simp only [h₁, h₂, ite_true, ite_false] <;> first | omega | exact UInt64.toNat_inj.1 (by omega)

/-- One turn joins the term of the reduction, whatever the accumulator is. -/
theorem U.split_val (o : Red) (n i x y : UInt64) (u : U) :
    ∀ {e : U}, u.split o = some e → u.val n i x = o.eval x (e.val n i y) := by
  induction u with
  | acc => intro e h; cases h; exact (o.zero_right _).symm
  | idx | n | lit | shl | shr => intro e h; cases h
  | bin op a b iha ihb =>
    intro e h
    simp only [U.split] at h
    split at h
    · next ho => exact (Red.op_eval ho _ _).trans (U.side_val n i x y iha ihb h)
    · split at h
      · next hs =>
        obtain ⟨rfl, rfl, hb⟩ := hs
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [U.val, Op.eval, iha hs, Red.eval, U.val_free n i x y b hb, UInt64.sub_eq_add_neg, UInt64.add_assoc]
      · cases h
  | ite c a b t e iha ihb iht ihe =>
    intro r h
    simp only [U.split] at h
    split at h
    · next hf =>
      simp only [Bool.and_eq_true] at hf
      simp only [bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨t', ht, e', he, rfl⟩ := h
      simp only [U.val, U.val_free n i x y a hf.1, U.val_free n i x y b hf.2, iht ht, ihe he]
      split <;> rfl
    · split at h
      · next hm =>
        obtain ⟨rfl, hc, rfl, rfl⟩ := hm
        exact (max_val hc _ _).trans (U.side_val n i x y iha ihb h)
      · cases h

/-! ## What the written-back definition means -/

theorem Head.lam (h : Head) : ∃ n t b i, h.expr = .lam n t b i := by
  cases h <;> first | exact ⟨_, _, _, _, rfl⟩ | (rename_i c; cases c <;> exact ⟨_, _, _, _, rfl⟩)

theorem Den.head {Γ : List Value} (h : Head) : Den Γ h.expr h.both.2.1 h.both.2.2 := by
  have c : Constant h.expr h.both.2 := .inr (.inr (.inr (.inr ⟨h, rfl, rfl⟩)))
  obtain ⟨n, t, b, i, e⟩ := h.lam
  rw [e] at c ⊢
  rw [Den]; exact .inl c

/-- The variables of a turn. -/
abbrev turnEnv (n i a : UInt64) : List Value := [⟨_, a⟩, ⟨_, i⟩, ⟨_, n⟩]

theorem lit64_den {Γ : List Value} (k : Nat) : Den Γ (mkApp (mkConst ``UInt64.ofNat) (mkNatLit k)) UInt64 (UInt64.ofNat k) :=
  .app (.prim (by simp [prims])) (.nat k)

theorem opW_den {Γ : List Value} (op : Op) : Den Γ (mkConst ((opW op).const .w64)) (UInt64 → UInt64 → UInt64) op.eval := by
  cases op
  · exact Den.prim (c := ``UInt64.add) (a := UInt64.add) (by simp [prims])
  · exact Den.prim (c := ``UInt64.sub) (a := UInt64.sub) (by simp [prims])
  · exact Den.prim (c := ``UInt64.mul) (a := UInt64.mul) (by simp [prims])
  · exact Den.prim (c := ``UInt64.div) (a := UInt64.div) (by simp [prims])
  · exact Den.prim (c := ``UInt64.mod) (a := UInt64.mod) (by simp [prims])
  · exact Den.prim (c := ``UInt64.land) (a := UInt64.land) (by simp [prims])
  · exact Den.prim (c := ``UInt64.lor) (a := UInt64.lor) (by simp [prims])
  · exact Den.prim (c := ``UInt64.xor) (a := UInt64.xor) (by simp [prims])

theorem ite_den {Γ : List Value} (c : Cnd) :
    Den Γ (Head.ite c).expr (UInt64 → UInt64 → UInt64 → UInt64 → UInt64) (fun a b t e => if c.eval a b then t else e) := by
  cases c <;> refine cast (congrArg (Den Γ _ _) ?_) (Den.head (.ite _)) <;> funext a b t e <;>
    simp [Head.both, Cnd.eval]

theorem iteTurn_den {Γ : List Value} (c : Cnd) :
    Den Γ (Head.iteTurn c).expr (UInt64 → UInt64 → ForInStep UInt64 → ForInStep UInt64 → ForInStep UInt64)
      (fun a b t e => if c.eval a b then t else e) := by
  cases c <;> refine cast (congrArg (Den Γ _ _) ?_) (Den.head (.iteTurn _)) <;> funext a b t e <;>
    simp [Head.both, Cnd.eval]

theorem U.term_den (n i a : UInt64) (u : U) : Den (turnEnv n i a) u.term UInt64 (u.val n i a) := by
  induction u with
  | acc | idx | n => exact .bvar rfl
  | lit k => exact lit64_den k
  | bin op x y ihx ihy => have h := Den.app (.app (opW_den op) ihx) ihy; exact h
  | shl x k ih => have h := Den.app (.app (f := UInt64.shiftLeft) (.prim (c := ``UInt64.shiftLeft) (by simp [prims])) ih) (lit64_den k); exact h
  | shr x k ih => have h := Den.app (.app (f := UInt64.shiftRight) (.prim (c := ``UInt64.shiftRight) (by simp [prims])) ih) (lit64_den k); exact h
  | ite c x y t e ihx ihy iht ihe =>
    have h := Den.app (.app (.app (.app (ite_den c) ihx) ihy) iht) ihe
    exact h

/-- What a turn of a `for` loop stands for. -/
def Turn.val (n i a : UInt64) (t : Turn) : ForInStep UInt64 := .yield (t.u.val n i a)

theorem Turn.term_den (n i a : UInt64) (t : Turn) : Den (turnEnv n i a) t.term (ForInStep UInt64) (t.val n i a) := by
  induction t with
  | yield u => exact .app (f := fun a => ForInStep.yield a) (Den.head .yield) (u.term_den n i a)
  | ite c x y t e iht ihe =>
    have h := Den.app (.app (.app (.app (iteTurn_den c) (x.term_den n i a)) (y.term_den n i a)) iht) ihe
    refine cast (congrArg (Den _ _ _) ?_) h
    simp only [Turn.val, Turn.u, U.val]; split <;> rfl

theorem for_fold (f : UInt64 → UInt64 → UInt64) (m : Nat) (z : UInt64) :
    Id.run (forIn [0:m] z fun i a => pure (ForInStep.yield (f (UInt64.ofNat i) a))) = m.fold (fun i _ a => f (UInt64.ofNat i) a) z := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, Id.run_pure, ← range_fold]
  congr 1
  simp [Std.Legacy.Range.size, List.range_eq_range']

/-- **The written-back definition is the loop over its turn.** -/
theorem Loop.source_den (l : Loop) : ∃ g : UInt64 → UInt64, Den [] l.source _ g ∧
    ∀ n, g n = n.toNat.fold (fun i _ a => l.turn.val n (UInt64.ofNat i) a) 0 := by
  cases l with
  | fold u =>
    exact ⟨_, .lam .u64 fun n => .app (.app (α := UInt64 → UInt64 → UInt64) (β := UInt64 → UInt64) (Den.head .fold)
      (.lam .u64 fun i => .lam .u64 fun a => u.term_den n i a)) (.bvar rfl), fun n => rfl⟩
  | range u =>
    exact ⟨_, .lam .u64 fun n => .app (.app (α := UInt64 → UInt64 → UInt64) (β := UInt64 → UInt64) (Den.head .range)
      (.lam .u64 fun i => .lam .u64 fun a => u.term_den n i a)) (.bvar rfl), fun n => range_fold _ _ _⟩
  | forIn t =>
    exact ⟨_, .lam .u64 fun n => .app (.app (α := UInt64 → UInt64 → ForInStep UInt64) (β := UInt64 → UInt64) (Den.head .forIn)
      (.lam .u64 fun i => .lam .u64 fun a => t.term_den n i a)) (.bvar rfl), fun n => for_fold (fun i a => t.u.val n i a) _ _⟩

/-! ## The loops that the compiler writes -/

/-- The sequential loop over the term is the loop over the turn. -/
theorem sum_value {l : Loop} {o : Red} {e : Exp} (h : l.term? = some (o, e)) (n : UInt64) :
    (seqK (.sum e o)).run [.u64 n] = n.toNat.fold (fun i _ a => l.turn.val n (UInt64.ofNat i) a) 0 := by
  obtain ⟨o', _, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨s, hs, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [seqK_run]
  show Nat.fold _ (fun i _ a => (o.exp .acc s.exp).eval [.u64 n] (UInt64.ofNat (0 + i)) a) 0 = _
  simp only [Red.exp_eval, Exp.eval, U.exp_eval, Nat.zero_add, ← U.split_val o n _ _ _ _ hs]

/-- What `markSum` accepts is a reduction, and its sequential loop computes the meaning of the written-back source. -/
theorem markSum_sound {d d' : Decl} {l : Loop} {p : Plan} (h : markSum d l = some (p, d')) :
    ∃ o e, p = .sum e o ∧ l.term? = some (o, e) ∧ ownE e = true ∧
      d' = { lower d.name (seqK (.sum e o)) with recursive := true } ∧
      ∃ g : UInt64 → UInt64, Den [] l.source _ g ∧ ∀ n, (seqK (.sum e o)).run [.u64 n] = g n := by
  simp only [markSum, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨o, e⟩, he, h⟩ := h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true, Plan.ok] at ok
    obtain ⟨g, h1, h2⟩ := l.source_den
    exact ⟨o, e, rfl, he, ok.2.1, rfl, g, h1, fun n => (sum_value he n).trans (h2 n).symm⟩
  · cases h

open LL LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower in
/-- The finished LLVM module computes the meaning of the written-back source, for every number of threads and whichever
starts are refused. -/
theorem sum_module_source {m : Module} {ll : LLVMModule} {f : String} {l : Loop} {o : Red} {e : Exp} {W minN : Nat}
    (he : l.term? = some (o, e)) (h : threadsOk m ll f (.sum e o) W minN = true) :
    ∃ g : UInt64 → UInt64, Den [] l.source _ g ∧
      ∀ {O : Oracle} (R : Runtime O) {gl : List (GlobalSym × BitVec 64)} {a : BitVec 64} (_ : gl.lookup (startName f) = some a)
        (T : Threads O R.Room rtNames ll gl (startName f) a) (n : UInt64) {μ : ByteMem}
        (_ : LL.Heap μ) (_ : R.Room ((2 + T.cost) * W) μ),
        ∃ μ', μ'.allocs = μ.allocs ∧ LL.Keeps (fun _ => True) μ μ' ∧
          Gives ll O gl w64 f [.bits .i64 n.toBitVec] μ (.bits .i64 (g n).toBitVec) μ' := by
  obtain ⟨g, h1, h2⟩ := l.source_den
  refine ⟨g, h1, fun R _ _ ha T n _ hm hr => ?_⟩
  rw [h2 n, ← sum_value he n]
  exact threads_ok_checked h R ha T n.toBitVec hm hr

end ThreadRules
