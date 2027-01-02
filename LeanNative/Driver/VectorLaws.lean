/-! # The theorems behind `Driver.VectorScalarize`

Pure-kernel `Init`-only laws for scalar replacement (register promotion) of fixed-size `Vector α K` (`1 ≤ K ≤ 16`)
pipelines: `#v[e_0, …, e_{K-1}]`, `v[i]` (`Nat` and `Fin K`), `v.set i x`, `Vector.zipWith`, and constant-bounded
`Nat.fold C` round loops.
Using `@[inline] def slet`, every intermediate scalar element computation is bound once as an unboxed SSA variable
without duplicating or unfolding previous step expressions during kernel typechecking (`Silent.reach? == none`). -/

universe u v w
namespace LeanNative.Driver.VectorLaws

@[macro_inline] def slet {α : Type u} {β : Type v} (val : α) (k : α → β) : β :=
  k val

theorem slet_bind {α : Type u} {β : Type v} (val : α) (f : α → β) :
    f val = slet val f := rfl

theorem slet_congr {α : Type u} {β : Type v} (val : α) (f1 f2 : α → β)
    (hf : ∀ x : α, f1 x = f2 x) :
    slet val f1 = slet val f2 :=
  congrArg (slet val) (funext hf)

theorem slet_push {α : Type u} {σ : Type v} {ρ : Type w}
    (val : α) (rest : α → σ) (ctx : σ → ρ) :
    ctx (slet val rest) = slet val (fun x => ctx (rest x)) := rfl

theorem eval_let_vec {σ : Type u} {ρ : Type v} (v1 v2 : σ) (hv : v1 = v2) (ctx : σ → ρ) :
    (let s := v1; ctx s) = ctx v2 := by
  subst hv; rfl

theorem vec_get_nat {α : Type u} {n : Nat} (xs : List α) (hsz : xs.toArray.size = n)
    (i : Nat) (hi : i < n) (hlen : i < xs.length) :
    (Vector.mk xs.toArray hsz)[i]'hi = xs[i]'hlen := rfl

theorem vec_get_fin {α : Type u} {n : Nat} (xs : List α) (hsz : xs.toArray.size = n)
    (i : Fin n) (hlen : i.1 < xs.length) :
    (Vector.mk xs.toArray hsz)[i] = xs[i.1]'hlen := rfl

theorem vec_set_list {α : Type u} {n : Nat} (xs ys : List α)
    (hsz : xs.toArray.size = n) (hysz : ys.toArray.size = n)
    (i : Nat) (val : α) (hi : i < n) (hset : xs.set i val = ys) :
    (Vector.mk xs.toArray hsz).set i val hi = Vector.mk ys.toArray hysz := by
  subst hset
  apply Vector.ext
  intro j hj
  simp [Vector.set]

theorem vec_set_slet {α : Type u} {n : Nat} (xs : List α)
    (hsz : xs.toArray.size = n) (i : Nat) (val : α) (hi : i < n)
    (mkUpd : α → List α) (hupd : ∀ y : α, xs.set i y = mkUpd y)
    (hupdsz : ∀ y : α, (mkUpd y).toArray.size = n) :
    (Vector.mk xs.toArray hsz).set i val hi =
      slet val (fun y => Vector.mk (mkUpd y).toArray (hupdsz y)) := by
  unfold slet
  exact vec_set_list xs (mkUpd val) hsz (hupdsz val) i val hi (hupd val)

theorem vec_zipWith_list {α : Type u} {β : Type v} {γ : Type w} {n : Nat}
    (op : α → β → γ) (as : List α) (bs : List β) (cs : List γ)
    (ha : as.toArray.size = n) (hb : bs.toArray.size = n) (hc : cs.toArray.size = n)
    (hzip : List.zipWith op as bs = cs) :
    Vector.zipWith op (Vector.mk as.toArray ha) (Vector.mk bs.toArray hb) =
      Vector.mk cs.toArray hc := by
  subst hzip
  apply Vector.ext
  intro j hj
  simp [Vector.zipWith]

theorem fold_peel_front {α : Type u} (k : Nat) (g : Nat → α → α) (s s1 : α) (hs1 : g 0 s = s1) :
    (k + 1).fold (fun i _ a => g i a) s = k.fold (fun i _ a => g (i + 1) a) s1 := by
  subst hs1
  induction k with
  | zero => simp [Nat.fold_succ]
  | succ k ih =>
    rw [Nat.fold_succ (k + 1), ih, Nat.fold_succ k]

theorem fold_zero_eq {α : Type u} (step : (i : Nat) → i < 0 → α → α) (s : α) :
    Nat.fold 0 step s = s := rfl

theorem fold_const_ignore_proof {α : Type u} (n : Nat) (step : (i : Nat) → i < n → α → α)
    (g : Nat → α → α) (s : α) (hstep : ∀ i (hi : i < n) a, step i hi a = g i a) :
    n.fold step s = n.fold (fun i _ a => g i a) s := by
  congr 1; funext i hi a; exact hstep i hi a

end LeanNative.Driver.VectorLaws
