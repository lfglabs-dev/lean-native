import Plans.Lane
import Rules.Steps

/-!
# Terms in steps

A part of a term that is used more than once is a step: its result has a register. `chain` is what a list of steps computes, `joinedSteps` the
same as one term, and `stepOn` the statements, for a vector of two slots.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

def chain : List (Term 64 .word) → BitVec 64 → BitVec 64
  | [], x => x
  | p :: ps, x => chain ps (p.den x)

/-- The steps as one term. -/
def joinedSteps : List (Term 64 .word) → Term 64 .word
  | [] => .x
  | p :: ps => (joinedSteps ps).after p

theorem chain_eq (x : BitVec 64) : ∀ ps, chain ps x = (joinedSteps ps).den x
  | [] => rfl
  | p :: ps => by rw [chain, chain_eq _ ps, joinedSteps, Term.after_den]

/-- The steps `ps` on vector variable `x`, one after the other. None: a term has no vector form. -/
def stepOn (cs : List Nat) (x : Nat) : List (Term 64 .word) → Option Stmt
  | [] => some .skip
  | p :: ps => (p.vexp 2 cs (w := .i64) (.var x)).bind fun r => (stepOn cs x ps).map fun t => .seq (.vset 2 .i64 x r) t

/-- `t` differs from `s` only in the variables of `w`. -/
structure Only (w : Var → Prop) (s t : St) : Prop where
  ok : s.ok = true → t.ok = true
  same : ∀ u, ¬ w u → t.vars.get u = s.vars.get u

variable {w w' : Var → Prop} {s t u : St} {inp : Nat → ByteArray} {cs : List Nat}

theorem Only.refl : Only w s s := ⟨id, fun _ _ => rfl⟩
theorem Only.trans (h : Only w s t) (k : Only w t u) : Only w s u := ⟨k.ok ∘ h.ok, fun v hv => (k.same v hv).trans (h.same v hv)⟩
theorem Only.mono (h : Only w s t) (k : ∀ v, w v → w' v) : Only w' s t := ⟨h.ok, fun v hv => h.same v fun e => hv (k v e)⟩
theorem Only.set (v : Var) (a : v.1.Val) (h : w v) : Only w s (s.setVar v a) := ⟨id, fun _ hu => get_setVar_ne _ _ fun e => hu (e ▸ h)⟩

theorem Hoisted.only (h : Hoisted 2 .i64 cs s.vars) (k : Only w s t) (hw : ∀ j, j < cs.length → ¬ w (.vec 2 .i64, first + j)) :
    Hoisted 2 .i64 cs t.vars := fun j u hu =>
  (k.same _ (hw j (List.getElem?_eq_some_iff.1 hu).1)).trans (h j u hu)

abbrev vec (x : Nat) : Var := (.vec 2 .i64, x)

theorem vec_ne {x y : Nat} (h : x ≠ y) : vec x ≠ vec y := fun e => h (congrArg Prod.snd e)

theorem stepOn_exec {x : Nat} (hx : ∀ j, j < cs.length → x ≠ first + j) : ∀ {ps : List (Term 64 .word)} {a : Stmt} {s : St}
    {f : Fin 2 → BitVec 64}, stepOn cs x ps = some a → Hoisted 2 .i64 cs s.vars → s.vars.get (vec x) = Vector.ofFn f →
    Only (· = vec x) s (a.exec inp s) ∧ (a.exec inp s).vars.get (vec x) = Vector.ofFn fun l => chain ps (f l)
  | [], a, s, f, h, _, hv => by cases h; exact ⟨.refl, hv⟩
  | p :: ps, a, s, f, h, hc, hv => by
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    have e : r.eval s.vars = Vector.ofFn fun l => p.den (f l) := p.vexp_eval hc (e := .var x) hv hr
    have o : Only (· = vec x) s ((Stmt.vset 2 .i64 x r).exec inp s) := .set _ _ rfl
    obtain ⟨h1, h2⟩ := stepOn_exec hx (s := (Stmt.vset 2 .i64 x r).exec inp s) (f := fun l => p.den (f l)) ha
      (hc.only o fun j hj => (vec_ne (hx j hj)).symm) ((get_setVar _ _ _).trans e)
    exact ⟨o.trans h1, h2⟩

end Entry
