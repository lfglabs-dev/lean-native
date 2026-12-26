import X86Lower.Emit

/-!
# Scaled addresses

`index` replaces the offset `t` of a load or store by `i * 2 ^ k + d` where the code before it has set `t` to that value:
the address of the instruction computes it, and `assign` drops `t` if nothing else reads it. Additions of 0 become moves.
All registers have the same values as before.
-/

namespace X86Lower

open LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

/-- Register `t` is `i * 2 ^ k + d`. -/
structure Fact where
  t : VR
  i : VR
  k : Nat
  d : BitVec 64

/-- What is known of the value of `r`. -/
def look (E : List Fact) (r : VR) : Fact := (E.find? (·.t = r)).getD ⟨r, r, 0, 0⟩

/-- The value of `r` for a register `t` that gets it. -/
def value (E : List Fact) (t : VR) : Rhs VR → Option Fact
  | .opd (.reg a) => some { look E a with t }
  | .bin .add (.reg a) (.imm v) => let f := look E a; some { f with t, d := f.d + v }
  | .bin .shl (.reg a) (.imm c) =>
    let f := look E a
    if f.k + c.toNat ≤ 3 then some ⟨t, f.i, f.k + c.toNat, f.d <<< c.toNat⟩ else none
  | _ => none

/-- What is known after an instruction. -/
def learn (E : List Fact) : Instr VR → List Fact
  | .set t r =>
    let E' := E.filter fun f => f.t ≠ t ∧ f.i ≠ t
    match value E t r with
    | some f => if f.i = t then E' else f :: E'
    | none => E'
  | _ => E

def offset (E : List Fact) : Off VR → Off VR
  | .opd (.reg t) =>
    let f := look E t
    if f.k = 0 ∧ f.d = 0 then .opd (.reg f.i) else if small f.d then .idx f.i f.k f.d else .opd (.reg t)
  | o => o

/-- The same instruction with better operands. -/
def better (E : List Fact) : Instr VR → Instr VR
  | .set t (.bin op a (.imm v)) => if (op = .add ∨ op = .sub) ∧ v = 0 then .set t (.opd a) else .set t (.bin op a (.imm v))
  | .set t (.load w b o) => .set t (.load w b (offset E o))
  | .store w b o a => .store w b (offset E o) a
  | .vset t (.load b o) => .vset t (.load b (offset E o))
  | .vstore b o a => .vstore b (offset E o) a
  | i => i

/-- The code, and what is known after it. -/
def index : Code VR → List Fact → Code VR × List Fact
  | .skip, E => (.skip, E)
  | .ins i, E => (.ins (better E i), learn E i)
  | .seq a b, E => let a := index a E; let b := index b a.2; (.seq a.1 b.1, b.2)
  | .ite c a b, E => (.ite c (index a E).1 (index b E).1, [])
  | .loop p c b, _ => let p := index p []; (.loop p.1 c (index b p.2).1, p.2)

/-! ## The runs stay -/

variable {W : Nat} {rd wr : BitVec 64 → Prop} {s t : MSt W VR} {E : List Fact}

def Fact.Holds (s : MSt W VR) (f : Fact) : Prop := s.x f.t = (s.x f.i <<< f.k) + f.d

theorem look_holds (h : ∀ f ∈ E, f.Holds s) (r : VR) : (look E r).t = r ∧ (look E r).Holds s := by
  unfold look
  cases e : E.find? (·.t = r) with
  | none => exact ⟨rfl, by simp [Fact.Holds]⟩
  | some f => exact ⟨by simpa using List.find?_some e, h f (List.mem_of_find?_eq_some e)⟩

theorem shl_add (x y : BitVec 64) (n : Nat) : (x + y) <<< n = x <<< n + y <<< n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.add_mul, ← Nat.add_mod]

theorem value_holds (h : ∀ f ∈ E, f.Holds s) {t : VR} {r : Rhs VR} {f : Fact} (e : value E t r = some f) :
    f.t = t ∧ r.eval s = (s.x f.i <<< f.k) + f.d := by
  unfold value at e
  split at e
  · rename_i a
    cases e
    obtain ⟨h1, h2⟩ := look_holds h a
    exact ⟨rfl, (congrArg s.x h1).symm.trans (show _ = _ from h2)⟩
  · rename_i a v
    cases e
    obtain ⟨h1, h2⟩ := look_holds h a
    refine ⟨rfl, ?_⟩
    have : s.x a = _ := (congrArg s.x h1).symm.trans (show _ = _ from h2)
    simp only [Rhs.eval, Opd.eval, BinOp.eval, this, BitVec.add_assoc]
  · rename_i a c
    dsimp only at e
    split at e
    · rename_i hc
      cases e
      obtain ⟨h1, h2⟩ := look_holds h a
      refine ⟨rfl, ?_⟩
      have : s.x a = _ := (congrArg s.x h1).symm.trans (show _ = _ from h2)
      simp only [Rhs.eval, Opd.eval, BinOp.eval, this]
      rw [Nat.mod_eq_of_lt (by omega), shl_add, BitVec.shiftLeft_add]
    · cases e
  · cases e

theorem learn_holds (h : ∀ f ∈ E, f.Holds s) (i : Instr VR) : ∀ f ∈ learn E i, f.Holds (i.exec s) := by
  cases i with
  | store | vset | vstore => exact h
  | set t r =>
    have old : ∀ f ∈ E.filter fun f => f.t ≠ t ∧ f.i ≠ t, f.Holds ((Instr.set t r).exec s) := by
      intro f hf
      simp only [List.mem_filter, decide_eq_true_eq] at hf
      simp only [Fact.Holds, Instr.exec, upd_ne _ _ hf.2.1, upd_ne _ _ hf.2.2]
      exact h f hf.1
    simp only [learn]
    split
    · rename_i f e
      split
      · exact old
      · rename_i hi
        obtain ⟨h1, h2⟩ := value_holds h e
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · simp only [Fact.Holds, Instr.exec, h1, upd_same, upd_ne _ _ hi]
          exact h2
        · exact old g hg
    · exact old

theorem offset_eval (h : ∀ f ∈ E, f.Holds s) (o : Off VR) : (offset E o).eval s = o.eval s := by
  unfold offset
  split
  · rename_i t
    obtain ⟨h1, h2⟩ := look_holds h t
    have h2 : s.x t = _ := (congrArg s.x h1).symm.trans (show _ = _ from h2)
    dsimp only
    split
    · rename_i z
      simp only [Off.eval, Opd.eval, h2, z.1, z.2, BitVec.shiftLeft_zero]
      exact (BitVec.add_zero _).symm
    · split
      · exact h2.symm
      · rfl
  · rfl

theorem better_runs (h : ∀ f ∈ E, f.Holds s) {i : Instr VR} (hi : i.Ok rd wr s) :
    (better E i).Ok rd wr s ∧ (better E i).exec s = i.exec s := by
  unfold better
  split
  · split
    · rename_i z
      refine ⟨trivial, ?_⟩
      obtain ⟨rfl | rfl, rfl⟩ := z <;> simp [Instr.exec, Rhs.eval, Opd.eval, BinOp.eval]
    · exact ⟨hi, rfl⟩
  all_goals simp_all [Instr.Ok, Rhs.Ok, VRhs.Ok, Instr.exec, Rhs.eval, VRhs.eval, offset_eval h]

/-- `index` keeps every run. -/
theorem index_runs {c : Code VR} (hr : Runs rd wr c s t) :
    ∀ {E : List Fact}, (∀ f ∈ E, f.Holds s) → Runs rd wr (index c E).1 s t ∧ ∀ f ∈ (index c E).2, f.Holds t := by
  induction hr with
  | skip => exact fun h => ⟨.skip, h⟩
  | ins hi =>
    intro E h
    obtain ⟨h1, h2⟩ := better_runs h hi
    exact ⟨h2 ▸ .ins h1, learn_holds h _⟩
  | seq _ _ i j =>
    intro E h
    obtain ⟨h1, h2⟩ := i h
    obtain ⟨h3, h4⟩ := j h2
    exact ⟨.seq h1 h3, h4⟩
  | iteT hc _ i => exact fun h => ⟨.iteT hc (i h).1, nofun⟩
  | iteF hc _ i => exact fun h => ⟨.iteF hc (i h).1, nofun⟩
  | stop _ hc i =>
    intro E _
    obtain ⟨h1, h2⟩ := i (E := []) nofun
    exact ⟨.stop h1 hc, h2⟩
  | next _ hc _ _ i j l =>
    intro E _
    obtain ⟨h1, h2⟩ := i (E := []) nofun
    obtain ⟨h3, h4⟩ := l (E := []) nofun
    exact ⟨.next h1 hc (j h2).1 h3, h4⟩

end X86Lower
