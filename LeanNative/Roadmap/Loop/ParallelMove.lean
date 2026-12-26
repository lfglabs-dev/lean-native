/-!
# A checker for parallel moves and for the edges of a flow graph

Self-contained: Lean core only. A register allocator that lets a value change its place needs moves between
places: on the edges of the flow graph, and before calls. They happen "at once", but a machine does them one
after the other. How the order is found is not trusted; `check` accepts or refuses the result.

* `check_sound`: accepted code gives every destination the value that its source had *before* the moves, and
  keeps all other places, except those named as clobbered.
* `check_complete`: code of moves and swaps that is right for all values is accepted. Nothing is refused
  because of its order, its cycles or its temporaries.
* `edge_sound`, `graph_sound`: if all edges of a graph pass, a run of the source program gives a run of the
  target program, and all live variables are in their places.

A place (`L`) is a register or a stack slot. That two places do not overlap is no assumption of the checker: it
is part of the law `Machine.law`, to be proved for each machine.
-/

namespace ParMove

/-! ## Code -/

/-- Where a value comes from: a place, or an expression to compute (a constant, an address). -/
inductive Src (L E : Type) where
  | loc (l : L)
  | comp (e : E)
  deriving DecidableEq, Repr

inductive Op (L E : Type) where
  | move (d s : L)
  | swap (a b : L)
  | comp (d : L) (e : E)
  deriving DecidableEq, Repr

variable {L E V : Type} [DecidableEq L]

def upd (f : L → V) (a : L) (v : V) : L → V := fun l => if l = a then v else f l

@[simp] theorem upd_same (f : L → V) (a : L) (v : V) : upd f a v a = v := by simp [upd]

theorem upd_ne (f : L → V) {a l : L} (v : V) (h : l ≠ a) : upd f a v l = f l := by simp [upd, h]

/-- What one operation does to the contents of the places. -/
def Op.run (eval : E → (L → V) → V) : Op L E → (L → V) → L → V
  | .move d s, f => upd f d (f s)
  | .swap a b, f => upd (upd f a (f b)) b (f a)
  | .comp d e, f => upd f d (eval e f)

def Src.eval (eval : E → (L → V) → V) (f : L → V) : Src L E → V
  | .loc l => f l
  | .comp e => eval e f

def Op.writes : Op L E → List L
  | .move d _ | .comp d _ => [d]
  | .swap a b => [a, b]

/-! ## The checker -/

variable [DecidableEq E]

/-- One operation on symbolic contents. An expression may only be computed while the places that it reads still
have their first contents. -/
def symStep (reads : E → List L) (g : L → Src L E) : Op L E → Option (L → Src L E)
  | .move d s => some (upd g d (g s))
  | .swap a b => some (upd (upd g a (g b)) b (g a))
  | .comp d e => if (reads e).all fun r => g r = .loc r then some (upd g d (.comp e)) else none

def symRun (reads : E → List L) : List (Op L E) → (L → Src L E) → Option (L → Src L E)
  | [], g => some g
  | o :: os, g => (symStep reads g o).bind (symRun reads os)

/-- `ops` does the moves `want`, all at once, and changes no other place outside `clob`. -/
def check (reads : E → List L) (ops : List (Op L E)) (want : List (L × Src L E)) (clob : List L) : Bool :=
  match symRun reads ops .loc with
  | none => false
  | some g =>
    want.all (fun w => g w.1 = w.2) &&
    (ops.flatMap Op.writes).all fun l => l ∈ clob || l ∈ want.map (·.1) || g l = .loc l

/-! ## Soundness for the contents of the places -/

def runAll (eval : E → (L → V) → V) : List (Op L E) → (L → V) → L → V
  | [], f => f
  | o :: os, f => runAll eval os (o.run eval f)

variable {reads : E → List L} {eval : E → (L → V) → V}

/-- An expression depends on nothing but `reads`. -/
def Local (reads : E → List L) (eval : E → (L → V) → V) : Prop :=
  ∀ e f g, (∀ l ∈ reads e, f l = g l) → eval e f = eval e g

omit [DecidableEq E] in
theorem upd_eval {f f0 : L → V} {g : L → Src L E} (h : ∀ l, f l = (g l).eval eval f0) (d : L) {v : V}
    {s : Src L E} (hv : v = s.eval eval f0) (l : L) : upd f d v l = (upd g d s l).eval eval f0 := by
  by_cases e : l = d
  · subst e; simpa using hv
  · rw [upd_ne _ _ e, upd_ne _ _ e, h]

theorem symStep_sound (hl : Local reads eval) {f f0 : L → V} {g g' : L → Src L E} {o : Op L E}
    (h : ∀ l, f l = (g l).eval eval f0) (hs : symStep reads g o = some g') :
    ∀ l, o.run eval f l = (g' l).eval eval f0 := by
  cases o with
  | move d s =>
    cases hs
    exact upd_eval h d (h s)
  | swap a b =>
    cases hs
    exact upd_eval (upd_eval h a (h b)) b (h a)
  | comp d e =>
    simp only [symStep] at hs
    split at hs
    · next hr =>
      cases hs
      refine upd_eval h d (hl e _ _ fun r hm => ?_)
      have := List.all_eq_true.1 hr r hm
      rw [h, of_decide_eq_true this]
      rfl
    · cases hs

theorem symRun_sound (hl : Local reads eval) {f0 : L → V} : ∀ (ops : List (Op L E)) {f : L → V}
    {g g' : L → Src L E}, (∀ l, f l = (g l).eval eval f0) → symRun reads ops g = some g' →
      ∀ l, runAll eval ops f l = (g' l).eval eval f0
  | [], _, _, _, h, hs => by cases hs; exact h
  | o :: os, _, _, _, h, hs => by
    obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.1 hs
    exact symRun_sound hl os (symStep_sound hl h h1) h2

omit [DecidableEq E] in
theorem run_other {o : Op L E} {f : L → V} {l : L} (h : l ∉ o.writes) : o.run eval f l = f l := by
  cases o <;> simp only [Op.writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  · exact upd_ne _ _ h
  · simp only [Op.run, upd_ne _ _ h.1, upd_ne _ _ h.2]
  · exact upd_ne _ _ h

omit [DecidableEq E] in
theorem runAll_other : ∀ {ops : List (Op L E)} {f : L → V} {l : L}, l ∉ ops.flatMap Op.writes →
    runAll eval ops f l = f l
  | [], _, _, _ => rfl
  | _ :: os, _, _, h => by
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    rw [runAll, runAll_other h.2, run_other h.1]

/-- The parallel move: every destination has what its source had at the start, the rest is unchanged. -/
def Moved (eval : E → (L → V) → V) (want : List (L × Src L E)) (clob : List L) (f f' : L → V) : Prop :=
  (∀ w ∈ want, f' w.1 = w.2.eval eval f) ∧ ∀ l, l ∉ want.map (·.1) → l ∉ clob → f' l = f l

theorem check_run (hl : Local reads eval) {ops : List (Op L E)} {want : List (L × Src L E)} {clob : List L}
    (h : check reads ops want clob = true) (f : L → V) : Moved eval want clob f (runAll eval ops f) := by
  unfold check at h
  split at h
  · cases h
  · next g hg =>
    have hr : ∀ l, runAll eval ops f l = (g l).eval eval f := symRun_sound hl ops (fun _ => rfl) hg
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    refine ⟨fun w hw => by rw [hr, h.1 w hw], fun l hw hc => ?_⟩
    by_cases ht : l ∈ ops.flatMap Op.writes
    · rcases h.2 l ht with (h' | h') | h'
      · exact absurd h' hc
      · exact absurd h' hw
      · rw [hr, h']; rfl
    · exact runAll_other ht

/-! ## Completeness -/

def Op.plain : Op L E → Bool
  | .comp .. => false
  | _ => true

/-- The symbolic run is the run on symbols as values. -/
theorem symRun_plain (ev : E → (L → Src L E) → Src L E) : ∀ {ops : List (Op L E)} (g : L → Src L E),
    ops.all Op.plain = true → symRun reads ops g = some (runAll ev ops g)
  | [], _, _ => rfl
  | o :: os, g, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := fun g => symRun_plain ev (ops := os) g h.2
    cases o with
    | comp d e => cases h.1
    | _ => exact ih _

/-- Moves and swaps that are right for all types of values are accepted. -/
theorem check_complete {ops : List (Op L E)} {want : List (L × Src L E)} {clob : List L}
    (hp : ops.all Op.plain = true)
    (h : ∀ (V : Type) (ev : E → (L → V) → V) (f : L → V), Moved ev want clob f (runAll ev ops f)) :
    check reads ops want clob = true := by
  have hm := h (Src L E) (fun e _ => .comp e) .loc
  have hw : ∀ s : Src L E, s.eval (fun e _ => .comp e) Src.loc = s := fun s => by cases s <;> rfl
  unfold check
  rw [symRun_plain (fun e _ => .comp e) _ hp]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  refine ⟨fun w hx => by rw [hm.1 w hx, hw], fun l _ => ?_⟩
  by_cases h1 : l ∈ clob
  · exact .inl (.inl h1)
  by_cases h2 : l ∈ want.map (·.1)
  · exact .inl (.inr h2)
  exact .inr (hm.2 l h2 h1)

/-! ## Machines -/

/-- A machine that can do the operations. `rest` is all of its state that they keep, above all the heap.
`ok` holds where they do not fault: the stack slots are mapped. -/
structure Machine (L E V : Type) [DecidableEq L] (eval : E → (L → V) → V) where
  St : Type
  Rest : Type
  read : St → L → V
  rest : St → Rest
  ok : St → Prop
  step : Op L E → St → St → Prop
  law : ∀ {o a b}, ok a → step o a b → read b = o.run eval (read a) ∧ rest b = rest a ∧ ok b
  total : ∀ (o a), ok a → ∃ b, step o a b

variable {M : Machine L E V eval}

inductive Steps (M : Machine L E V eval) : List (Op L E) → M.St → M.St → Prop where
  | nil {a} : Steps M [] a a
  | cons {o os a b c} (h : M.step o a b) (t : Steps M os b c) : Steps M (o :: os) a c

omit [DecidableEq E] in
theorem Steps.run {ops : List (Op L E)} {a b : M.St} (h : Steps M ops a b) (ha : M.ok a) :
    M.read b = runAll eval ops (M.read a) ∧ M.rest b = M.rest a ∧ M.ok b := by
  induction h with
  | nil => exact ⟨rfl, rfl, ha⟩
  | cons h _ ih =>
    obtain ⟨h1, h2, h3⟩ := M.law ha h
    obtain ⟨i1, i2, i3⟩ := ih h3
    exact ⟨by rw [i1, h1]; rfl, i2.trans h2, i3⟩

omit [DecidableEq E] in
theorem Steps.total : ∀ (ops : List (Op L E)) (a : M.St), M.ok a → ∃ b, Steps M ops a b
  | [], a, _ => ⟨a, .nil⟩
  | o :: os, a, ha => by
    obtain ⟨b, h⟩ := M.total o a ha
    obtain ⟨c, t⟩ := Steps.total os b (M.law ha h).2.2
    exact ⟨c, .cons h t⟩

/-- **The checker is sound** for every machine that obeys the law. -/
theorem check_sound (hl : Local reads eval) {ops : List (Op L E)} {want : List (L × Src L E)} {clob : List L}
    (h : check reads ops want clob = true) {a b : M.St} (ha : M.ok a) (hs : Steps M ops a b) :
    Moved eval want clob (M.read a) (M.read b) ∧ M.rest b = M.rest a ∧ M.ok b := by
  obtain ⟨h1, h2⟩ := hs.run ha
  exact ⟨h1 ▸ check_run hl h _, h2⟩

/-! ## Flow graphs -/

variable {N X : Type} [DecidableEq X]

/-- An edge with its phis (`x := y`, all at once) and the code that the allocator put on it. No code is `[]`,
so moves that were forgotten or done twice are nothing special. -/
structure Edge (N X L E : Type) where
  src : N
  dst : N
  phi : List (X × X) := []
  code : List (Op L E) := []
  clob : List L := []

def Edge.from (e : Edge N X L E) (x : X) : X := (e.phi.lookup x).getD x

/-- Where the live variables are at the start of each block, and at its end. A variable that can be computed
again needs no place at the end. -/
structure Places (N X L E : Type) where
  start : N → List (X × L)
  stop : N → List (X × Src L E)

/-- The parallel move that an edge needs: one entry for *each* variable live after it, moved or not.
`none` if such a variable has no place before it. -/
def Edge.want (P : Places N X L E) (e : Edge N X L E) : Option (List (L × Src L E)) :=
  (P.start e.dst).mapM fun q => ((P.stop e.src).lookup (e.from q.1)).map (q.2, ·)

def checkEdge (reads : E → List L) (P : Places N X L E) (e : Edge N X L E) : Bool :=
  match e.want P with
  | none => false
  | some w => check reads e.code w e.clob

/-- A state of the source program: its variables and the heap. -/
structure SSt (X V H : Type) where
  var : X → V
  heap : H

def Edge.after {H : Type} (e : Edge N X L E) (s : SSt X V H) : SSt X V H :=
  { s with var := fun x => s.var (e.from x) }

structure AtStart (P : Places N X L E) (n : N) (s : SSt X V M.Rest) (a : M.St) : Prop where
  var : ∀ q ∈ P.start n, M.read a q.2 = s.var q.1
  heap : M.rest a = s.heap
  ok : M.ok a

structure AtStop (P : Places N X L E) (n : N) (s : SSt X V M.Rest) (a : M.St) : Prop where
  var : ∀ q ∈ P.stop n, q.2.eval eval (M.read a) = s.var q.1
  heap : M.rest a = s.heap
  ok : M.ok a

omit [DecidableEq L] [DecidableEq E] in
theorem mem_of_lookup {β : Type} {x : X} {b : β} : ∀ {l : List (X × β)}, l.lookup x = some b → (x, b) ∈ l
  | (y, c) :: l, h => by
    simp only [List.lookup_cons] at h
    split at h
    · next e => cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    ∀ a ∈ l, ∃ b, f a = some b ∧ b ∈ r
  | [], _, _, _, h => by cases h
  | x :: l, r, h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, hb, List.mem_cons_self⟩
    · obtain ⟨c, hc, hm⟩ := mapM_mem hbs a ha
      exact ⟨c, hc, List.mem_cons_of_mem _ hm⟩

/-- **One edge.** -/
theorem edge_sound (hl : Local reads eval) {P : Places N X L E} {e : Edge N X L E}
    (h : checkEdge reads P e = true) {s : SSt X V M.Rest} {a b : M.St} (ha : AtStop P e.src s a)
    (hs : Steps M e.code a b) : AtStart P e.dst (e.after s) b := by
  unfold checkEdge at h
  split at h
  · cases h
  · next w hw =>
    obtain ⟨⟨hm, _⟩, hr, hk⟩ := check_sound hl h ha.ok hs
    refine ⟨fun q hq => ?_, hr.trans ha.heap, hk⟩
    obtain ⟨r, h1, h2⟩ := mapM_mem hw q hq
    obtain ⟨v, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact (hm _ h2).trans (ha.var _ (mem_of_lookup h3))

/-- Runs of the source program: the body of a block chooses an edge. -/
inductive SRun {H : Type} (es : List (Edge N X L E)) (body : N → SSt X V H → SSt X V H → Edge N X L E → Prop) :
    N → SSt X V H → N → SSt X V H → Prop where
  | done {n s} : SRun es body n s n s
  | next {n s s' e m t} (h : body n s s' e) (he : e ∈ es) (hn : e.src = n)
      (r : SRun es body e.dst (e.after s') m t) : SRun es body n s m t

/-- Runs of the target program: the body, then the code of the edge. -/
inductive TRun (M : Machine L E V eval) (body : N → M.St → M.St → Edge N X L E → Prop) :
    N → M.St → N → M.St → Prop where
  | done {n a} : TRun M body n a n a
  | next {n a a' b e m c} (h : body n a a' e) (hs : Steps M e.code a' b) (r : TRun M body e.dst b m c) :
      TRun M body n a m c

/-- **All edges.** If the code of each block is right from its start to its stop, and `checkEdge` accepts each
edge, then the allocated program follows the source program: loops, joins and critical edges included. -/
theorem graph_sound (hl : Local reads eval) {P : Places N X L E} {es : List (Edge N X L E)}
    (h : es.all (checkEdge reads P) = true) {sb : N → SSt X V M.Rest → SSt X V M.Rest → Edge N X L E → Prop}
    {tb : N → M.St → M.St → Edge N X L E → Prop}
    (hb : ∀ {n s s' e a}, sb n s s' e → AtStart P n s a → ∃ a', tb n a a' e ∧ AtStop P n s' a')
    {n m : N} {s t : SSt X V M.Rest} (hr : SRun es sb n s m t) :
    ∀ {a : M.St}, AtStart P n s a → ∃ b, TRun M tb n a m b ∧ AtStart P m t b := by
  induction hr with
  | done => exact fun ha => ⟨_, .done, ha⟩
  | next hx he hn _ ih =>
    intro a ha
    subst hn
    obtain ⟨a', h1, h2⟩ := hb hx ha
    obtain ⟨b, h3⟩ := Steps.total _ a' h2.ok
    obtain ⟨c, h4, h5⟩ := ih (edge_sound hl (List.all_eq_true.1 h _ he) h2 h3)
    exact ⟨c, .next h1 h3 h4, h5⟩

/-! ## A search, not trusted -/

/-- Do a move whose destination nobody reads; if there is none, free one through `tmp`. -/
def order (tmp : L) : Nat → List (L × L) → List (Op L E)
  | 0, _ => []
  | n + 1, ms =>
    let ms := ms.filter fun m => m.1 ≠ m.2
    match ms.find? fun m => !(ms.any fun k => k.2 = m.1) with
    | some m => .move m.1 m.2 :: order tmp n (ms.filter (· ≠ m))
    | none => match ms with
      | [] => []
      | m :: _ => .move tmp m.2 :: order tmp n (ms.map fun k => if k.2 = m.2 then (k.1, tmp) else k)

/-! ## Examples -/

section Examples

inductive Loc where
  | r (n : Nat)
  | slot (n : Nat)
  deriving DecidableEq, Repr

open Loc

/-- Expressions: a constant, or `r n + k`. -/
inductive Ex where
  | imm (n : Nat)
  | add (l : Loc) (k : Nat)
  deriving DecidableEq, Repr

def Ex.uses : Ex → List Loc
  | .imm _ => []
  | .add l _ => [l]

def Ex.val : Ex → (Loc → Nat) → Nat
  | .imm n, _ => n
  | .add l k, f => f l + k

theorem Ex.local : Local Ex.uses Ex.val := by
  intro e f g h
  cases e with
  | imm n => rfl
  | add l k => simp only [Ex.val, h l (by simp [Ex.uses])]

abbrev ck := check Ex.uses
abbrev O := Op Loc Ex

/-! Accepted. -/

-- a cycle of three through a temporary
example : ck [.move (r 9) (r 1), .move (r 1) (r 2), .move (r 2) (r 3), .move (r 3) (r 9)]
    [(r 1, .loc (r 2)), (r 2, .loc (r 3)), (r 3, .loc (r 1))] [r 9] = true := by decide
-- the same with swaps, which need no temporary
example : ck [.swap (r 1) (r 2), .swap (r 2) (r 3)]
    [(r 1, .loc (r 2)), (r 2, .loc (r 3)), (r 3, .loc (r 1))] [] = true := by decide
-- one source for three destinations
example : ck [.move (r 2) (r 1), .move (r 3) (r 1), .move (slot 0) (r 1)]
    [(r 2, .loc (r 1)), (r 3, .loc (r 1)), (slot 0, .loc (r 1))] [] = true := by decide
-- a cycle through two slots, with two temporaries
example : ck [.move (r 9) (slot 0), .move (r 8) (slot 1), .move (slot 1) (r 9), .move (slot 0) (r 8)]
    [(slot 0, .loc (slot 1)), (slot 1, .loc (slot 0))] [r 8, r 9] = true := by decide
-- a temporary that is saved and restored needs no mention
example : ck [.move (slot 7) (r 9), .move (r 9) (r 1), .move (r 1) (r 2), .move (r 2) (r 9), .move (r 9) (slot 7)]
    [(r 1, .loc (r 2)), (r 2, .loc (r 1))] [slot 7] = true := by decide
-- an address that reads a register written later
example : ck [.comp (r 3) (.add (r 1) 8), .move (r 1) (r 2)]
    [(r 1, .loc (r 2)), (r 3, .comp (.add (r 1) 8))] [] = true := by decide
-- all 256 maps of four registers to four registers, ordered by the search
example : ((List.range 256).all fun k =>
    let ms := [(r 0, r (k % 4)), (r 1, r (k / 4 % 4)), (r 2, r (k / 16 % 4)), (r 3, r (k / 64 % 4))]
    ck (order (r 9) 12 ms) (ms.map fun m => (m.1, .loc m.2)) [r 9]) = true := by decide +kernel

/-! Refused. -/

-- a swap done as two moves
example : ck [.move (r 1) (r 2), .move (r 2) (r 1)] [(r 1, .loc (r 2)), (r 2, .loc (r 1))] [] = false := by decide
-- a chain in the wrong order
example : ck [.move (r 1) (r 2), .move (r 3) (r 1)] [(r 1, .loc (r 2)), (r 3, .loc (r 1))] [] = false := by decide
-- the last move is missing
example : ck [.move (r 1) (r 2)] [(r 1, .loc (r 2)), (r 3, .loc (r 1))] [] = false := by decide
-- the same swap twice
example : ck [.swap (r 1) (r 2), .swap (r 1) (r 2)] [(r 1, .loc (r 2)), (r 2, .loc (r 1))] [] = false := by decide
-- two sources for one destination
example : ck [.move (r 1) (r 2), .move (r 1) (r 3)] [(r 1, .loc (r 2)), (r 1, .loc (r 3))] [] = false := by decide
-- all destinations are right, but the temporary was not declared: a check of the destinations alone passes this
example : ck [.move (r 9) (r 1), .move (r 1) (r 2), .move (r 2) (r 9)]
    [(r 1, .loc (r 2)), (r 2, .loc (r 1))] [] = false := by decide
-- the temporary is saved but not restored
example : ck [.move (slot 7) (r 9), .move (r 9) (r 1), .move (r 1) (r 2), .move (r 2) (r 9)]
    [(r 1, .loc (r 2)), (r 2, .loc (r 1))] [slot 7] = false := by decide
-- an address computed after its register was written
example : ck [.move (r 1) (r 2), .comp (r 3) (.add (r 1) 8)]
    [(r 1, .loc (r 2)), (r 3, .comp (.add (r 1) 8))] [] = false := by decide

/-! A loop: `x`, `y` change places on the back edge, `z` is in a register before the loop and in a slot in it,
`c` is a constant without a place. Blocks: 0 before the loop, 1 the loop. -/

def P : Places Nat String Loc Ex where
  start | 0 => [] | _ => [("x", r 1), ("y", r 2), ("z", slot 0), ("i", r 3)]
  stop
    | 0 => [("x", .loc (r 1)), ("y", .loc (r 2)), ("z", .loc (r 3)), ("c", .comp (.imm 0))]
    | _ => [("x", .loc (r 1)), ("y", .loc (r 2)), ("z", .loc (slot 0)), ("i", .loc (r 3))]

def enter : Edge Nat String Loc Ex :=
  { src := 0, dst := 1, phi := [("i", "c")], code := [.move (slot 0) (r 3), .comp (r 3) (.imm 0)] }
def back : Edge Nat String Loc Ex :=
  { src := 1, dst := 1, phi := [("x", "y"), ("y", "x")], code := [.swap (r 1) (r 2)] }

example : [enter, back].all (checkEdge Ex.uses P) = true := by decide
-- the moves of an edge are never emitted, or twice, or in the wrong order
example : checkEdge Ex.uses P { back with code := [] } = false := by decide
example : checkEdge Ex.uses P { back with code := back.code ++ back.code } = false := by decide
example : checkEdge Ex.uses P { enter with code := enter.code.reverse } = false := by decide
-- the moves destroy a variable that stays in its place
example : checkEdge Ex.uses P { back with code := .comp (r 3) (.imm 5) :: back.code } = false := by decide
-- a live variable has no place at the end of the block before
example : checkEdge Ex.uses P { enter with phi := [] } = false := by decide

end Examples

/-- info: 'ParMove.check_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_sound
/-- info: 'ParMove.check_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_complete
/-- info: 'ParMove.graph_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms graph_sound

end ParMove
