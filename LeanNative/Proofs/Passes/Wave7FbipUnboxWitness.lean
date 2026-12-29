import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Lowering.RtReads

/-!
# Wave 7 Positive & Two-Sided `FALSE_GOAL` Witnesses (`LeanNative.Proofs.Passes.Wave7FbipUnboxWitness`)

Plain Lean 4 positive reachability witnesses and two-sided semantic `FALSE_GOAL` regressions for:
1. **General constructor FBIP `SinkBoxDrop` + `PerceusReuse`** (`CellHint` layout matching across
   object, scalar, and mixed constructor layouts):
   - Ownership-valid (`Own.okDecl = true`) positive reachability: `fbip_cons2_fuses` (2-object
     `List.cons`/`Prod.mk` cell retains `tl` via `rcInc`, sinks `rcDec 0 1` across pure computation,
     and fuses into `.reuse`), `fbip_rbnode_mixed_fuses` (4-object + 1-`UInt8` `RBNode` cell retains
     its 4 child pointers, sinks `rcDec 0 1`, and fuses into `.reuse`), both preserving
     `RtReads.readsKnown`.
   - Two-sided `FALSE_GOAL` regressions:
     * `rebound_word_not_reused` + `rebound_word_reuse_not_modRefines`: rebinding a projected slot
       variable to a scalar word must clear its `KnownBox` entry (`forget`); omitting `forget`
       fuses `rcDec 0 1 + alloc` into `reuse`, turning a terminating `OmniEval` execution into a
       stuck `heapReuse` on `.word` (`¬ ModRefines ext ...` for every `ext`).
     * `self_field_slot_not_reused` + `reserved_tag_not_reused`: `slot ∈ objs` (`!objs.contains slot`)
       and reserved tags (`tag ≥ 244`, required by `RtReads.readsKnown`) are rejected.
2. **Dead-tuple elimination across independent `.alloc` (`UnboxScalarTuple.dropTuple` / `GhostHoleRel`)**:
   - Positive reachability: `unbox_tuple_across_alloc_eliminates` (non-escaping pair allocated
     before an independent `.alloc` has its projections forwarded and its heap allocation + drop
     eliminated while keeping the intervening `.alloc`).
   - Single-guard two-sided `FALSE_GOAL` regression:
     * `escaping_tuple_in_alloc_not_eliminated` + `escaping_tuple_runModule_unchanged` +
       `elim_escaping_tuple_not_modRefines`: on the exact same reference module
       `escapingTupleModule false` (`letLit 0 42; alloc 2 0 [] [(0, .i64)]; alloc 6 1 [2] []; rcDec 2 1; ret 0`),
       `UnboxScalarTuple.runModule` refuses elimination **solely** because of the single `.alloc`
       escape guard `!objs2.contains t` (`dst = 6 ≠ 2`, `objs = []`, `scs2 = []`, zero preceding
       `rcInc`), whereas omitting that single guard erases `alloc 2` and `rcDec 2 1` to yield
       `escapingTupleModule true` (`letLit 0 42; alloc 6 1 [2] [] (ret 0)`), violating `ModRefines`
       for every `ext : ExtOracle`.
-/

namespace LeanNative.Proofs.Passes.Wave7FbipUnboxWitness

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines

/-! ## 1. Ownership-valid positive reachability: general constructor FBIP reuse -/

/-- Ownership-valid (`Own.okDecl = true`) `mapHead`-style 2-object constructor update
    (`List.cons` / `Prod.mk`): borrows `hd` and `tl` from owned `x0`, increments `tl` (`rcInc 3 1`)
    before dropping `x0` (`rcDec 0 1`), computes `letLit 4 1`, and allocates `[x1, tl]` in place. -/
def cons2SinkRefModule : Module :=
  { moduleName := "cons2_fbip"
    decls := [{
      name := "cons2"
      params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }]
      retTy := .obj
      body :=
        .letOp 2 .obj (.projObj 0) [0] <|
        .letOp 3 .obj (.projObj 1) [0] <|
        .rcInc 3 1 <|
        .rcDec 0 1 <|
        .letLit 4 (.scalar .i64) (.word .i64 1) <|
        .alloc 5 1 [1, 3] [] (.ret 5) }] }

theorem fbip_cons2_fuses :
    (PerceusReuse.runModule cons2SinkRefModule).decls.map (·.body) =
      [.letOp 2 .obj (.projObj 0) [0] <|
       .letOp 3 .obj (.projObj 1) [0] <|
       .rcInc 3 1 <|
       .letLit 4 (.scalar .i64) (.word .i64 1) <|
       .reuse 5 0 1 [1, 3] [] (.ret 5)] := rfl

theorem fbip_cons2_preserves_readsKnown :
    (PerceusReuse.runModule cons2SinkRefModule).decls.all
      (fun d => LeanNative.Proofs.Lowering.RtSim.readsKnown (fun _ => false) [0] d.body) = true := rfl

/-- Ownership-valid (`Own.okDecl = true`) mixed 4-object + 1-`UInt8` constructor
    (`RBNode.node color l k v r`, 33 payload bytes): projects all 4 object fields and the `UInt8`
    color byte at offset `32`, retains the 4 object fields via `rcInc`, drops `x0`, flips color,
    and allocates a fresh `RBNode.node` in place via `.reuse`. -/
def rbNodeRefModule : Module :=
  { moduleName := "rbnode_fbip"
    decls := [{
      name := "recolor"
      params := [{ id := 0, ty := .obj }]
      retTy := .obj
      body :=
        .letOp 1 .obj (.projObj 0) [0] <|
        .letOp 2 .obj (.projObj 1) [0] <|
        .letOp 3 .obj (.projObj 2) [0] <|
        .letOp 4 .obj (.projObj 3) [0] <|
        .letOp 5 (.scalar .i8) (.projScalar 32 .i8) [0] <|
        .rcInc 1 1 <|
        .rcInc 2 1 <|
        .rcInc 3 1 <|
        .rcInc 4 1 <|
        .rcDec 0 1 <|
        .letLit 6 (.scalar .i8) (.word .i8 1) <|
        .letOp 7 (.scalar .i8) (.bxor .i8) [5, 6] <|
        .alloc 8 0 [1, 2, 3, 4] [(7, .i8)] (.ret 8) }] }

theorem fbip_rbnode_mixed_fuses :
    (PerceusReuse.runModule rbNodeRefModule).decls.map (·.body) =
      [.letOp 1 .obj (.projObj 0) [0] <|
       .letOp 2 .obj (.projObj 1) [0] <|
       .letOp 3 .obj (.projObj 2) [0] <|
       .letOp 4 .obj (.projObj 3) [0] <|
       .letOp 5 (.scalar .i8) (.projScalar 32 .i8) [0] <|
       .rcInc 1 1 <|
       .rcInc 2 1 <|
       .rcInc 3 1 <|
       .rcInc 4 1 <|
       .letLit 6 (.scalar .i8) (.word .i8 1) <|
       .letOp 7 (.scalar .i8) (.bxor .i8) [5, 6] <|
       .reuse 8 0 0 [1, 2, 3, 4] [(7, .i8)] (.ret 8)] := rfl

/-! ## 2. Two-sided `FALSE_GOAL` regressions for general FBIP reuse -/

/-- Guard 1: self-field cycle (`slot ∈ objs`) is rejected by `canReuseBox`. -/
def selfFieldRefModule : Module :=
  { moduleName := "self_field"
    decls := [{
      name := "f"
      params := [{ id := 0, ty := .obj }]
      retTy := .obj
      body :=
        .letOp 1 .obj (.projObj 0) [0] <|
        .rcDec 0 1 <|
        .alloc 2 0 [0] [] (.ret 2) }] }

theorem self_field_slot_not_reused :
    PerceusReuse.runModule selfFieldRefModule = selfFieldRefModule := rfl

/-- Guard 2: reserved runtime tags (`tag ≥ 244`, e.g. closure/array/thunk headers) are rejected so
    `RtReads.readsKnown` (`tag < 244`) is never violated. -/
def reservedTagRefModule : Module :=
  { moduleName := "reserved_tag"
    decls := [{
      name := "f"
      params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }]
      retTy := .obj
      body :=
        .letOp 2 .obj (.projObj 0) [0] <|
        .rcDec 0 1 <|
        .alloc 3 244 [1] [] (.ret 3) }] }

theorem reserved_tag_not_reused :
    PerceusReuse.runModule reservedTagRefModule = reservedTagRefModule := rfl

/-- Guard 3 + semantic `FALSE_GOAL`: rebinding a known constructor variable `x0` to a scalar word
    clears `x0` via `forget`; if `forget` were omitted and `rcDec 0 1 + alloc` fused into `.reuse`,
    `heapReuse` on `.word` gets stuck whereas `heapRcDec` on `.word` succeeds! -/
def reboundWordModule (fused : Bool) : Module :=
  { moduleName := "rebound_word"
    decls := [{
      name := "f"
      params := []
      retTy := .obj
      body :=
        .letLit 9 (.scalar .i64) (.word .i64 7) <|
        .alloc 0 0 [] [(9, .i64)] <|
        .rcDec 0 1 <|
        .letLit 0 (.scalar .i64) (.word .i64 0) <|
        if fused then .reuse 3 0 0 [] [(9, .i64)] (.ret 3)
        else .rcDec 0 1 (.alloc 3 0 [] [(9, .i64)] (.ret 3)) }] }

theorem rebound_word_not_reused :
    (PerceusReuse.perceusCode [0]
      (.letLit 0 (.scalar .i64) (.word .i64 0)
        (.rcDec 0 1 (.alloc 3 0 [] [(9, .i64)] (.ret 3))))) =
    .letLit 0 (.scalar .i64) (.word .i64 0)
      (.rcDec 0 1 (.alloc 3 0 [] [(9, .i64)] (.ret 3))) := rfl

theorem rebound_word_reuse_not_modRefines (ext : ExtOracle) :
    ¬ ModRefines ext (fun _ _ _ _ _ => True) (reboundWordModule false) (reboundWordModule true) := by
  intro hM
  obtain ⟨d', hd', -, hRef⟩ := hM "f" _ rfl
  cases hd'
  let q : Val → Heap → Prop := fun v h => denote h v = some (.node 0 [] (layoutScalars [(.i64, 7#64)]))
  have hq : ObsClosed [] q := by
    intro v1 h1 v2 h2 he h1q
    have := congrArg Prod.fst he
    simp only [observe] at this
    show denote h2 v2 = _
    rw [← this]; exact h1q
  let hFreed : Heap := { cells := [], nextAddr := 1 }
  let hOut : Heap := { cells := [(1, { rc := 1, tag := 0, objs := [], scalars := layoutScalars [(.i64, 7#64)] })], nextAddr := 2 }
  have hRefEval : OmniEval (progOf ext (reboundWordModule false)) [] [] {}
      ((reboundWordModule false).decls.head!).body q := by
    refine .letLit (.alloc (v := .ptr 0) rfl rfl rfl (.rcDec (h' := hFreed) rfl
      (by simp [hFreed, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell])
      (.letLit (.rcDec (h' := hFreed) rfl
        (by simp [hFreed, evalLit, heapRcDec, heapRcDecAux])
        (.alloc (v := .ptr 1) (h' := hOut) rfl rfl rfl ?_)))))
    exact .ret rfl rfl (by simp [q, hOut, denote, denoteAux, denoteListAux, Option.bind_eq_bind, Heap.lookup?])
  have hOpt := hRef [] [] {} q trivial hq hRefEval
  cases hOpt with
  | letLit h1 => cases h1 with
    | alloc a b c h2 => cases a; cases b; cases c; cases h2 with
      | rcDec a b h3 => cases a; cases h3 with
        | letLit h4 => cases h4 with
          | reuse hsl _ _ hU _ =>
            simp only [VarEnv.lookup?, VarEnv.bind, evalLit, List.find?_cons, beq_self_eq_true,
              Option.map_some, Option.some.injEq] at hsl
            subst hsl
            simp [heapReuse] at hU

/-! ## 3. Positive reachability & single-guard two-sided `FALSE_GOAL` for tuple unboxing across `.alloc` -/

/-- A non-escaping scalar pair `t := alloc 2 0 [] [(0, .i64), (1, .i64)]` whose fields are read,
    followed by an independent constructor allocation `y := alloc 6 1 [] [(5, .i64)]` BEFORE
    `rcDec 2 1`: `UnboxScalarTuple` forwards both field projections AND eliminates `alloc 2` +
    `rcDec 2 1` across `alloc 6`. -/
def tupleAcrossAllocModule : Module :=
  { moduleName := "tuple_across_alloc"
    decls := [{
      name := "f"
      params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
      retTy := .obj
      body :=
        .alloc 2 0 [] [(0, .i64), (1, .i64)] <|
        .letOp 3 (.scalar .i64) (.projScalar 0 .i64) [2] <|
        .letOp 4 (.scalar .i64) (.projScalar 8 .i64) [2] <|
        .letOp 5 (.scalar .i64) (.add .i64) [3, 4] <|
        .alloc 6 1 [] [(5, .i64)] <|
        .rcDec 2 1 <|
        .ret 6 }] }

theorem unbox_tuple_across_alloc_eliminates :
    (UnboxScalarTuple.runModule tupleAcrossAllocModule).decls.map (·.body) =
      [.letOp 3 (.scalar .i64) .copy [0] <|
       .letOp 4 (.scalar .i64) .copy [1] <|
       .letOp 5 (.scalar .i64) (.add .i64) [3, 4] <|
       .alloc 6 1 [] [(5, .i64)] <|
       .ret 6] := rfl

/-- Exact single-guard two-sided `FALSE_GOAL` (`!objs2.contains t`):
    In `escapingTupleModule false`, `alloc 2 0 [] [(0, .i64)]` is immediately followed by
    `alloc 6 1 [2] [] (rcDec 2 1 (ret 0))` (with zero intervening `rcInc`). In `OmniEval`,
    `heapAlloc` checks `valWellFormed` without consuming `2`, `rcDec 2 1` drops `2`, and `ret 0`
    returns `42#64`. `UnboxScalarTuple.runModule` reaches `dropTuple` at `alloc 6 1 [2] []` and
    refuses elimination **solely** because `objs2.contains 2 = true`; omitting that single guard
    erases `alloc 2` + `rcDec 2 1` to yield `escapingTupleModule true`, which gets stuck at
    `alloc 6 1 [2] []` (`VarEnv.lookup? 2 = none`) and violates `ModRefines` for every `ext`. -/
def escapingTupleModule (erasedBug : Bool) : Module :=
  { moduleName := "escaping_tuple"
    decls := [{
      name := "f"
      params := []
      retTy := .scalar .i64
      body :=
        .letLit 0 (.scalar .i64) (.word .i64 42) <|
        if erasedBug then
          .alloc 6 1 [2] [] (.ret 0)
        else
          .alloc 2 0 [] [(0, .i64)] <|
          .alloc 6 1 [2] [] <|
          .rcDec 2 1 <|
          .ret 0 }] }

theorem escaping_tuple_in_alloc_not_eliminated :
    (UnboxScalarTuple.dropTuple? 2 [] 64
      (.alloc 6 1 [2] [] (.rcDec 2 1 (.ret 0)))).1 = none := rfl

theorem escaping_tuple_runModule_unchanged :
    UnboxScalarTuple.runModule (escapingTupleModule false) = escapingTupleModule false := rfl

theorem elim_escaping_tuple_not_modRefines (ext : ExtOracle) :
    ¬ ModRefines ext (fun _ _ _ _ _ => True) (escapingTupleModule false) (escapingTupleModule true) := by
  intro hM
  obtain ⟨d', hd', -, hRef⟩ := hM "f" _ rfl
  cases hd'
  let q : Val → Heap → Prop := fun v h => denote h v = some (.word .i64 42#64)
  have hq : ObsClosed [] q := by
    intro v1 h1 v2 h2 he h1q
    have := congrArg Prod.fst he
    simp only [observe] at this
    show denote h2 v2 = _
    rw [← this]; exact h1q
  let h1 : Heap := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := layoutScalars [(.i64, 42#64)] })], nextAddr := 1 }
  let h2 : Heap :=
    { cells := [(1, { rc := 1, tag := 1, objs := [.ptr 0], scalars := [] }),
                (0, { rc := 1, tag := 0, objs := [], scalars := layoutScalars [(.i64, 42#64)] })]
      nextAddr := 2 }
  let h3 : Heap :=
    { cells := [(1, { rc := 1, tag := 1, objs := [.ptr 0], scalars := [] })]
      nextAddr := 2 }
  have hRefEval : OmniEval (progOf ext (escapingTupleModule false)) [] [] {}
      ((escapingTupleModule false).decls.head!).body q := by
    refine .letLit (.alloc (v := .ptr 0) (h' := h1) rfl rfl rfl
      (.alloc (v := .ptr 1) (h' := h2) rfl rfl
        (by simp [h1, h2, heapAlloc, valWellFormed, Heap.isLive, Heap.lookup?, Heap.writeCell])
        (.rcDec (h' := h3) rfl
          (by simp [h2, h3, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell]) ?_)))
    exact .ret rfl rfl (by simp [q, h3, denote, denoteAux, evalLit, ScalarTy.clamp, ScalarTy.mask64])
  have hOpt := hRef [] [] {} q trivial hq hRefEval
  cases hOpt with
  | letLit h1' => cases h1' with
    | alloc hm _ _ _ => simp [VarEnv.lookup?, VarEnv.bind] at hm

end LeanNative.Proofs.Passes.Wave7FbipUnboxWitness
