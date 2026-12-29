import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.PerceusReuse

/-! Decision records of `PerceusReuse`: every `rcInc` and every `rcDec` is a site. The pass has two steps, which are
recorded one after the other and then joined: `SinkBoxDrop` moves a decrement, the fusion cancels it or makes it part of a
`reuse`. The first step moves decrements over literals and operations only, so both steps meet the same sites in the
same order. A decrement is applied if one of them changes it, and otherwise has the reason of the first.

After the fusion the sites that are not applied are the `rcInc` and `rcDec` of the finished code: a decrement that goes
away with its increment is applied too, one that only gets smaller is not. -/

namespace LeanNative.Transform.Decision.PerceusReuse
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.PerceusReuse
open LeanNative.Transform.SinkBoxDrop (Boxes CellHint forget lookupHint? containsBox canReuseHint canReuseBox
  noteOp noteAlloc isBox sink sinkDrop? sinkCode sinkAlts sinkOpt)

inductive Reason where
  /-- A decrement of a count other than one. -/
  | count
  /-- The code has not shown that the variable is a heap constructor cell (`lookupHint? = none`). -/
  | box
  /-- For an increment, the search for its decrement stopped here. For a decrement, the search for a compatible
  constructor allocation did. -/
  | search (at_ : Stop)

/-- Stable schema reason code `"not-known-as-boxed-number"` is retained for `optimization_observatory.py`
    catalog compatibility; under generalized `SinkBoxDrop.CellHint`, `.box` denotes `lookupHint? = none`
    (not known as a heap constructor cell). -/
instance : Explains Reason where
  code | .count => "count-not-one" | .box => "not-known-as-boxed-number" | .search _ => stopped
  at? | .search at_ => some at_ | _ => none
  codes := ["count-not-one", "not-known-as-boxed-number", stopped]
  code_mem r := by cases r <;> simp

/-! ## Moving the decrements -/

/-- `rcDec x n` at its new place in `k'`, or why it stays. -/
def move (boxes : Boxes) (x : VarId) (n : Nat) (k' : Code) : Except Reason Code :=
  if n != 1 then .error .count
  else match lookupHint? boxes x with
    | none => .error .box
    | some h => (sink h x k').mapError .search

theorem move_eq (boxes : Boxes) (x : VarId) (n : Nat) (k : Code) :
    (move boxes x n (sinkCode boxes k)).toOption.getD (.rcDec x n (sinkCode boxes k)) =
      sinkCode boxes (.rcDec x n k) := by
  simp only [move, sinkCode, sinkDrop?]
  by_cases h : n = 1
  · subst h
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    cases lookupHint? boxes x with
    | none => rfl
    | some ch =>
      dsimp only
      cases sink ch x (sinkCode boxes k) <;> rfl
  · have hne : (n != 1) = true := bne_iff_ne.mpr h
    have heq : (n == 1) = false := beq_eq_false_iff_ne.mpr h
    simp [hne, heq, Except.toOption]

/-- A decrement that `sink` accepts is changed: it moves, or it already stands in front of a compatible
constructor allocation, where the fusion takes it. -/
theorem sink_applied {h : CellHint} {x : VarId} {k c : Code} (hs : sink h x k = .ok c) :
    c ≠ .rcDec x 1 k ∨ ∃ d tag objs scs k', k = .alloc d tag objs scs k' ∧ canReuseHint h x tag objs scs := by
  cases k with
  | alloc d tag objs scs k' =>
    refine .inr ⟨d, tag, objs, scs, k', rfl, ?_⟩
    simp only [sink] at hs
    split at hs
    · assumption
    · cases hs
  | letLit | letOp =>
    refine .inl ?_
    simp only [sink] at hs
    split at hs
    · cases hs
    · generalize sink h x _ = o at hs
      cases o <;> cases hs
      simp
  | _ => simp [sink] at hs

/-- The fusion takes the decrement of a known cell in front of a compatible constructor allocation. -/
theorem fusion_applied {boxes : Boxes} {x d tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)} {k : Code}
    (hx : containsBox boxes x) (hb : canReuseBox boxes x tag objs scs) :
    perceusCode boxes (.rcDec x 1 (.alloc d tag objs scs k)) =
      .reuse d x tag objs scs (perceusCode (noteAlloc boxes d objs scs) k) := by
  simp [perceusCode, hx, hb]

mutual
def moves (boxes : Boxes) : Code → Code × Log Reason
  | .letLit d t l k => let r := moves (forget boxes d) k; (.letLit d t l r.1, r.2)
  | .letOp d t op args k => let r := moves (noteOp boxes d op args) k; (.letOp d t op args r.1, r.2)
  | .alloc d tag objs scs k => let r := moves (noteAlloc boxes d objs scs) k; (.alloc d tag objs scs r.1, r.2)
  | .reuse d s tag objs scs k => let r := moves (noteAlloc boxes d objs scs) k; (.reuse d s tag objs scs r.1, r.2)
  | .rcInc x n k => let r := moves boxes k; (.rcInc x n r.1, r.2)
  | .rcDec x n k =>
    let r := moves boxes k; let v := move boxes x n r.1
    (v.toOption.getD (.rcDec x n r.1), judged .rcDec x v :: r.2)
  | .call d t f args k => let r := moves (forget boxes d) k; (.call d t f args r.1, r.2)
  | .cases x alts df => let a := movesAlts boxes alts; let b := movesOpt boxes df; (.cases x a.1 b.1, a.2 ++ b.2)
  | .jp i ps b k =>
    let a := moves (ps.foldl (fun bs p => forget bs p.id) boxes) b; let r := moves boxes k
    (.jp i ps a.1 r.1, a.2 ++ r.2)
  | .jmp i args => (.jmp i args, [])
  | .guard c f r => let a := moves boxes f; let b := moves boxes r; (.guard c a.1 b.1, a.2 ++ b.2)
  | .ret x => (.ret x, [])
  | .unreachable => (.unreachable, [])
def movesAlts (boxes : Boxes) : List (Alt Code) → List (Alt Code) × Log Reason
  | [] => ([], [])
  | .litAlt l b :: as => let a := moves boxes b; let r := movesAlts boxes as; (.litAlt l a.1 :: r.1, a.2 ++ r.2)
  | .ctorAlt t os ss b :: as =>
    let a := moves (ss.foldl (fun bs p => forget bs p.1) (os.foldl forget boxes)) b; let r := movesAlts boxes as
    (.ctorAlt t os ss a.1 :: r.1, a.2 ++ r.2)
def movesOpt (boxes : Boxes) : Option Code → Option Code × Log Reason
  | none => (none, [])
  | some b => let r := moves boxes b; (some r.1, r.2)
end

mutual
theorem moves_fst (bs : Boxes) : ∀ c, (moves bs c).1 = sinkCode bs c
  | .rcDec _ _ k => by simp only [moves, moves_fst bs k, move_eq]
  | .rcInc _ _ k | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .call _ _ _ _ k => by
    simp only [moves, sinkCode, moves_fst _ k]
  | .cases _ as df => by simp only [moves, sinkCode, movesAlts_fst bs as, movesOpt_fst bs df]
  | .jp _ _ b k | .guard _ b k => by simp only [moves, sinkCode, moves_fst _ b, moves_fst _ k]
  | .jmp .. | .ret _ | .unreachable => by simp only [moves, sinkCode]
theorem movesAlts_fst (bs : Boxes) : ∀ as, (movesAlts bs as).1 = sinkAlts bs as
  | [] => by simp only [movesAlts, sinkAlts]
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => by
    simp only [movesAlts, sinkAlts, moves_fst _ b, movesAlts_fst bs as]
theorem movesOpt_fst (bs : Boxes) : ∀ o, (movesOpt bs o).1 = sinkOpt bs o
  | none => by simp only [movesOpt, sinkOpt]
  | some b => by simp only [movesOpt, sinkOpt, moves_fst bs b]
end

/-! ## Cancellation and fusion -/

/-- The count of the decrement that the code comes to after literals and operations. -/
def nextDecrement : Code → Option Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k => nextDecrement k
  | .rcDec _ m _ => some m
  | _ => none

/-- An increment of `n` that goes away takes the next decrement in `k` with it, unless that one is larger. -/
def withDecrement (n : Nat) (k : Code) (v : Except Stop Code) (log : Log Reason) : Log Reason :=
  if v.toOption.isSome && nextDecrement k == some n then answerAgain .rcDec none log else log

/-- What becomes of `rcInc src n` in front of the finished code `k'`, whose log is `log`. An increment that is gone,
or part of the next one, is applied; the next one is then asked again with the sum. -/
def increment (src : VarId) (n : Nat) (k' : Code) (log : Log Reason) : Code × Log Reason :=
  let alone := cancelBorrow src n k'
  let kept := (alone.toOption.getD (.rcInc src n k'),
    judged .rcInc src (alone.mapError .search) :: withDecrement n k' alone log)
  if n == 0 then (k', ⟨.rcInc, src, none⟩ :: log)
  else
    match k' with
    | .rcInc src2 m k2 =>
      if src == src2 then
        let both := cancelBorrow src (n + m) k2
        (both.toOption.getD (.rcInc src (n + m) k2), ⟨.rcInc, src, none⟩ ::
          answerAgain .rcInc (judged .rcInc src (both.mapError Reason.search)).why? (withDecrement (n + m) k2 both log))
      else kept
    | _ => kept

/-- What becomes of `rcDec slot n` in front of the finished code `k'`. -/
def decrement (boxes : Boxes) (slot : VarId) (n : Nat) (k' : Code) : Code × Log Reason :=
  if n == 0 then (k', [⟨.rcDec, slot, none⟩])
  else
    let stays := (.rcDec slot n k', [⟨.rcDec, slot, some (.search k')⟩])
    match k' with
    | .alloc dst tag objs scalars kRest =>
      if n == 1 && containsBox boxes slot && canReuseBox boxes slot tag objs scalars then
        (.reuse dst slot tag objs scalars kRest, [⟨.rcDec, slot, none⟩])
      else stays
    | _ => stays

theorem increment_fst (boxes : Boxes) (src : VarId) (n : Nat) (k : Code) (log : Log Reason) :
    (increment src n (perceusCode boxes k) log).1 = perceusCode boxes (.rcInc src n k) := by
  simp only [increment, perceusCode]
  generalize perceusCode boxes k = k'
  split
  · rfl
  · cases k' with
    | rcInc =>
      simp only
      split
      · simp only [cancelReadOnlyBorrow?]; generalize cancelBorrow _ _ _ = o; cases o <;> rfl
      · simp only [cancelReadOnlyBorrow?]; generalize cancelBorrow _ _ _ = o; cases o <;> rfl
    | _ => simp only [cancelReadOnlyBorrow?]; generalize cancelBorrow _ _ _ = o; cases o <;> rfl

theorem decrement_fst (boxes : Boxes) (slot : VarId) (n : Nat) (k : Code) :
    (decrement boxes slot n (perceusCode boxes k)).1 = perceusCode boxes (.rcDec slot n k) := by
  simp only [decrement, perceusCode]
  generalize perceusCode boxes k = k'
  split
  · rfl
  · cases k' <;> try rfl
    simp only; split <;> rfl

mutual
def traceAlt (boxes : Boxes) : Alt Code → Alt Code × Log Reason
  | .ctorAlt tag ob sb body =>
    let ov1 := ob.foldl forget boxes
    let ov2 := sb.foldl (fun acc p => forget acc p.1) ov1
    let r := trace ov2 body
    (.ctorAlt tag ob sb r.1, r.2)
  | .litAlt l body => let r := trace boxes body; (.litAlt l r.1, r.2)

def traceAltList (boxes : Boxes) : List (Alt Code) → List (Alt Code) × Log Reason
  | [] => ([], [])
  | a :: rest =>
    let r := traceAlt boxes a; let s := traceAltList boxes rest
    (r.1 :: s.1, r.2 ++ s.2)

def traceOpt (boxes : Boxes) : Option Code → Option Code × Log Reason
  | none => (none, [])
  | some d => let r := trace boxes d; (some r.1, r.2)

def trace (boxes : Boxes) : Code → Code × Log Reason
  | .letLit dst ty lit k =>
    let r := trace (forget boxes dst) k; (.letLit dst ty lit r.1, r.2)
  | .letOp dst ty op args k =>
    let r := trace (noteOp boxes dst op args) k; (.letOp dst ty op args r.1, r.2)
  | .alloc dst tag objs scalars k =>
    let r := trace (noteAlloc boxes dst objs scalars) k; (.alloc dst tag objs scalars r.1, r.2)
  | .reuse dst slot tag objs scalars k =>
    let r := trace (noteAlloc boxes dst objs scalars) k; (.reuse dst slot tag objs scalars r.1, r.2)
  | .rcInc src n k =>
    let r := trace boxes k; increment src n r.1 r.2
  | .rcDec slot n k =>
    let r := trace boxes k; let v := decrement boxes slot n r.1
    (v.1, v.2 ++ r.2)
  | .call dst ty fn args k =>
    let r := trace (forget boxes dst) k; (.call dst ty fn args r.1, r.2)
  | .cases scrut alts default? =>
    let a := traceAltList boxes alts; let b := traceOpt boxes default?
    (.cases scrut a.1 b.1, a.2 ++ b.2)
  | .jp id params body k =>
    let ovBody := params.foldl (fun acc p => forget acc p.id) boxes
    let a := trace ovBody body; let r := trace boxes k
    (.jp id params a.1 r.1, a.2 ++ r.2)
  | .jmp id args => (.jmp id args, [])
  | .guard cond fast ref =>
    let a := trace boxes fast; let b := trace boxes ref
    (.guard cond a.1 b.1, a.2 ++ b.2)
  | .ret src => (.ret src, [])
  | .unreachable => (.unreachable, [])
end

mutual
theorem traceAlt_fst (ov : Boxes) : ∀ a, (traceAlt ov a).1 = perceusAlt ov a
  | .ctorAlt _ _ _ b | .litAlt _ b => by simp only [traceAlt, perceusAlt, trace_fst _ b]
theorem traceAltList_fst (ov : Boxes) : ∀ as, (traceAltList ov as).1 = perceusAltList ov as
  | [] => by simp only [traceAltList, perceusAltList]
  | a :: as => by simp only [traceAltList, perceusAltList, traceAlt_fst ov a, traceAltList_fst ov as]
theorem traceOpt_fst (ov : Boxes) : ∀ o, (traceOpt ov o).1 = perceusOpt ov o
  | none => by simp only [traceOpt, perceusOpt]
  | some b => by simp only [traceOpt, perceusOpt, trace_fst ov b]
theorem trace_fst (ov : Boxes) : ∀ c, (trace ov c).1 = perceusCode ov c
  | .rcInc _ _ k => by simp only [trace, trace_fst ov k, increment_fst]
  | .rcDec _ _ k => by simp only [trace, trace_fst ov k, decrement_fst]
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .call _ _ _ _ k => by
    simp only [trace, perceusCode, trace_fst _ k]
  | .cases _ as df => by simp only [trace, perceusCode, traceAltList_fst ov as, traceOpt_fst ov df]
  | .jp _ _ b k | .guard _ b k => by simp only [trace, perceusCode, trace_fst _ b, trace_fst _ k]
  | .jmp .. | .ret _ | .unreachable => by simp only [trace, perceusCode]
end

/-- The records of the fusion, where a decrement that stays has the answer of the move. -/
def join : Log Reason → Log Reason → Log Reason
  | m :: ms, f :: fs =>
    if f.kind = .rcDec then (if f.why?.isSome then { f with why? := m.why? } else f) :: join ms fs
    else f :: join (m :: ms) fs
  | [], fs => fs
  | _, [] => []

def traceDecl (d : Decl) : Decl × Log Reason :=
  let m := moves [] d.body
  let r := trace [] m.1
  ({ d with body := r.1 }, join m.2 r.2)

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl (SinkBoxDrop.runDecl d) := by
  simp only [traceDecl, runDecl, SinkBoxDrop.runDecl, trace_fst, moves_fst]

theorem traceModule_fst (m : Module) : (overDecls traceDecl m).1 = runModule m := by
  simp only [overDecls_fst traceDecl_fst, runModule, fuseModule, SinkBoxDrop.runModule, List.map_map, Function.comp_def]

end LeanNative.Transform.Decision.PerceusReuse
