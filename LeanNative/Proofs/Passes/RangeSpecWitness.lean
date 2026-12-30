import LeanNative.Proofs.Passes.RangeSpecProofs
import LeanNative.Analysis.RangePlan

/-!
# Range specialization: witness, mutant and rejected certificates (`LeanNative.Proofs.Passes.RangeSpecWitness`)

* `model` meets `RangeShimSpec`, so `runModule_passSound` is not vacuous, and `count_fires` runs the
  rewritten loop.
* `unchecked_not_modRefines` refutes the pass without its range check: a product that wraps at `2^64`.
* `Not an object` shows that a variable which does not hold an object is never tested.
* `Rejected` lists certificates and loops that the checker must refuse, next to the closest accepted one.
-/

namespace LeanNative.Proofs.Passes.RangeSpecWitness
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Analysis.RangeFacts LeanNative.Transform.RangeSpec
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.RangeSpecRules
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (small)
open LeanNative.Analysis.ObjTypes (typed outside)
open LeanNative.Proofs.Passes.ObjTypes (ObjExt)
open LeanNative.Proofs.Ingest (isObjVal)

def tag : Val → Nat
  | .imm n => n
  | _ => 0

/-- What the C code of `is_scalar` answers: the lowest bit. `unit` is `box(0)`. -/
def lowBit : Val → Bool
  | .word _ w => w.getLsbD 0
  | .unit => true
  | v => small v

/-- The law `test` is true of the C code for objects, and was false for the word `3` and for `unit`. -/
theorem lowBit_small : (∀ v, isObjVal v = true → lowBit v = small v) ∧
    lowBit (.word .i64 3) ≠ small (.word .i64 3) ∧ lowBit .unit ≠ small .unit :=
  ⟨fun v hv => by cases v with | word | unit => cases hv | _ => rfl, by decide, by decide⟩

/-- Immediate `Nat`s of any size; the shims on them are exact, and `is_scalar` looks at the lowest bit. -/
def model : ExtOracle := fun f args h q =>
  match args with
  | [v] =>
    if f = "lean_native_rt_is_scalar" then q (.word .i8 (if lowBit v then 1 else 0)) h
    else if f = "lean_native_rt_unbox" then q (.word .i64 (BitVec.ofNat 64 (tag v))) h
    else match v with
      | .word s w =>
        if f = "lean_native_rt_box" then q (.imm w.toNat) h
        else if toNat.any (fun p => p.1 == f && p.2 == s) then
          q (.imm (s.clamp w).toNat) h
        else False
      | .imm n => match ofNat.lookup f with
        | some s => q (.word s (s.clamp (BitVec.ofNat 64 n))) h
        | none => False
      | _ => False
  | [.imm n, .imm m] =>
    match arith? f, cmp? f with
    | some op, _ => q (.imm (op.eval n m)) h
    | none, some op => q (.word .i8 (if op.eval n m then 1 else 0)) h
    | none, none => False
  | _ => False

theorem model_spec : RangeShimSpec model where
  test v hv _ _ hq := by
    show _; rw [← lowBit_small.1 v hv] at hq; exact hq
  unbox v _ := ⟨_, fun _ hv _ => by rw [hv]; rfl, fun _ hq => hq⟩
  box n hn h Q hq := by
    show Q (.imm (BitVec.ofNat 64 n).toNat) h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hq
  arith op _ _ _ _ _ _ _ hc := by cases op <;> exact hc
  cmp op _ _ _ _ _ _ hc := by cases op <;> exact hc
  ofNat f s hf _ _ _ _ hc := by
    simp only [ofNat, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hc
  toNat f s hf v h Q hc := by
    simp only [toNat, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases v with
      | word s w => cases s <;> first | exact False.elim hc | exact ⟨w, rfl, fun _ => hc⟩
      | _ => exact False.elim hc
  size f hi hf v h Q hc := by
    simp only [sizes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases v <;> exact False.elim hc

/-- The model keeps to the C signatures. -/
theorem model_objExt (sigs) : ObjExt sigs model := by
  intro f s hs vs h Q hv hh he
  clear hv
  have word : ∀ {g t}, f = g → outside sigs g = some t → t.2 = false → s.2 = true → ∀ r, isObjVal r = true := by
    rintro g t rfl h1 h2 h3
    rw [hs, Option.some.injEq] at h1; rw [h1, h2] at h3; cases h3
  unfold model at he ⊢
  split at he
  · rename_i v
    dsimp only at he ⊢
    by_cases h1 : f = "lean_native_rt_is_scalar"
    · rw [ite_eq_left h1] at he ⊢; exact ⟨he, fun hb => word h1 rfl rfl hb _, hh⟩
    rw [ite_eq_right h1] at he ⊢
    by_cases h2 : f = "lean_native_rt_unbox"
    · rw [ite_eq_left h2] at he ⊢; exact ⟨he, fun hb => word h2 rfl rfl hb _, hh⟩
    rw [ite_eq_right h2] at he ⊢
    cases v with
    | word =>
      dsimp only at he ⊢
      split at he
      · rename_i h3; rw [ite_eq_left h3]; exact ⟨he, fun _ => rfl, hh⟩
      · rename_i h3; rw [ite_eq_right h3]
        split at he
        · rename_i h4; rw [ite_eq_left h4]; exact ⟨he, fun _ => rfl, hh⟩
        · exact he.elim
    | imm =>
      dsimp only at he ⊢
      cases hl : ofNat.lookup f with
      | none => rw [hl] at he; exact he.elim
      | some =>
        rw [hl] at he
        have : f ∈ ofNat.map (·.1) := by
          obtain ⟨l, r, hr, -⟩ := List.lookup_eq_some_iff.mp hl
          rw [hr]; simp
        simp only [ofNat, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this
        refine ⟨he, fun hb => ?_, hh⟩
        rcases this with hf | hf | hf | hf <;> exact word hf rfl rfl hb _
    | ptr | unit => exact he.elim
  · dsimp only at he ⊢
    cases ha : arith? f with
    | some => rw [ha] at he; exact ⟨he, fun _ => rfl, hh⟩
    | none =>
      cases hc : cmp? f with
      | none => rw [ha, hc] at he; exact he.elim
      | some op =>
        rw [ha, hc] at he
        have hf : cmpSym op = f := eq_of_beq (List.find?_some (p := (cmpSym · == f)) hc)
        exact ⟨he, fun hb => by cases op <;> exact word hf.symm rfl rfl hb _, hh⟩
  · exact he.elim

abbrev obj : LNIRType := .obj
def nat (d : VarId) (op : Arith) (a b : VarId) (k : Code) : Code := .call d obj op.sym [a, b] k
def one (d : VarId) (k : Code) : Code := .letLit d obj (.imm 1) k
def again (args : List VarId) : Code := .call 9 obj "f" args (.ret 9)

/-- `f i n acc := if i < n then step else acc`, or with another comparison. -/
def loop (step : Code) (test : Cmp := .lt) : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }, { id := 2, ty := .obj }],
    retTy := .obj, recursive := true, body :=
      .call 3 (.scalar .i8) (cmpSym test) [0, 1] <|
      .cases 3 [.litAlt (.word .i8 0) (.ret 2), .litAlt (.word .i8 1) step] none }

/-- `f (i + 1) n (acc + 1)`. -/
def count : Decl := loop (one 4 <| nat 5 .add 0 4 <| nat 6 .add 2 4 <| again [5, 1, 6])

def alone (d : Decl) : Module := { moduleName := "test", decls := [d] }

/-- A plan that keeps `cert` in the loop `d`; the entry tests establish each fact. -/
def keep (cert : Facts) (d : Decl) : Plan where
  cfg := { M := 20, loop := some { fn := "f", id := 9, params := d.params, cert }, strict := true }
  tests := (natsOf cert).map (.small · (2 ^ 31)) ++ cert.filterMap fun
    | .rng x lo _ => if lo = 0 then none else some (.least x lo)
    | .le x y 0 => some (.le x y)
    | .fld x i hi => some (.field x i hi)
    | _ => none

/-- `i` and `n` immediate, `i ≤ n`. -/
def below : Facts := [.nat 0, .nat 1, .rng 0 0 (2 ^ 31), .rng 1 0 (2 ^ 31), .le 0 1 0]

theorem count_fires : ((runModule (some <| keep below ·) (alone count)).decls.map (·.body) == [count.body]) = false := by
  decide +kernel

theorem count_modRefines : ModRefines model entryAdm (alone count) (runModule (some <| keep below ·) (alone count)) :=
  (runModule_passSound model_spec _ _ (model_objExt _)).2

/-- The default planner finds a plan for this loop too. -/
theorem count_planned :
    ((runModule LeanNative.Analysis.RangePlan.plan (alone count)).decls.map (·.body) == [count.body]) = false := by
  decide +kernel

/-- The same loop, but each round hands its number to another function. -/
def feed : Decl := loop (one 4 <| nat 5 .add 0 4 <| .call 7 obj "g" [0] <| nat 6 .add 2 7 <| again [5, 1, 6])

/-- `feed`, with the signature of `g`, without which no plan is asked for. -/
def fed : Module := { alone feed with externSigs := [("g", [.obj], .obj)] }

/-- The default planner leaves it alone, because a round does too little besides the call. The checker would take a plan. -/
theorem feed_unplanned :
    ((runModule LeanNative.Analysis.RangePlan.plan fed).decls.map (·.body) == [feed.body]) = true ∧
    ((runModule (some <| keep below ·) fed).decls.map (·.body) == [feed.body]) = false := by
  decide +kernel

/-- `f x w := if x = 0 then w else f (x - 1) (w >>> 1)`: the `Nat` only counts the rounds of a loop on words.
    `more` may add to a round. -/
def countdown (more : Code → Code := id) : Decl :=
  let step := one 4 <| more <| nat 5 .sub 0 4 <| .letLit 6 i64 (.word .i64 1) <| .letOp 7 i64 (.lshr .i64) [1, 6] <|
    .call 9 i64 "f" [5, 7] (.ret 9)
  { name := "f", params := [{ id := 0, ty := .obj }, { id := 1, ty := i64 }], retTy := i64, recursive := true, body :=
      .letLit 2 obj (.imm 0) <| .call 3 (.scalar .i8) (cmpSym .eq) [0, 2] <|
      .cases 3 [.litAlt (.word .i8 1) (.ret 1), .litAlt (.word .i8 0) step] none }

/-- To count down is reason enough for a plan. It is not if a round also calls another function or allocates, which
    takes far longer than the two operations on the counter. -/
theorem countdown_planned :
    (LeanNative.Analysis.RangePlan.plan countdown).isSome = true ∧
    (LeanNative.Analysis.RangePlan.plan (countdown (.call 8 i64 "g" [1] ·))).isSome = false ∧
    (LeanNative.Analysis.RangePlan.plan (countdown (.alloc 8 1 [0] [] ·))).isSome = false := by
  decide +kernel

/-- `f i r acc := if i < r.1 then f (i + 1) r (acc + i * i % 7) else acc`: each round reads its bound again. The
    `n` literals stand for the rest of a longer body. The round changes the heap if `touch`, and passes on `r`. -/
def fetched (n : Nat) (touch : Bool := true) (r : VarId := 1) : Decl :=
  let rest := nat 6 .mul 0 0 <| nat 7 .mod 6 5 <| nat 8 .add 2 7 <| nat 11 .add 0 4 <| again [11, r, 8]
  let rest := if touch then .rcInc 1 1 <| .rcDec 1 1 rest else rest
  let step := one 4 <| (List.range n).foldr (fun _ => .letLit 5 obj (.imm 7)) (.letLit 5 obj (.imm 7) rest)
  let round := .cases 10 [.litAlt (.word .i8 0) (.ret 2), .litAlt (.word .i8 1) step] none
  { loop .unreachable with
    body := .letOp 3 obj (.projObj 0) [1] <| .call 10 (.scalar .i8) (cmpSym .lt) [0, 3] round }

/-- If the heap stays as it is and every round gets the same `r`, one test of its field before the loop is enough;
    what remains is a test of the sum, variable 8.
    If the round changes the heap, or passes on another object, the field may be another one each time. -/
theorem fetched_once :
    [(false, 1), (true, 1), (false, 2)].map (fun (touch, r) =>
      (LeanNative.Analysis.RangePlan.plan (fetched 0 touch r)).map fun p =>
        (p.tests.contains (.field 1 0 (2 ^ 31 - 1)), p.cfg.hints.map (·.1))) =
      [some (true, [8]), some (false, [3]), some (false, [3])] := by
  decide +kernel

/-- In a short body the default planner tests the bound, variable 3, at the start of a round (and with dead boxed
    `.imm` literals elided by `litRule`, 25 dead-object literals still fit inside the early-test budget). Once the body
    is genuinely long (`n = 55`), it tests the next `i`, variable 11, at the end, so that only the tail call is there
    twice. -/
theorem fetched_planned :
    [0, 25, 55].map (fun n => (LeanNative.Analysis.RangePlan.plan (fetched n)).map (·.cfg.hints.map (·.1))) =
      [some [3], some [3], some [11]] := by
  decide +kernel

/-- The checker decides this, not the planner: does it take the bound on field 0 of `r` as an invariant? The sum,
    variable 8, is tested in each round, because an addition that may need a big number also changes the heap. -/
def holds (d : Decl) (hints : List (VarId × Nat) := [(8, 2 ^ 40)]) : Bool :=
  let p := keep [.nat 0, .rng 0 0 (2 ^ 31), .nat 2, .rng 2 0 (2 ^ 40), .fld 1 0 (2 ^ 31)] d
  (trDecl { p with cfg := { p.cfg with hints } } d).toOption.isSome

theorem field_kept : holds (fetched 0 false) = true ∧ holds (fetched 0 true) = false ∧
    holds (fetched 0 false 2) = false ∧ holds (fetched 0 false) [] = false := by decide +kernel

/-! ## The planted fault: word arithmetic without the range check -/

def product : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }], retTy := .obj, body :=
      nat 2 .mul 0 1 (.ret 2) }

def unchecked : Decl := { product with
  body := .call 3 i64 "lean_native_rt_unbox" [0] <| .call 4 i64 "lean_native_rt_unbox" [1] <|
  .letOp 5 i64 (.mul .i64) [3, 4] <| .call 2 obj "lean_native_rt_box" [5] (.ret 2) }

theorem obsClosed_imm (n : Nat) : ObsClosed [] (fun v _ => v = .imm n) := by
  intro v1 h1 v2 h2 hE hQ
  subst hQ
  simp only [ObsEquiv, observe, List.map_nil, Prod.mk.injEq, and_true] at hE
  cases v2 with
  | imm m => simp only [denote, denoteAux, Option.some.injEq, ValTree.imm.injEq] at hE; rw [hE]
  | word => simp [denote, denoteAux] at hE
  | unit => simp [denote, denoteAux] at hE
  | ptr a =>
    simp only [denote, denoteAux] at hE
    cases hl : h2.lookup? a with
    | none => simp [hl] at hE
    | some o =>
      cases hc : denoteListAux h2.cells.length h2 o.objs with
      | none => simp [hl, hc] at hE
      | some cs => simp [hl, hc] at hE

/-- `2^32 * 2^32` is not zero. -/
theorem unchecked_not_modRefines : ¬ ModRefines model entryAdm (alone product) (alone unchecked) := by
  intro r
  obtain ⟨d, hd, _, hr⟩ := r "f" product rfl
  cases hd
  have he : OmniEval (progOf model (alone product)) [(0, .imm (2 ^ 32)), (1, .imm (2 ^ 32))] [] {} product.body
      (fun v _ => v = .imm (2 ^ 64)) := by
    refine .callExtern (Qmid := fun v _ => v = .imm (2 ^ 64)) rfl rfl ?_ ?_
    · show Val.imm (2 ^ 32 * 2 ^ 32) = _; rfl
    · rintro _ _ rfl; exact .ret rfl rfl rfl
  have bad := hr [] _ {} _ ⟨by
      intro x hx
      simp only [product, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩, by
      intro x hx
      change x ∈ [1, 0] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨_, rfl, rfl⟩, fun _ hp => nomatch hp⟩ (obsClosed_imm _) he
  cases bad with
  | callInternal _ hf => cases hf
  | callExtern ha _ hx hk =>
  cases ha
  cases hk _ _ hx with
  | callInternal _ hf => cases hf
  | callExtern ha _ hx hk =>
  cases ha
  cases hk _ _ hx with
  | letOp ha hv hk =>
  cases ha; cases hv
  cases hk with
  | callInternal _ hf => cases hf
  | callExtern ha _ hx hk =>
  cases ha
  cases hk _ _ hx with
  | ret hx _ hq => cases hx; cases hq

/-! ## Not an object: not tested -/

/-- `f x w` with body `c`; `x` is an object and `w` is a word. -/
def pair (c : Code) : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }, { id := 1, ty := i64 }], retTy := .obj, body := c }

/-- Does the checker insert the test that a planner asks for on `x`? -/
def tests (x : VarId) (c : Code) : Bool :=
  let out (hints : List (VarId × Nat)) := (trDecl { cfg := { M := 20, hints }, tests := [] } (pair c)).toOption
  (out [(x, 2 ^ 31)]).isSome && out [(x, 2 ^ 31)] != out []

/-- A parameter of a join point, by its declared type. -/
theorem join_param : tests 10 (.jp 1 [{ id := 10, ty := .obj }] (.ret 0) (.jmp 1 [0])) = true ∧
    tests 10 (.jp 1 [{ id := 10, ty := i64 }] (.ret 0) (.jmp 1 [1])) = false ∧
    tests 10 (.jp 1 [{ id := 10, ty := .unit }] (.ret 0) (.jmp 1 [1])) = false := by decide +kernel
/-- The result of a call. -/
theorem call_result : tests 3 (.call 3 obj "g" [0] (.ret 0)) = true ∧
    tests 3 (.call 3 i64 "g" [0] (.ret 0)) = false ∧ tests 3 (.call 3 .unit "g" [0] (.ret 0)) = false := by decide +kernel
/-- The result of an operation. The address of a function has the type `.obj`, and it is not an object. -/
theorem op_result : tests 3 (.letOp 3 obj (.projObj 0) [0] (.ret 0)) = true ∧
    tests 3 (.letOp 3 i64 (.copy) [1] (.ret 0)) = false ∧
    tests 3 (.letOp 3 obj (.fnAddr "g") [] (.ret 0)) = false := by decide +kernel
/-- The parameters of the function. -/
theorem entry_param :
    (trDecl { cfg := { M := 20 }, tests := [.small 0 (2 ^ 31)] } (pair (.ret 0))).toOption.isSome = true ∧
    (trDecl { cfg := { M := 20 }, tests := [.small 1 (2 ^ 31)] } (pair (.ret 0))).toOption.isSome = false := by
  decide +kernel

/-- A field, only if the body itself reads it on entry, so that the object has it, and as an object: not behind a
    call or a branch, not another field, not of a variable the body binds, and not a word. -/
theorem entry_field :
    let ok (c : Code) := (trDecl { cfg := { M := 20 }, tests := [.field 0 1 (2 ^ 31)] } (pair c)).toOption.isSome
    let read : Code := .letOp 3 obj (.projObj 1) [0] (.ret 0)
    ok read = true ∧ ok (.ret 0) = false ∧ ok (.call 4 i64 "g" [0] read) = false ∧ ok (.cases 1 [] read) = false ∧
    ok (.letOp 3 obj (.projObj 0) [0] (.ret 0)) = false ∧ ok (.letOp 0 obj (.projObj 0) [0] read) = false ∧
    ok (.letOp 3 i64 (.projObj 1) [0] (.ret 0)) = false := by decide +kernel

/-- `count`, and a function that calls it. -/
def called (c : Code) : Module := { moduleName := "test", decls := [count, { pair c with name := "g" }] }
def rewrites (m : Module) : Bool :=
  !((runModule (some <| keep below ·) m).decls.map (·.body) == m.decls.map (·.body))
theorem untyped_same (plan : Decl → Option Plan) (m : Module) (h : typed m = false) : runModule plan m = m := by
  simp [runModule, h]
/-- One word, or the address of a function, passed for an object, or one callee without a signature, and the
    module stays as it was. -/
theorem untyped_module : rewrites (called (.call 3 obj "f" [0, 0, 0] (.ret 3))) = true ∧
    typed (called (.call 3 obj "f" [0, 1, 0] (.ret 3))) = false ∧
    typed (called (.letOp 4 obj .copy [1] (.call 3 obj "f" [0, 4, 0] (.ret 3)))) = false ∧
    typed (called (.letOp 4 obj (.fnAddr "f") [] (.call 3 obj "f" [0, 4, 0] (.ret 3)))) = false ∧
    typed (called (.call 3 obj "unknown" [0] (.ret 3))) = false := by decide +kernel

/-! ## The limit `2^63`, exactly -/

/-- Is `d := f args` rewritten under the facts `Γ`? -/
def takes (Γ : Facts) (f : String) (args : List VarId) : Bool := (callRule 20 Γ 9 obj f args).isSome
def upTo (a b : Nat) : Facts := [.nat 0, .nat 1, .rng 0 0 a, .rng 1 0 b]

theorem sum_limit : takes (upTo (2 ^ 62) (2 ^ 62 - 1)) Arith.add.sym [0, 1] = true ∧
    takes (upTo (2 ^ 62) (2 ^ 62)) Arith.add.sym [0, 1] = false ∧
    takes (upTo (2 ^ 63 - 1) (2 ^ 63 - 1)) Arith.add.sym [0, 1] = false := by decide +kernel
/-- `7 * 1317624576693539401 = 2^63 - 1`. -/
theorem product_limit : takes (upTo 7 1317624576693539401) Arith.mul.sym [0, 1] = true ∧
    takes (upTo (2 ^ 31) (2 ^ 32)) Arith.mul.sym [0, 1] = false ∧
    takes (upTo (2 ^ 32) (2 ^ 32)) Arith.mul.sym [0, 1] = false := by decide +kernel
/-- A 64-bit word becomes a `Nat` without allocation only below `2^63`; narrower words always do. -/
theorem word_limit : takes [.rng 0 0 (2 ^ 63 - 1)] "lean_native_rt_uint64_to_nat" [0] = true ∧
    takes [.rng 0 0 (2 ^ 63)] "lean_native_rt_uint64_to_nat" [0] = false ∧
    takes [] "lean_native_rt_uint64_to_nat" [0] = false ∧
    takes [] "lean_native_rt_usize_to_nat" [0] = false ∧
    takes [] "lean_native_rt_uint32_to_nat" [0] = true := by decide +kernel

/-! ## Certificates the checker refuses -/

/-- Does the checker take loop invariant `cert` for `f i n acc := if i < n then step else acc`?
    The entry tests establish each fact, so a refusal comes from the back edge. -/
def accepts (cert : Facts) (step : Code) (test : Cmp := .lt) : Bool :=
  match trDecl (keep cert (loop step test)) (loop step test) with
  | .ok _ => true
  | .error _ => false

theorem step_one : accepts below (one 4 <| nat 5 .add 0 4 <| again [5, 1, 2]) = true := by decide +kernel
/-- Planted fault: `≤` where the loop needs `<`. After `i ≤ n` the next `i` may be `n + 1`. -/
theorem le_for_lt : accepts below (one 4 <| nat 5 .add 0 4 <| again [5, 1, 2]) .le = false := by decide +kernel

/-- Planted fault: "not less" is not "greater"; the two numbers may be equal. -/
theorem not_less : decided (learn [] Cmp.lt.rel.not 0 1) ⟨false, false, true⟩ 0 1 = none ∧
    decided (learn [] Cmp.lt.rel.not 0 1) Cmp.lt.rel 0 1 = some false := by decide +kernel
/-- `i ≤ n` and `i ≠ n` give `i < n`; without the first nothing follows. -/
theorem not_equal : decided (learn [.le 0 1 0] Cmp.eq.rel.not 0 1) Cmp.lt.rel 0 1 = some true ∧
    decided (learn [] Cmp.eq.rel.not 0 1) Cmp.lt.rel 0 1 = none := by decide +kernel
/-- A fact goes when its variable is bound again. -/
theorem bound_again : decided (kill (learn [] Cmp.lt.rel 0 1) 0) Cmp.lt.rel 0 1 = none := by decide +kernel

/-- The sum may pass any bound, up to and over `2^64`. -/
theorem no_bound : accepts [.nat 2, .rng 2 0 (2 ^ 31)] (nat 5 .add 2 2 <| again [0, 1, 5]) = false := by decide +kernel
theorem no_bound_mul : accepts [.nat 2, .rng 2 0 (2 ^ 31)] (nat 5 .mul 2 2 <| again [0, 1, 5]) = false := by decide +kernel

/-- Step 0 keeps `i ≤ n`, and proves no progress. -/
theorem step_zero : accepts below (.letLit 4 obj (.imm 0) <| nat 5 .add 0 4 <| again [5, 1, 2]) = true := by decide +kernel
theorem step_zero_progress : accepts (.rng 0 1 (2 ^ 31) :: below)
    (.letLit 4 obj (.imm 0) <| nat 5 .mul 0 4 <| again [5, 1, 2]) = false := by decide +kernel
/-- A step of unknown size may jump over `n`. -/
theorem step_unknown : accepts (.nat 2 :: .rng 2 0 (2 ^ 31) :: below)
    (nat 5 .add 0 2 <| again [5, 1, 2]) = false := by decide +kernel
theorem step_two : accepts below (.letLit 4 obj (.imm 2) <| nat 5 .add 0 4 <| again [5, 1, 2]) = false := by decide +kernel

/-- Counting down past 0: `i - 1` is 0 at 0, so `1 ≤ i` is not kept, and `0 ≤ i` is. -/
theorem down_past_zero : accepts (.rng 0 1 (2 ^ 31) :: below) (one 4 <| nat 5 .sub 0 4 <| again [5, 1, 2]) = false := by
  decide +kernel
theorem down_to_zero : accepts below (one 4 <| nat 5 .sub 0 4 <| again [5, 1, 2]) = true := by decide +kernel

/-- The bound falls while `i` stays. -/
theorem bound_changes : accepts below (one 4 <| nat 5 .add 0 4 <| nat 6 .sub 1 4 <| again [5, 6, 2]) = false := by
  decide +kernel

/-- `n` was the size of `acc`; the next `acc` is another array, whose size says nothing about `i`. -/
theorem array_replaced : accepts below
    (one 4 <| nat 5 .add 0 4 <| .call 6 obj "g" [2] <| .call 7 obj "lean_native_rt_array_get_size" [6] <|
      again [5, 7, 6]) = false := by decide +kernel

/-- Two back edges: every one has to keep the invariant. -/
theorem two_edges : accepts below (.cases 2 [.litAlt (.imm 0) (one 4 <| nat 5 .add 0 4 <| again [5, 1, 2])]
    (some (one 7 <| nat 8 .sub 0 7 <| again [8, 1, 2]))) = true := by decide +kernel
theorem two_edges_one_bad : accepts below (.cases 2 [.litAlt (.imm 0) (one 4 <| nat 5 .add 0 4 <| again [5, 1, 2])]
    (some (nat 8 .add 0 1 <| again [8, 1, 2]))) = false := by decide +kernel

/-- An inner join point that is itself a loop: its body runs again, so it may not use what `i < n` said
    about a parameter that it changes. Its certificate speaks about its own parameters `10` and `12`. -/
def inner (cert : Facts) (step : Code) : Bool :=
  let d := loop (.jp 1 [{ id := 10, ty := .obj }, { id := 12, ty := .obj }]
    (.call 11 (.scalar .i8) "lean_native_rt_nat_dec_lt" [10, 12] <|
      .cases 11 [.litAlt (.word .i8 0) (again [10, 12, 2]), .litAlt (.word .i8 1) step] none) (.jmp 1 [0, 1]))
  let cfg : Cfg :=
    { M := 20, certs := [(1, cert)], strict := true
      loop := some { fn := "f", id := 9, params := d.params, cert := below } }
  match trDecl { cfg, tests := [.small 0 (2 ^ 31), .small 1 (2 ^ 31), .le 0 1] } d with
  | .ok _ => true
  | .error _ => false

/-- `j` and `m` immediate, `j ≤ m`. -/
def within : Facts := [.nat 10, .nat 12, .rng 10 0 (2 ^ 31), .rng 12 0 (2 ^ 31), .le 10 12 0]

theorem inner_kept : inner within (one 4 <| nat 5 .add 10 4 <| .jmp 1 [5, 12]) = true := by decide +kernel
/-- The inner loop is entered below `n`, not at 1 or more. -/
theorem inner_entry_bad : inner (.rng 10 1 (2 ^ 31) :: within) (one 4 <| nat 5 .add 10 4 <| .jmp 1 [5, 12]) = false := by
  decide +kernel
theorem inner_edge_bad : inner within (nat 5 .add 10 10 <| .jmp 1 [5, 12]) = false := by decide +kernel
/-- The outer `i ≤ n` is not a fact about the inner parameters unless the inner certificate says so. -/
theorem inner_says_nothing : inner [] (one 4 <| nat 5 .add 10 4 <| .jmp 1 [5, 12]) = false := by decide +kernel

/-- A jump into a loop from outside its scope (an irreducible graph) has no header to check against. -/
theorem out_of_scope : accepts below (.jp 1 [] (.jmp 2 []) <| .jp 2 [] (.jmp 1 []) (.jmp 1 [])) = false := by decide +kernel

/-- A certificate may not name a local variable, a comparison, or a parameter twice. -/
theorem local_variable : accepts [.nat 4] (one 4 <| again [4, 1, 2]) = false := by decide +kernel
theorem outcome : accepts [.cmp 3 Cmp.lt.rel 0 1] (again [0, 1, 2]) = false := by decide +kernel

end LeanNative.Proofs.Passes.RangeSpecWitness
