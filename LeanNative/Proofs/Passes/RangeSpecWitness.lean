import LeanNative.Proofs.Passes.RangeSpecProofs
import LeanNative.Analysis.RangePlan

/-!
# Range specialization: witness, mutant and rejected certificates (`LeanNative.Proofs.Passes.RangeSpecWitness`)

* `model` meets `RangeShimSpec`, so `runModule_passSound` is not vacuous, and `count_fires` runs the
  rewritten loop.
* `unchecked_not_modRefines` refutes the pass without its range check: a product that wraps at `2^64`.
* `Rejected` lists certificates and loops that the checker must refuse, next to the closest accepted one.
-/

namespace LeanNative.Proofs.Passes.RangeSpecWitness
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Analysis.RangeFacts LeanNative.Transform.RangeSpec
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.RangeSpecRules
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (small)

def tag : Val → Nat
  | .imm n => n
  | _ => 0

/-- The `Nat` made from a word. From `2^63` on, `unit` stands for the big number that the C code
    allocates: the contract promises nothing about it. -/
def fromWord (n : Nat) : Val := if n < 2 ^ 63 then .imm n else .unit
theorem fromWord_small {n : Nat} (hn : n < 2 ^ 63) : fromWord n = .imm n := ite_eq_left hn

/-- Immediate `Nat`s of any size; the shims on them are exact. -/
def model : ExtOracle := fun f args h q =>
  match args with
  | [v] =>
    if f = "lean_native_rt_is_scalar" then q (.word .i8 (if small v then 1 else 0)) h
    else if f = "lean_native_rt_unbox" then q (.word .i64 (BitVec.ofNat 64 (tag v))) h
    else match v with
      | .word s w =>
        if f = "lean_native_rt_box" then q (.imm w.toNat) h
        else if toNat.any (fun p => p.1 == f && p.2 == s) then
          q (fromWord (s.clamp w).toNat) h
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
  test _ _ _ hq := hq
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
      | word s w => cases s <;> first | exact False.elim hc | exact ⟨w, rfl, fun hw => fromWord_small hw ▸ hc⟩
      | _ => exact False.elim hc
  size f hi hf v h Q hc := by
    simp only [sizes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases v <;> exact False.elim hc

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
    | _ => none

/-- `i` and `n` immediate, `i ≤ n`. -/
def below : Facts := [.nat 0, .nat 1, .rng 0 0 (2 ^ 31), .rng 1 0 (2 ^ 31), .le 0 1 0]

theorem count_fires : ((runModule (some <| keep below ·) (alone count)).decls.map (·.body) == [count.body]) = false := by
  decide +kernel

theorem count_modRefines : ModRefines model entryAdm (alone count) (runModule (some <| keep below ·) (alone count)) :=
  (runModule_passSound model_spec _ _ trivial).2

/-- The default planner finds a plan for this loop too. -/
theorem count_planned :
    ((runModule LeanNative.Analysis.RangePlan.plan (alone count)).decls.map (·.body) == [count.body]) = false := by
  decide +kernel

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
  have bad := hr [] _ {} _ (by
      intro x hx
      simp only [product, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩) (obsClosed_imm _) he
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
