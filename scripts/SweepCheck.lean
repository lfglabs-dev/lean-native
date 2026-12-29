import Lean
/-!
Reads compiled modules for `check_optimize_sweep.sh`, so that nothing is decided from the text of a Lean file.

    lean --run SweepCheck.lean source <module>
    lean --run SweepCheck.lean certs <source module> <stage 1 module> <stage 2 module> <stem> <cone>...

`source` prints `<receipt name> <FastCheck samples>` for every function that the module defines.
`certs` succeeds if the two modules prove exactly one certificate for each cone, about functions with as many
parameters as the source function has, and nothing else besides the emitter's helper lemmas. The modules must be on `LEAN_PATH`. Whether the kernel accepts them is `leanchecker`'s job.
-/

open Lean

/-- The constants that `module` itself declares. -/
def declared (module : Name) : IO (Environment × List ConstantInfo) := do
  let env ← importModules #[{ module }] {}
  let some idx := env.getModuleIdx? module | throw (.userError s!"{module} is not imported")
  let some data := env.header.moduleData[idx.toNat]? | throw (.userError s!"{module} has no data")
  return (env, data.constants.toList)

/-- `n` if `type` is `word → … → word` with `n > 0` parameters, otherwise 0. -/
def arity (word type : Expr) : Nat :=
  let rec go : Expr → Nat → Nat
    | .forallE _ d body _, n => if d == word then go body (n + 1) else 0
    | e, n => if e == word then n else 0
  go type 0

def uint64 : Expr := mkConst ``UInt64
def bitVec64 : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)

/-- 25 boundary words (all pairs for two parameters) and 256 random samples; more parameters get 256 samples. -/
def samples : Nat → Nat
  | 0 => 0
  | 1 => 25 + 256
  | 2 => 25 * 25 + 256
  | _ => 256

/-- Receipt name and type of every function of `module`, without the four definitions listed below, which Lean adds to a
recursive function `f`. Lean adds others in other cases (`f._unary`, or `T.casesOn` for a type `T`). Those count as
functions, so a program that needs them is refused until they are listed here. -/
def sourceFunctions (module : Name) : IO (List (String × Expr)) := do
  let constants := (← declared module).2
  let added : Name → Bool
    | .str f s => ["_f", "_sunfold", "_unsafe_rec", "match_1"].contains s && constants.any (·.name == f)
    | _ => false
  constants.filterMapM fun c => do
    let .defnInfo d := c | return none
    if added d.name then return none
    return some (if d.name == `main then "_lean_main" else d.name.mangle "l_", d.type)

def source (module : Name) : IO Unit := do
  for (decl, type) in ← sourceFunctions module do
    IO.println s!"{decl} {samples (arity uint64 type)}"

/-- All axioms that `names` rest on, read from the terms (`collectAxioms` believes a table in the module). -/
def axiomsOf (env : Environment) (names : List Name) : Array Name := Id.run do
  let mut todo := names.toArray
  let mut seen : NameSet := names.foldl (·.insert ·) {}
  let mut axioms := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if let some c := env.find? name then
      if c matches .axiomInfo _ then axioms := axioms.push name
      for used in c.getUsedConstantsAsSet do
        unless seen.contains used do
          seen := seen.insert used
          todo := todo.push used
    else axioms := axioms.push name
  return axioms

/-- `WordCertLemmas.certInlineSimpRules` emitted as `private theorem cert_*` in Stage-1/Stage-2 certificates. -/
def helpers : List String :=
  ["cert_u64_toBitVec_cond", "cert_u64_beq_toBitVec", "cert_u64_bne_toBitVec",
   "cert_and_ones", "cert_ones_and", "cert_or_ones", "cert_ones_or",
   "cert_umod_pow2",
   "cert_mba_or_and", "cert_mba_and_or", "cert_mba_xor_shl",
   "cert_mba_or_and_comm", "cert_mba_and_or_comm",
   "cert_mba_xor_two_mul", "cert_mba_xor_two_mul_comm",
   "cert_mba_xor_shl1", "cert_mba_xor_shl1_comm",
   "cert_mba_shl1_xor", "cert_mba_shl1_xor_comm",
   "cert_disjoint_mask_add_eq_or", "cert_disjoint_mask_or_eq_xor",
   "cert_disjoint_mask_lit_add_eq_or", "cert_disjoint_lit_mask_add_eq_or",
   "cert_disjoint_mask_lit_or_eq_xor", "cert_disjoint_lit_mask_or_eq_xor",
   "cert_urem_odd_eq_zero", "cert_zero_eq_urem_odd",
   "cert_urem_odd_ne_zero", "cert_zero_ne_urem_odd",
   "cert_and_const_ushiftRight", "cert_const_and_ushiftRight",
   "cert_or_const_ushiftRight", "cert_const_or_ushiftRight",
   "cert_xor_const_ushiftRight", "cert_const_xor_ushiftRight",
   "cert_and_const_shiftLeft", "cert_const_and_shiftLeft",
   "cert_or_const_shiftLeft", "cert_const_or_shiftLeft",
   "cert_xor_const_shiftLeft", "cert_const_xor_shiftLeft",
   "cert_shiftLeft_shiftLeft", "cert_ushiftRight_ushiftRight",
   "cert_shiftLeft_lit", "cert_ushiftRight_lit",
   "cert_and_left_comm", "cert_or_left_comm",
   "cert_and_cancel_left", "cert_or_cancel_left",
   "cert_and_consts_left", "cert_or_consts_left",
   "cert_and_consts_split", "cert_or_consts_split",
   "cert_and_or_distrib_right", "cert_mask_and_or_distrib",
   "cert_and_xor_distrib_right", "cert_mask_and_xor_distrib",
   "cert_or_and_absorb_self", "cert_or_and_absorb_self_comm",
   "cert_and_or_absorb_self", "cert_and_or_absorb_self_comm",
   "cert_or_mask_and_subsumed", "cert_or_and_mask_subsumed",
   "cert_and_mask_or_subsumed", "cert_mask_and_or_subsumed",
   "cert_or_mask_and_subsumed_left", "cert_or_and_mask_subsumed_left",
   "cert_or_mask_and_subsumed_right", "cert_or_and_mask_subsumed_right",
   "cert_not_or", "cert_not_and",
   "cert_and_not_self", "cert_not_and_self",
   "cert_and_not_self_left", "cert_not_and_self_left",
   "cert_or_not_self", "cert_not_or_self",
   "cert_or_not_self_left", "cert_not_or_self_left",
   "cert_mask_and_mul_pow2_zero", "cert_mask_and_mul_pow2_zero_comm",
   "cert_mask_and_mul_pow2_zero_left", "cert_mask_and_mul_pow2_zero_comm_left",
   "cert_mask_and_mul_pow2_zero_right", "cert_mask_and_mul_pow2_zero_comm_right",
   "cert_mask_and_mul_pow2_cover", "cert_mask_and_mul_pow2_cover_comm",
   "cert_mask_or_mul_pow2_subsumed", "cert_mask_or_mul_pow2_subsumed_comm",
   "cert_mul_pow2_and_mask_cover", "cert_mul_pow2_comm_and_mask_cover",
   "cert_mask_and_udiv_pow2_cover", "cert_mask_or_udiv_pow2_subsumed",
   "cert_mask_and_udiv_pow2_zero", "cert_mask_and_udiv_pow2_zero_left",
   "cert_mask_and_udiv_pow2_zero_right",
   "cert_and_mask_udiv_zero", "cert_mask_and_udiv_zero",
   "cert_mul_consts_left", "cert_mul_consts_right",
   "cert_mul_consts_split", "cert_mul_consts_split_right",
   "cert_udiv_udiv_zero",
   "cert_mul_pow2_and_udiv_zero", "cert_mul_pow2_comm_and_udiv_zero",
   "cert_udiv_and_mul_pow2_zero", "cert_udiv_and_mul_pow2_comm_zero",
   "cert_cond_self", "cert_cond_one_zero_bne",
   "cert_or_pos_bne_zero", "cert_or_pos_bne_zero_comm", "cert_or_pos_bne_zero_mid",
   "cert_ofNat_bne_zero", "cert_ofNat_beq_zero",
   "cert_xor_left_comm", "cert_xor_cancel_left",
   "cert_and_or_distrib_all_left", "cert_and_or_distrib_all_right",
   "cert_and_or_absorb_right", "cert_and_comm_or_absorb_right",
   "cert_or_and_absorb_mid1", "cert_or_and_absorb_mid2",
   "cert_or_and_absorb_mid3", "cert_or_and_absorb_mid4",
   "cert_or_and_absorb_mid5", "cert_or_and_absorb_mid6",
   "cert_and_not_self_right", "cert_not_and_self_right",
   "cert_or_not_self_right", "cert_not_or_self_right",
   "cert_udiv_pow2_and_distrib", "cert_udiv_pow2_or_distrib",
   "cert_mul_pow2_and_distrib_left", "cert_mul_pow2_and_distrib_right",
   "cert_mul_pow2_or_distrib_left", "cert_mul_pow2_or_distrib_right",
   "cert_not_udiv_pow2", "cert_not_mul_pow2_left", "cert_not_mul_pow2_right",
   "cert_udiv_udiv_combine",
   "cert_mul_udiv_pow2_le", "cert_mul_udiv_pow2_le_comm",
   "cert_mul_udiv_pow2_gt", "cert_mul_udiv_pow2_gt_comm",
   "cert_udiv_mul_pow2_le", "cert_udiv_mul_pow2_le_comm",
   "cert_udiv_mul_pow2_gt", "cert_udiv_mul_pow2_gt_comm",
   "cert_udiv_pow2_and_mask_cover", "cert_udiv_pow2_or_mask_subsumed",
   "cert_mask_or_udiv_pow2_subsumed_left", "cert_mask_or_udiv_pow2_subsumed_right",
   "cert_udiv_pow2_and_mask_zero",
   "cert_mul_pow2_or_mask_subsumed", "cert_mul_pow2_comm_or_mask_subsumed",
   "cert_mask_or_mul_pow2_subsumed_left", "cert_mask_or_mul_pow2_subsumed_comm_left",
   "cert_mask_or_mul_pow2_subsumed_right", "cert_mask_or_mul_pow2_subsumed_comm_right",
   "cert_mul_pow2_and_mask_zero", "cert_mul_pow2_comm_and_mask_zero",
   "cert_or_bne_zero", "cert_or_beq_zero", "cert_ushiftRight_ge64"]

/-- `∀ v₀ … : word, ref v₀ … = opt v₀ …` with exactly `n` variables; for `n = 0` this is `ref = opt`. -/
def states (ref opt : Name) (word : Expr) (n : Nat) (type : Expr) : Bool :=
  let side (f : Name) := mkAppN (.const f []) ((List.range n).reverse.map Expr.bvar).toArray
  let rec go : Nat → Expr → Bool
    | k + 1, .forallE _ d body _ => d == word && go k body
    | 0, e => match e.eq? with
      | some (_, l, r) => l == side ref && r == side opt
      | none => false
    | _, _ => false
  go n type

/-- The theorems that `module` marks `csimp`; `importModules` alone does not fill the table of all modules. -/
def csimpMarks (env : Environment) (module : Name) : Array Name :=
  match env.getModuleIdx? module with
  | some idx => (Compiler.CSimp.ext.ext.getModuleEntries env idx).filterMap fun
    | .global e => some e.thmName
    | .scoped .. => none
  | none => #[]

inductive Stage | one | two
  deriving BEq

/-- The certificates of one module are `<cone><suffix>`, for the functions `<cone><mid>ref` and `<cone><mid>opt`.
Stage 1 is about `UInt64`, states `ref = opt`, marked `csimp`, and is public with both functions. Stage 2 is about `BitVec 64`,
states the equation for all arguments, and is private with both functions. `cones` pairs each cone with the number of its parameters. -/
def certs (stage : Stage) (module ns : Name) (cones : List (String × Nat)) : IO Unit := do
  let (mid, suffix, word) := match stage with
    | .one => ("_", "_csimp", uint64)
    | .two => ("_lnir_", "_lnir_veir_cert", bitVec64)
  let (env, constants) ← declared module
  let bad {α} (what : String) : IO α := throw (.userError s!"{module}: {what}")
  let user (c : ConstantInfo) := privateToUserName c.name
  for c in constants do
    unless c matches .thmInfo _ | .defnInfo _ do bad s!"{user c} is neither a definition nor a theorem"
  for ax in axiomsOf env (constants.map (·.name)) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do bad s!"something rests on {ax}"
  let functions := cones.flatMap fun (cone, _) => [s!"{cone}{mid}ref", s!"{cone}{mid}opt"]
  for c in constants do
    -- Lean adds `f.eq_1` for a function `f` that a proof unfolds, and `h._proof_*` for tactic subproofs of private `h ∈ helpers`.
    let isHelperSubproof : Name → Bool
      | .str p s => (s.startsWith "_proof_" || s.startsWith "_simp_") &&
          (helpers.map ns.str).contains p && isPrivateName c.name
      | _ => false
    let known := if c matches .thmInfo _ then
        (helpers ++ cones.map (·.1 ++ suffix)).map ns.str ++ functions.map (ns.str · |>.str "eq_1")
      else functions.map ns.str
    unless known.contains (user c) || (c matches .thmInfo _ && isHelperSubproof (user c)) do
      bad s!"{user c} is not expected"
    if (helpers.map ns.str).contains (user c) && !isPrivateName c.name then bad s!"{user c} is not private"
  for (cone, n) in cones do
    let named (s : String) : IO ConstantInfo :=
      match constants.filter (user · == ns.str s) with
      | [c] => pure c
      | cs => bad s!"{cs.length} declarations named {s}"
    let ref ← named s!"{cone}{mid}ref"
    let opt ← named s!"{cone}{mid}opt"
    let cert ← named s!"{cone}{suffix}"
    unless ref matches .defnInfo _ && opt matches .defnInfo _ && cert matches .thmInfo _ do
      bad s!"{cone}: a function or its certificate is of the wrong kind"
    unless arity word ref.type == n && arity word opt.type == n do
      bad s!"{cone}: a function does not have the {n} parameters of the source"
    unless states ref.name opt.name word (if stage == .one then 0 else n) cert.type do
      bad s!"{user cert} states something else"
    for c in [ref, opt, cert] do
      unless isPrivateName c.name == (stage == .two) do bad s!"{user c} is private in stage 1 or public in stage 2"
    if stage == .one && !(csimpMarks env module).contains cert.name then bad s!"{user cert} is not marked csimp"

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["source", module] => source module.toName
  | "certs" :: src :: stage1 :: stage2 :: stem :: names =>
    if names.isEmpty then throw (.userError "no cones named")
    let functions ← sourceFunctions src.toName
    let cones ← names.mapM fun cone => do
      let n := match functions.filter (·.1 == "l_" ++ cone) with
        | [(_, type)] => arity uint64 type
        | _ => 0
      if n == 0 then throw (.userError s!"{src}: no single function {cone} on UInt64")
      return (cone, n)
    certs .one stage1.toName (.mkSimple s!"{stem}Optimized") cones
    certs .two stage2.toName (.mkSimple s!"{stem}Certs") cones
  | _ => throw (.userError "usage: source <module> | certs <source> <stage 1> <stage 2> <stem> <cone>...")
  return 0
