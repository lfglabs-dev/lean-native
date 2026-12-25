import Lean
/-!
Reads compiled modules for `check_optimize_sweep.sh`, so that nothing is decided from the text of a Lean file.

    lean --run SweepCheck.lean source <module>
    lean --run SweepCheck.lean certs <stage 1 module> <stage 2 module> <stem> <cone>...

`source` prints `<receipt name> <FastCheck samples>` for every function that the module defines.
`certs` succeeds if the two modules prove exactly one certificate for each cone and nothing else besides the
emitter's helper lemmas. The modules must be on `LEAN_PATH`. Whether the kernel accepts them is `leanchecker`'s job.
-/

open Lean

/-- The constants that `module` itself declares. -/
def declared (module : Name) : IO (Environment × List ConstantInfo) := do
  let env ← importModules #[{ module }] {}
  let some idx := env.getModuleIdx? module | throw (.userError s!"{module} is not imported")
  let some data := env.header.moduleData[idx.toNat]? | throw (.userError s!"{module} has no data")
  return (env, data.constants.toList)

/-- `n` if `type` is `UInt64 → … → UInt64` with `n > 0` parameters, otherwise 0. -/
def scalarArity (type : Expr) : Nat :=
  let rec go : Expr → Nat → Nat
    | .forallE _ (.const ``UInt64 []) body _, n => go body (n + 1)
    | .const ``UInt64 [], n => n
    | _, _ => 0
  go type 0

/-- 25 boundary words (all pairs for two parameters) and 256 random samples; more parameters get 256 samples. -/
def samples : Nat → Nat
  | 0 => 0
  | 1 => 25 + 256
  | 2 => 25 * 25 + 256
  | _ => 256

def source (module : Name) : IO Unit := do
  for c in (← declared module).2 do
    if let .defnInfo d := c then
      unless d.name.isInternalDetail do
        let decl := if d.name == `main then "_lean_main" else d.name.mangle "l_"
        IO.println s!"{decl} {samples (scalarArity d.type)}"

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

/-- `certHelperLemmas` of `LeanNative/Driver/Optimize.lean`. -/
def helpers : List String :=
  ["add_lit_assoc", "sub_lit", "and_lit_assoc", "and_ones", "ones_and", "or_ones", "ones_or", "xor_left_comm",
    "xor_cancel_left", "shiftLeft_lit", "ushiftRight_lit", "umod_pow2"].map ("lnir_" ++ ·)

/-- `ref v₀ … = opt v₀ …` for all `v` of type `word`, or `ref = opt` where `word` is `none`. -/
def states (ref opt : Name) (word : Option Expr) (type : Expr) : Bool :=
  let rec go : Expr → Nat → Bool
    | .forallE _ d body _, n => some d == word && go body (n + 1)
    | e, n =>
      let side (f : Name) := mkAppN (.const f []) ((List.range n).reverse.map Expr.bvar).toArray
      match e.eq? with
      | some (_, l, r) => (n > 0 || word.isNone) && l == side ref && r == side opt
      | none => false
  go type 0

/-- The theorems that `module` marks `csimp`; `importModules` alone does not fill the table of all modules. -/
def csimpMarks (env : Environment) (module : Name) : Array Name :=
  match env.getModuleIdx? module with
  | some idx => (Compiler.CSimp.ext.ext.getModuleEntries env idx).filterMap fun
    | .global e => some e.thmName
    | .scoped .. => none
  | none => #[]

/-- The certificates of one module are `<cone><suffix>`, for the functions `<cone><mid>ref` and `<cone><mid>opt`. -/
def certs (module ns : Name) (cones : List String) (mid suffix : String) (word : Option Expr) : IO Unit := do
  let (env, constants) ← declared module
  let bad {α} (what : String) : IO α := throw (.userError s!"{module}: {what}")
  let user (c : ConstantInfo) := privateToUserName c.name
  for c in constants do
    unless c matches .thmInfo _ | .defnInfo _ do bad s!"{user c} is neither a definition nor a theorem"
  for ax in axiomsOf env (constants.map (·.name)) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do bad s!"something rests on {ax}"
  let functions := cones.flatMap fun cone => [s!"{cone}{mid}ref", s!"{cone}{mid}opt"]
  for c in constants do
    let known := if c matches .thmInfo _ then helpers ++ cones.map (· ++ suffix) else functions
    unless (user c).isInternalDetail || known.any (user c == ns.str ·) do bad s!"{user c} is not expected"
  for cone in cones do
    let named (s : String) : IO ConstantInfo :=
      match constants.filter (user · == ns.str s) with
      | [c] => pure c
      | cs => bad s!"{cs.length} declarations named {s}"
    let ref ← named s!"{cone}{mid}ref"
    let opt ← named s!"{cone}{mid}opt"
    let cert ← named s!"{cone}{suffix}"
    unless ref matches .defnInfo _ && opt matches .defnInfo _ && cert matches .thmInfo _ do
      bad s!"{cone}: a function or its certificate is of the wrong kind"
    unless states ref.name opt.name word cert.type do bad s!"{user cert} states something else"
    if word.isNone && !(csimpMarks env module).contains cert.name then bad s!"{user cert} is not marked csimp"

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["source", module] => source module.toName
  | "certs" :: stage1 :: stage2 :: stem :: cones =>
    if cones.isEmpty then throw (.userError "no cones named")
    certs stage1.toName (.mkSimple s!"{stem}Optimized") cones "_" "_csimp" none
    certs stage2.toName (.mkSimple s!"{stem}Certs") cones "_lnir_" "_lnir_veir_cert"
      (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
  | _ => throw (.userError "usage: source <module> | certs <stage 1> <stage 2> <stem> <cone>...")
  return 0
