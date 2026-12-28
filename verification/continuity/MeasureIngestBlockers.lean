import LeanNativeProofs

/-!
# What keeps native functions out of the ingestion theorem

  lake env lean --run verification/continuity/MeasureIngestBlockers.lean FILE.lean ...

The theorem is `ingest_sound_closed_world`, its decided condition `closedPartOKW`. A function meets it if its body and the bodies of
all functions that it reaches are in the fragment. For each native function this prints the constructs that must get a rule first,
and at the end a ranking of the constructs. It proves nothing.

No check is written a second time here. `without` takes constructs out of a body and puts accepted ones in their place, and then the
checks of the fragment run on the result. A construct blocks a body if they fail when all others are taken out and this one
stays. If they fail also without all of them (`other`), a construct of `Construct.outside` counts if it is in the body.
`refused` is the rule for `unsafe` code, `notLowered` a body in the fragment that the compiler did not lower.

A number "covered with a rule for X" is an optimistic upper bound for the fragment only. It supposes that ingest lowers and validates
the code that the rule admits, that all other conditions of the theorem hold for it, and that the theorem can still be proved. The
script checks none of that.

What it does check: it stops if `closedPartOKW` refuses the part that holds all functions called covered here, with what they
reach, or accepts one of the other functions with what it reaches.

The functions are those that `Measure.lean` calls native. A function that two programs contain counts twice.
-/

open Lean (CoreM Json ToJson toJson)
open Lean.Compiler.LCNF (LetValue)
open LeanNative LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics.LCNFImpure
open LeanNative.Transform LeanNative.Proofs.Ingest LeanNative.Proofs.Continuity

abbrev Source := Lean.Compiler.LCNF.Decl .impure
abbrev Callees := List (Lean.Name × CalleeInfo)

inductive Construct where
  | persistent | closureCall | closureMade | wideScalar | stringLit | bigNat | del | reset | decForm | refused | notLowered
  deriving BEq, Repr

def Construct.all : List Construct :=
  [.persistent, .closureCall, .closureMade, .wideScalar, .stringLit, .bigNat, .del, .reset, .decForm, .refused]

/-- No body with one of these is in the fragment. `ofFile` checks that on every body where the others can be judged. -/
def Construct.outside : List Construct :=
  [.persistent, .closureMade, .wideScalar, .stringLit, .bigNat, .del, .reset, .decForm]

def Construct.text : Construct → String
  | .persistent => "count of a persistent object"
  | .closureCall => "call of a closure outside the rule for it"
  | .closureMade => "closure made"
  | .wideScalar => "scalar fields of more than one byte"
  | .stringLit => "string literal"
  | .bigNat => "Nat literal from 2^31"
  | .del => "del"
  | .reset => "reset or reuse"
  | .decForm => "dec by more than one, or checked with known fields"
  | .refused => "code that ingest refuses because of `unsafe`"
  | .notLowered => "in the fragment, but not lowered"

/-- An accepted literal of the scalar type `ty`. -/
def zero (ty : Lean.Expr) : LetValue .impure :=
  match scalarOfType? ty with
  | some .i8 => .lit (.uint8 0)
  | some .i16 => .lit (.uint16 0)
  | some .i32 => .lit (.uint32 0)
  | some .i64 => .lit (.uint64 0)
  | some .usize => .lit (.usize 0)
  | _ => .erased

def valueWithout (gone : Construct → Bool) (ty : Lean.Expr) (v : LetValue .impure) : LetValue .impure :=
  match v with
  | .fvar _ args => if !args.isEmpty && gone .closureCall then .erased else v
  | .pap .. => if gone .closureMade then .erased else v
  | .ctor c _ _ => if !isBoolCtor c && c.ssize > 1 && gone .wideScalar then .erased else v
  | .sproj .. => if scalarOfType? ty != some .i8 && gone .wideScalar then zero ty else v
  | .lit (.str _) => if gone .stringLit then .erased else v
  | .lit (.nat n) => if n ≥ 2 ^ 31 && gone .bigNat then .lit (.nat 0) else v
  | .reset .. | .reuse .. => if gone .reset then .erased else v
  | _ => v

/-- The code with an accepted construct in place of each construct in `gone`. It does not mean the same. -/
partial def without (gone : Construct → Bool) : Lean.Compiler.LCNF.Code .impure → Lean.Compiler.LCNF.Code .impure
  | .let d k => .let { d with value := valueWithout gone d.type d.value } (without gone k)
  | .jp (.mk f n ps ty b) k => .jp (.mk f n ps ty (without gone b)) (without gone k)
  | .cases (.mk t r x alts) => .cases (.mk t r x (alts.map fun a => a.updateCode (without gone a.getCode)))
  | .oset y i a k => .oset y i a (without gone k)
  | .uset y i z k => .uset y i z (without gone k)
  | .sset y i o z ty k => .sset y i o z ty (without gone k)
  | .setTag y c k => .setTag y c (without gone k)
  | .inc y n c p k => .inc y n c (p && !gone .persistent) (without gone k)
  | .dec y n c p objs k =>
    let p := p && !gone .persistent
    if (n != 1 || (objs.isSome && c)) && gone .decForm then .dec y 1 c p none (without gone k)
    else .dec y n c p objs (without gone k)
  | .del y k => if gone .del then without gone k else .del y (without gone k)
  | c => c

/-- The conditions of the fragment about the declaration `d` of `ds`, with the constructs in `gone` taken out of it. -/
def bodyOK (callees : Callees) (ds : List Source) (d : Source) (gone : Construct → Bool) : Bool :=
  match d.value with
  | .extern _ => false
  | .code c =>
    let c := without gone c
    let d := { d with value := .code c }
    declInFragB d && simFragW ds callees 16384 c && CalleesCovered ds callees d && declCallsOK ds callees d &&
      (gone .refused || !refusedUnsafe callees d)

/-- Whether `c` is in the body. -/
def present (d : Source) (c : Construct) : Bool :=
  match d.value with
  | .extern _ => false
  | .code code => without (· == c) code != code

/-- What the body needs, and whether it fails also without these constructs. -/
def needs (callees : Callees) (ds : List Source) (made : List LNIR0.Decl) (d : Source) : List Construct × Bool :=
  let found := Construct.all.filter fun c => !bodyOK callees ds d (· != c)
  if !bodyOK callees ds d found.contains then
    (Construct.outside.filter (present d) ++ if refusedUnsafe callees d then [.refused] else [], true)
  else if found.isEmpty && !loweredIn "" callees [d] made then ([.notLowered], false)
  else (found, false)

/-- The source declarations that `todo` reaches, as in `Measure.lean`. -/
def reached (ds : List Source) : Nat → List Lean.Name → (seen : List Lean.Name := []) → List Lean.Name
  | 0, _, seen | _, [], seen => seen
  | steps + 1, n :: rest, seen =>
    if seen.contains n then reached ds steps rest seen else
      match ds.find? (·.name == n) with
      | some { value := .code c, .. } => reached ds steps (collectCalleeNames 16384 c ++ rest) (n :: seen)
      | some _ => reached ds steps rest (n :: seen)
      | none => reached ds steps rest seen

structure Row where
  file : String
  name : String
  size : Nat
  /-- The condition of the theorem holds. -/
  covered : Bool
  /-- What the own body needs. -/
  body : List String
  /-- What the body and all that it reaches need. -/
  needs : List String
  /-- Functions that it reaches, or itself, that fail for a reason outside the list of constructs. -/
  other : List String
  deriving ToJson

def ofFile (file : String) : CoreM (List Row) := do
  let loops ← Driver.BuildExe.acceptedCopies
  let (raw, fallbacks) ← Driver.BuildExe.ingestValidatedForMode file .hybrid (loops := loops)
  let (ds, callees) ← IngestValidate.localImpureSources "" loops
  let sel := selected file raw fallbacks .x86_64
  let table := ds.map fun d => (d, needs callees ds raw.decls d)
  for (d, found, other) in table do
    if !other then
      if let some c := Construct.outside.find? fun (c : Construct) => present d c && !found.contains c then
        throwError "{d.name} is in the fragment with: {c.text}"
  let found ← table.filterMapM fun (d, own) => do
    let .code c := d.value | return none
    let name := mangleDeclName "" d.name
    if d.params.isEmpty || (sel.findDecl? name).isNone then return none
    let names := reached ds 1000000 [d.name]
    let used := table.filter fun (e, _) => names.contains e.name && !e.params.isEmpty
    let all := used.flatMap fun (_, n) => n.1
    let other := (used.filter (·.2.2)).map fun (e, _) => toString e.name
    let covered := all.isEmpty && other.isEmpty
    if !covered && closedPartOKW "" callees ds names raw.decls then throwError "closedPartOKW accepts {name}"
    return some (names, {
      file, name, covered, other, size := c.size, body := own.1.map (Construct.text ·)
      needs := ((Construct.all ++ [Construct.notLowered]).filter all.contains).map (·.text) : Row })
  -- One part for all covered functions. The theorem speaks about each function of the part.
  let part := (found.flatMap fun (names, r) => if r.covered then names else []).eraseDups
  if !closedPartOKW "" callees ds part raw.decls then throwError "closedPartOKW refuses the covered functions of {file}"
  return found.map (·.2)

/-- Number and size of the functions in `rows` with `p`. -/
def share (rows : List Row) (p : Row → Bool) : Nat × Nat :=
  let rows := rows.filter p
  (rows.length, rows.foldl (fun n r => n + r.size) 0)

def shown (x : Nat × Nat) : String := s!"{x.1} | {x.2}"

/-- The functions that the theorem would cover with rules for the constructs in `have`. -/
def coveredWith (rows : List Row) (ruled : List String) : Nat × Nat :=
  share rows fun r => r.other.isEmpty && r.needs.all ruled.contains

/-- All sublists with `n` entries. -/
def choose : Nat → List String → List (List String)
  | 0, _ => [[]]
  | _, [] => []
  | n + 1, x :: xs => (choose n xs).map (x :: ·) ++ choose (n + 1) xs

def summary (rows : List Row) : List String :=
  let kinds := (Construct.all ++ [Construct.notLowered]).map (·.text) |>.filter fun k => rows.any (·.needs.contains k)
  let line := fun k => s!"| {k} | {shown (share rows (·.body.contains k))} | {shown (share rows (·.needs.contains k))} | " ++
    s!"{shown (coveredWith rows [k])} |"
  let best := (List.range (kinds.length + 1)).map fun n =>
    let sets := (choose n kinds).map fun s => (s, coveredWith rows s)
    let top := sets.foldl (fun b s => if s.2.1 > b.2.1 || (s.2.1 == b.2.1 && s.2.2 > b.2.2) then s else b) (sets.headD ([], 0, 0))
    s!"| {n} | {if n == 0 then "none" else "; ".intercalate top.1} | {shown top.2} |"
  [s!"native: {shown (share rows fun _ => true)}, covered: {shown (share rows (·.covered))}", "",
    "| construct | own body needs it | size | it or a function that it reaches needs it | size | covered with a rule for it alone | size |",
    "|---|---|---|---|---|---|---|"] ++ kinds.map line ++
  [s!"| another reason | | | {shown (share rows (!·.other.isEmpty))} | | |", "",
    "| new rules | the best choice | covered | size |", "|---|---|---|---|"] ++ best ++
  ["", "Functions that fail for another reason: " ++ ", ".intercalate (rows.flatMap (·.other)).eraseDups]

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then IO.eprintln "MeasureIngestBlockers.lean FILE.lean ..."; return 2
  let mut rows := []
  for file in args do
    rows := rows ++ (← Driver.BuildExe.withElaboratedFile file `Main (ofFile file))
  for r in rows do IO.println (toJson r).compress
  for l in summary rows do IO.println l
  return 0
