import LeanNative.IR.LNIR0
import LeanNative.Backend.RuntimeAbi

/-!
# Which variables hold objects (`LeanNative.Analysis.ObjTypes`)

`OmniEval` does not look at declared types, so "declared `.obj`" alone says nothing about a value.
`typed m` checks that it does: every value bound under the type `.obj` comes from an operation that
yields an object, or from a call whose signature says so, and every argument, join argument and result
that is declared `.obj` is such a variable. `Proofs.Passes.ObjTypesProofs` proves what follows from it.

A code address (`PrimOp.fnAddr`) is declared `.obj` but is neither a `Nat` nor a pointer to an object.
It is not counted here, and only `lean_native_rt_alloc_closure` may take one.
-/

namespace LeanNative.Analysis.ObjTypes
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend

/-- Which parameters are objects, and whether the result is one. -/
abbrev Sig := List Bool × Bool

/-- The runtime names in a string, split when this file is compiled: the kernel does not unfold `String.splitOn`,
    and proofs evaluate `typed`. -/
local macro "names% " s:str : term => do
  let ns := (s.getString.splitOn " ").toArray.map fun n => Lean.Syntax.mkStrLit ("lean_native_rt_" ++ n)
  `([$ns,*])

/-- Prototypes of the `lean.h` functions on numbers, strings and arrays that have no runtime shim: `o` is
    `lean_object *`, `.` a scalar, the result comes last. The lowerer refuses a call of one, and its caller
    then falls back to C; without the prototype one such call would switch the pass off for the module. -/
def headerFns : List (String × List String) := [
  ("o>o", names% "array_mark_linear byte_array_data float_array_data float_array_mk float_array_size \
    int_neg_succ_of_nat int_trailing_zeros mk_empty_float_array nat_pred nat_trailing_zeros \
    sarray_mark_linear string_mark_linear"),
  ("oo>o", names% "array_propagate_mark int_div_exact nat_div_exact nat_extended_gcd sarray_propagate_mark \
    string_propagate_mark string_utf8_prev"),
  (".>.", names% "bool_to_int16 bool_to_int32 bool_to_int64 bool_to_int8 bool_to_isize bool_to_uint16 bool_to_uint32 \
    bool_to_uint64 bool_to_uint8 bool_to_usize float32_isfinite float32_isinf float32_isnan \
    float32_negate float32_of_bits float32_to_bits float32_to_float float32_to_int16 float32_to_int32 \
    float32_to_int64 float32_to_int8 float32_to_isize float32_to_uint16 float32_to_uint32 \
    float32_to_uint64 float32_to_uint8 float32_to_usize float_isfinite float_isinf float_isnan \
    float_negate float_of_bits float_to_bits float_to_float32 float_to_int16 float_to_int32 \
    float_to_int64 float_to_int8 float_to_isize float_to_uint16 float_to_uint32 float_to_uint64 \
    float_to_uint8 float_to_usize int16_abs int16_complement int16_neg int16_to_float int16_to_float32 \
    int16_to_int32 int16_to_int64 int16_to_int8 int16_to_isize int32_abs int32_complement int32_neg \
    int32_to_float int32_to_float32 int32_to_int16 int32_to_int64 int32_to_int8 int32_to_isize \
    int64_abs int64_complement int64_neg int64_to_float int64_to_float32 int64_to_int16 int64_to_int32 \
    int64_to_int8 int64_to_isize int8_abs int8_complement int8_neg int8_to_float int8_to_float32 \
    int8_to_int16 int8_to_int32 int8_to_int64 int8_to_isize isize_abs isize_complement isize_neg \
    isize_to_float isize_to_float32 isize_to_int16 isize_to_int32 isize_to_int64 isize_to_int8 \
    uint16_complement uint16_log2 uint16_neg uint16_to_float uint16_to_float32 uint16_to_uint64 \
    uint16_to_usize uint32_log2 uint32_neg uint32_to_float uint32_to_float32 uint32_to_uint16 \
    uint32_to_uint64 uint32_to_uint8 uint64_complement uint64_log2 uint64_neg uint64_to_float \
    uint64_to_float32 uint64_to_uint16 uint64_to_uint32 uint64_to_uint8 uint64_to_usize \
    uint8_complement uint8_log2 uint8_neg uint8_to_float uint8_to_float32 uint8_to_uint64 \
    uint8_to_usize usize_complement usize_log2 usize_neg usize_to_float usize_to_float32 \
    usize_to_uint16 usize_to_uint32 usize_to_uint64 usize_to_uint8"),
  ("oo>.", names% "byte_array_compare byte_array_dec_lt float_array_fget float_array_get string_compare \
    string_get_byte_fast string_utf8_at_end"),
  ("o>.", names% "byte_array_hash int16_of_int int16_of_nat int32_of_nat int64_of_nat int8_of_int int8_of_nat \
    isize_of_int isize_of_nat nat_hash uint16_of_nat uint16_of_nat_mk uint32_of_nat_mk \
    uint64_of_nat_mk uint8_of_nat_mk usize_of_nat_mk"),
  ("..>.", names% "float32_add float32_beq float32_decLe float32_decLt float32_div float32_maximum \
    float32_maximum_number float32_minimum float32_minimum_number float32_mul float32_sub float_add \
    float_beq float_decLe float_decLt float_div float_maximum float_maximum_number float_minimum \
    float_minimum_number float_mul float_sub int16_add int16_dec_eq int16_dec_le int16_dec_lt \
    int16_div int16_land int16_lor int16_mod int16_mul int16_shift_left int16_shift_right int16_sub \
    int16_xor int32_add int32_dec_le int32_dec_lt int32_div int32_land int32_lor int32_mod int32_mul \
    int32_shift_left int32_shift_right int32_sub int32_xor int64_add int64_dec_eq int64_dec_le \
    int64_dec_lt int64_div int64_land int64_lor int64_mod int64_mul int64_shift_left int64_shift_right \
    int64_sub int64_xor int8_add int8_dec_eq int8_dec_le int8_dec_lt int8_div int8_land int8_lor \
    int8_mod int8_mul int8_shift_left int8_shift_right int8_sub int8_xor isize_add isize_dec_eq \
    isize_dec_le isize_dec_lt isize_div isize_land isize_lor isize_mod isize_mul isize_shift_left \
    isize_shift_right isize_sub isize_xor strict_and strict_or uint16_add uint16_dec_eq uint16_dec_le \
    uint16_dec_lt uint16_div uint16_land uint16_lor uint16_mod uint16_mul uint16_sub uint16_xor \
    uint32_add uint32_dec_eq uint32_dec_le uint32_dec_lt uint32_div uint32_land uint32_lor \
    uint32_mix_hash uint32_mod uint32_mul uint32_shift_left uint32_shift_right uint32_sub uint32_xor \
    uint64_add uint64_dec_eq uint64_dec_le uint64_dec_lt uint64_div uint64_land uint64_lor uint64_mod \
    uint64_mul uint64_shift_left uint64_shift_right uint64_sub uint64_xor uint8_add uint8_dec_eq \
    uint8_dec_le uint8_dec_lt uint8_div uint8_land uint8_lor uint8_mod uint8_mul uint8_sub uint8_xor \
    usize_add usize_dec_eq usize_dec_le usize_dec_lt usize_div usize_land usize_lor usize_mod \
    usize_mul usize_shift_left usize_shift_right usize_sub usize_xor"),
  (".>o", names% "float32_frexp float32_to_string float_frexp float_to_string int16_to_int int64_to_int_sint \
    int8_to_int isize_to_int string_of_usize"),
  (".o>.", names% "float32_scaleb float_scaleb"),
  ("oo.>o", names% "float_array_fset float_array_set"),
  ("o.>o", names% "float_array_push"),
  ("o.>.", names% "float_array_uget string_uget_byte_fast"),
  ("o..>o", names% "float_array_uset"),
  ("ooo>o", names% "nat_powmod string_utf8_extract"),
  ("ooooo>.", names% "string_memcmp_compare string_memcmp_lt"),
  ("...>.", names% "uint64_mul_mod")]

def headerSig (f : String) : Option Sig :=
  (headerFns.find? (·.2.contains f)).map fun g =>
    ((g.1.toList.takeWhile (· != '>')).map (· == 'o'), g.1.endsWith "o")

/-- The signature of a function outside the module: the C prototype of a runtime shim, the signature the
    module declares for it, or the prototype in `lean.h`. -/
def outside (sigs : List (String × List LNIRType × LNIRType)) (f : String) : Option Sig :=
  match RuntimeAbi.lookupRuntimeShim? f with
  | some a =>
    let ps := a.paramTys.map (· == .ptr 0)
    some (if f == "lean_native_rt_alloc_closure" then ps.set 0 false else ps, a.retTy == .ptr 0)
  | none =>
    match sigs.find? (·.1 == f) with
    | some s => some (s.2.1.map (· == .obj), s.2.2 == .obj)
    | none => headerSig f

def sigOf (m : Module) (f : String) : Option Sig :=
  match m.decls.find? (·.name == f) with
  | some d => some (d.params.map (·.ty == .obj), d.retTy == .obj)
  | none => outside m.externSigs f

/-- The variables that hold objects after `x` is bound; `b` says whether it is bound to one. -/
def bindTy (G : List VarId) (x : VarId) (b : Bool) : List VarId :=
  if b then x :: G else if G.contains x then G.filter (· != x) else G

def bindParams (G : List VarId) (ps : List Param) : List VarId := ps.foldl (fun G p => bindTy G p.id (p.ty == .obj)) G

/-- The parameters that hold objects. -/
def objParams (ps : List Param) : List VarId := bindParams [] ps

/-- One argument for each parameter, and an object where the parameter is one. -/
def argsOk (G : List VarId) : List Bool → List VarId → Bool
  | [], [] => true
  | b :: bs, x :: xs => (!b || G.contains x) && argsOk G bs xs
  | _, _ => false

def isFnAddr : PrimOp → Bool
  | .fnAddr _ => true
  | _ => false

/-- An operation whose result, if it has one, is an object. -/
def objOp (G : List VarId) : PrimOp → List VarId → Bool
  | .copy, [x] => G.contains x
  | .box _, _ | .projObj _, _ => true
  | _, _ => false

abbrev Joins := List (JoinPointId × List Param)

mutual
/-- `ret`: the result is an object. `js`: the join points in scope. `G`: the variables that hold objects. -/
def check (sg : String → Option Sig) (ret : Bool) (js : Joins) (G : List VarId) : Code → Bool
  | .letLit x ty l k => (ty != .obj || match l with | .imm _ => true | _ => false) && check sg ret js (bindTy G x (ty == .obj)) k
  | .letOp x ty op xs k =>
    (ty != .obj || isFnAddr op || objOp G op xs) && check sg ret js (bindTy G x (ty == .obj && !isFnAddr op)) k
  | .alloc x _ os _ k | .reuse x _ _ os _ k => os.all G.contains && check sg ret js (bindTy G x true) k
  | .rcInc _ _ k | .rcDec _ _ k => check sg ret js G k
  | .call x ty f xs k =>
    (match sg f with | some s => argsOk G s.1 xs && (ty != .obj || s.2) | none => false) &&
      check sg ret js (bindTy G x (ty == .obj)) k
  | .cases _ alts none => checkAlts sg ret js G alts
  | .cases _ alts (some k) => checkAlts sg ret js G alts && check sg ret js G k
  | .jp j ps b k =>
    let js := (j, ps) :: js.filter (·.1 != j)
    check sg ret js (bindParams G ps) b && check sg ret js G k
  | .jmp j xs => match js.find? (·.1 == j) with | some e => argsOk G (e.2.map (·.ty == .obj)) xs | none => false
  | .guard _ a b => check sg ret js G a && check sg ret js G b
  | .ret x => !ret || G.contains x
  | .unreachable => true

def checkAlts (sg : String → Option Sig) (ret : Bool) (js : Joins) (G : List VarId) : List (Alt Code) → Bool
  | [] => true
  | .ctorAlt _ os ss k :: rest =>
    check sg ret js ((ss.map (·.1)).foldl (bindTy · · false) (os.foldl (bindTy · · true) G)) k && checkAlts sg ret js G rest
  | .litAlt _ k :: rest => check sg ret js G k && checkAlts sg ret js G rest
end

/-- Every variable that a declaration of `m` declares `.obj` holds an object, given object parameters. -/
def typed (m : Module) : Bool :=
  m.decls.all fun d => check (sigOf m) (d.retTy == .obj) [] (objParams d.params) d.body

end LeanNative.Analysis.ObjTypes
