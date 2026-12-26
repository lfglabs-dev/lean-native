import LeanNative.Transform.ParCheck

/-! # `install`: one declaration of a module becomes `lower f k`

It runs after the optimizer, so what goes to `LLVMLower` is the declaration `lower_ok` is about. What it promises is
`install_ok` in `Proofs/Replace/InstallProof`, where `install_some` says that it refuses no correct input.

It checks the declaration, not the callers. `install_ok` is about calls with one `i64` word for each parameter. `assembleModule`
checks the LLVM signature of a call, but `usize` is an LLVM `i64` too, so this does not give the premise of `install_ok`; whoever uses
`install` has to.
A module does not show stock C code, its initializers and export aliases; whoever uses `install` has to keep `f` out of
those, and has to choose an `f` that is not the name of a runtime function. -/

namespace LeanNative.Replace
open LeanNative.IR LeanNative.IR.LNIR0

/-- Types and borrow marks of the parameters of a kernel over words. -/
def K.wordParams (k : K) : List (LNIRType × Bool) := k.params.map fun _ => (i64, false)

/-- No code of the module takes the address of `f`, and no constant reader names it: a closure would pass boxed arguments.
    A closure of the boxed wrapper of `f` is allowed, because the wrapper calls `f` with words. The text of a constant reader
    is compared word by word, not as a C compiler reads it; ingestion writes that text. -/
def callsOnly (f : String) (m : Module) : Bool :=
  (m.decls.all fun d => !(ThreadRules.takenAddrs d.body).contains f) &&
    m.constReads.all fun r => !(r.1 :: (ThreadRules.cWords r.2.1 ++ ThreadRules.cWords r.2.2)).contains f

/-- `m` with `lower f k` for its one declaration `f`. Ingestion lists called functions of the same module in
    `externSigs` too. An entry of `f` must have the type of `f`; it is dropped, because the call goes to the
    declaration. -/
def install (m : Module) (f : String) (k : K) : Option Module :=
  match splitAtName f m.decls with
  | none => none
  | some (pre, d, post) =>
    let m' := { m with decls := pre ++ lower f k :: post, externSigs := m.externSigs.filter (·.1 ≠ f) }
    if (k.wf = true ∧ k.params.all (· == .u64) = true) ∧
        ((d.params.map fun p => (p.ty, p.borrow)) = k.wordParams ∧ d.retTy = i64) ∧ (∀ e ∈ post, e.name ≠ f) ∧
        (∀ s ∈ m.externSigs, s.1 = f → s.2 = (k.wordParams.map (·.1), i64)) ∧ callsOnly f m' = true
    then some m' else none

end LeanNative.Replace
