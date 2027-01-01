import LeanNative.Tests.StockCodegenPrograms
import LeanNative.Proofs.Passes.UnpackWitness

/-!
# Unpacked loops against stock Lean

Each program prints what stock's prints, to both streams, with the same exit code, and the LLVM text shows which loops got a
worker. `sign` is a part of the output that shows that the interesting code ran.
-/
namespace LeanNative.Tests.UnpackLoops
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

/-! `OmniEval` has no types, so the theorem about the stage says nothing of the types that a plan gives to a worker.
The lowering compares each call, jump and return with the signature. -/
section
open LeanNative.Proofs.Passes.UnpackLoopsPass LeanNative.Transform.UnpackLoops LeanNative.Backend.LLVMLower

/-- Does the stage make a worker with these types, and does the lowering take the module? -/
def typed (pats : List Pat) (retTy : Option LeanNative.IR.LNIRType) : Bool × Bool :=
  match build { loopPlan with workers := [{ name := "go.w", fn := "go", pats, retTy }] } loopModule with
  | some m => (true, (lowerModuleChecked m).isSome)
  | none => (false, false)

#guard typed [.cell 0 [] [.i64]] none == (true, true)
#guard typed [.any .obj] none == (true, true)
#guard typed [.any (.scalar .i64)] none == (true, false)
#guard typed [.cell 0 [] [.i64]] (some .obj) == (true, false)

/-! The search splits a loop only if a round then makes fewer cells, counted after the later stages. With stages that
remove every cell of the old code themselves there is nothing to save, and the plan is empty though the same workers fit. -/
section
open LeanNative.IR.LNIR0 LeanNative.Analysis.UnpackPlan
open LeanNative.Transform (optimizeModuleCore)

def noCells : Code → Code
  | .alloc _ _ _ _ k => noCells k
  | .letLit x t l k => .letLit x t l (noCells k)
  | .letOp x t op as k => .letOp x t op as (noCells k)
  | .rcDec x n k => .rcDec x n (noCells k)
  | .cases x as (some d) => .cases x as (some (noCells d))
  | c => c

/-- Whether the search finds workers that fit, and whether the plan has some. -/
def split (later : LeanNative.IR.LNIR0.Module → LeanNative.IR.LNIR0.Module) : Bool × Bool :=
  let P := search 0 loopModule 200 [] ["go"]
  (!P.workers.isEmpty && (build P loopModule).isSome, !(plan later loopModule).workers.isEmpty)

#guard split optimizeModuleCore == (true, true)
#guard split (fun m => { m with decls := m.decls.map fun d => { d with body := noCells d.body } }) == (true, false)
end
end

/-! An object that leaves the loop is built again, right where it leaves. In these variants of `loopModule` the object of a
round goes somewhere else too: `after` is the code between the allocation and the next round. The premise of the theorem
about calls speaks only of objects in the heap, so a call must get a real one. -/
section
open LeanNative.IR.LNIR0 LeanNative.Transform.UnpackLoops LeanNative.Proofs.Passes.UnpackLoopsPass

/-- The body of `go` in `loopModule` with `after` between the allocation of the object 4 and the call with it. -/
def round (after : Code → Code) : Code :=
  .letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0] <| .rcDec 0 1 <|
  .cases 1 [.litAlt (.word .i64 0) (.ret 1)] (some <|
    .letLit 2 (.scalar .i64) (.word .i64 1) <| .letOp 3 (.scalar .i64) (.sub .i64) [1, 2] <|
    .alloc 4 0 [] [(3, .i64)] <| after <| .call 5 (.scalar .i64) "go" [4] <| .ret 5)

def leaves (after : Code → Code) : LeanNative.IR.LNIR0.Module :=
  { loopModule with decls := loopModule.decls.map fun d => if d.name == "go" then { d with body := round after } else d }

/-- The allocations in the worker, if the plan fits. -/
def inWorker (after : Code → Code) : Option Nat := do
  let m ← build loopPlan (leaves after)
  return allocs (← m.findDecl? "go.w").body

-- Nothing leaves: no object.
#guard inWorker id == some 0
-- Passed to an outside function.
#guard inWorker (.call 6 .obj "lean_native_rt_look" [4]) == some 1
-- Stored in an object that itself leaves, while the next round gets a new one.
#guard inWorker (fun k => .alloc 6 1 [4] [] (.call 7 .obj "lean_native_rt_look" [6] (.alloc 4 0 [] [(3, .i64)] k))) == some 2
-- An object with two references is never built, so the plan does not fit and the module stays as it is.
#guard inWorker (fun k => .rcInc 4 1 (.call 6 .obj "lean_native_rt_look" [4] k)) == none
#guard inWorker (fun k => .rcInc 4 1 (.alloc 6 1 [4] [] (.call 7 .obj "lean_native_rt_look" [6] k))) == none
-- Counted twice and given back: no one sees it.
#guard inWorker (fun k => .rcInc 4 1 (.rcDec 4 1 k)) == some 0
end

/-! A self call in tail position takes constant stack, and the lowering promises it for no other call. If the shape of the
state changes from round to round, the workers would call each other in turn. Such a loop stays as it is. -/
section
open LeanNative.IR.LNIR0 LeanNative.Transform.UnpackLoops LeanNative.Analysis.UnpackPlan LeanNative.Proofs.Passes.UnpackLoopsPass
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower

/-- `loopModule` where the object of a round has the tag `next t` after a round with the tag `t`, for tags 0 to 2. -/
def tagged (next : Nat → Nat) : LeanNative.IR.LNIR0.Module :=
  let arm t : Alt Code := .ctorAlt t [] [] <| .letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0] <| .rcDec 0 1 <|
    .cases 1 [.litAlt (.word .i64 0) (.ret 1)] (some <|
      .letLit 2 (.scalar .i64) (.word .i64 1) <| .letOp 3 (.scalar .i64) (.sub .i64) [1, 2] <|
      .alloc 4 (next t) [] [(3, .i64)] <| .call 5 (.scalar .i64) "go" [4] <| .ret 5)
  { loopModule with decls := loopModule.decls.map fun d =>
      if d.name == "go" then { d with body := .cases 0 ((List.range 3).map arm) none } else d }

/-- The number of workers that the search finds, and whether the loop keeps its constant stack with them. -/
def searched (m : LeanNative.IR.LNIR0.Module) : Option (Nat × Bool) :=
  let P := search 0 m 200 [] ["go"]
  (build P m).map fun m' => (P.workers.length, stackKept P m m')

/-- The calls among the functions of the module after `passes`, each with whether it is a `musttail` call. -/
def inner (passes : LeanNative.IR.LNIR0.Module → LeanNative.IR.LNIR0.Module) (m : LeanNative.IR.LNIR0.Module) :
    Option (List (String × String × Bool)) := do
  let ll ← lowerModuleChecked (passes m)
  return ll.fns.flatMap fun f => (f.blocks.flatMap (·.body)).filterMap fun
    | .call _ _ g _ _ _ _ must => if ll.fns.any (·.name == g) then some (f.name, g, must) else none
    | _ => none

/-- Every call after `passes` is a self call that takes no stack, or never comes back. -/
def constantStack (m : LeanNative.IR.LNIR0.Module) (passes := LeanNative.Transform.optimizeAll) : Bool :=
  (inner passes m).any fun cs =>
    let calls := cs.map fun (f, g, _) => (f, g)
    cs.all fun (f, g, must) => if f == g then must else !(leadsTo calls calls.length [g]).contains f

-- One tag for ever, and a tag that settles after the first round: unpacked.
#guard searched (tagged fun _ => 0) == some (1, true)
#guard searched (tagged fun _ => 1) == some (2, true)
#guard (LeanNative.Transform.unpackLoops (tagged fun _ => 1)).decls.length == 4
-- Two tags in turn, and three: the workers fit, and the stage refuses them, from the search and from any other plan.
#guard [fun t => 1 - t, fun t => (t + 1) % 3].all fun next =>
  let m := tagged next
  let P := { search 0 m 200 [] ["go"] with wanted := [] }
  (searched m).any (fun (n, kept) => n ≥ 2 && !kept) &&
    (runModule (fun _ => P) m).decls.map (·.name) == ["go", "run"] &&
    (LeanNative.Transform.unpackLoops m).decls.map (·.name) == ["go", "run"]
#guard [fun _ => 0, fun _ => 1, fun t => 1 - t, fun t => (t + 1) % 3].all fun next => constantStack (tagged next)

/-- `n` literals that nobody reads. The search inlines only small functions; the later stages inline larger ones. -/
def padded (n : Nat) (k : Code) : Code := (List.range n).foldr (fun i c => .letLit (100 + i) (.scalar .i64) (.word .i64 i) c) k

/-- As `tagged`, but the way from the tag 0 to the tag 1 leads through another function, except in the last round.
    With `deep`, that function calls a third one, and the search does not inline it. -/
def through (n : Nat) (deep : Bool := false) : LeanNative.IR.LNIR0.Module :=
  let i64 := LeanNative.IR.LNIRType.scalar .i64
  let arm t (last next : Code) : Alt Code := .ctorAlt t [] [] <| .letOp 1 i64 (.projScalar 0 .i64) [0] <| .rcDec 0 1 <|
    .cases 1 [.litAlt (.word .i64 0) (.ret 1), .litAlt (.word .i64 1) last] (some <|
      .letLit 2 i64 (.word .i64 1) <| .letOp 3 i64 (.sub .i64) [1, 2] next)
  let again t x : Code := .alloc 4 t [] [(x, .i64)] <| .call 5 i64 "go" [4] <| .ret 5
  let zero : Code := .letLit 3 i64 (.word .i64 0) (again 0 3)
  { loopModule with decls := loopModule.decls.map (fun d => if d.name == "go" then
      { d with body := .cases 0 [arm 0 zero (.call 5 i64 "hop" [3] (.ret 5)), arm 1 zero (again 0 3)] none } else d) ++
      [{ name := "hop", params := [{ id := 0, ty := i64 }], retTy := i64, body := padded n (if deep then .call 1 i64 "same" [0] (again 1 1) else again 1 0) },
        { name := "same", params := [{ id := 0, ty := i64 }], retTy := i64, body := .ret 0 }] }

-- The later stages inline `hop`, and the old loop takes no stack. Workers would lead to each other through `hop`.
#guard [through 0, through 61, through 0 true].all fun m =>
  let P := { search 0 m 200 [] ["go"] with wanted := [] }
  P.workers.length ≥ 2 && (build P m).any (!stackKept P m ·) &&
    (runModule (fun _ => P) m).decls.map (·.name) == ["go", "run", "hop", "same"] &&
    constantStack m LeanNative.Transform.optimizeModuleCore && constantStack m

-- The inliner refuses a module with two functions of one name; `stackKept` must then refuse too, since it took the old one.
#guard let P := { search 0 loopModule 200 [] ["go"] with wanted := [] }
  (build P loopModule).any fun m' => stackKept P loopModule m' && !stackKept P loopModule { m' with decls := m'.decls ++ m'.decls }

/-! The later stages can remove all code after a self call. A worker for which some of that code stays would need stack in every
round, and the graph of the calls does not show it. -/

/-- `loopModule` with another result type and other code at the end of the loop, before the self call and after it. -/
def after (retTy : LeanNative.IR.LNIRType) (last : Code) (before k : Code → Code) : LeanNative.IR.LNIR0.Module :=
  let go : Code := .letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0] <| .rcDec 0 1 <| .cases 1 [.litAlt (.word .i64 0) last] <| some <|
    .letLit 2 (.scalar .i64) (.word .i64 1) <| .letOp 3 (.scalar .i64) (.sub .i64) [1, 2] <| before <|
    .alloc 4 0 [] [(3, .i64)] <| .call 5 retTy "go" [4] <| k <| .ret 5
  let run : Code := .alloc 1 0 [] [(0, .i64)] <| .call 2 retTy "go" [1] <| .ret 2
  { loopModule with decls := loopModule.decls.map fun d => { d with retTy := retTy, body := if d.name == "go" then go else run } }

/-- Two temporary objects around a 32-bit field, which the search does not take apart. -/
def temporaries : LeanNative.IR.LNIR0.Module := after (.scalar .i64) (.ret 1) id fun k =>
  .alloc 6 0 [] [(5, .i64)] <| .letLit 7 (.scalar .i32) (.word .i32 42) <| .alloc 8 0 [6] [(7, .i32)] <|
  .letOp 9 (.scalar .i32) (.projScalar 8 .i32) [8] <| .rcDec 8 1 k

/-- A branch on a constant. The worker would get the constant as an argument. -/
def branch : LeanNative.IR.LNIR0.Module := after .obj (.alloc 6 0 [] [(1, .i64)] (.ret 6)) (.letLit 80 (.scalar .i64) (.word .i64 0) ·) fun k =>
  .cases 80 [.litAlt (.word .i64 0) k, .litAlt (.word .i64 1) <| .letOp 91 (.scalar .i64) (.projScalar 0 .i64) [5] <| .rcDec 5 1 <|
    .letLit 92 .obj (.imm 0) (.ret 92)] none

#guard [temporaries, branch].all fun m =>
  let P := search 0 m 200 [] ["go"]
  let later := LeanNative.Transform.optimizeModuleCore
  LeanNative.Analysis.ObjTypes.typed m && constantStack m later &&
    -- the search finds workers, and the graph of the calls is fine
    (build P m).any (fun m' => !P.workers.isEmpty && stackKept P m m' && !(losesStack (later m) (later m')).isEmpty &&
      !constantStack m' later) &&
    (LeanNative.Transform.unpackLoops m).decls.map (·.name) == ["go", "run"] && constantStack m

/-- Pieces of code that read the word `o`; new variables start at `n`. -/
def pieces (o n : LeanNative.IR.VarId) : List (Code → Code) :=
  let i64 := LeanNative.IR.LNIRType.scalar .i64
  let i32 := LeanNative.IR.LNIRType.scalar .i32
  [id, fun k => .alloc n 0 [] [(o, .i64)] <| .rcDec n 1 k,
    fun k => .letLit n i32 (.word .i32 7) <| .alloc (n + 1) 0 [] [(n, .i32)] <| .letOp (n + 2) i32 (.projScalar 0 .i32) [n + 1] <| .rcDec (n + 1) 1 k,
    fun k => .alloc n 0 [] [(o, .i64)] <| .letOp (n + 1) i64 (.projScalar 0 .i64) [n] <| .rcDec n 1 <| .cases (n + 1) [.litAlt (.word .i64 3) k] (some k),
    fun k => .letLit n i64 (.word .i64 0) <| .cases n [.litAlt (.word .i64 0) k, .litAlt (.word .i64 1) (.ret o)] none,
    fun k => .cases o [.litAlt (.word .i64 0) k] (some k),
    fun k => .jp n [{ id := n + 1, ty := i64 }] k (.jmp n [o]),
    fun k => .letLit n i64 (.word .i64 1) <| .letOp (n + 1) i64 (.add .i64) [o, n] k,
    fun k => .alloc n 0 [] [(o, .i64)] <| .call (n + 1) i64 "go" [n] k]

-- One piece before the self call and one after it, 81 loops: none loses its constant stack, and some are unpacked.
#guard
  let ms := (pieces 3 200).flatMap fun p => (pieces 5 210).map fun q => after (.scalar .i64) (.ret 1) p q
  let kept := ms.filter (constantStack · LeanNative.Transform.optimizeModuleCore)
  kept.all constantStack && kept.any fun m => (LeanNative.Transform.unpackLoops m).decls.length > 2

/-! A literal between a self call and the return costs no instruction, so the call is still a `musttail` call. A count of the
calls whose result is not returned at once would take such a call for one that needs stack already, and would miss that it
needs some only in the new code. -/

/-- `loopModule` where `run` calls itself, with `k` after that call, and starts the loop in its last round. -/
def recursiveRun (k : Code → Code) : LeanNative.IR.LNIR0.Module :=
  let i64 := LeanNative.IR.LNIRType.scalar .i64
  let body : Code := .cases 0 [.litAlt (.word .i64 0) <| .alloc 1 0 [] [(0, .i64)] <| .call 2 i64 "go" [1] <| .ret 2] <| some <|
    .letLit 2 i64 (.word .i64 1) <| .letOp 3 i64 (.sub .i64) [0, 2] <| .call 5 i64 "run" [3] <| k <| .ret 5
  { loopModule with decls := loopModule.decls.map fun d => if d.name == "run" then { d with recursive := true, body := body } else d }

/-- What stands after the self call in `temporaries`. -/
def twoObjects (k : Code) : Code :=
  .alloc 6 0 [] [(5, .i64)] <| .letLit 7 (.scalar .i32) (.word .i32 42) <| .alloc 8 0 [6] [(7, .i32)] <|
  .letOp 9 (.scalar .i32) (.projScalar 8 .i32) [8] <| .rcDec 8 1 k

/-- A loop with three kinds of round: one that the search unpacks, one with `twoObjects`, and one with a shared end. -/
def threeKinds : LeanNative.IR.LNIR0.Module :=
  let i64 := LeanNative.IR.LNIRType.scalar .i64
  let again (k : Code → Code) : Code := .call 5 i64 "go" [0] <| k <| .ret 5
  let down : Code := .letOp 1 i64 (.projScalar 0 .i64) [0] <| .rcDec 0 1 <| .cases 1 [.litAlt (.word .i64 0) (.ret 1)] <| some <|
    .letLit 2 i64 (.word .i64 1) <| .letOp 3 i64 (.sub .i64) [1, 2] <| .alloc 4 0 [] [(3, .i64)] <| .call 5 i64 "go" [4] <| .ret 5
  let shared : Code := .jp 10 [] (again id) <| .letOp 11 i64 (.projScalar 0 .i64) [0] <|
    .cases 11 [.litAlt (.word .i64 0) (.jmp 10 [])] (some (.jmp 10 []))
  { loopModule with decls := (loopModule.decls.filter (·.name == "go")).map fun d =>
      { d with body := .cases 0 [.ctorAlt 0 [] [] down, .ctorAlt 1 [] [] (again twoObjects), .ctorAlt 2 [] [] shared] none } }

#guard [recursiveRun twoObjects, threeKinds].all fun m =>
  let P := search 0 m 200 [] ["go"]
  let later := LeanNative.Transform.optimizeModuleCore
  LeanNative.Analysis.ObjTypes.typed m && constantStack m later &&
    (build P m).any (fun m' => !P.workers.isEmpty && stackKept P m m' && !(losesStack (later m) (later m')).isEmpty &&
      !constantStack m' later) &&
    (LeanNative.Transform.unpackLoops m).decls.map (·.name) == m.decls.map (·.name) && constantStack m

-- One piece or two after the self call of `run`, 81 callers: none loses its constant stack.
#guard
  let ms := (pieces 5 200).flatMap fun p => (pieces 5 210).map fun q => recursiveRun (p ∘ q)
  let kept := ms.filter (constantStack · LeanNative.Transform.optimizeModuleCore)
  kept.length > 9 && kept.all constantStack

-- A function that needs stack in any case. The loop is unpacked beside it. If the function starts the loop, the loop stays:
-- the search does not tell a call that surely needs stack from one that may.
#guard
  let i64 := LeanNative.IR.LNIRType.scalar .i64
  let grows (k : Code) : Code := .call 8 i64 "run" [3] <| .letOp 9 i64 (.add .i64) [5, 8] <| .alloc 10 0 [] [(9, .i64)] <| .rcDec 10 1 k
  let body : Code := .cases 0 [.litAlt (.word .i64 0) (.ret 0)] <| some <| .letLit 2 i64 (.word .i64 1) <|
    .letOp 3 i64 (.sub .i64) [0, 2] <| .call 5 i64 "deep" [3] <| .letOp 6 i64 (.add .i64) [5, 2] (.ret 6)
  let beside : Decl := { name := "deep", params := [{ id := 0, ty := i64 }], retTy := i64, body := body, recursive := true }
  let names (m : LeanNative.IR.LNIR0.Module) := (LeanNative.Transform.unpackLoops m).decls.map (·.name)
  names { loopModule with decls := loopModule.decls ++ [beside] } == ["go", "run", "deep", "go._unpacked0"] &&
    names (recursiveRun grows) == ["go", "run"]
end

/-! A worker's name must be new. If something outside the module or the runtime has it, or code takes its address, the stage makes no worker:
the address would lead to the wrong function. -/
section
open LeanNative.IR.LNIR0 LeanNative.Transform.UnpackLoops LeanNative.Proofs.Passes.UnpackLoopsPass

def address : Decl := { name := "address", params := [], retTy := .obj, body := .letOp 0 .obj (.fnAddr "go.w") [] (.ret 0) }

#guard (build loopPlan loopModule).isSome
#guard [{ loopModule with externSigs := [("go.w", [.obj], .obj)] }, { loopModule with constReads := [("go.w", "lean_object*", "x")] },
  { loopModule with decls := loopModule.decls ++ [address] }].all fun m => (build loopPlan m).isNone
#guard (build { loopPlan with workers := loopPlan.workers.map ({ · with name := "lean_native_rt_unbox" }) } loopModule).isNone
end

/-- `dir/Main.lean` as stock Lean compiles and links it: `h.path out`. -/
def stockBuild (h : Harness) (dir src out : String) : IO Unit := do
  let c := h.path s!"{out}.c"
  let r ← IO.Process.output { cmd := h.lean, env := h.env, args := #["-R", dir, src, "-c", c] }
  unless r.exitCode == 0 do throw <| IO.userError s!"stock, {src}: {r.stdout}{r.stderr}"
  let l ← IO.Process.output { cmd := s!"{← resolveLeanSysroot}/bin/leanc", env := h.env, args := #["-o", h.path out, c] }
  unless l.exitCode == 0 do throw <| IO.userError s!"stock, {src}: {l.stdout}{l.stderr}"

/-- Loops over numbers in registers. The state is a tuple in the compiled code, and no round makes a call that stays. -/
def program := "
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def two (n : UInt64) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := 0
  let mut s : UInt64 := 1
  let mut i := n
  while i != 0 do
    s := next s
    a := a + i * (s >>> 60)
    i := i - 1
  return (a, s)

def skips (n : UInt64) : UInt64 := Id.run do
  let mut a : UInt64 := 0
  let mut b : UInt64 := 1
  let mut i := n
  while i != 0 do
    i := i - 1
    if i % 4 == 1 then continue
    (a, b) := (b, a + b + i)
    if a > 5000 then break
  return a * 3 + b

def early (n want : UInt64) : Option UInt64 := Id.run do
  let mut seen : UInt64 := 0
  let mut sum : UInt64 := 7
  let mut i := n
  while i != 0 do
    sum := next sum + i
    if sum % 11 == want then return some (i + 1000 * seen)
    if sum % 2 == 0 then seen := seen + 1
    i := i - 1
  return none

def nested (n : UInt64) : UInt64 × UInt64 := Id.run do
  let mut total : UInt64 := 0
  let mut mix : UInt64 := 5
  let mut i := n
  while i != 0 do
    let mut j := i
    let mut acc : UInt64 := 0
    while j != 0 do
      acc := acc + j * mix
      j := j &&& (j - 1)
    total := total + acc
    mix := mix * 31 + total
    i := i - 1
  return (total, mix)

def widths (n : UInt8) : UInt8 × UInt16 × UInt32 × Bool := Id.run do
  let mut a := n
  let mut b : UInt16 := 65000
  let mut c : UInt32 := 4294967000
  let mut d := false
  while a != 0 do
    b := b + 100
    c := c + 77
    d := !d
    a := a - 1
  return (a, b, c, d)

def carried (n : UInt64) (name : String) : String × UInt64 := Id.run do
  let mut text := name
  let mut old := \"none\"
  let mut i := n
  while i != 0 do
    (text, old) := (old, text)
    i := i - 1
  return (text ++ old, i)

def main : IO Unit := do
  for n in ([0, 1, 2, 3, 8, 200] : List UInt64) do
    IO.println s!\"{two n} {skips n} {early n 3} {nested n} {widths n.toUInt8} {carried n \"x\"}\"
"

/-- Loops whose state leaves them: returned, returned from the middle, passed to a call, stored, or shared. `peek` is a call
that stays, and all the objects are printed later, so a wrong object or a wrong count would show. `returned` gets a worker,
which builds the pair at its end, and so do `seen` and `stored`, which free cells of their state without its fields (`del`). -/
def leaving := "
@[noinline] def peek (p : UInt64 × UInt64) : UInt64 := p.1 * 10 + p.2

def returned (n : UInt64) : UInt64 × UInt64 := Id.run do
  let mut p := 0
  let mut q := 1
  let mut i := n
  while i != 0 do
    (p, q) := (q, p + i)
    i := i - 1
  return (p, q)

def cut (n stop : UInt64) : Option (UInt64 × UInt64) := Id.run do
  let mut a := 0
  let mut b := 1
  let mut k := n
  while k != 0 do
    (a, b) := (b, a + k * 3)
    if a > stop then return some (a, b)
    k := k - 1
  return none

def seen (n : UInt64) : UInt64 := Id.run do
  let mut c := 0
  let mut d := 1
  let mut l := n
  while l != 0 do
    (c, d) := (d, c + l * 5)
    if l == 3 then d := d + peek (c, d)
    l := l - 1
  return c

def stored (n : UInt64) : Array (UInt64 × UInt64) := Id.run do
  let mut e := 0
  let mut f := 1
  let mut out := #[]
  let mut m := n
  while m != 0 do
    (e, f) := (f, e + m * 7)
    if m % 3 == 0 then out := out.push (e, f)
    m := m - 1
  return out

def inRef (n : UInt64) (r : IO.Ref (UInt64 × UInt64)) : IO UInt64 := do
  let mut g := 0
  let mut h := 1
  let mut o := n
  while o != 0 do
    (g, h) := (h, g + o * 9)
    if o % 2 == 1 then r.set (g, h)
    o := o - 1
  return g

def twice (n : UInt64) : List (UInt64 × UInt64) × (UInt64 × UInt64) := Id.run do
  let mut s : UInt64 × UInt64 := (0, 1)
  let mut t := [s, s]
  let mut u := n
  while u != 0 do
    s := (s.2, s.1 + u * 11)
    t := [s, s] ++ t.take 1
    u := u - 1
  return (t, s)

def main : IO Unit := do
  let r ← IO.mkRef ((7, 7) : UInt64 × UInt64)
  for n in ([0, 1, 2, 3, 6, 9] : List UInt64) do
    IO.println s!\"{returned n} {cut n 14} {seen n} {stored n} {← inRef n r} {← r.get} {twice n}\"
"

/-- The attribute gives `f` another implementation before `f` exists, so the compiled code is not that of the definition.
The second one has the name of a worker of `k`. -/
def later :=
  let loop (f : String) := s!"def {f} (n : UInt64) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := 0
  let mut b : UInt64 := 1
  let mut i := n
  while i != 0 do
    (a, b) := (b, a + b)
    i := i - 1
  return (a, b)
"
  "import Lean\nopen Lean Compiler\ndef g (_ : UInt64) : UInt64 × UInt64 := (777, 0)\n" ++
  "run_cmd modifyEnv fun env => (implementedByAttr.setParam env `f `g).toOption.getD env\n" ++ loop "k" ++
  "run_cmd modifyEnv fun env => (implementedByAttr.setParam env (.str `k \"_unpacked0\") `g).toOption.getD env\n" ++
  loop "f" ++ "def main : IO Unit := IO.println s!\"{f 10} {k 10}\"\n"

/-- Builds `text` with both compilers and compares. The LLVM text has a worker for each of `workers` and for none of `whole`,
and the functions `callers` call a worker. -/
def compare (h : Harness) (label out text sign : String) (workers : List String) (whole callers : List String := []) :
    IO Unit := do
  let dir := h.path s!"{out}-src"
  IO.FS.createDirAll dir
  let src := s!"{dir}/Main.lean" -- both compilers take the name of the module from here
  IO.FS.writeFile src text
  stockBuild h dir src s!"{out}-stock"
  let r ← h.build [src] out (dataflow := false)
  unless r.exitCode == 0 do h.fail s!"{label}: {r.stderr.take 2000}"; return
  let quiet := #[("LEAN_BACKTRACE", some "0")] -- addresses differ
  let a ← IO.Process.output { cmd := h.path out, env := quiet }
  let b ← IO.Process.output { cmd := h.path s!"{out}-stock", env := quiet }
  unless a.exitCode == b.exitCode && a.stdout == b.stdout && a.stderr == b.stderr do
    h.fail s!"{label}: {a.exitCode} {a.stdout}{a.stderr}\nstock: {b.exitCode} {b.stdout}{b.stderr}"
  unless ((b.stderr ++ b.stdout).splitOn sign).length > 1 do h.fail s!"{label}: the program does not show it: {b.stderr}{b.stdout}"
  let ll ← IO.FS.readFile (h.path s!"{out}.lnir.ll")
  let made := (ll.splitOn "\n").filter fun l => l.startsWith "define" && (l.splitOn "._unpacked").length > 1
  for w in workers do
    unless made.any fun l => (l.splitOn w).length > 1 do h.fail s!"{label}: no worker for {w}: {made}"
  for w in whole do
    if made.any fun l => (l.splitOn w).length > 1 then h.fail s!"{label}: a worker for {w}: {made}"
  for f in callers do
    let body := ((ll.splitOn s!"@{f}(").filterMap fun p =>
      let head := (p.splitOn "\n").headD ""
      if head.endsWith "\u007b" then (p.splitOn "\n}").head? else none).headD ""
    unless (body.splitOn "._unpacked").length > 1 do h.fail s!"{label}: {f} calls no worker: {body}"

run_cmd withHarness fun h => do
  compare h "program" "program" program "(0, (19464, (15104, false)))" ["_00nested_"] ["_00carried_"]
  compare h "leaving" "leaving" leaving "(some (18, 16))" ["_00returned_", "_00seen_", "_00stored_"]
    ["_00cut_", "_00inRef_", "_00twice_"]
  compare h "a name of the future" "later" later "(777, 0) (55, 89)" ["_00k_"]

end LeanNative.Tests.UnpackLoops
