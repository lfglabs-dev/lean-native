import ArmLower.Encode
import ArmLower.Main
import LeanNative.Roadmap.Loop.Unroll

/-!
# The compiler: search, not proved, then the checker

Liveness with a fixpoint for each loop, then graph colouring with 16 registers of each file and two predicates for
each lane size. Nothing is spilled: if the code of one version of the program needs more registers, the next version is
tried (`versions`); if all need more, the program is refused.
-/

namespace ArmLower

open Arm64 AsmCore Feas LeanNative.Loop.Mach
open LeanNative.Loop hiding St

/-! ## Liveness, in the way of `assign` -/

/-- The live set before `i`, when `L` is that after it. -/
def liveIns (L : Live VR) : Mach.Instr VR → Live VR
  | .set d r => if (false, d) ∈ L then r.uses.join (L.filter (· ≠ (false, d))) else L
  | .store _ b o a => Live.join ((false, b) :: (o.uses ++ a.uses)) L
  | .vset d r => if (true, d) ∈ L then r.uses.join (L.filter (· ≠ (true, d))) else L
  | .vstore b o a => Live.join ((false, b) :: (true, a) :: o.uses) L

/-- Grow a set until `f` adds nothing, at most `n` times. -/
def grow (f : Live VR → Live VR) : Nat → Live VR → Live VR
  | 0, H => H
  | n + 1, H => let N := (f H).join H; if N.length = H.length then H else grow f n N

def live : Code VR → Live VR → Hint VR × Live VR
  | .skip, L => (.leaf, L)
  | .ins i, L => (.leaf, liveIns L i)
  | .seq a b, L =>
    let (k, L) := live b L
    let (h, L) := live a L
    (.two h k, L)
  | .ite c a b, L =>
    let (h, La) := live a L
    let (k, Lb) := live b L
    (.two h k, c.uses.join (La.join Lb))
  | .loop pre c body, L =>
    let H := grow (fun H => (live pre (c.uses.join ((live body H).2.join L))).2) 64 []
    let (k, Lb) := live body H
    (.loop H (live pre (c.uses.join (Lb.join L))).1 k, H)

/-! ## Interference -/

/-- Pairs of registers that need different places, and moves, which are better in one place. -/
structure Graph where
  nodes : List VR := []
  edges : List (VR × VR) := []
  moves : List (VR × VR) := []

def Graph.add (g : Graph) (r : VR) : Graph := if r ∈ g.nodes then g else { g with nodes := r :: g.nodes }

/-- A definition of `d` in the file `f`, from `uses`. -/
def Graph.define (g : Graph) (L : Live VR) (f : Bool) (d : VR) (uses : Live VR) (src : Option VR) : Graph :=
  if (f, d) ∈ L then
    let g := (uses.map (·.2)).foldl Graph.add (g.add d)
    let es := (L.filter fun q => q.1 = f ∧ q.2 ≠ d ∧ some q.2 ≠ src).map fun q => (d, q.2)
    { g with edges := es ++ g.edges, moves := match src with | some s => (d, s) :: g.moves | none => g.moves }
  else g

def graphIns (L : Live VR) (g : Graph) : Mach.Instr VR → Graph
  | .set d r => g.define L false d r.uses r.src
  | .store _ b o a => (b :: (o.uses ++ a.uses).map (·.2)).foldl Graph.add g
  | .vset d r => g.define L true d r.uses r.src
  | .vstore b o a => (b :: a :: o.uses.map (·.2)).foldl Graph.add g

def graph : Code VR → Hint VR → Live VR → Graph → Graph × Live VR
  | .ins i, _, L, g => (graphIns L g i, liveIns L i)
  | .seq a b, .two h k, L, g =>
    let (g, L) := graph b k L g
    graph a h L g
  | .ite c a b, .two h k, L, g =>
    let (g, La) := graph a h L g
    let (g, Lb) := graph b k L g
    ((c.uses.map (·.2)).foldl Graph.add g, c.uses.join (La.join Lb))
  | .loop pre c body, .loop H h k, L, g =>
    let (g, Lb) := graph body k H g
    let (g, _) := graph pre h (c.uses.join (Lb.join L)) g
    ((c.uses.map (·.2)).foldl Graph.add g, H)
  | _, _, L, g => (g, L)

def neighbours (es : List (VR × VR)) (r : VR) : List VR :=
  (es.filterMap fun (a, b) => if a = r then some b else if b = r then some a else none).eraseDups

/-! ## Colouring -/

/-- The registers with a fixed place. -/
def fixed : VR → Option Nat
  | .arg p => some p
  | .res => some 0
  | _ => none

/-- Take away a register of least degree again and again; the last one is coloured first. -/
def order : Nat → List (VR × List VR) → List VR → List VR
  | 0, _, acc => acc
  | n + 1, g, acc =>
    match g with
    | [] => acc
    | p :: ps =>
      let m := (ps.foldl (fun m q => if q.2.length < m.2.length then q else m) p).1
      order n ((g.filter (·.1 ≠ m)).map fun (r, ns) => (r, ns.filter (· ≠ m))) (m :: acc)

/-- Follow moves, two steps far, to a place that would save them. -/
def wishes (g : Graph) (place : List (VR × Nat)) (r : VR) : List Nat :=
  let near := neighbours g.moves r
  (near ++ near.flatMap (neighbours g.moves)).filterMap (place.lookup ·)

/-- The registers that get a predicate, with their lane size. -/
def masks : Code VR → List (VR × Nat)
  | .ins (.vset d (.test k ..)) | .ins (.vset d (.nz k _)) => [(d, k)]
  | .seq a b | .ite _ a b | .loop a _ b => masks a ++ masks b
  | _ => []

def colour (g : Graph) (ms : List (VR × Nat)) : List VR → List (VR × Nat) → List (VR × Nat)
  | [], place => place
  | r :: rs, place =>
    let bad := (neighbours g.edges r).filterMap (place.lookup ·)
    let all := match ms.lookup r with
      | some k => if k = 64 then [18, 19] else [16, 17]
      | none => wishes g place r ++ List.range 16
    colour g ms rs ((r, (all.filter (· ∉ bad)).headD 99) :: place)

/-! ## The compiler -/

/-- The registers that `c` reads before it writes them. -/
def unset (c : Code VR) : Live VR := ((live c [(false, .res)]).2).filter fun r => r.1 || !isArg r.2

/-- The choices for the code `c`. -/
def allot (level : Nat) (zero : Live VR) (c : Code VR) : Found :=
  let h := (live c [(false, .res)]).1
  let g := (graph c h [(false, .res)] {}).1
  let rest := g.nodes.filter fun r => (fixed r).isNone
  let place := g.nodes.filterMap fun r => (fixed r).map (r, ·)
  let place := if .res ∈ g.nodes then place else (.res, 0) :: place
  ⟨level, zero, colour g (masks c) (order rest.length (rest.map fun r => (r, neighbours g.edges r |>.filter (· ∈ rest))) []) place, h⟩

def search (k : K) (level : Nat := 2) : Found :=
  let zero := unset (comp [] k)
  allot level zero (optimize level (comp zero k))

/-- The bytes of `c` for the choices `f`. -/
def assemble (c : Code VR) (f : Found) : Option (List (BitVec 8)) := do
  let (c, _) ← assign f.at c f.heads [(false, .res)]
  let ws ← (emitAll c ++ [Instr.ret (x 30)]).mapM encode
  return ws.flatMap bytesOf

/-- The bytes at one level, if the checker accepts them. -/
def compileAt (k : K) (level : Nat) : Option (List (BitVec 8)) := do
  let f := search k level
  let bytes ← assemble (optimize level (comp f.zero k)) f
  if check k f bytes then some bytes else none

/-- What is tried, in this order: how many copies of the body are added to a loop with vectors (`K.unroll`), and the
level of the optimizer. -/
def versions : List (Nat × Nat) := [(3, 2), (1, 2), (0, 2), (0, 1), (0, 0)]

def compile (k : K) : Option (List (BitVec 8)) := versions.findSome? fun (n, l) => compileAt (k.unroll n) l

theorem compileAt_none {k : K} (h : sup k = false) (l : Nat) : compileAt k l = none := by
  simp only [compileAt, check, h, Bool.false_and, Bool.false_eq_true, ite_false, Option.bind_eq_bind,
    Option.bind_eq_none_iff, implies_true]

/-- Programs with a shape that the lowering does not have. -/
theorem compile_none {k : K} (h : versions.all (fun (n, _) => !sup (k.unroll n)) = true) : compile k = none :=
  List.findSome?_eq_none_iff.2 fun (n, l) m => compileAt_none (by simpa using List.all_eq_true.1 h (n, l) m) l

theorem compile_check {k : K} {bytes : List (BitVec 8)} (h : compile k = some bytes) :
    ∃ n f, check (k.unroll n) f bytes = true := by
  obtain ⟨⟨n, l⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [compileAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, -, h⟩ := h
  split at h
  · cases h; exact ⟨n, _, by assumption⟩
  · cases h

theorem Before.unroll {k : K} {xs : List Arg} {bytes : List (BitVec 8)} {s : St} (h : Before k xs bytes s) (n : Nat) :
    Before (k.unroll n) xs bytes s :=
  ⟨h.running, h.aligned, h.mapped, h.args, h.buffer⟩

/-- **Correctness of the compiler.** Every execution of compiled bytes, from every state that is a call
with arguments `xs` in the contract of `k`, returns to the caller with `K.denote k xs`. -/
theorem compile_correct {k : K} {bytes : List (BitVec 8)} (h : compile k = some bytes)
    {xs : List Arg} (hb : k.inBounds xs = true) (prog : CpuProgram) {s : St} (hs : Before k xs bytes s) :
    StepReaches prog (After k xs s) s :=
  have ⟨n, _, h⟩ := compile_check h
  (check_correct h ((congrArg St.ok (K.unroll_run n hb)).trans hb) prog (hs.unroll n)).mono fun _ hu =>
    ⟨hu.running, hu.pc, K.unroll_denote n hb ▸ hu.result, hu.memory, hu.sp, hu.saved, hu.savedD⟩

end ArmLower
