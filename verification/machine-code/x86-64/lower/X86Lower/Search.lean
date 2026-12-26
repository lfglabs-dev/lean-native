import X86Lower.Main

/-!
# The compiler: search, not proved, then the checker

Liveness with a fixpoint for each loop, then graph colouring with 12 word and 15 vector registers, as for
ARM64. Nothing is spilled: a program that needs more registers is refused.
-/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop.Mach LeanNative.Backend.TargetIR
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
  /-- The vector registers. -/
  vecs : List VR := []

def Graph.add (g : Graph) (r : VR) : Graph := if r ∈ g.nodes then g else { g with nodes := r :: g.nodes }

/-- A definition of `d` in the file `f`, from `uses`. -/
def Graph.define (g : Graph) (L : Live VR) (f : Bool) (d : VR) (uses : Live VR) (src : Option VR) : Graph :=
  if (f, d) ∈ L then
    let g := (uses.map (·.2)).foldl Graph.add (g.add d)
    let es := (L.filter fun q => q.1 = f ∧ q.2 ≠ d ∧ some q.2 ≠ src).map fun q => (d, q.2)
    { g with edges := es ++ g.edges, moves := match src with | some s => (d, s) :: g.moves | none => g.moves
             vecs := if f then d :: g.vecs else g.vecs }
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

def colour (g : Graph) : List VR → List (VR × Nat) → List (VR × Nat)
  | [], place => place
  | r :: rs, place =>
    let bad := (neighbours g.edges r).filterMap (place.lookup ·)
    let ok := (wishes g place r ++ List.range (if g.vecs.contains r then 15 else 12)).filter (· ∉ bad)
    colour g rs ((r, ok.headD 99) :: place)

/-! ## The compiler -/

/-- The shapes of the vector statements in a program. -/
def shapes : Stmt → List (Nat × IntWidth)
  | .seq a b | .ite _ a b => shapes a ++ shapes b
  | .while_ _ _ b | .for_ _ _ _ _ b => shapes b
  | .vload n w .. | .vstore n w .. | .vset n w .. | .lane n w .. => [(n, w)]
  | .count n .. => [(n, .i1)]
  | _ => []

/-- The length of the vectors in a program: from the first shape with whole lanes, or else from the lanes of a mask,
with 32 bits for each. -/
def lengthOf (s : Stmt) : Option Length :=
  let bits := match (shapes s).find? (·.2 ≠ .i1), (shapes s).head? with
    | some (n, w), _ => n * w.bits
    | none, some (n, _) => max 128 (32 * n)
    | none, none => 0
  if bits = 128 then some .v128 else if bits = 256 then some .v256 else if bits = 512 then some .v512 else none

/-- `keep`: the caller's buffer is not cleared. That is right for programs that `fills` accepts. -/
def search (k : K) (keep : Bool := fills k) : Found :=
  let len := lengthOf k.body
  let W := width len
  let zero := ((live (virtual W [] k keep) [(false, .res)]).2).filter fun r => r.1 || !isArg r.2
  let c := virtual W zero k keep
  let h := (live c [(false, .res)]).1
  let g := (graph c h [(false, .res)] {}).1
  let rest := g.nodes.filter fun r => (fixed r).isNone
  let place := g.nodes.filterMap fun r => (fixed r).map (r, ·)
  let place := if .res ∈ g.nodes then place else (.res, 0) :: place
  ⟨len, zero, colour g (order rest.length (rest.map fun r => (r, neighbours g.edges r |>.filter (· ∈ rest))) []) place, h, keep⟩

/-- The bytes for the choices `f`; empty if there are none. -/
def assemble (k : K) (f : Found) : List Byte := (items k f).flatMap (·.bytes)

def compile (k : K) (keep : Bool := fills k) : Option (List Byte) :=
  let f := search k keep
  let bytes := assemble k f
  if check k f bytes then some bytes else none

/-- The CPU features that the compiled code needs. -/
def features (k : K) (keep : Bool := fills k) : List Feature := needs k (search k keep)

theorem compile_check {k : K} {keep : Bool} {bytes : List Byte} (h : compile k keep = some bytes) :
    check k (search k keep) bytes = true := by
  simp only [compile] at h
  split at h
  · cases h; assumption
  · cases h

/-- `compile_correct` for any reason why the start contents of the caller's buffer have no influence. -/
theorem compile_correct' {k : K} {keep : Bool} {bytes : List Byte} (h : compile k keep = some bytes)
    {xs : List Arg} (hb : k.inBounds xs = true) (full : keep = true → AnyStart k xs)
    {cfg : UserConfig} {fp : Footprint} {v : View} {base : Nat} {ret : U64}
    {a : Vec.Registers} {m : Contents} (hs : Before k (features k keep) xs bytes cfg fp v base ret a m) :
    Vec.Reaches cfg fp v (After k xs v ret a m) a m :=
  check_correct (compile_check h) hb full hs

/-- **Correctness of the compiler.** Every run from a call of compiled bytes, with arguments `xs` in the
contract of `k`, returns to the caller with `K.denote k xs`. -/
theorem compile_correct {k : K} {bytes : List Byte} (h : compile k = some bytes)
    {xs : List Arg} (hb : k.inBounds xs = true) {cfg : UserConfig} {fp : Footprint} {v : View} {base : Nat} {ret : U64}
    {a : Vec.Registers} {m : Contents} (hs : Before k (features k) xs bytes cfg fp v base ret a m) :
    Vec.Reaches cfg fp v (After k xs v ret a m) a m :=
  compile_correct' h hb (fills_sound · hb) hs

/-- The same for whole machines: if the caller ends well after every correct return, then every fair run of the
closed machine from the call ends, and well. Store buffers, torn accesses, paging, faults, interrupts and
migration between cores are included. -/
theorem compile_total {k : K} {bytes : List Byte} (h : compile k = some bytes)
    {xs : List Arg} (hb : k.inBounds xs = true) {X : Demo.Setting} {v : View} {base : Nat} {ret : U64} {u : UserRegs}
    (hs : Before k (features k) xs bytes X.config X.footprint v base ret (Vec.registers u) v.mem)
    (caller : ∀ b m', After k xs v ret (Vec.registers u) v.mem b m' → Vec.Halts X b { v with mem := m' })
    {s : UserMachine Linux.interface Linux.State}
    (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, (), []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    Total x86Isa X.config X.scope.linux (.reliableOutput 1#64) ⟨s, (), []⟩ fun _ => (Demo.goal X.text).post :=
  Vec.Halts.total ((compile_correct h hb hs).halts caller) valid alone ready plain idle

end X86Lower
