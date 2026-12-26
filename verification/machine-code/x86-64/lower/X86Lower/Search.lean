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
  /-- Every definition and use, the last one first. -/
  nodes : List VR := []
  /-- A register and those that are live when it is written. -/
  edges : List (VR × List VR) := []
  moves : List (VR × VR) := []
  /-- The vector registers. -/
  vecs : List VR := []

def Graph.add (g : Graph) (r : VR) : Graph := { g with nodes := r :: g.nodes }

/-- A definition of `d` in the file `f`, from `uses`. -/
def Graph.define (g : Graph) (L : Live VR) (f : Bool) (d : VR) (uses : Live VR) (src : Option VR) : Graph :=
  if (f, d) ∈ L then
    let g := (uses.map (·.2)).foldl Graph.add (g.add d)
    let es := (L.filter fun q => q.1 = f ∧ q.2 ≠ d ∧ some q.2 ≠ src).map (·.2)
    { g with edges := (d, es) :: g.edges, moves := match src with | some s => (d, s) :: g.moves | none => g.moves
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

/-! ## Numbers for registers

The kernel evaluates this search, and it is quick with large numbers. So a set of registers is a number with a field of
`F` bits for each register, which is 1 for the registers in the set. The sum of such sets has a count in each field.
Functions as `Nat.lor` are named, and not written as operators, where that saves the kernel much time. -/

/-- The registers of a graph in the order of their first use. -/
structure Names where
  count : Nat := 0
  olds : List (VR × Nat) := []
  /-- The number of `VR.new n`, plus 1, in bits `32 * n` to `32 * n + 31`. -/
  news : Nat := 0
  /-- The registers, the last one first. -/
  all : List VR := []

def Names.find (t : Names) : VR → Option Nat
  | .new n => match Nat.mod (Nat.shiftRight t.news (Nat.mul 32 n)) 4294967296 with
    | 0 => none
    | i + 1 => some i
  | r => t.olds.lookup r

def Names.add (t : Names) (r : VR) : Names :=
  match t.find r with
  | some _ => t
  | none =>
    match r with
    | .new n => { t with count := t.count + 1, news := t.news ||| (t.count + 1) <<< (32 * n), all := r :: t.all }
    | r => { t with count := t.count + 1, olds := (r, t.count) :: t.olds, all := r :: t.all }

def one (F i : Nat) : Nat := Nat.shiftLeft 1 (Nat.mul i F)

/-- The interference as a matrix with `N` rows of `N` fields. -/
def matrix (F N : Nat) (num : VR → Nat) (es : List (VR × List VR)) : Nat :=
  es.foldl (fun M (d, qs) =>
    let i := num d
    let row := qs.foldl (fun s q => Nat.lor s (one F (num q))) 0
    let col := qs.foldl (fun s q => Nat.lor s (one F (Nat.mul (num q) N))) 0
    Nat.lor M (Nat.lor (Nat.shiftLeft row (Nat.mul (Nat.mul i F) N)) (Nat.shiftLeft col (Nat.mul i F)))) 0

/-! ## Colouring -/

/-- The registers with a fixed place. -/
def fixed : VR → Option Nat
  | .arg p => some p
  | .res => some 0
  | _ => none

/-- Take away a register of least degree again and again; the last one is coloured first. `D` has the degrees of the
registers `A` that are left, and none is less than `t`. -/
def order (F : Nat) (row : Nat → Nat) : Nat → (D A t : Nat) → List Nat → List Nat
  | 0, _, _, _, acc => acc
  | n + 1, D, A, t, acc =>
    bif Nat.beq A 0 then acc else
      let H := Nat.shiftLeft A (Nat.sub F 1)
      -- the highest bit of a field stays 0 if the degree is at most `t`
      let z := Nat.xor H (Nat.land H (Nat.add D (Nat.mul A (Nat.sub (Nat.sub (Nat.pow 2 (Nat.sub F 1)) 1) t))))
      bif Nat.beq z 0 then order F row n D A (Nat.succ t) acc
      else
        let i := Nat.div (Nat.log2 z) F
        let A := Nat.xor A (one F i)
        order F row n (Nat.sub (Nat.sub D (Nat.shiftLeft t (Nat.mul i F))) (Nat.land (row i) A)) A (Nat.sub t 1) (i :: acc)

/-- The registers that a move joins with `i`. -/
def near (moves : List (Nat × Nat)) (i : Nat) : List Nat :=
  (moves.filterMap fun (a, b) => bif Nat.beq a i then some b else bif Nat.beq b i then some a else none).eraseDups

/-- The place of `i`, if `used` has the set of the registers in each place. -/
def placeOf (F : Nat) (used : List Nat) (i : Nat) : Option Nat := used.findIdx? fun s => Nat.beq (Nat.land (Nat.shiftRight s (Nat.mul i F)) 1) 1

def use (F : Nat) (used : List Nat) (p i : Nat) : List Nat := used.modify p (· ||| one F i)

/-- Follow moves, two steps far, to a place that would save them. -/
def wishes (F : Nat) (moves : List (Nat × Nat)) (used : List Nat) (i : Nat) : List Nat :=
  let ns := near moves i
  (ns ++ ns.flatMap (near moves)).filterMap (placeOf F used)

/-- A place for each register; one without a free place gets none. -/
def colour (F : Nat) (row : Nat → Nat) (moves : List (Nat × Nat)) (vecs : Nat) : List Nat → List Nat → List Nat
  | [], used => used
  | i :: is, used =>
    let s := row i
    let all := wishes F moves used i ++ List.range (if vecs.testBit (i * F) then 15 else 12)
    colour F row moves vecs is (match all.find? fun p => Nat.beq (Nat.land (used.getD p 0) s) 0 with
      | some p => use F used p i
      | none => used)

/-- Places for the registers of `g`, as in `Found`. -/
def places (g : Graph) : List (VR × Nat) × Nat :=
  let t := (g.nodes.foldr (fun r t => t.add r) ({} : Names)).add .res
  let num := fun r => (t.find r).getD t.count
  let N := t.count + 1
  let F := N.log2 + 2
  let M := matrix F N num g.edges
  let row := fun i => Nat.mod (Nat.shiftRight M (Nat.mul (Nat.mul i F) N)) (Nat.pow 2 (Nat.mul F N))
  let start := t.all.foldl (fun u r => match fixed r with | some p => use F u p (num r) | none => u) (List.replicate 16 0)
  let rest := (t.all.filter fun r => (fixed r).isNone).map num
  let A := rest.foldl (fun s i => s ||| one F i) 0
  let D := rest.foldl (fun s i => s + (row i &&& A)) 0
  let used := colour F row (g.moves.map fun (a, b) => (num a, num b)) (g.vecs.foldl (fun s r => s ||| one F (num r)) 0)
    (order F row (3 * N) D A 0 []) start
  (t.olds.map fun (r, i) => (r, (placeOf F used i).getD 99),
    t.all.foldl (fun s r => match r with
      | .new n => match placeOf F used (num r) with
        | some p => Nat.lor s (Nat.shiftLeft (Nat.succ p) (Nat.mul 8 n))
        | none => s
      | _ => s) 0)

/-! ## The compiler -/

/-- The shapes of the vector statements in a program. -/
def shapes : Stmt → List (Nat × IntWidth)
  | .seq a b | .ite _ a b => shapes a ++ shapes b
  | .while_ _ _ b | .for_ _ _ _ _ b => shapes b
  | .vload n w .. | .vstore n w .. | .vset n w .. | .lane n w .. => [(n, w)]
  | _ => []

/-- The length of the vectors in a program: from the first shape with whole lanes, or else from the lanes of a mask,
with 32 bits for each. -/
def lengthOf (s : Stmt) : Option Length :=
  let bits := match (shapes s).find? (·.2 ≠ .i1), (shapes s).head? with
    | some (n, w), _ => n * w.bits
    | none, some (n, _) => max 128 (32 * n)
    | none, none => 0
  if bits = 128 then some .v128 else if bits = 256 then some .v256 else if bits = 512 then some .v512 else none

/-- The choices at one level of `optimize`. -/
def searchAt (k : K) (keep : Bool) (level : Nat) : Found :=
  let len := lengthOf k.body
  let W := width len
  -- the pass reads no register that the code before it does not read
  let zero := ((live (virtual W [] k keep 0) [(false, .res)]).2).filter fun r => r.1 || !isArg r.2
  let c := virtual W zero k keep level
  let h := (live c [(false, .res)]).1
  let g := (graph c h [(false, .res)] {}).1
  let (place, news) := places g
  ⟨len, zero, place, h, keep, level, news⟩

/-- The bytes for the choices `f`; empty if there are none. -/
def assemble (k : K) (f : Found) : List Byte := (items k f).flatMap (·.bytes)

/-- The highest level whose code the checker accepts: a program may need too many registers at a higher one.
`keep`: the caller's buffer is not cleared. That is right for programs that `fills` accepts. -/
def search (k : K) (keep : Bool := fills k) : Found :=
  (([2, 1].map (searchAt k keep)).find? fun f => check k f (assemble k f)).getD (searchAt k keep 0)

theorem search_keep {k : K} {keep : Bool} : (search k keep).keep = keep := by
  unfold search
  cases h : ([2, 1].map (searchAt k keep)).find? fun f => check k f (assemble k f) with
  | none => rfl
  | some f =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
    rfl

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

/-- The checker accepts the code of `level`. -/
def accepts (k : K) (keep : Bool) (level : Nat) : Bool :=
  let f := searchAt k keep level
  check k f (assemble k f)

/-- `compile` and `features` from the results for each level, so that the kernel need not hold them all at once. -/
theorem compile_level {k : K} {keep : Bool} {bytes : List Byte} {fs : List Feature} {level : Nat}
    (hl : (level = 2 ∨ accepts k keep 2 = false) ∧ (level = 2 ∨ level = 1 ∨ accepts k keep 1 = false) ∧ level ≤ 2)
    (h : let f := searchAt k keep level; assemble k f = bytes ∧ check k f bytes = true ∧ needs k f = fs) :
    compile k keep = some bytes ∧ features k keep = fs := by
  obtain ⟨rfl, hc, rfl⟩ := h
  have hs : search k keep = searchAt k keep level := by
    simp only [accepts] at hl
    match level, hl with
    | 2, _ => simp [search, hc]
    | 1, ⟨h2, _⟩ => simp [search, hc, h2.resolve_left (by decide)]
    | 0, ⟨h2, h1, _⟩ =>
      simp [search, h2.resolve_left (by decide), (h1.resolve_left (by decide)).resolve_left (by decide)]
    | _ + 3, ⟨_, _, h⟩ => exact absurd h (by omega)
  simp [compile, features, hs, hc]

/-- `compile_correct` for any reason why the start contents of the caller's buffer have no influence. -/
theorem compile_correct' {k : K} {keep : Bool} {bytes : List Byte} (h : compile k keep = some bytes)
    {xs : List Arg} (hb : k.inBounds xs = true) (full : keep = true → AnyStart k xs)
    {cfg : UserConfig} {fp : Footprint} {v : View} {base : Nat} {ret : U64}
    {a : Vec.Registers} {m : Contents} (hs : Before k (features k keep) xs bytes cfg fp v base ret a m) :
    Vec.Reaches cfg fp v (After k xs v ret a m) a m :=
  check_correct (compile_check h) hb (fun e => full (search_keep.symm.trans e)) hs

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
