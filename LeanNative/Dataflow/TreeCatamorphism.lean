import LeanNative.Dataflow.StreamFuse
import LeanNative.Transform.CertifiedGate

/-!
# Algebraic Tree Catamorphisms, Banana-Split Tupling & Zygomorphisms (`LeanNative.Dataflow.TreeCatamorphism`)

General algebraic data-structure recursion-scheme combinators (Meijer–Fokkinga–Paterson 1991,
Hinze–Wu–Gibbons 2013):
1. `AlgTree α β`: parametric binary algebraic tree with leaf payload `α` and internal node label `β`.
2. `cata`, `para`, `mapTree`: structural catamorphism, paramorphism, and bifunctorial map.
3. `bananaSplit`: single-pass product catamorphism computing two independent folds in one sweep.
4. `zygo` vs `zygoSpec`: single-pass dependent zygomorphism collapsing `O(n log n)` / `O(n²)`
   repeated subtree summary traversals (`zygoSpec`) into a single `O(n)` bottom-up pass.
5. Concrete instantiations: single-pass AVL height+balance (`heightAndBalanced`) and single-pass
   subtree weight + weighted path-length cost (`weightAndDepthCost`), guarded by `CertifiedGate`.
-/

namespace LeanNative.Dataflow.TreeCata

/-- Parametric binary algebraic tree with leaf payload `α` and internal node label `β`. -/
inductive AlgTree (α β : Type) where
  | leaf (a : α)
  | node (b : β) (left right : AlgTree α β)
  deriving Repr, DecidableEq

variable {α α' α'' β β' β'' γ γ₁ γ₂ : Type}

/-- Structural catamorphism (bottom-up fold) over `AlgTree`. -/
def cata (leafAlg : α → γ) (nodeAlg : β → γ → γ → γ) : AlgTree α β → γ
  | .leaf a => leafAlg a
  | .node b l r => nodeAlg b (cata leafAlg nodeAlg l) (cata leafAlg nodeAlg r)

/-- Structural paramorphism: node algebra receives both raw subtrees and recursive summaries. -/
def para (leafAlg : α → γ)
    (nodeAlg : β → AlgTree α β → γ → AlgTree α β → γ → γ) : AlgTree α β → γ
  | .leaf a => leafAlg a
  | .node b l r => nodeAlg b l (para leafAlg nodeAlg l) r (para leafAlg nodeAlg r)

/-- Bifunctorial tree map transforming leaf payloads and internal node labels. -/
def mapTree (f : α → α') (g : β → β') : AlgTree α β → AlgTree α' β'
  | .leaf a => .leaf (f a)
  | .node b l r => .node (g b) (mapTree f g l) (mapTree f g r)

/-- Single-pass Banana-Split product catamorphism: computes two independent folds in 1 traversal. -/
def bananaSplit (l₁ : α → γ₁) (n₁ : β → γ₁ → γ₁ → γ₁)
    (l₂ : α → γ₂) (n₂ : β → γ₂ → γ₂ → γ₂) : AlgTree α β → γ₁ × γ₂ :=
  cata (fun a => (l₁ a, l₂ a))
       (fun b p q => (n₁ b p.1 q.1, n₂ b p.2 q.2))

/-- Single-pass dependent zygomorphism: pass 2 reads pass 1's subtree summaries in 1 traversal. -/
def zygo (l₁ : α → γ₁) (n₁ : β → γ₁ → γ₁ → γ₁)
    (l₂ : α → γ₂) (n₂ : β → γ₁ → γ₂ → γ₁ → γ₂ → γ₂) : AlgTree α β → γ₁ × γ₂ :=
  cata (fun a => (l₁ a, l₂ a))
       (fun b p q => (n₁ b p.1 q.1, n₂ b p.1 p.2 q.1 q.2))

/-- Unfused `O(n log n)` / `O(n²)` zygomorphism reference specification that recomputes
`cata l₁ n₁` from scratch at every subtree node. -/
def zygoSpec (l₁ : α → γ₁) (n₁ : β → γ₁ → γ₁ → γ₁)
    (l₂ : α → γ₂) (n₂ : β → γ₁ → γ₂ → γ₁ → γ₂ → γ₂) : AlgTree α β → γ₂
  | .leaf a => l₂ a
  | .node b l r =>
    n₂ b (cata l₁ n₁ l) (zygoSpec l₁ n₁ l₂ n₂ l)
         (cata l₁ n₁ r) (zygoSpec l₁ n₁ l₂ n₂ r)

/-! ### Instantiation 1: Single-Pass `O(n)` AVL Height + Balance Zygomorphism -/

/-- Subtree height catamorphism (`leaf ↦ 0`, `node ↦ max hl hr + 1`). -/
def treeHeight : AlgTree α β → Nat :=
  cata (fun _ => 0) (fun _ hl hr => max hl hr + 1)

/-- Reference AVL balance specification recomputing `treeHeight` at every node (`O(n log n)` / `O(n²)`). -/
def isBalancedSpec : AlgTree α β → Bool :=
  zygoSpec (fun _ => 0) (fun _ hl hr => max hl hr + 1)
           (fun _ => true)
           (fun _ hl bl hr br => bl && br && decide (hl ≤ hr + 1 ∧ hr ≤ hl + 1))

/-- Fused single-pass `O(n)` AVL height + balance zygomorphism. -/
def heightAndBalanced : AlgTree α β → Nat × Bool :=
  zygo (fun _ => 0) (fun _ hl hr => max hl hr + 1)
       (fun _ => true)
       (fun _ hl bl hr br => bl && br && decide (hl ≤ hr + 1 ∧ hr ≤ hl + 1))

/-! ### Instantiation 2: Single-Pass `O(n)` Subtree Weight + Path-Length Cost Zygomorphism -/

/-- Subtree total leaf weight (`leaf w ↦ w`, `node ↦ wl + wr`). -/
def treeWeight : AlgTree Nat β → Nat :=
  cata id (fun _ wl wr => wl + wr)

/-- Reference weighted internal path-length specification recomputing `treeWeight` per subtree. -/
def weightedDepthSpec : AlgTree Nat β → Nat :=
  zygoSpec id (fun _ wl wr => wl + wr)
           (fun _ => 0)
           (fun _ wl cl wr cr => cl + cr + wl + wr)

/-- Fused single-pass `O(n)` total weight + weighted path-length cost zygomorphism. -/
def weightAndDepthCost : AlgTree Nat β → Nat × Nat :=
  zygo id (fun _ wl wr => wl + wr)
       (fun _ => 0)
       (fun _ wl cl wr cr => cl + cr + wl + wr)

/-! ### CertifiedGate-Checked Tree Zygomorphism Schedule -/

/-- Untrusted tree-balance execution candidate:
- `unfused`: run multi-pass `isBalancedSpec`
- `fusedZygo`: run single-pass `heightAndBalanced`
- `rootHeightOnly`: unsound local check comparing only top-level child heights without
  propagating recursive child balance flags. -/
inductive TreeBalanceSchedule where
  | unfused
  | fusedZygo
  | rootHeightOnly
  deriving DecidableEq, Repr

/-- Legality checker accepting only semantically preserving schedules. -/
def checkTreeBalanceSchedule : TreeBalanceSchedule → Bool
  | .unfused => true
  | .fusedZygo => true
  | .rootHeightOnly => false

/-- Witness-bounded `CertifiedGate` for `TreeBalanceSchedule`. -/
def treeBalanceGate : Transform.CertifiedGate TreeBalanceSchedule Unit :=
  ⟨0, fun _ => 0, fun _ _ cand => checkTreeBalanceSchedule cand⟩

/-- Checked schedule falling back to `.unfused` on unsound proposals. -/
def checkedTreeBalanceSchedule (cand : TreeBalanceSchedule) : TreeBalanceSchedule :=
  treeBalanceGate.withFallback .unfused () cand

/-- Raw schedule executor without re-checking legality (so soundness genuinely requires
`checkedTreeBalanceSchedule` to reject `.rootHeightOnly`). -/
def execTreeBalanceRaw (s : TreeBalanceSchedule) (t : AlgTree α β) : Bool :=
  match s with
  | .unfused => isBalancedSpec t
  | .fusedZygo => (heightAndBalanced t).2
  | .rootHeightOnly =>
    match t with
    | .leaf _ => true
    | .node _ l r =>
      let hl := treeHeight l
      let hr := treeHeight r
      decide (hl ≤ hr + 1 ∧ hr ≤ hl + 1)

end LeanNative.Dataflow.TreeCata

namespace LeanNative.Dataflow

open Extract

/-! ## Multi-Consumer Banana-Split Stream Tupling & Product `K`-Way Accumulators -/

/-- Single-pass product accumulator fold over `[0, n)`. -/
def foldWordsPair (n : Nat) (f : UInt64 × UInt64 → Nat → UInt64 × UInt64)
    (z : UInt64 × UInt64) : UInt64 × UInt64 :=
  (List.range n).foldl f z

/-- Zero-list-allocation `Nat.fold` lowering of `foldWordsPair`. -/
def foldWordsPairImpl (n : Nat) (f : UInt64 × UInt64 → Nat → UInt64 × UInt64)
    (z : UInt64 × UInt64) : UInt64 × UInt64 :=
  n.fold (fun i _ a => f a i) z

theorem foldWordsPair_eq_impl : foldWordsPair = foldWordsPairImpl := by
  funext n f z
  unfold foldWordsPair foldWordsPairImpl
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih]

/-- Componentwise binary operator over a product carrier `α × β`. -/
def prodOp {α β : Type} (op₁ : α → α → α) (op₂ : β → β → β) :
    α × β → α × β → α × β :=
  fun (a₁, a₂) (b₁, b₂) => (op₁ a₁ b₁, op₂ a₂ b₂)

/-- Product of two monoids is a monoid under `prodOp`. -/
theorem prodMonoidLaw {α β : Type} {op₁ : α → α → α} {e₁ : α} {op₂ : β → β → β} {e₂ : β}
    (h₁ : MonoidLaw op₁ e₁) (h₂ : MonoidLaw op₂ e₂) :
    MonoidLaw (prodOp op₁ op₂) (e₁, e₂) :=
  ⟨fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => Prod.ext (h₁.assoc a₁ b₁ c₁) (h₂.assoc a₂ b₂ c₂),
   ⟨fun ⟨a₁, a₂⟩ => Prod.ext (h₁.identity.1 a₁) (h₂.identity.1 a₂),
    fun ⟨a₁, a₂⟩ => Prod.ext (h₁.identity.2 a₁) (h₂.identity.2 a₂)⟩⟩

/-- Product of two commutative monoids is a commutative monoid under `prodOp`. -/
theorem prodCommMonoidLaw {α β : Type} {op₁ : α → α → α} {e₁ : α} {op₂ : β → β → β} {e₂ : β}
    (h₁ : CommMonoidLaw op₁ e₁) (h₂ : CommMonoidLaw op₂ e₂) :
    CommMonoidLaw (prodOp op₁ op₂) (e₁, e₂) :=
  { toMonoidLaw :=
      ⟨fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => Prod.ext (h₁.assoc a₁ b₁ c₁) (h₂.assoc a₂ b₂ c₂),
       ⟨fun ⟨a₁, a₂⟩ => Prod.ext (h₁.identity.1 a₁) (h₂.identity.1 a₂),
        fun ⟨a₁, a₂⟩ => Prod.ext (h₁.identity.2 a₁) (h₂.identity.2 a₂)⟩⟩
    comm := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ => Prod.ext (h₁.comm a₁ b₁) (h₂.comm a₂ b₂) }

/-- Multi-consumer stream pair sharing a common `[0, n)` word range:
- `pairMapReduce`: two independent `map + foldl` consumers
- `pairFilterMapReduce`: two independent `filter + map + foldl` consumers. -/
inductive StreamPair where
  | pairMapReduce (n z₁ z₂ : UInt64) (f₁ f₂ : ScalarFn1) (op₁ op₂ : ReduceOp)
  | pairFilterMapReduce (n z₁ z₂ : UInt64) (p₁ p₂ : UInt64 → Bool)
      (f₁ f₂ : ScalarFn1) (op₁ op₂ : ReduceOp)

/-- Unfused two-pass reference semantics materializing both mapped/filtered intermediate streams. -/
def evalStreamPair : StreamPair → UInt64 × UInt64
  | .pairMapReduce n z₁ z₂ f₁ f₂ op₁ op₂ =>
    (((words n).map f₁.eval).foldl op₁.eval z₁,
     ((words n).map f₂.eval).foldl op₂.eval z₂)
  | .pairFilterMapReduce n z₁ z₂ p₁ p₂ f₁ f₂ op₁ op₂ =>
    ((((words n).filter p₁).map f₁.eval).foldl op₁.eval z₁,
     (((words n).filter p₂).map f₂.eval).foldl op₂.eval z₂)

/-- Fused single-pass banana-split execution (`foldWordsPair`, zero intermediate lists). -/
def runFusedPair : StreamPair → UInt64 × UInt64
  | .pairMapReduce n z₁ z₂ f₁ f₂ op₁ op₂ =>
    foldWordsPair n.toNat (fun (a₁, a₂) i =>
      let x := UInt64.ofNat i
      (op₁.eval a₁ (f₁.eval x), op₂.eval a₂ (f₂.eval x))) (z₁, z₂)
  | .pairFilterMapReduce n z₁ z₂ p₁ p₂ f₁ f₂ op₁ op₂ =>
    foldWordsPair n.toNat (fun (a₁, a₂) i =>
      let x := UInt64.ofNat i
      (if p₁ x then op₁.eval a₁ (f₁.eval x) else a₁,
       if p₂ x then op₂.eval a₂ (f₂.eval x) else a₂)) (z₁, z₂)

/-- Untrusted execution schedule for a `StreamPair` (carrying explicit lane-identity words
`(e₁, e₂)` inside `.fusedKWay` so `checkPairSchedule` binds them mechanically against the
certified `CommMonoidLaw` witnesses before `execPairRaw` executes). -/
inductive PairSchedule where
  | seq
  | fusedSinglePass
  | fusedKWay (lanes : Nat) (e₁ e₂ : UInt64)
  deriving DecidableEq, Repr

/-- Legality check for `PairSchedule`: `.fusedSinglePass` holds unconditionally by banana-split,
while `.fusedKWay k e₁ e₂` (`k > 1`) requires `CommMonoidLaw` evidence on BOTH reducers whose
certified identity words match `(e₁, e₂)` and `k ≤ min 16 n`. -/
def checkPairSchedule (sp : StreamPair)
    (lookupComm : (op : ReduceOp) → Option {e // CommMonoidLaw op.eval e})
    (s : PairSchedule) : Bool :=
  match sp, s with
  | _, .seq => true
  | _, .fusedSinglePass => true
  | .pairMapReduce n _ _ _ _ op₁ op₂, .fusedKWay k e₁ e₂ =>
    1 ≤ k && k ≤ 16 &&
      (k == 1 ||
        (k ≤ n.toNat &&
          match lookupComm op₁, lookupComm op₂ with
          | some w₁, some w₂ => w₁.val == e₁ && w₂.val == e₂
          | _, _ => false))
  | .pairFilterMapReduce _ _ _ _ _ _ _ _ _, .fusedKWay k _ _ =>
    k == 1

def pairFusionGate (sp : StreamPair)
    (lookupComm : (op : ReduceOp) → Option {e // CommMonoidLaw op.eval e}) :
    Transform.CertifiedGate PairSchedule Unit :=
  ⟨0, fun _ => 0, fun _ _ cand => checkPairSchedule sp lookupComm cand⟩

def checkedPairSchedule (sp : StreamPair)
    (lookupComm : (op : ReduceOp) → Option {e // CommMonoidLaw op.eval e})
    (cand : PairSchedule) : PairSchedule :=
  (pairFusionGate sp lookupComm).withFallback .fusedSinglePass () cand

/-- Raw `PairSchedule` executor that does NOT re-check `lookupComm` inside `.fusedKWay k e₁ e₂`, so
`checkedPairSchedule_raw_sound` relies directly on `checkedPairSchedule` rejecting non-commutative,
mismatched-identity, or out-of-range `K`-way proposals. -/
def execPairRaw (sp : StreamPair) (s : PairSchedule) : UInt64 × UInt64 :=
  match sp, s with
  | sp, .seq => evalStreamPair sp
  | sp, .fusedSinglePass => runFusedPair sp
  | .pairMapReduce n z₁ z₂ f₁ f₂ op₁ op₂, .fusedKWay k e₁ e₂ =>
    if k ≤ 1 then runFusedPair (.pairMapReduce n z₁ z₂ f₁ f₂ op₁ op₂)
    else
      kWayLanes (prodOp op₁.eval op₂.eval) (e₁, e₂) k n.toNat (z₁, z₂)
        (fun i => let x := UInt64.ofNat i; (f₁.eval x, f₂.eval x))
  | .pairFilterMapReduce n z₁ z₂ p₁ p₂ f₁ f₂ op₁ op₂, .fusedKWay _ _ _ =>
    runFusedPair (.pairFilterMapReduce n z₁ z₂ p₁ p₂ f₁ f₂ op₁ op₂)

end LeanNative.Dataflow
