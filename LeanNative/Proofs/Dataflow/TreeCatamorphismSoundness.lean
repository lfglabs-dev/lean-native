import LeanNative.Dataflow.TreeCatamorphism
import LeanNative.Proofs.Dataflow.ScheduleSoundness

/-!
# Algebraic Tree Catamorphism & Multi-Consumer Stream Tupling Soundness (`TreeCatamorphismSoundness`)

Pure-kernel proofs (`0 sorry`, `0 bv_decide`, `0 native_decide`) of:
1. Functor & deforestation laws: `cata_id`, `mapTree_id`, `mapTree_comp`, `cata_mapTree`,
   `iterate_mapTree`.
2. Algebra homomorphism fusion (`cata_fusion`), single-pass Banana-Split multi-consumer tupling
   (`cata_banana_split`), dependent zygomorphism soundness (`cata_zygo`), and paramorphism
   reduction (`para_eq_zygo`).
3. Concrete `O(n)` single-pass AVL balance (`heightAndBalanced_sound`) and subtree weighted
   path-length (`weightAndDepthCost_sound`), plus load-bearing `CertifiedGate` theorems for
   both `TreeBalanceSchedule` and `StreamPair` product `K`-way execution.
4. Two-sided `FALSE_GOAL` refutation theorems falsifying non-homomorphic post-map fusion,
   swapped zygomorphism child-summary projections, unsound root-only balance checks, and
   non-commutative `K`-way paired stream accumulators.
-/

namespace LeanNative.Dataflow.TreeCata

variable {α α' α'' β β' β'' γ γ₁ γ₂ : Type}

/-- Identity catamorphism reconstructs any `AlgTree`. -/
theorem cata_id (t : AlgTree α β) : cata AlgTree.leaf AlgTree.node t = t := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ihl ihr => simp [cata, ihl, ihr]

/-- Bifunctor identity law for `mapTree`. -/
theorem mapTree_id (t : AlgTree α β) : mapTree id id t = t := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ihl ihr => simp [mapTree, ihl, ihr]

/-- Bifunctor composition law: fuses two sequential tree sweeps into one without intermediate tree allocation. -/
theorem mapTree_comp (f₂ : α' → α'') (g₂ : β' → β'') (f₁ : α → α') (g₁ : β → β')
    (t : AlgTree α β) :
    mapTree f₂ g₂ (mapTree f₁ g₁ t) = mapTree (f₂ ∘ f₁) (g₂ ∘ g₁) t := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ihl ihr => simp [mapTree, ihl, ihr, Function.comp_def]

/-- **Map-Catamorphism Deforestation**: eliminates the intermediate heap-allocated `mapTree` structure. -/
theorem cata_mapTree (l : α' → γ) (n : β' → γ → γ → γ) (f : α → α') (g : β → β')
    (t : AlgTree α β) :
    cata l n (mapTree f g t) = cata (l ∘ f) (n ∘ g) t := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ihl ihr => simp [cata, mapTree, ihl, ihr, Function.comp_def]

/-- **Iterated Endomorphism Composition**: collapses `k` sequential `mapTree` sweeps into 1 traversal. -/
theorem iterate_mapTree (f : α → α) (g : β → β) (k : Nat) (t : AlgTree α β) :
    Nat.repeat (mapTree f g) k t = mapTree (Nat.repeat f k) (Nat.repeat g k) t := by
  induction k with
  | zero => exact (mapTree_id t).symm
  | succ k ih =>
    simp only [Nat.repeat, ih, mapTree_comp]
    rfl

/-- **Catamorphism Homomorphism Fusion**: post-processing `h` fuses into `cata` whenever `h`
intertwines `(l, n)` and `(l', n')`. -/
theorem cata_fusion {l : α → γ₁} {n : β → γ₁ → γ₁ → γ₁}
    {l' : α → γ₂} {n' : β → γ₂ → γ₂ → γ₂} (h : γ₁ → γ₂)
    (hLeaf : ∀ a, h (l a) = l' a)
    (hNode : ∀ b x y, h (n b x y) = n' b (h x) (h y))
    (t : AlgTree α β) :
    h (cata l n t) = cata l' n' t := by
  induction t with
  | leaf a => exact hLeaf a
  | node b _ _ ihl ihr => simp [cata, hNode, ihl, ihr]

/-- **Banana-Split Multi-Consumer Tupling**: two independent tree catamorphisms execute in one bottom-up pass. -/
theorem cata_banana_split (l₁ : α → γ₁) (n₁ : β → γ₁ → γ₁ → γ₁)
    (l₂ : α → γ₂) (n₂ : β → γ₂ → γ₂ → γ₂) (t : AlgTree α β) :
    bananaSplit l₁ n₁ l₂ n₂ t = (cata l₁ n₁ t, cata l₂ n₂ t) := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ihl ihr =>
    unfold bananaSplit at ihl ihr ⊢
    simp only [cata]
    rw [ihl, ihr]

/-- **Dependent Zygomorphism Soundness**: collapses `O(n log n)` / `O(n²)` repeated subtree
summary re-computation (`zygoSpec`) into a single `O(n)` bottom-up pass (`zygo`). -/
theorem cata_zygo (l₁ : α → γ₁) (n₁ : β → γ₁ → γ₁ → γ₁)
    (l₂ : α → γ₂) (n₂ : β → γ₁ → γ₂ → γ₁ → γ₂ → γ₂) (t : AlgTree α β) :
    zygo l₁ n₁ l₂ n₂ t = (cata l₁ n₁ t, zygoSpec l₁ n₁ l₂ n₂ t) := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ihl ihr =>
    unfold zygo at ihl ihr ⊢
    simp only [cata, zygoSpec]
    rw [ihl, ihr]

/-- Every structural paramorphism `para` reduces to a zygomorphism paired with the identity algebra. -/
theorem para_eq_zygo (l : α → γ)
    (n : β → AlgTree α β → γ → AlgTree α β → γ → γ) (t : AlgTree α β) :
    (zygo AlgTree.leaf AlgTree.node l n t).2 = para l n t := by
  induction t with
  | leaf _ => rfl
  | node _ lsub rsub ihl ihr =>
    have h1l := congrArg Prod.fst (cata_zygo AlgTree.leaf AlgTree.node l n lsub)
    have h1r := congrArg Prod.fst (cata_zygo AlgTree.leaf AlgTree.node l n rsub)
    unfold zygo at ihl ihr h1l h1r ⊢
    simp only [cata, para] at ihl ihr h1l h1r ⊢
    rw [h1l, h1r, cata_id, cata_id, ihl, ihr]

/-- Consumer #1a soundness: single-pass `heightAndBalanced` computes `(treeHeight t, isBalancedSpec t)`. -/
theorem heightAndBalanced_sound (t : AlgTree α β) :
    heightAndBalanced t = (treeHeight t, isBalancedSpec t) :=
  cata_zygo _ _ _ _ t

/-- Consumer #1b soundness: single-pass `weightAndDepthCost` computes `(treeWeight t, weightedDepthSpec t)`. -/
theorem weightAndDepthCost_sound (t : AlgTree Nat β) :
    weightAndDepthCost t = (treeWeight t, weightedDepthSpec t) :=
  cata_zygo _ _ _ _ t

/-- Load-bearing `CertifiedGate` soundness for `execTreeBalanceRaw`: `checkedTreeBalanceSchedule`
rejects `.rootHeightOnly` and preserves `isBalancedSpec` on all trees. -/
theorem checkedTreeBalanceSchedule_raw_sound (cand : TreeBalanceSchedule) (t : AlgTree α β) :
    execTreeBalanceRaw (checkedTreeBalanceSchedule cand) t = isBalancedSpec t := by
  cases cand with
  | unfused => rfl
  | fusedZygo =>
    change (heightAndBalanced t).2 = isBalancedSpec t
    exact congrArg Prod.snd (heightAndBalanced_sound t)
  | rootHeightOnly => rfl

/-! ### Two-Sided `FALSE_GOAL` Refutations for Tree Catamorphisms -/

/-- **`FALSE_GOAL` Refutation #1**: Post-composing a non-homomorphic map `h x = 2 * x` with an
affine node algebra `x + y + 1` fails naïve `cata (h ∘ l) n` fusion (`8 ≠ 7`). -/
theorem false_goal_nonHomomorphic_postMap_refuted :
    let h : Nat → Nat := fun x => x * 2
    let l : Nat → Nat := id
    let n : Unit → Nat → Nat → Nat := fun _ x y => x + y + 1
    let t : AlgTree Nat Unit := .node () (.leaf 1) (.leaf 2)
    h (cata l n t) ≠ cata (h ∘ l) n t := by
  decide

/-- **`FALSE_GOAL` Refutation #2**: Swapping left and right child height summaries in an
asymmetric leftist-heap zygomorphism (`hl ≥ hr`) disagrees with `zygoSpec` (`false ≠ true`). -/
theorem false_goal_zygo_swapped_child_summary_refuted :
    let l₁ : Unit → Nat := fun _ => 0
    let n₁ : Unit → Nat → Nat → Nat := fun _ hl hr => max hl hr + 1
    let l₂ : Unit → Bool := fun _ => true
    let nGood : Unit → Nat → Bool → Nat → Bool → Bool :=
      fun _ hl bl hr br => bl && br && decide (hr ≤ hl)
    let nSwapped : Unit → Nat → Bool → Nat → Bool → Bool :=
      fun _ hl bl hr br => bl && br && decide (hl ≤ hr)
    let t : AlgTree Unit Unit := .node () (.node () (.leaf ()) (.leaf ())) (.leaf ())
    (zygo l₁ n₁ l₂ nSwapped t).2 ≠ zygoSpec l₁ n₁ l₂ nGood t := by
  decide

/-- **`FALSE_GOAL` Refutation #3**: `execTreeBalanceRaw .rootHeightOnly` falsely accepts a symmetric
tree whose both subtrees are internally unbalanced, while `checkedTreeBalanceSchedule` rejects it. -/
theorem false_goal_rootHeightOnly_unbalanced_refuted :
    let spine : AlgTree Unit Unit :=
      .node () (.node () (.node () (.leaf ()) (.leaf ())) (.leaf ())) (.leaf ())
    let t : AlgTree Unit Unit := .node () spine spine
    execTreeBalanceRaw .rootHeightOnly t ≠ isBalancedSpec t ∧
      execTreeBalanceRaw (checkedTreeBalanceSchedule .rootHeightOnly) t = isBalancedSpec t := by
  decide

end LeanNative.Dataflow.TreeCata

namespace LeanNative.Dataflow

/-! ## Multi-Consumer Banana-Split List & Stream Tupling Soundness -/

/-- Two independent `map + foldl` passes over `xs` fuse into a single product `foldl` sweep. -/
theorem listFoldl_banana_split {α β₁ β₂ γ₁ γ₂ : Type}
    (f₁ : α → β₁) (op₁ : γ₁ → β₁ → γ₁) (z₁ : γ₁)
    (f₂ : α → β₂) (op₂ : γ₂ → β₂ → γ₂) (z₂ : γ₂) (xs : List α) :
    ((xs.map f₁).foldl op₁ z₁, (xs.map f₂).foldl op₂ z₂) =
      xs.foldl (fun (a₁, a₂) x => (op₁ a₁ (f₁ x), op₂ a₂ (f₂ x))) (z₁, z₂) := by
  induction xs generalizing z₁ z₂ with
  | nil => rfl
  | cons x xs ih => exact ih (op₁ z₁ (f₁ x)) (op₂ z₂ (f₂ x))

/-- Two independent `filter + map + foldl` passes over `xs` fuse into a single conditional `foldl` sweep. -/
theorem listFoldl_filter_banana_split {α β₁ β₂ γ₁ γ₂ : Type}
    (p₁ : α → Bool) (f₁ : α → β₁) (op₁ : γ₁ → β₁ → γ₁) (z₁ : γ₁)
    (p₂ : α → Bool) (f₂ : α → β₂) (op₂ : γ₂ → β₂ → γ₂) (z₂ : γ₂) (xs : List α) :
    (((xs.filter p₁).map f₁).foldl op₁ z₁, ((xs.filter p₂).map f₂).foldl op₂ z₂) =
      xs.foldl (fun (a₁, a₂) x =>
        (if p₁ x then op₁ a₁ (f₁ x) else a₁,
         if p₂ x then op₂ a₂ (f₂ x) else a₂)) (z₁, z₂) := by
  induction xs generalizing z₁ z₂ with
  | nil => rfl
  | cons x xs ih =>
    cases hp₁ : p₁ x <;> cases hp₂ : p₂ x <;> simp [List.filter, hp₁, hp₂, ih]

/-- Homomorphism fusion for left folds: a binary homomorphism `h` pushes across `List.foldl`. -/
theorem listFoldl_homomorphism {α β : Type} (h : α → β)
    (op₁ : α → α → α) (op₂ : β → β → β)
    (hhom : HomomorphismLaw h op₁ op₂) (z : α) (xs : List α) :
    h (xs.foldl op₁ z) = (xs.map h).foldl op₂ (h z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih (op₁ z x), hhom z x]

/-- Single-pass `runFusedPair` equals two-pass `evalStreamPair` for every `StreamPair`. -/
theorem fusePair_sound (sp : StreamPair) : runFusedPair sp = evalStreamPair sp := by
  cases sp with
  | pairMapReduce n z₁ z₂ f₁ f₂ op₁ op₂ =>
    simp only [runFusedPair, evalStreamPair, foldWordsPair, Extract.words]
    have h := listFoldl_banana_split (fun i => f₁.eval (UInt64.ofNat i)) op₁.eval z₁
      (fun i => f₂.eval (UInt64.ofNat i)) op₂.eval z₂ (List.range n.toNat)
    simpa [List.map_map, Function.comp_def] using h.symm
  | pairFilterMapReduce n z₁ z₂ p₁ p₂ f₁ f₂ op₁ op₂ =>
    simp only [runFusedPair, evalStreamPair, foldWordsPair, Extract.words]
    have h := listFoldl_filter_banana_split
      (fun i => p₁ (UInt64.ofNat i)) (fun i => f₁.eval (UInt64.ofNat i)) op₁.eval z₁
      (fun i => p₂ (UInt64.ofNat i)) (fun i => f₂.eval (UInt64.ofNat i)) op₂.eval z₂
      (List.range n.toNat)
    simpa [List.filter_map, List.map_map, Function.comp_def] using h.symm

/-- Unconditional load-bearing `CertifiedGate` theorem for multi-consumer `StreamPair`
(`pairMapReduce` AND `pairFilterMapReduce`) execution: `execPairRaw` does NOT re-check `lookupComm`
or identity agreement, so soundness of `execPairRaw sp (checkedPairSchedule sp lookupComm cand)`
relies directly on `checkedPairSchedule` rejecting `.fusedKWay k e₁ e₂` (`k > 1`) unless BOTH
reducers carry `CommMonoidLaw` witnesses whose certified identities equal `(e₁, e₂)`. -/
theorem checkedPairSchedule_raw_sound
    (sp : StreamPair)
    (lookupComm : (op : ReduceOp) → Option {e // CommMonoidLaw op.eval e})
    (cand : PairSchedule) :
    execPairRaw sp (checkedPairSchedule sp lookupComm cand) = evalStreamPair sp := by
  change execPairRaw sp
    ((if checkPairSchedule sp lookupComm cand then some cand else none).getD .fusedSinglePass) =
    evalStreamPair sp
  by_cases hok : checkPairSchedule sp lookupComm cand = true
  · rw [ite_eq_left hok]
    dsimp only [Option.getD]
    cases cand with
    | seq => rfl
    | fusedSinglePass => exact fusePair_sound sp
    | fusedKWay k e₁ e₂ =>
      cases sp with
      | pairFilterMapReduce n z₁ z₂ p₁ p₂ f₁ f₂ op₁ op₂ =>
        exact fusePair_sound (.pairFilterMapReduce n z₁ z₂ p₁ p₂ f₁ f₂ op₁ op₂)
      | pairMapReduce n z₁ z₂ f₁ f₂ op₁ op₂ =>
        dsimp only [execPairRaw]
        by_cases hk1 : k ≤ 1
        · rw [ite_eq_left hk1]; exact fusePair_sound _
        · rw [ite_eq_right hk1]
          have hkpos : 0 < k := by omega
          have hkneq : (k == 1) = false := by
            cases hbeq : (k == 1)
            · rfl
            · exfalso; have := eq_of_beq hbeq; omega
          simp only [checkPairSchedule, hkneq, Bool.false_or, Bool.and_eq_true] at hok
          rcases h1 : lookupComm op₁ with _ | w₁
          · simp [h1] at hok
          · rcases h2 : lookupComm op₂ with _ | w₂
            · simp [h1, h2] at hok
            · simp only [h1, h2, Bool.and_eq_true, beq_iff_eq] at hok
              obtain ⟨⟨_, _⟩, _, hw1, hw2⟩ := hok
              subst hw1 hw2
              rw [kWayLanes_sound (prodCommMonoidLaw w₁.property w₂.property) hkpos]
              rw [← fusePair_sound (.pairMapReduce n z₁ z₂ f₁ f₂ op₁ op₂)]
              simp only [runFusedPair, foldWordsPair, List.foldl_map]
              rfl
  · rw [ite_eq_right hok]
    exact fusePair_sound sp

/-- **`FALSE_GOAL` Refutation #4**: Running `execPairRaw` with `.fusedKWay 2 0 0` on a `StreamPair`
whose second reducer is non-commutative (`2 * a + x`) diverges from `evalStreamPair`, while
`checkedPairSchedule` rejects `.fusedKWay 2 0 0` and falls back to `.fusedSinglePass`. -/
theorem false_goal_pairKWay_nonComm_refuted :
    let nonCommOp : ReduceOp := .custom ⟨fun a x => 2 * a + x⟩
    let sp : StreamPair := .pairMapReduce 3 1 1 .index .index .u64Add nonCommOp
    execPairRaw sp (.fusedKWay 2 0 0) ≠ evalStreamPair sp ∧
      execPairRaw sp (checkedPairSchedule sp ReduceOp.commEvidence (.fusedKWay 2 0 0)) =
        evalStreamPair sp := by
  decide

/-- **`FALSE_GOAL` Refutation #5**: Even when both reducers are commutative (`.u64Add`), supplying
mismatched lane identities `(1, 1) ≠ (0, 0)` in `.fusedKWay 2 1 1` causes raw `execPairRaw` to
compute `(4, 4) ≠ (1, 1)`, whereas `checkedPairSchedule` verifies witness-identity agreement and
recovers the exact `(1, 1)` specification. -/
theorem false_goal_pairKWay_mismatchedIdentity_refuted :
    let sp : StreamPair := .pairMapReduce 2 0 0 .index .index .u64Add .u64Add
    execPairRaw sp (.fusedKWay 2 1 1) ≠ evalStreamPair sp ∧
      execPairRaw sp (checkedPairSchedule sp ReduceOp.commEvidence (.fusedKWay 2 1 1)) =
        evalStreamPair sp := by
  decide

end LeanNative.Dataflow
