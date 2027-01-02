/-! # The theorems behind `Driver.MatrixTranspose`

Pure-kernel `Init`-only laws for pre-transposing the column-strided right matrix `B` (`B[k * N + j]!`) in general
3-loop row-major matrix multiplication (`M × K` by `K × N`) into a unit-stride buffer `BT[j * K + k]` and eliminating
all inner-loop `!` bounds checks whenever `M * K ≤ A.size ∧ K * N ≤ B.size` (checked once in `O(1)` before the loop,
with exact `slowMatMul` fallback on undersized arrays).
Because additions and multiplications occur in the exact same order, equivalence holds for every `[Inhabited α]`
(including IEEE-754 `Float`/`Float32` as well as `UInt32`, `UInt64`, `Int32`, `Int64`, `Nat`, `Int`) with zero
algebraic assumptions on `add` or `mul`. -/

universe u
namespace LeanNative.Driver.MatrixTransposeLaws

/-- Reference `O(M * N * K)` row-major matrix multiplication with `!` indexing. -/
def slowMatMul {α : Type u} [Inhabited α] (zero : α) (add mul : α → α → α)
    (M K N : Nat) (A B : Array α) : Array α :=
  M.fold (fun i _ out =>
    N.fold (fun j _ out =>
      out.push (K.fold (fun k _ acc => add acc (mul A[i * K + k]! B[k * N + j]!)) zero))
      out) (Array.emptyWithCapacity (M * N))

/-- Build transposed `N × K` buffer `BT` where `BT[j * K + k] = B[k * N + j]` in `O(N * K)` time. -/
def buildTranspose {α : Type u} (K N : Nat) (B : Array α) (hB : K * N ≤ B.size) : Array α :=
  N.fold (fun j hj bt =>
    K.fold (fun k hk bt =>
      have hb : k * N + j < B.size := by
        have h1 : (k + 1) * N ≤ K * N := Nat.mul_le_mul_right N hk
        rw [Nat.succ_mul] at h1
        have := hB; have := hj; omega
      bt.push (B[k * N + j]'hb)) bt)
    (Array.emptyWithCapacity (N * K))

/-- Unit-stride transposed `O(M * N * K)` matrix multiplication when `4 ≤ M ∧ 4 ≤ K ∧ 4 ≤ N ∧ M * K ≤ A.size ∧ K * N ≤ B.size`,
    with exact `slowMatMul` fallback on tiny, skinny (`K < 4`, e.g. `K = 1` outer products), or undersized inputs. -/
def fastMatMul {α : Type u} [Inhabited α] (zero : α) (add mul : α → α → α)
    (M K N : Nat) (A B : Array α) : Array α :=
  if h : 4 ≤ M ∧ 4 ≤ K ∧ 4 ≤ N ∧ M * K ≤ A.size ∧ K * N ≤ B.size then
    let bt := buildTranspose K N B h.2.2.2.2
    if hbt : N * K ≤ bt.size then
      M.fold (fun i hi out =>
        let baseA := i * K
        N.fold (fun j hj out =>
          let baseB := j * K
          out.push (K.fold (fun k hk acc =>
            have ha : baseA + k < A.size := by
              have h1 : (i + 1) * K ≤ M * K := Nat.mul_le_mul_right K hi
              rw [Nat.succ_mul] at h1
              have := h.2.2.2.1; have := hk; omega
            have hb : baseB + k < bt.size := by
              have h1 : (j + 1) * K ≤ N * K := Nat.mul_le_mul_right K hj
              rw [Nat.succ_mul] at h1
              have := hbt; have := hk; omega
            add acc (mul (A[baseA + k]'ha) (bt[baseB + k]'hb))) zero))
          out) (Array.emptyWithCapacity (M * N))
    else
      slowMatMul zero add mul M K N A B
  else
    slowMatMul zero add mul M K N A B

theorem fold_push_size {α : Type u} (m : Nat) (f : (i : Nat) → i < m → α) (init : Array α) :
    (m.fold (fun i hi a => a.push (f i hi)) init).size = init.size + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.fold_succ, Array.size_push, ih (fun i hi => f i (Nat.lt_succ_of_lt hi))]
    omega

theorem fold_push_get_old {α : Type u} (m : Nat) (f : (i : Nat) → i < m → α) (init : Array α)
    (idx : Nat) (hidx : idx < init.size) :
    (m.fold (fun i hi a => a.push (f i hi)) init)[idx]? = some (init[idx]'hidx) := by
  induction m with
  | zero => exact Array.getElem?_eq_getElem hidx
  | succ m ih =>
    let prev := m.fold (fun i hi a => a.push (f i (Nat.lt_succ_of_lt hi))) init
    have hprev : idx < prev.size := by dsimp [prev]; rw [fold_push_size]; omega
    have hout : idx < (prev.push (f m (Nat.lt_succ_self m))).size := by
      rw [Array.size_push]; omega
    simp only [Nat.fold_succ]
    change (prev.push (f m (Nat.lt_succ_self m)))[idx]? = _
    rw [Array.getElem?_eq_getElem hout, Array.getElem_push_lt hprev, ← Array.getElem?_eq_getElem hprev]
    exact ih (fun i hi => f i (Nat.lt_succ_of_lt hi))

theorem fold_push_get_new {α : Type u} (m : Nat) (f : (i : Nat) → i < m → α) (init : Array α)
    (r : Nat) (hr : r < m) :
    (m.fold (fun i hi a => a.push (f i hi)) init)[init.size + r]? = some (f r hr) := by
  induction m with
  | zero => exact absurd hr (Nat.not_lt_zero r)
  | succ m ih =>
    let prev := m.fold (fun i hi a => a.push (f i (Nat.lt_succ_of_lt hi))) init
    have hpsz : prev.size = init.size + m := fold_push_size m _ init
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · have hprev : init.size + r < prev.size := by omega
      have hout : init.size + r < (prev.push (f m (Nat.lt_succ_self m))).size := by
        rw [Array.size_push]; omega
      simp only [Nat.fold_succ]
      change (prev.push (f m (Nat.lt_succ_self m)))[init.size + r]? = _
      rw [Array.getElem?_eq_getElem hout, Array.getElem_push_lt hprev, ← Array.getElem?_eq_getElem hprev]
      exact ih (fun i hi => f i (Nat.lt_succ_of_lt hi)) hlt
    · subst heq
      have hout : init.size + r < (prev.push (f r (Nat.lt_succ_self r))).size := by
        rw [Array.size_push]; omega
      simp only [Nat.fold_succ]
      change (prev.push (f r (Nat.lt_succ_self r)))[init.size + r]? = _
      rw [Array.getElem?_eq_getElem hout]
      congr 1
      have hEq : init.size + r = prev.size := hpsz.symm
      simp only [hEq, Array.getElem_push_eq]

theorem fold2_push_spec {α : Type u} (R C cap : Nat)
    (cell : (r : Nat) → r < R → (c : Nat) → c < C → α) :
    let arr := R.fold (fun r hr out =>
      C.fold (fun c hc out => out.push (cell r hr c hc)) out) (Array.emptyWithCapacity cap)
    arr.size = R * C ∧
    ∀ (r : Nat) (hr : r < R) (c : Nat) (hc : c < C),
      arr[r * C + c]? = some (cell r hr c hc) := by
  have hrows : ∀ (m : Nat) (hm : m ≤ R),
      let am := m.fold (fun r hr out =>
        C.fold (fun c hc out => out.push (cell r (Nat.lt_of_lt_of_le hr hm) c hc)) out)
        (Array.emptyWithCapacity cap)
      am.size = m * C ∧
      ∀ (r : Nat) (hr : r < m) (c : Nat) (hc : c < C),
        am[r * C + c]? = some (cell r (Nat.lt_of_lt_of_le hr hm) c hc) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp, ?_⟩
      intro r hr; exact absurd hr (Nat.not_lt_zero r)
    | succ m ih =>
      have ⟨hszM, hgetM⟩ := ih (Nat.le_of_succ_le hm)
      let prev := m.fold (fun r hr out =>
        C.fold (fun c hc out => out.push (cell r (Nat.lt_of_lt_of_le hr (Nat.le_of_succ_le hm)) c hc)) out)
        (Array.emptyWithCapacity cap)
      have hszNext : (C.fold (fun c hc out => out.push (cell m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm) c hc)) prev).size =
          (m + 1) * C := by
        rw [fold_push_size, hszM, Nat.succ_mul]
      refine ⟨by simpa only [Nat.fold_succ] using hszNext, ?_⟩
      intro r hr c hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · have hold : r * C + c < prev.size := by
          rw [hszM]
          have h1 : (r + 1) * C ≤ m * C := Nat.mul_le_mul_right C hlt
          rw [Nat.succ_mul] at h1; omega
        simp only [Nat.fold_succ]
        rw [fold_push_get_old C _ prev (r * C + c) hold, ← Array.getElem?_eq_getElem hold]
        exact hgetM r hlt c hc
      · subst heq
        simp only [Nat.fold_succ]
        have hnew := fold_push_get_new C (fun c hc => cell r (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hm) c hc) prev c hc
        have hidxEq : r * C + c = prev.size + c := by rw [hszM]
        rw [hidxEq]
        exact hnew
  exact hrows R (Nat.le_refl R)

theorem buildTranspose_size {α : Type u} (K N : Nat) (B : Array α) (hB : K * N ≤ B.size) :
    (buildTranspose K N B hB).size = N * K :=
  (fold2_push_spec N K (N * K) _).1

theorem buildTranspose_get {α : Type u} (K N : Nat) (B : Array α) (hB : K * N ≤ B.size)
    (j : Nat) (hj : j < N) (k : Nat) (hk : k < K)
    (hbt : j * K + k < (buildTranspose K N B hB).size)
    (hb : k * N + j < B.size) :
    (buildTranspose K N B hB)[j * K + k]'hbt = B[k * N + j]'hb := by
  let cellT (j' : Nat) (hj' : j' < N) (k' : Nat) (hk' : k' < K) : α :=
    B[k' * N + j']'(by
      have h1 : (k' + 1) * N ≤ K * N := Nat.mul_le_mul_right N hk'
      rw [Nat.succ_mul] at h1; omega)
  have hq := (fold2_push_spec N K (N * K) cellT).2 j hj k hk
  change (buildTranspose K N B hB)[j * K + k]? = _ at hq
  rw [Array.getElem?_eq_getElem hbt] at hq
  exact Option.some.inj hq

theorem slowMatMul_eq_fastMatMul {α : Type u} [Inhabited α] (zero : α) (add mul : α → α → α)
    (M K N : Nat) (A B : Array α) :
    slowMatMul zero add mul M K N A B = fastMatMul zero add mul M K N A B := by
  unfold fastMatMul
  by_cases h : 4 ≤ M ∧ 4 ≤ K ∧ 4 ≤ N ∧ M * K ≤ A.size ∧ K * N ≤ B.size
  · rw [dite_eq_left h]
    dsimp only
    have hA : M * K ≤ A.size := h.2.2.2.1
    have hB : K * N ≤ B.size := h.2.2.2.2
    have hbtSz : N * K ≤ (buildTranspose K N B hB).size := by
      rw [buildTranspose_size]
      exact Nat.le_refl _
    rw [dite_eq_left hbtSz]
    unfold slowMatMul
    let cell1 (i : Nat) (_ : i < M) (j : Nat) (_ : j < N) : α :=
      K.fold (fun k _ acc => add acc (mul A[i * K + k]! B[k * N + j]!)) zero
    let cell2 (i : Nat) (hi : i < M) (j : Nat) (hj : j < N) : α :=
      K.fold (fun k hk acc =>
        have ha : i * K + k < A.size := by
          have h1 : (i + 1) * K ≤ M * K := Nat.mul_le_mul_right K hi
          rw [Nat.succ_mul] at h1; omega
        have hb : j * K + k < (buildTranspose K N B hB).size := by
          have h1 : (j + 1) * K ≤ N * K := Nat.mul_le_mul_right K hj
          rw [Nat.succ_mul] at h1; omega
        add acc (mul (A[i * K + k]'ha) ((buildTranspose K N B hB)[j * K + k]'hb))) zero
    have ⟨hs1, hg1⟩ := fold2_push_spec M N (M * N) cell1
    have ⟨hs2, hg2⟩ := fold2_push_spec M N (M * N) cell2
    apply Array.ext
    · exact hs1.trans hs2.symm
    · intro idx h1 h2
      have hMN : idx < M * N := hs1 ▸ h1
      have hNpos : 0 < N := by
        by_cases h0 : N = 0
        · subst h0; simp at hMN
        · omega
      let i := idx / N
      let j := idx % N
      have hj : j < N := Nat.mod_lt idx hNpos
      have hi : i < M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hMN)
      have hidx : i * N + j = idx := by
        have hdm := Nat.div_add_mod idx N
        rw [Nat.mul_comm N i] at hdm
        exact hdm
      have q1 := hg1 i hi j hj
      have q2 := hg2 i hi j hj
      rw [hidx, Array.getElem?_eq_getElem h1] at q1
      rw [hidx, Array.getElem?_eq_getElem h2] at q2
      rw [Option.some.inj q1, Option.some.inj q2]
      dsimp only [cell1, cell2]
      congr 1; funext k hk acc
      have ha : i * K + k < A.size := by
        have h1 : (i + 1) * K ≤ M * K := Nat.mul_le_mul_right K hi
        rw [Nat.succ_mul] at h1; omega
      have hb : k * N + j < B.size := by
        have h1 : (k + 1) * N ≤ K * N := Nat.mul_le_mul_right N hk
        rw [Nat.succ_mul] at h1; omega
      have hbt : j * K + k < (buildTranspose K N B hB).size := by
        rw [buildTranspose_size]
        have h1 : (j + 1) * K ≤ N * K := Nat.mul_le_mul_right K hj
        rw [Nat.succ_mul] at h1; omega
      rw [getElem!_pos A (i * K + k) ha, getElem!_pos B (k * N + j) hb,
        buildTranspose_get K N B hB j hj k hk hbt hb]
  · rw [dite_eq_right h]

theorem fold_to_fastMatMul {α : Type u} [Inhabited α] (zero : α) (add mul : α → α → α)
    (M K N cap : Nat) (A B : Array α)
    (outerStep : (i : Nat) → i < M → Array α → Array α)
    (houter : ∀ i (hi : i < M) out,
      outerStep i hi out =
        N.fold (fun j _ out2 =>
          out2.push (K.fold (fun k _ acc => add acc (mul A[i * K + k]! B[k * N + j]!)) zero)) out) :
    M.fold outerStep (Array.emptyWithCapacity cap) = fastMatMul zero add mul M K N A B := by
  have h1 : M.fold outerStep (Array.emptyWithCapacity cap) =
      M.fold (fun i _ out =>
        N.fold (fun j _ out2 =>
          out2.push (K.fold (fun k _ acc => add acc (mul A[i * K + k]! B[k * N + j]!)) zero)) out)
        (Array.emptyWithCapacity cap) := by
    congr 1; funext i hi out; exact houter i hi out
  rw [h1, ← slowMatMul_eq_fastMatMul]
  unfold slowMatMul
  let cell (i : Nat) (_ : i < M) (j : Nat) (_ : j < N) : α :=
    K.fold (fun k _ acc => add acc (mul A[i * K + k]! B[k * N + j]!)) zero
  have ⟨hs1, hg1⟩ := fold2_push_spec M N cap cell
  have ⟨hs2, hg2⟩ := fold2_push_spec M N (M * N) cell
  apply Array.ext
  · exact hs1.trans hs2.symm
  · intro idx hsz1 hsz2
    have hMN : idx < M * N := hs1 ▸ hsz1
    have hNpos : 0 < N := by
      by_cases h0 : N = 0
      · subst h0; simp at hMN
      · omega
    let i := idx / N
    let j := idx % N
    have hj : j < N := Nat.mod_lt idx hNpos
    have hi : i < M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hMN)
    have hidx : i * N + j = idx := by
      have hdm := Nat.div_add_mod idx N
      rw [Nat.mul_comm N i] at hdm
      exact hdm
    have q1 := hg1 i hi j hj
    have q2 := hg2 i hi j hj
    rw [hidx, Array.getElem?_eq_getElem hsz1] at q1
    rw [hidx, Array.getElem?_eq_getElem hsz2] at q2
    rw [Option.some.inj q1, Option.some.inj q2]

theorem dep_fold_to_fastMatMul {α : Type u} [Inhabited α] (zero : α) (add mul : α → α → α)
    (M K N cap : Nat) (A B : Array α) (hA : M * K ≤ A.size) (hB : K * N ≤ B.size)
    (outerStep : (i : Nat) → i < M → Array α → Array α)
    (houter : ∀ i (hi : i < M) out,
      outerStep i hi out =
        N.fold (fun j hj out2 =>
          out2.push (K.fold (fun k hk acc =>
            have ha : i * K + k < A.size := by
              have h1 : (i + 1) * K ≤ M * K := Nat.mul_le_mul_right K hi
              rw [Nat.succ_mul] at h1; have := hA; have := hk; omega
            have hb : k * N + j < B.size := by
              have h1 : (k + 1) * N ≤ K * N := Nat.mul_le_mul_right N hk
              rw [Nat.succ_mul] at h1; have := hB; have := hj; omega
            add acc (mul (A[i * K + k]'ha) (B[k * N + j]'hb))) zero)) out) :
    M.fold outerStep (Array.emptyWithCapacity cap) = fastMatMul zero add mul M K N A B := by
  refine fold_to_fastMatMul zero add mul M K N cap A B outerStep ?_
  intro i hi out
  rw [houter i hi out]
  congr 1; funext j hj out2
  congr 1; congr 1; funext k hk acc
  have ha : i * K + k < A.size := by
    have h1 : (i + 1) * K ≤ M * K := Nat.mul_le_mul_right K hi
    rw [Nat.succ_mul] at h1; omega
  have hb : k * N + j < B.size := by
    have h1 : (k + 1) * N ≤ K * N := Nat.mul_le_mul_right N hk
    rw [Nat.succ_mul] at h1; omega
  rw [getElem!_pos A (i * K + k) ha, getElem!_pos B (k * N + j) hb]

theorem comm_i32_mul (a b : Int32) : a * b = b * a := by
  apply Int32.toBitVec_inj.mp; exact BitVec.mul_comm _ _

theorem comm_i64_mul (a b : Int64) : a * b = b * a := by
  apply Int64.toBitVec_inj.mp; exact BitVec.mul_comm _ _

/-- Unit-stride transposed `O(M * N * K)` matrix multiplication under `M * K ≤ A.size ∧ K * N ≤ B.size`
    (zero `!` bounds checks and zero `Array.get!Internal` / `panic` references). -/
def fastInBoundsMatMul {α : Type u} (zero : α) (add mul : α → α → α)
    (M K N : Nat) (A B : Array α) (hA : M * K ≤ A.size) (hB : K * N ≤ B.size) : Array α :=
  let bt := buildTranspose K N B hB
  have hbt : bt.size = N * K := buildTranspose_size K N B hB
  M.fold (fun i hi out =>
    let baseA := i * K
    N.fold (fun j hj out =>
      let baseB := j * K
      out.push (K.fold (fun k hk acc =>
        have ha : baseA + k < A.size := by
          have h1 : (i + 1) * K ≤ M * K := Nat.mul_le_mul_right K hi
          rw [Nat.succ_mul] at h1
          have := hA; have := hk; omega
        have hb : baseB + k < bt.size := by
          rw [hbt]
          have h1 : (j + 1) * K ≤ N * K := Nat.mul_le_mul_right K hj
          rw [Nat.succ_mul] at h1
          have := hk; omega
        add acc (mul (A[baseA + k]'ha) (bt[baseB + k]'hb))) zero))
      out) (Array.emptyWithCapacity (M * N))

theorem fastInBoundsMatMul_eq_fastMatMul {α : Type u} [Inhabited α] (zero : α) (add mul : α → α → α)
    (M K N : Nat) (A B : Array α) (hM : 4 ≤ M) (hK : 4 ≤ K) (hN : 4 ≤ N)
    (hA : M * K ≤ A.size) (hB : K * N ≤ B.size) :
    fastInBoundsMatMul zero add mul M K N A B hA hB = fastMatMul zero add mul M K N A B := by
  unfold fastMatMul fastInBoundsMatMul
  have h : 4 ≤ M ∧ 4 ≤ K ∧ 4 ≤ N ∧ M * K ≤ A.size ∧ K * N ≤ B.size := ⟨hM, hK, hN, hA, hB⟩
  rw [dite_eq_left h]
  dsimp only
  have hbtSz : N * K ≤ (buildTranspose K N B hB).size := by
    rw [buildTranspose_size]; exact Nat.le_refl _
  rw [dite_eq_left hbtSz]

theorem guarded_fold_to_fastInBoundsMatMul {α : Type u} [Inhabited α] (zero : α) (add mul : α → α → α)
    (M K N cap : Nat) (A B : Array α)
    (outerStep : (i : Nat) → i < M → Array α → Array α)
    (houter : ∀ i (hi : i < M) out,
      outerStep i hi out =
        N.fold (fun j _ out2 =>
          out2.push (K.fold (fun k _ acc => add acc (mul A[i * K + k]! B[k * N + j]!)) zero)) out) :
    M.fold outerStep (Array.emptyWithCapacity cap) =
      dite (4 ≤ M ∧ 4 ≤ K ∧ 4 ≤ N ∧ M * K ≤ A.size ∧ K * N ≤ B.size)
        (fun h => fastInBoundsMatMul zero add mul M K N A B h.2.2.2.1 h.2.2.2.2)
        (fun _mt_oob => M.fold outerStep (Array.emptyWithCapacity cap)) := by
  by_cases h : 4 ≤ M ∧ 4 ≤ K ∧ 4 ≤ N ∧ M * K ≤ A.size ∧ K * N ≤ B.size
  · rw [dite_eq_left h, fastInBoundsMatMul_eq_fastMatMul zero add mul M K N A B h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2]
    exact fold_to_fastMatMul zero add mul M K N cap A B outerStep houter
  · rw [dite_eq_right h]

end LeanNative.Driver.MatrixTransposeLaws
