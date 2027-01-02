/-! # CUDA Megakernel Dispatch Source Emitter (`LeanNative.GPU.Meta.EmitMegaKernel`) -/

namespace LeanNative.GPU.Meta.EmitMegaKernel

def portableHeaderPath : String := "c/metagpu_portable_engine.hpp"

structure MegaKernelConfig where
  smMajor : Nat := 9
  smMinor : Nat := 0
  threadsPerBlock : Nat := 256
  minBlocksPerSm : Nat := 2
  sharedMemBytes : Nat := 16384
  deriving Repr, DecidableEq, Inhabited, BEq

inductive LaunchBoundsError where
  | unsupportedArch (smMajor smMinor : Nat)
  | invalidThreadsPerBlock (threadsPerBlock : Nat)
  | nonWarpAlignedThreads (threadsPerBlock : Nat)
  | invalidMinBlocks (minBlocksPerSm : Nat)
  | occupancyLimitExceeded (threadsPerBlock minBlocksPerSm : Nat)
  | sharedMemLimitExceeded (sharedMemBytes : Nat)
  deriving Repr, DecidableEq, Inhabited, BEq

def validateLaunchBounds (cfg : MegaKernelConfig) : Except LaunchBoundsError MegaKernelConfig :=
  if cfg.smMajor * 10 + cfg.smMinor < 50 then .error (.unsupportedArch cfg.smMajor cfg.smMinor)
  else if cfg.threadsPerBlock < 1 then .error (.invalidThreadsPerBlock cfg.threadsPerBlock)
  else if cfg.threadsPerBlock > 1024 then .error (.invalidThreadsPerBlock cfg.threadsPerBlock)
  else if cfg.threadsPerBlock % 32 > 0 then .error (.nonWarpAlignedThreads cfg.threadsPerBlock)
  else if cfg.minBlocksPerSm < 1 then .error (.invalidMinBlocks cfg.minBlocksPerSm)
  else if cfg.threadsPerBlock * cfg.minBlocksPerSm > 2048 then .error (.occupancyLimitExceeded cfg.threadsPerBlock cfg.minBlocksPerSm)
  else if cfg.sharedMemBytes > 49152 then .error (.sharedMemLimitExceeded cfg.sharedMemBytes)
  else .ok cfg

private def decDigit (d : Nat) : Char :=
  if d == 0 then '0' else if d == 1 then '1' else if d == 2 then '2' else if d == 3 then '3' else if d == 4 then '4'
  else if d == 5 then '5' else if d == 6 then '6' else if d == 7 then '7' else if d == 8 then '8' else '9'
private def natStrAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | _ + 1, 0, acc => acc
  | fuel + 1, n, acc => natStrAux fuel (n / 10) (decDigit (n % 10) :: acc)
def natStr (n : Nat) : String :=
  if n == 0 then "0" else String.ofList (natStrAux n n [])
private def joinLines : List String → String
  | [] => ""
  | l :: ls => l ++ ("\n" ++ joinLines ls)
private def staticSeamLines : List String :=
  [ "// Option 1 CUDA Mega-Kernel Dispatch Adapter (pure source emission).",
    "#define MGPU_HD __device__ __host__",
    "#include \"metagpu_portable_engine.hpp\"",
    "namespace mgpu {",
    "struct CudaWarpSeam {",
    "  static constexpr bool kIsSingleLane = false;",
    "  __device__ __forceinline__ static uint32_t lane_id() { return threadIdx.x & 31u; }",
    "  __device__ __forceinline__ static uint32_t ballot32(bool p) { return __ballot_sync(0xffffffffu, p ? 1 : 0); }",
    "  __device__ __forceinline__ static uint32_t shfl_xor32(uint32_t v, uint32_t m) { return __shfl_xor_sync(0xffffffffu, v, static_cast<int>(m)); }",
    "  __device__ __forceinline__ static uint32_t ffs32(uint32_t m) { return static_cast<uint32_t>(__ffs(static_cast<int>(m))); }",
    "  __device__ __forceinline__ static void block_barrier() { __syncthreads(); }",
    "  __device__ __forceinline__ static uint32_t atomic_add_u32(uint32_t* a, uint32_t v) { return atomicAdd(a, v); }",
    "  __device__ __forceinline__ static uint32_t atomic_cas_u32(uint32_t* a, uint32_t e, uint32_t d) { return atomicCAS(a, e, d); }",
    "};",
    "}" ]
def cudaMegaKernelLines (cfg : MegaKernelConfig) : List String :=
  let maj := natStr cfg.smMajor; let min := natStr cfg.smMinor
  let tpb := natStr cfg.threadsPerBlock; let mb := natStr cfg.minBlocksPerSm
  [ "// Build with nvcc -arch=sm_" ++ maj ++ min ++ " -std=c++17 -O2 -Ic" ] ++ staticSeamLines ++
  [ "extern \"C\" __global__ void __launch_bounds__(" ++ tpb ++ ", " ++ mb ++ ") metagpu_mega_kernel(uint8_t* img, uint32_t img_len) {",
    "  (void)mgpu::run_device_slice_with_seam<mgpu::CudaWarpSeam>(img, img_len);",
    "}" ]
def emitCudaMegaKernelSource (cfg : MegaKernelConfig) : Except LaunchBoundsError String :=
  match validateLaunchBounds cfg with | .error e => .error e | .ok valid => .ok (joinLines (cudaMegaKernelLines valid))
private def hasPrefixChars : List Char → List Char → Bool
  | _, [] => true | [], _ :: _ => false | h :: hs, n :: ns => if h == n then hasPrefixChars hs ns else false
private def containsChars : List Char → List Char → Bool
  | _, [] => true | [], _ :: _ => false | h :: hs, n :: ns => if hasPrefixChars (h :: hs) (n :: ns) then true else containsChars hs (n :: ns)
def containsToken (haystack needle : String) : Bool := containsChars haystack.toList needle.toList
def forbiddenShimTokens : List String := ["dlopen", "dlsym", "libcuda", "libnvrtc", "CUdeviceptr"]
def requiredDispatchMarkers : List String :=
  [ "__launch_bounds__", "metagpu_mega_kernel", "run_device_slice_with_seam", "CudaWarpSeam",
    "lane_id", "ballot32", "shfl_xor32", "ffs32", "block_barrier", "atomic_add_u32", "atomic_cas_u32" ]
def checkVendorNeutralSource (s : String) : Bool := !(forbiddenShimTokens.any fun tok => containsToken s tok)
def hasRequiredDispatchMarkers (s : String) : Bool := requiredDispatchMarkers.all fun tok => containsToken s tok
private theorem hasPrefixChars_self : ∀ (n : List Char), hasPrefixChars n n = true
  | [] => by simp [hasPrefixChars] | _ :: xs => by simp [hasPrefixChars, hasPrefixChars_self xs]
private theorem containsChars_self (n : List Char) : containsChars n n = true := by
  cases n with | nil => rfl | cons _ _ => simp [containsChars, hasPrefixChars_self]
private theorem hasPrefixChars_append_left : ∀ {a b n : List Char}, hasPrefixChars a n = true → hasPrefixChars (a ++ b) n = true
  | _, _, [], _ => by simp [hasPrefixChars]
  | [], _, _ :: _, h => by simp [hasPrefixChars] at h
  | _ :: _, b, _ :: _, h => by
    simp only [List.cons_append, hasPrefixChars] at h ⊢; split at h
    · rename_i heq; simp [heq, hasPrefixChars_append_left h]
    · contradiction
private theorem containsChars_append_left : ∀ {a b n : List Char}, containsChars a n = true → containsChars (a ++ b) n = true
  | _, _, [], _ => by simp [containsChars]
  | [], _, _ :: _, h => by simp [containsChars] at h
  | _ :: _, b, _ :: _, h => by
    simp only [List.cons_append, containsChars] at h ⊢; split at h
    · rename_i hp; have hp' := hasPrefixChars_append_left (b := b) hp; simp only [List.cons_append] at hp'; simp [hp']
    · simp [containsChars_append_left h]
private theorem containsChars_append_right : ∀ {a b n : List Char}, containsChars b n = true → containsChars (a ++ b) n = true
  | [], _, _, h => h | _ :: _, _, [], _ => by simp [containsChars]
  | _ :: _, _, _ :: _, h => by simp only [List.cons_append, containsChars]; split <;> first | rfl | exact containsChars_append_right h
private theorem hasPrefixChars_no_nl : ∀ {a b n : List Char}, '\n' ∉ n → hasPrefixChars (a ++ '\n' :: b) n = true → hasPrefixChars a n = true
  | _, _, [], _, _ => by simp [hasPrefixChars]
  | [], _, c :: _, hnl, h => by
    simp only [List.nil_append, hasPrefixChars] at h; split at h
    · rename_i heq; exact absurd (eq_of_beq heq ▸ List.mem_cons_self) hnl
    · contradiction
  | _ :: _, _, c :: cs, hnl, h => by
    simp only [List.cons_append, hasPrefixChars] at h ⊢; split at h
    · rename_i heq; simp [heq, hasPrefixChars_no_nl (fun hm => hnl (List.mem_cons_of_mem c hm)) h]
    · contradiction
private theorem containsChars_split_nl : ∀ {a b n : List Char}, '\n' ∉ n → containsChars (a ++ '\n' :: b) n = true →
      containsChars a n = true ∨ containsChars b n = true
  | _, _, [], _, _ => Or.inl (by simp [containsChars])
  | [], _, _ :: _, hnl, h => by
    simp only [List.nil_append, containsChars] at h; split at h
    · rename_i hp; exact absurd (hasPrefixChars_no_nl (a := []) hnl hp) (by simp [hasPrefixChars])
    · exact Or.inr h
  | x :: xs, _, _ :: _, hnl, h => by
    simp only [List.cons_append, containsChars] at h ⊢; split at h
    · rename_i hp; simp [hasPrefixChars_no_nl (a := x :: xs) hnl hp]
    · rcases containsChars_split_nl hnl h with ha | hb
      · apply Or.inl; split <;> first | rfl | exact ha
      · exact Or.inr hb
private theorem containsChars_joinLines_false {n : List Char} (hne : n ≠ []) (hnl : '\n' ∉ n) :
    ∀ {ls : List String}, ls.all (fun l => !containsChars l.toList n) = true → containsChars (joinLines ls).toList n = false
  | [], _ => by cases n with | nil => exact absurd rfl hne | cons _ _ => rfl
  | l :: ls, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ih := containsChars_joinLines_false hne hnl h.2
    have hnlStr : "\n".toList = ['\n'] := by decide
    rw [joinLines, String.toList_append, String.toList_append, hnlStr, List.singleton_append]
    cases hc : containsChars (l.toList ++ ('\n' :: (joinLines ls).toList)) n
    · rfl
    · rcases containsChars_split_nl hnl hc with hl | hrest <;> simp_all
private theorem containsChars_joinLines_true {n : List Char} :
    ∀ {ls : List String}, ls.any (fun l => containsChars l.toList n) = true → containsChars (joinLines ls).toList n = true
  | [], h => by simp at h
  | _ :: _, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h; rw [joinLines, String.toList_append, String.toList_append]
    rcases h with hl | hrest
    · exact containsChars_append_left hl
    · exact containsChars_append_right (containsChars_append_right (containsChars_joinLines_true hrest))
private theorem decDigit_isDigit (d : Nat) : '0' ≤ decDigit d ∧ decDigit d ≤ '9' := by
  unfold decDigit; repeat (first | decide | split)

private theorem natStrAux_nonempty_and_digits (fuel n : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, '0' ≤ c ∧ c ≤ '9') (hne : n ≠ 0 ∨ acc ≠ []) :
    (natStrAux fuel n acc ≠ [] ∨ fuel = 0) ∧ (∀ c ∈ natStrAux fuel n acc, '0' ≤ c ∧ c ≤ '9') := by
  induction fuel generalizing n acc with
  | zero => exact ⟨Or.inr rfl, hacc⟩
  | succ f ih =>
    cases n with
    | zero =>
      rcases hne with h0 | ha
      · exact absurd rfl h0
      · exact ⟨Or.inl ha, hacc⟩
    | succ m =>
      have hhd : ∀ c ∈ decDigit ((m + 1) % 10) :: acc, '0' ≤ c ∧ c ≤ '9' := fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hm
        · exact decDigit_isDigit _
        · exact hacc c hm
      have ih1 := ih ((m + 1) / 10) (decDigit ((m + 1) % 10) :: acc) hhd (Or.inr (List.cons_ne_nil _ _))
      cases f with
      | zero => exact ⟨Or.inl (List.cons_ne_nil _ _), hhd⟩
      | succ _ => exact ⟨Or.inl (ih1.1.resolve_right (by omega)), ih1.2⟩
private theorem natStr_spec (n : Nat) : (natStr n).toList ≠ [] ∧ ∀ c ∈ (natStr n).toList, '0' ≤ c ∧ c ≤ '9' := by
  unfold natStr; split
  · refine ⟨by decide, fun c hc => ?_⟩; have : c = '0' := by simpa using hc
    subst this; decide
  · rename_i hne0; have hn : n ≠ 0 := fun h => by subst h; simp at hne0
    have h := natStrAux_nonempty_and_digits n n [] (fun _ h => by simp at h) (Or.inl hn)
    rw [String.toList_ofList]; exact ⟨h.1.resolve_right hn, h.2⟩
private theorem hasPrefixChars_disjoint_tail :
    ∀ {a b c n : List Char}, b ≠ [] → (∀ x ∈ b, x ∉ n) → hasPrefixChars (a ++ (b ++ c)) n = true → hasPrefixChars a n = true
  | _, _, _, [], _, _, _ => by simp [hasPrefixChars]
  | [], b, _, _ :: _, hbne, hb, h => by
    cases b with | nil => exact absurd rfl hbne | cons y _ =>
      simp only [List.nil_append, List.cons_append, hasPrefixChars] at h; split at h
      · rename_i heq; exact absurd List.mem_cons_self (eq_of_beq heq ▸ hb y List.mem_cons_self)
      · contradiction
  | _ :: _, b, c, x :: xs, hbne, hb, h => by
    simp only [List.cons_append, hasPrefixChars] at h ⊢; split at h
    · rename_i heq; simp [heq, hasPrefixChars_disjoint_tail hbne (fun w hw hm => hb w hw (List.mem_cons_of_mem x hm)) h]
    · contradiction
private theorem containsChars_disjoint_sep (a b c n : List Char) (hbne : b ≠ []) (hb : ∀ x ∈ b, x ∉ n) :
    containsChars (a ++ (b ++ c)) n = true → containsChars a n = true ∨ containsChars c n = true := by
  induction a with
  | nil =>
    simp only [List.nil_append]; intro h
    induction b with
    | nil => exact Or.inr h
    | cons y ys ihb =>
      cases n with | nil => exact Or.inl (by simp [containsChars]) | cons _ _ =>
        simp only [List.cons_append, containsChars] at h; split at h
        · rename_i hp; simp only [hasPrefixChars] at hp; split at hp
          · rename_i heq; exact absurd List.mem_cons_self (eq_of_beq heq ▸ hb y List.mem_cons_self)
          · contradiction
        · cases ys with | nil => exact Or.inr h | cons _ _ => exact ihb (List.cons_ne_nil _ _) (fun w hw => hb w (List.mem_cons_of_mem y hw)) h
  | cons z zs iha =>
    cases n with | nil => intro; exact Or.inl (by simp [containsChars]) | cons _ _ =>
      simp only [List.cons_append, containsChars]; intro h; split at h
      · rename_i hp; rw [← List.cons_append] at hp; exact Or.inl (by simp [hasPrefixChars_disjoint_tail hbne hb hp])
      · rcases iha h with ha | hc
        · exact Or.inl (by simp [ha])
        · exact Or.inr hc
private theorem containsChars_insert_digits_false (a b c n : List Char)
    (hbne : b ≠ []) (hbd : ∀ x ∈ b, '0' ≤ x ∧ x ≤ '9') (hnd : ∀ x ∈ n, !('0' ≤ x ∧ x ≤ '9'))
    (ha : containsChars a n = false) (hc : containsChars c n = false) : containsChars (a ++ b ++ c) n = false := by
  cases hres : containsChars (a ++ b ++ c) n with
  | false => rfl
  | true =>
    rw [List.append_assoc] at hres
    have hdisj := containsChars_disjoint_sep a b c n hbne (fun x hx hm => by have hd := hbd x hx; have hno := hnd x hm; simp [hd] at hno) hres
    rcases hdisj with ha1 | hc1 <;> simp_all
/-- Validation iff specification for architectural, warp-alignment, occupancy, and shared-memory bounds. -/
theorem validateLaunchBounds_iff (cfg : MegaKernelConfig) :
    (validateLaunchBounds cfg).isOk = true ↔
      (cfg.smMajor * 10 + cfg.smMinor ≥ 50 ∧ 1 ≤ cfg.threadsPerBlock ∧ cfg.threadsPerBlock ≤ 1024 ∧
       cfg.threadsPerBlock % 32 = 0 ∧ 1 ≤ cfg.minBlocksPerSm ∧ cfg.threadsPerBlock * cfg.minBlocksPerSm ≤ 2048 ∧
       cfg.sharedMemBytes ≤ 49152) := by
  unfold validateLaunchBounds
  by_cases h1 : cfg.smMajor * 10 + cfg.smMinor < 50
  · simp [h1, Except.isOk, Except.toBool]; omega
  · by_cases h2 : cfg.threadsPerBlock < 1
    · simp [h1, h2, Except.isOk, Except.toBool]; omega
    · by_cases h3 : cfg.threadsPerBlock > 1024
      · simp [h1, h2, h3, Except.isOk, Except.toBool]; omega
      · by_cases h4 : cfg.threadsPerBlock % 32 > 0
        · simp [h1, h2, h3, h4, Except.isOk, Except.toBool]; omega
        · by_cases h5 : cfg.minBlocksPerSm < 1
          · simp [h1, h2, h3, h4, h5, Except.isOk, Except.toBool]; omega
          · by_cases h6 : cfg.threadsPerBlock * cfg.minBlocksPerSm > 2048
            · simp [h1, h2, h3, h4, h5, h6, Except.isOk, Except.toBool]; omega
            · by_cases h7 : cfg.sharedMemBytes > 49152 <;> (simp [h1, h2, h3, h4, h5, h6, h7, Except.isOk, Except.toBool]; try omega)
private theorem validateLaunchBounds_ok_eq (cfg valid : MegaKernelConfig) (h : validateLaunchBounds cfg = .ok valid) : valid = cfg := by
  unfold validateLaunchBounds at h; repeat (split at h <;> try contradiction)
  injection h with heq; exact heq.symm
/-- Invalid launch bounds always fail closed without emitting source code. -/
theorem emitCudaMegaKernelSource_invalid_fails_closed (cfg : MegaKernelConfig)
    (hbad : (validateLaunchBounds cfg).isOk = false) : (emitCudaMegaKernelSource cfg).isOk = false := by
  unfold emitCudaMegaKernelSource; cases h : validateLaunchBounds cfg with
  | error _ => simp [Except.isOk, Except.toBool]
  | ok _ => rw [h] at hbad; simp [Except.isOk, Except.toBool] at hbad
/-- Every successfully emitted CUDA megakernel source is vendor-neutral across all `MegaKernelConfig`s. -/
theorem emitCudaMegaKernelSource_vendor_neutral_all (cfg : MegaKernelConfig) (src : String)
    (hok : emitCudaMegaKernelSource cfg = .ok src) : checkVendorNeutralSource src = true := by
  unfold emitCudaMegaKernelSource at hok
  cases hv : validateLaunchBounds cfg with
  | error _ => rw [hv] at hok; contradiction
  | ok valid =>
    rw [hv] at hok; injection hok with hsrc; subst hsrc
    unfold checkVendorNeutralSource containsToken; rw [Bool.not_eq_true']; apply List.any_eq_false.mpr; intro tok htok
    have ⟨hne, hnl, hnd⟩ : tok.toList ≠ [] ∧ '\n' ∉ tok.toList ∧ ∀ c ∈ tok.toList, !('0' ≤ c ∧ c ≤ '9') := by
      simp only [forbiddenShimTokens, List.mem_cons, List.not_mem_nil, or_false] at htok
      rcases htok with rfl | rfl | rfl | rfl | rfl <;> decide
    have hm := natStr_spec valid.smMajor; have hn := natStr_spec valid.smMinor
    have ht := natStr_spec valid.threadsPerBlock; have hb := natStr_spec valid.minBlocksPerSm
    have hmajMin : (natStr valid.smMajor ++ natStr valid.smMinor).toList ≠ [] ∧
        ∀ c ∈ (natStr valid.smMajor ++ natStr valid.smMinor).toList, '0' ≤ c ∧ c ≤ '9' := by
      rw [String.toList_append]; refine ⟨fun h => hm.1 (List.append_eq_nil_iff.mp h).1, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with h1 | h2
      · exact hm.2 c h1
      · exact hn.2 c h2
    have hnoTok : ∀ (p s : String), containsChars p.toList tok.toList = false → containsChars s.toList tok.toList = false →
        ∀ b : String, b.toList ≠ [] → (∀ c ∈ b.toList, '0' ≤ c ∧ c ≤ '9') →
        containsChars (p ++ b ++ s).toList tok.toList = false := fun p s hp hs b hb1 hb2 => by
      simpa [String.toList_append, List.append_assoc] using containsChars_insert_digits_false p.toList b.toList s.toList tok.toList hb1 hb2 hnd hp hs
    have hstatic : ∀ (s : String), (forbiddenShimTokens.any (fun t => containsChars s.toList t.toList)) = false →
        containsChars s.toList tok.toList = false := fun s h => Bool.eq_false_iff.mpr (List.any_eq_false.mp h tok htok)
    have hstaticAll : staticSeamLines.all (fun s => !containsChars s.toList tok.toList) = true := by
      have h : staticSeamLines.all (fun s => !(forbiddenShimTokens.any fun t => containsChars s.toList t.toList)) = true := by decide
      rw [List.all_eq_true] at h ⊢; intro s hs
      have h1 := h s hs; simp only [Bool.not_eq_true'] at h1 ⊢; exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h1 tok htok)
    rw [Bool.not_eq_true]; apply containsChars_joinLines_false hne hnl
    simp only [cudaMegaKernelLines, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨?_, hstaticAll⟩, ?_, ?_, ?_⟩
    · simpa [String.append_assoc] using hnoTok "// Build with nvcc -arch=sm_" " -std=c++17 -O2 -Ic" (hstatic _ (by decide)) (hstatic _ (by decide)) _ hmajMin.1 hmajMin.2
    · have s23 := hnoTok ", " ") metagpu_mega_kernel(uint8_t* img, uint32_t img_len) {" (hstatic _ (by decide)) (hstatic _ (by decide)) _ hb.1 hb.2
      simpa [String.append_assoc] using hnoTok "extern \"C\" __global__ void __launch_bounds__(" _ (hstatic _ (by decide)) s23 _ ht.1 ht.2
    · exact hstatic _ (by decide)
    · exact hstatic _ (by decide)
private theorem staticSeam_marker (tok : String)
    (htok : tok ∈ ["CudaWarpSeam", "lane_id", "ballot32", "shfl_xor32", "ffs32", "block_barrier", "atomic_add_u32", "atomic_cas_u32"]) :
    ∃ l ∈ staticSeamLines, containsChars l.toList tok.toList = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at htok
  rcases htok with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact List.any_eq_true.mp (by decide)
/-- Every emitted CUDA megakernel source contains all 6 warp primitives, launch bounds, and target SM markers. -/
theorem emitCudaMegaKernelSource_markers_all (cfg : MegaKernelConfig) (src : String)
    (hok : emitCudaMegaKernelSource cfg = .ok src) :
    hasRequiredDispatchMarkers src = true ∧
    containsToken src ("sm_" ++ natStr cfg.smMajor ++ natStr cfg.smMinor) = true ∧
    containsToken src ("__launch_bounds__(" ++ natStr cfg.threadsPerBlock ++ ", " ++ natStr cfg.minBlocksPerSm ++ ")") = true := by
  unfold emitCudaMegaKernelSource at hok
  cases hv : validateLaunchBounds cfg with
  | error _ => rw [hv] at hok; contradiction
  | ok valid =>
    have hcfg : valid = cfg := validateLaunchBounds_ok_eq cfg valid hv
    rw [hv] at hok; injection hok with hsrc; subst hsrc; subst hcfg
    have hsub : ∀ p m s : String, containsChars (p ++ m ++ s).toList m.toList = true := fun p m s => by
      rw [String.toList_append, String.toList_append]; exact containsChars_append_left (containsChars_append_right (containsChars_self _))
    let lineArch := "// Build with nvcc -arch=sm_" ++ natStr valid.smMajor ++ natStr valid.smMinor ++ " -std=c++17 -O2 -Ic"
    let lineLB := "extern \"C\" __global__ void __launch_bounds__(" ++ natStr valid.threadsPerBlock ++
      ", " ++ natStr valid.minBlocksPerSm ++ ") metagpu_mega_kernel(uint8_t* img, uint32_t img_len) {"
    let lineCall := "  (void)mgpu::run_device_slice_with_seam<mgpu::CudaWarpSeam>(img, img_len);"
    refine ⟨?_, ?_, ?_⟩
    · unfold hasRequiredDispatchMarkers containsToken; apply List.all_eq_true.mpr; intro m hm
      apply containsChars_joinLines_true; simp only [requiredDispatchMarkers, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | hm'
      · refine List.any_eq_true.mpr ⟨lineLB, by simp [lineLB, cudaMegaKernelLines], ?_⟩
        simpa [lineLB, String.append_assoc] using hsub "extern \"C\" __global__ void " "__launch_bounds__"
          ("(" ++ natStr valid.threadsPerBlock ++ ", " ++ natStr valid.minBlocksPerSm ++ ") metagpu_mega_kernel(uint8_t* img, uint32_t img_len) {")
      · refine List.any_eq_true.mpr ⟨lineLB, by simp [lineLB, cudaMegaKernelLines], ?_⟩
        simpa [lineLB, String.append_assoc] using hsub ("extern \"C\" __global__ void __launch_bounds__(" ++ natStr valid.threadsPerBlock ++ ", " ++ natStr valid.minBlocksPerSm ++ ") ")
          "metagpu_mega_kernel" "(uint8_t* img, uint32_t img_len) {"
      · exact List.any_eq_true.mpr ⟨lineCall, by simp [lineCall, cudaMegaKernelLines], by decide⟩
      · obtain ⟨l, hl, hmatch⟩ := staticSeam_marker m (by simpa using hm')
        exact List.any_eq_true.mpr ⟨l, by simp [cudaMegaKernelLines, hl], hmatch⟩
    · unfold containsToken; apply containsChars_joinLines_true
      refine List.any_eq_true.mpr ⟨lineArch, by simp [lineArch, cudaMegaKernelLines], ?_⟩
      simpa [lineArch, String.append_assoc] using hsub "// Build with nvcc -arch=" ("sm_" ++ natStr valid.smMajor ++ natStr valid.smMinor) " -std=c++17 -O2 -Ic"
    · unfold containsToken; apply containsChars_joinLines_true
      refine List.any_eq_true.mpr ⟨lineLB, by simp [lineLB, cudaMegaKernelLines], ?_⟩
      simpa [lineLB, String.append_assoc] using hsub "extern \"C\" __global__ void "
        ("__launch_bounds__(" ++ natStr valid.threadsPerBlock ++ ", " ++ natStr valid.minBlocksPerSm ++ ")")
        " metagpu_mega_kernel(uint8_t* img, uint32_t img_len) {"
/-- Appending any suffix carrying a forbidden dynamic-loader or driver shim token fails vendor-neutrality. -/
theorem vendorLock_forbidden_shim_mutants_rejected (base suffix tok : String)
    (htok : tok ∈ forbiddenShimTokens) (hfound : containsToken suffix tok = true) :
    checkVendorNeutralSource (base ++ suffix) = false := by
  unfold checkVendorNeutralSource
  have hmem : containsToken (base ++ suffix) tok = true := by
    unfold containsToken at hfound ⊢; rw [String.toList_append]; exact containsChars_append_right hfound
  simp [List.any_eq_true.mpr ⟨tok, htok, hmem⟩]
end LeanNative.GPU.Meta.EmitMegaKernel
