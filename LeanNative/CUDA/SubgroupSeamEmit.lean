/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Vendor-Neutral 6-Primitive Subgroup Seam Emitter

Pure Lean source generator mapping the 6-primitive GPU tile seam (`lane_id`,
`ballot32`, `shfl_xor32`, `ffs32`, `block_barrier`, `atomic_add_u32` /
`atomic_cas_u32`) to Vulkan Compute 1.3 GLSL 4.60, freestanding Clang/LLVM
(`nvptx64` / `amdgcn`), and an opt-in isolated `.cu` launch wrapper, with a
pure vendor-neutrality check rejecting dynamic-loader and driver-API tokens.
-/

namespace LeanNative.CUDA.SubgroupSeamEmit

def forbiddenVendorTokens : List String :=
  ["dlopen", "dlsym", "libcuda", "libnvrtc",
   "CUdeviceptr", "CUmodule", "CUfunction", "CUstream"]

private def hasPrefixChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, n :: ns => if h == n then hasPrefixChars hs ns else false

private def containsChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, n :: ns =>
    if hasPrefixChars (h :: hs) (n :: ns) then true
    else containsChars hs (n :: ns)

private def joinLines : List String → String
  | [] => ""
  | l :: ls => l ++ ("\n" ++ joinLines ls)

def containsSubstr (haystack needle : String) : Bool :=
  containsChars haystack.toList needle.toList

def checkVendorNeutralSource (src : String) : Bool :=
  let hs := src.toList
  forbiddenVendorTokens.all fun tok => !containsChars hs tok.toList

def containsAllMarkers (src : String) (markers : List String) : Bool :=
  let hs := src.toList
  markers.all fun tok => containsChars hs tok.toList

private theorem hasPrefixChars_append_left :
    ∀ {a b n : List Char}, hasPrefixChars a n = true → hasPrefixChars (a ++ b) n = true
  | _, _, [], _ => by simp [hasPrefixChars]
  | [], _, _ :: _, h => by simp [hasPrefixChars] at h
  | _ :: _, b, _ :: _, h => by
    simp only [List.cons_append, hasPrefixChars] at h ⊢
    split at h
    · rename_i heq; simp [heq, hasPrefixChars_append_left h]
    · contradiction

private theorem containsChars_append_left :
    ∀ {a b n : List Char}, containsChars a n = true → containsChars (a ++ b) n = true
  | _, _, [], _ => by simp [containsChars]
  | [], _, _ :: _, h => by simp [containsChars] at h
  | _ :: _, b, _ :: _, h => by
    simp only [List.cons_append, containsChars] at h ⊢
    split at h
    · rename_i hp
      have hp' := hasPrefixChars_append_left (b := b) hp
      simp only [List.cons_append] at hp'; simp [hp']
    · simp [containsChars_append_left h]

private theorem containsChars_append_right :
    ∀ {a b n : List Char}, containsChars b n = true → containsChars (a ++ b) n = true
  | [], _, _, h => h
  | _ :: _, _, [], _ => by simp [containsChars]
  | _ :: _, _, _ :: _, h => by
    simp only [List.cons_append, containsChars]
    split
    · rfl
    · exact containsChars_append_right h

private theorem hasPrefixChars_no_nl :
    ∀ {a b n : List Char}, '\n' ∉ n → hasPrefixChars (a ++ '\n' :: b) n = true →
    hasPrefixChars a n = true
  | _, _, [], _, _ => by simp [hasPrefixChars]
  | [], _, c :: _, hnl, h => by
    simp only [List.nil_append, hasPrefixChars] at h
    split at h
    · rename_i heq; exact absurd (eq_of_beq heq ▸ List.mem_cons_self) hnl
    · contradiction
  | _ :: _, _, c :: cs, hnl, h => by
    simp only [List.cons_append, hasPrefixChars] at h ⊢
    split at h
    · rename_i heq
      have hnl' : '\n' ∉ cs := fun hm => hnl (List.mem_cons_of_mem c hm)
      simp [heq, hasPrefixChars_no_nl hnl' h]
    · contradiction

private theorem containsChars_split_nl :
    ∀ {a b n : List Char}, '\n' ∉ n → containsChars (a ++ '\n' :: b) n = true →
    containsChars a n = true ∨ containsChars b n = true
  | _, _, [], _, _ => Or.inl (by simp [containsChars])
  | [], _, _ :: _, hnl, h => by
    simp only [List.nil_append, containsChars] at h
    split at h
    · rename_i hp
      exact absurd (hasPrefixChars_no_nl (a := []) hnl hp) (by simp [hasPrefixChars])
    · exact Or.inr h
  | x :: xs, _, _ :: _, hnl, h => by
    simp only [List.cons_append, containsChars] at h ⊢
    split at h
    · rename_i hp; simp [hasPrefixChars_no_nl (a := x :: xs) hnl hp]
    · rcases containsChars_split_nl hnl h with ha | hb
      · apply Or.inl; split
        · rfl
        · exact ha
      · exact Or.inr hb

private theorem containsChars_joinLines_false {n : List Char} (hne : n ≠ []) (hnl : '\n' ∉ n) :
    ∀ {ls : List String}, ls.all (fun l => !containsChars l.toList n) = true →
    containsChars (joinLines ls).toList n = false
  | [], _ => by cases n with | nil => exact absurd rfl hne | cons _ _ => rfl
  | l :: ls, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ih := containsChars_joinLines_false hne hnl h.2
    have hnlStr : "\n".toList = ['\n'] := by decide
    rw [joinLines, String.toList_append, String.toList_append, hnlStr, List.singleton_append]
    cases hc : containsChars (l.toList ++ ('\n' :: (joinLines ls).toList)) n
    · rfl
    · rcases containsChars_split_nl hnl hc with hl | hrest
      · rw [h.1] at hl; contradiction
      · rw [ih] at hrest; contradiction

private theorem containsChars_joinLines_true {n : List Char} :
    ∀ {ls : List String}, ls.any (fun l => containsChars l.toList n) = true →
    containsChars (joinLines ls).toList n = true
  | [], h => by simp at h
  | _ :: _, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h
    rw [joinLines, String.toList_append, String.toList_append]
    rcases h with hl | hrest
    · exact containsChars_append_left hl
    · exact containsChars_append_right (containsChars_append_right (containsChars_joinLines_true hrest))

private theorem clean_joinLines (ls : List String)
    (hnl : forbiddenVendorTokens.all (fun t => !t.toList.isEmpty && !t.toList.contains '\n') = true)
    (h : forbiddenVendorTokens.all (fun t => ls.all (fun l => !containsChars l.toList t.toList)) = true) :
    checkVendorNeutralSource (joinLines ls) = true := by
  simp only [checkVendorNeutralSource, List.all_eq_true] at hnl h ⊢
  intro tok hmem
  have hok := hnl tok hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  have hne : tok.toList ≠ [] := by intro he; rw [he] at hok; exact absurd hok.1 (by decide)
  have hno : '\n' ∉ tok.toList := by simpa [List.contains_eq_mem] using hok.2
  rw [Bool.not_eq_true']
  exact containsChars_joinLines_false hne hno (List.all_eq_true.mpr (h tok hmem))

private theorem markers_joinLines (ls ms : List String)
    (h : ms.all (fun m => ls.any (fun l => containsChars l.toList m.toList)) = true) :
    containsAllMarkers (joinLines ls) ms = true := by
  simp only [containsAllMarkers, List.all_eq_true] at h ⊢
  intro m hm; exact containsChars_joinLines_true (h m hm)

private def cudaLaunchAdapterLines (smMajor smMinor : UInt32) : List String :=
  let maj := Nat.repr smMajor.toNat
  let min := Nat.repr smMinor.toNat
  [ "// Option 1 CUDA Launch Adapter for SM " ++ maj ++ "." ++ min ++ " (sm_" ++ maj ++ min ++ ")",
    "// Build separately with nvcc -arch=sm_" ++ maj ++ min ++ " -std=c++17 -O2 -Ic",
    "#define MGPU_HD __device__ __host__",
    "#include \"metagpu_portable_engine.hpp\"",
    "namespace mgpu { struct CudaWarpSeam {",
    "  static constexpr bool kIsSingleLane = false;",
    "  __device__ __forceinline__ static uint32_t lane_id() { return threadIdx.x & 31u; }",
    "  __device__ __forceinline__ static uint32_t ballot32(bool p) { return __ballot_sync(0xffffffffu, p ? 1 : 0); }",
    "  __device__ __forceinline__ static uint32_t shfl_xor32(uint32_t v, uint32_t m) { return __shfl_xor_sync(0xffffffffu, v, (int)m); }",
    "  __device__ __forceinline__ static uint32_t ffs32(uint32_t m) { return (uint32_t)__ffs((int)m); }",
    "  __device__ __forceinline__ static void block_barrier() { __syncthreads(); }",
    "  __device__ __forceinline__ static uint32_t atomic_add_u32(uint32_t* a, uint32_t v) { return atomicAdd(a, v); }",
    "  __device__ __forceinline__ static uint32_t atomic_cas_u32(uint32_t* a, uint32_t e, uint32_t d) { return atomicCAS(a, e, d); }",
    "}; }",
    "extern \"C\" __global__ void metagpu_mega_kernel(uint8_t* img, uint32_t img_len) {",
    "  (void)mgpu::run_device_slice_with_seam<mgpu::CudaWarpSeam>(img, img_len); }" ]

def emitCudaLaunchAdapter (smMajor smMinor : UInt32) : String :=
  joinLines (cudaLaunchAdapterLines smMajor smMinor)

private def option2SeamLines : List String :=
  [ "// Option 2 Open-Standard Subgroup Seam Specification",
    "// Part A: Vulkan Compute 1.3 GLSL 4.60 Subgroup Adapter",
    "// #version 460",
    "// #extension GL_KHR_shader_subgroup_ballot : require",
    "// #extension GL_KHR_shader_subgroup_shuffle : require",
    "// #extension GL_EXT_shader_explicit_arithmetic_types_int64 : require",
    "// layout(local_size_x = 32, local_size_y = 1, local_size_z = 1) in;",
    "// layout(std430, binding = 0) buffer MgpuImageBuf { uint words[]; } mgpu_img;",
    "// uint mgpu_lane_id() { return gl_SubgroupInvocationID; }",
    "// uint mgpu_ballot32(bool p) { return subgroupBallot(p).x; }",
    "// uint mgpu_shfl_xor32(uint v, uint m) { return subgroupShuffleXor(v, m); }",
    "// uint mgpu_ffs32(uint m) { int l = findLSB(m); return l < 0 ? 0u : uint(l + 1); }",
    "// void mgpu_block_barrier() { barrier(); }",
    "// uint mgpu_atomic_add_u32(uint i, uint v) { return atomicAdd(mgpu_img.words[i], v); }",
    "// uint mgpu_atomic_cas_u32(uint i, uint e, uint d) { return atomicCompSwap(mgpu_img.words[i], e, d); }",
    "// Part B: Freestanding Clang/LLVM (nvptx64 / amdgcn) C++17 Seam Adapter",
    "#include \"metagpu_portable_engine.hpp\"",
    "namespace mgpu { struct LlvmFreestandingSeam {",
    "  static constexpr bool kIsSingleLane = false;",
    "  static inline uint32_t lane_id() {",
    "#if defined(__NVPTX__)",
    "    return (uint32_t)__nvvm_read_ptx_sreg_laneid();",
    "#elif defined(__AMDGCN__)",
    "    return __builtin_amdgcn_mbcnt_hi(~0u, __builtin_amdgcn_mbcnt_lo(~0u, 0u)) & 31u;",
    "#else",
    "    return 0u;",
    "#endif",
    "  }",
    "  static inline uint32_t ballot32(bool p) {",
    "#if defined(__NVPTX__)",
    "    return (uint32_t)__nvvm_vote_ballot_sync(0xffffffffu, p);",
    "#elif defined(__AMDGCN__)",
    "    return (uint32_t)__builtin_amdgcn_ballot_w32(p);",
    "#else",
    "    return p ? 1u : 0u;",
    "#endif",
    "  }",
    "  static inline uint32_t shfl_xor32(uint32_t v, uint32_t m) {",
    "#if defined(__NVPTX__)",
    "    return __nvvm_shfl_sync_bfly_i32(0xffffffffu, (int32_t)v, (int32_t)m, 0x1f);",
    "#elif defined(__AMDGCN__)",
    "    return (uint32_t)__builtin_amdgcn_ds_swizzle((int32_t)v, (int32_t)((m & 31u) << 10));",
    "#else",
    "    (void)m; return v;",
    "#endif",
    "  }",
    "  static inline uint32_t ffs32(uint32_t m) { return m == 0u ? 0u : 1u + (uint32_t)__builtin_ctz(m); }",
    "  static inline void block_barrier() {",
    "#if defined(__NVPTX__)",
    "    __nvvm_bar0();",
    "#elif defined(__AMDGCN__)",
    "    __builtin_amdgcn_s_barrier();",
    "#else",
    "    std::atomic_thread_fence(std::memory_order_seq_cst);",
    "#endif",
    "  }",
    "  static inline uint32_t atomic_add_u32(uint32_t* a, uint32_t v) { return __atomic_fetch_add(a, v, __ATOMIC_SEQ_CST); }",
    "  static inline uint32_t atomic_cas_u32(uint32_t* a, uint32_t e, uint32_t d) {",
    "    __atomic_compare_exchange_n(a, &e, d, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST); return e; }",
    "}; extern \"C\" int32_t metagpu_llvm_entry(uint8_t* img, uint32_t len) {",
    "  return run_device_slice_with_seam<LlvmFreestandingSeam>(img, len); } }" ]

def emitOption2SubgroupSeamSpec : String := joinLines option2SeamLines

def option2RequiredMarkers : List String := [
  "lane_id", "ballot32", "shfl_xor32", "ffs32", "block_barrier",
  "atomic_add_u32", "atomic_cas_u32", "GL_KHR_shader_subgroup_ballot",
  "GL_KHR_shader_subgroup_shuffle", "__nvvm_vote_ballot_sync",
  "__builtin_amdgcn_ballot_w32" ]

def cudaRequiredMarkers : List String := [
  "sm_90", "CudaWarpSeam", "lane_id", "ballot32", "shfl_xor32",
  "ffs32", "block_barrier", "atomic_add_u32", "atomic_cas_u32" ]

theorem option2Seam_clean_and_contains_six_primitives :
    checkVendorNeutralSource emitOption2SubgroupSeamSpec = true ∧
    containsAllMarkers emitOption2SubgroupSeamSpec option2RequiredMarkers = true :=
  ⟨clean_joinLines option2SeamLines (by decide) (by decide),
   markers_joinLines option2SeamLines option2RequiredMarkers (by decide)⟩

theorem cudaAdapter_clean_and_targets_requested_sm :
    checkVendorNeutralSource (emitCudaLaunchAdapter 9 0) = true ∧
    containsAllMarkers (emitCudaLaunchAdapter 9 0) cudaRequiredMarkers = true :=
  ⟨clean_joinLines (cudaLaunchAdapterLines 9 0) (by decide) (by decide),
   markers_joinLines (cudaLaunchAdapterLines 9 0) cudaRequiredMarkers (by decide)⟩

theorem vendorLock_mutants_rejected :
    checkVendorNeutralSource "void* h = dlopen(\"x\", 0);" = false ∧
    checkVendorNeutralSource "// link against libcuda.so" = false ∧
    checkVendorNeutralSource "CUdeviceptr ptr = 0;" = false ∧
    checkVendorNeutralSource "// load libnvrtc runtime" = false := by
  decide

end LeanNative.CUDA.SubgroupSeamEmit
