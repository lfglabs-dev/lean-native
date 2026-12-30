import LeanNative.Transform.UnboxScalarArray
import LeanNative.Semantics.RepIso
import LeanNative.Semantics.ScalarLayout
import LeanNative.Proofs.Passes.ArrayShim
import LeanNative.Proofs.Passes.UnboxElimSound
import LeanNative.Proofs.Passes.UnboxPass
import LeanNative.Proofs.Passes.PassContract

/-!
# Pure-Kernel Soundness of `UnboxScalarArray` (`LeanNative.Proofs.Passes.UnboxScalarArrayProofs`)

Certifies all three transformations of `LeanNative.Transform.UnboxScalarArray` under
`ArrayShimSpec ext`, `ExtRename n₀`, and `ExtNorm`:
1. Constant-index `≤ 32`-bit scalar array store-to-load forwarding (`fget_borrowed`/`fget` →
   `PrimOp.box s [rawVar]`, `array_size` → `Lit.word .usize len`, `array_get_size` → `Lit.imm len`,
   and balanced `rcInc`/`rcDec` elision on forwarded immediates), routed through `RepIso.leBytesIso`
   and `RepIso.bitpackIso`.
2. Exclusive overwritten-store coalescing (`laterOverwrites_sound`, `coalesceOverwrite_sound`),
   restricted to verified immediate slots `immSlots` so mixed pointer+immediate arrays never skip
   a displaced pointer's `lean_dec`.
3. Complete non-escaping local scalar `Array` elimination (`dropLocalChain_sound`), across both
   in-place and capacity-relocated `lean_array_push` outcomes (`IsPushOutcome` / `GhostHoleRel`).
-/

namespace LeanNative.Proofs.Passes.UnboxScalarArrayProofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Semantics.ScalarLayout
open LeanNative.Transform.UnboxScalarArray
open LeanNative.Proofs.Passes (PassContract PassContractUp)
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.ArrayShim
open LeanNative.Proofs.Passes.UnboxElim
open LeanNative.Proofs.Passes.UnboxSim (unboxAdm)
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## Heap, `List`, and Module Helpers -/

theorem writeCell_writeCell_self (h : Heap) (a : Addr) (o1 o2 : HeapObj) :
    (h.writeCell a o1).writeCell a o2 = h.writeCell a o2 := by
  simp [Heap.writeCell, List.filter_filter]

theorem lookup_writeCell_ne' (h : Heap) (a x : Addr) (o : HeapObj) (hne : x ≠ a) :
    (h.writeCell a o).lookup? x = h.lookup? x :=
  lookup_writeCell_ne h o (Ne.symm hne)

theorem lookup_bind_ne (env : VarEnv) {d x : VarId} (v : Val) (hne : x ≠ d) :
    (env.bind d v).lookup? x = env.lookup? x := by
  simp [lookup_bind, hne]

private theorem scalarTy_beq_refl (s : ScalarTy) : (s == s) = true := by
  cases s <;> rfl

private theorem scalarTy_eq_of_beq {s1 s2 : ScalarTy} (h : (s1 == s2) = true) : s1 = s2 := by
  cases s1 <;> cases s2 <;> first | rfl | cases h

/-- `RepIso`-backed representation invariant for a tracked immediate scalar slot `idx` of type `s`
    holding raw machine word `bv`:
    - for byte-aligned `s` (`s ∈ {.i8, .i16, .i32}`), `elems[idx]? = some (.imm w.toNat)` where
      `[w]` is a valid 1-slot `leBytesIso s 1` state whose encoded little-endian byte slice
      `buf : List UInt8` decodes at slot `0` via `leBytesGet` to `s.clamp bv`;
    - for sub-byte `s` (`s = .i1`), `elems[idx]? = some (.imm bit)` where `[bit]` is a valid
      1-lane `bitpackIso 1 1` state whose packed `BitVec 64` word decodes at lane `0` via
      `bitpackGet` to `(ScalarTy.i1.clamp bv).toNat`. -/
def SlotRepOK (elems : List Val) (idx : Nat) (s : ScalarTy) (bv : BitVec 64) : Prop :=
  if hs : isByteAlignedScalar s = true then
    ∃ (w : BitVec 64) (buf : List UInt8),
      (leBytesIso s 1 hs).validA [w] ∧
      buf = (leBytesIso s 1 hs).encode [w] ∧
      leBytesGet s buf 0 = s.clamp bv ∧
      elems[idx]? = some (.imm w.toNat)
  else
    ∃ (bit : Nat) (packed : BitVec 64),
      (bitpackIso 1 1 (by decide) (by decide)).validA [bit] ∧
      packed = (bitpackIso 1 1 (by decide) (by decide)).encode [bit] ∧
      bitpackGet 1 packed 0 = (ScalarTy.i1.clamp bv).toNat ∧
      elems[idx]? = some (.imm bit)

/-- Write-side `RepIso` bridge: writing `.imm (s.clamp bv).toNat` into `elems[idx]?` establishes
    `SlotRepOK elems idx s bv` by updating the zero buffer through `RepIso.leBytes_set_sim`
    (or `RepIso.bitpack_set_sim` when `s = .i1`) and reading back via `leBytes_get_sim` /
    `bitpack_get_sim`. -/
theorem slotRepOK_of_write {elems : List Val} {idx : Nat} {s : ScalarTy} {bv : BitVec 64}
    (helem : elems[idx]? = some (.imm (s.clamp bv).toNat)) :
    SlotRepOK elems idx s bv := by
  unfold SlotRepOK
  by_cases hs : isByteAlignedScalar s = true
  · simp only [hs, ↓reduceDIte]
    have hValid0 : (leBytesIso s 1 hs).validA [0#64] :=
      ⟨rfl, fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw
        cases s <;> rfl⟩
    obtain ⟨hValid1, hSetSim⟩ := leBytes_set_sim s 1 hs (0, bv) [0#64] hValid0
    simp only [List.set_cons_zero] at hValid1 hSetSim
    have hGetSim := leBytes_get_sim s 1 hs 0 [s.clamp bv] hValid1
    simp only [Nat.zero_lt_one, List.length_singleton, ↓reduceIte, List.getD_cons_zero] at hGetSim
    exact ⟨s.clamp bv, leBytesSet s ((leBytesIso s 1 hs).encode [0#64]) 0 bv,
      hValid1, hSetSim, hSetSim.symm ▸ hGetSim, helem⟩
  · simp only [hs, ↓reduceDIte]
    have hs1 : s = .i1 := by
      cases s <;> simp [isByteAlignedScalar] at hs ⊢
    subst hs1
    have hValid0 : (bitpackIso 1 1 (by decide) (by decide)).validA [0] :=
      ⟨rfl, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide⟩
    obtain ⟨hValid1, hSetSim⟩ :=
      bitpack_set_sim 1 1 (by decide) (by decide) (0, (ScalarTy.i1.clamp bv).toNat) [0] hValid0
    have hMod : (ScalarTy.i1.clamp bv).toNat % 2 ^ 1 = (ScalarTy.i1.clamp bv).toNat := by
      have hlt : (ScalarTy.i1.clamp bv).toNat < 2 ^ 1 := by
        rw [clamp_toNat_eq_mod]; exact Nat.mod_lt _ (by decide)
      exact Nat.mod_eq_of_lt hlt
    simp only [Nat.zero_lt_one, ↓reduceIte, List.set_cons_zero, hMod] at hValid1 hSetSim
    have hGetSim :=
      bitpack_get_sim 1 1 (by decide) (by decide) 0 [(ScalarTy.i1.clamp bv).toNat] hValid1
    simp only [Nat.zero_lt_one, List.length_singleton, ↓reduceIte, List.getD_cons_zero] at hGetSim
    exact ⟨(ScalarTy.i1.clamp bv).toNat,
      bitpackSet 1 ((bitpackIso 1 1 (by decide) (by decide)).encode [0]) 0
        (ScalarTy.i1.clamp bv).toNat,
      hValid1, hSetSim, hSetSim.symm ▸ hGetSim, helem⟩

/-- Read-side one-way `RepIso` bridge: from `SlotRepOK elems idx s bv`, `RepIso.leBytes_get_sim`
    (or `RepIso.bitpack_get_sim`) uniquely identifies the stored abstract slot `w = s.clamp bv`
    from `buf = encode [w]` and `leBytesGet s buf 0 = s.clamp bv`, yielding both the heap-array
    element equation and the forwarded `PrimOp.box s` result. -/
theorem slotRepOK_read {elems : List Val} {idx : Nat} {s : ScalarTy} {bv : BitVec 64}
    (hsb : s.bits ≤ 32) (h : Heap) (hRep : SlotRepOK elems idx s bv) :
    elems[idx]? = some (.imm (s.clamp bv).toNat) ∧
      evalPrimOp (.box s) [.word s bv] h = some (.imm (s.clamp bv).toNat) := by
  unfold SlotRepOK at hRep
  by_cases hs : isByteAlignedScalar s = true
  · simp only [hs, ↓reduceDIte] at hRep
    obtain ⟨w, buf, hValid, hBuf, hGet, helem⟩ := hRep
    have hSim := leBytes_get_sim s 1 hs 0 [w] hValid
    simp only [Nat.zero_lt_one, List.length_singleton, ↓reduceIte, List.getD_cons_zero] at hSim
    have hw : w = s.clamp bv := by
      rw [← hSim, ← hBuf, hGet]
    subst hw
    exact ⟨helem, by simp [evalPrimOp, scalarTy_beq_refl, hsb]⟩
  · simp only [hs, ↓reduceDIte] at hRep
    have hs1 : s = .i1 := by
      cases s <;> simp [isByteAlignedScalar] at hs ⊢
    subst hs1
    obtain ⟨bit, packed, hValid, hPack, hGet, helem⟩ := hRep
    have hSim := bitpack_get_sim 1 1 (by decide) (by decide) 0 [bit] hValid
    simp only [Nat.zero_lt_one, List.length_singleton, ↓reduceIte, List.getD_cons_zero] at hSim
    have hbit : bit = (ScalarTy.i1.clamp bv).toNat := by
      rw [← hSim, ← hPack, hGet]
    subst hbit
    exact ⟨helem, by simp [evalPrimOp, scalarTy_beq_refl, hsb]⟩

theorem slotRepOK_of_getElem?_eq {elems1 elems2 : List Val} {idx : Nat}
    {s : ScalarTy} {bv : BitVec 64}
    (hEq : elems2[idx]? = elems1[idx]?) (hRep : SlotRepOK elems1 idx s bv) :
    SlotRepOK elems2 idx s bv := by
  unfold SlotRepOK at hRep ⊢
  by_cases hs : isByteAlignedScalar s = true
  · simp only [hs, ↓reduceDIte] at hRep ⊢
    obtain ⟨w, buf, h1, h2, h3, h4⟩ := hRep
    exact ⟨w, buf, h1, h2, h3, hEq.trans h4⟩
  · simp only [hs, ↓reduceDIte] at hRep ⊢
    obtain ⟨bit, packed, h1, h2, h3, h4⟩ := hRep
    exact ⟨bit, packed, h1, h2, h3, hEq.trans h4⟩

theorem evalPrimOp_sameLive_some {op : PrimOp} {vs : List Val} {h1 h2 : Heap} {v : Val}
    (hOp : opReadsHeapCell op = false) (hLive : ∀ addr, h2.isLive addr = h1.isLive addr)
    (he : evalPrimOp op vs h1 = some v) :
    evalPrimOp op vs h2 = some v := by
  by_cases hp : NoPtr vs
  · rw [evalPrimOp_noPtr_indep op vs h2 h1 hp]; exact he
  · cases vs with
    | nil => exact absurd (fun _ h => absurd h List.not_mem_nil) hp
    | cons x rest =>
      cases rest with
      | cons _ _ => exact absurd (evalPrimOp_long_noPtr he (by simp)) hp
      | nil =>
        cases x with
        | ptr a =>
          cases op <;> simp only [opReadsHeapCell, evalPrimOp, valWellFormed, hLive] at hOp he ⊢ <;>
            first | exact he | cases hOp
        | _ => exact absurd (fun _ h => by simp at h) hp

theorem valsRel_set_imm {ρ : AMap} (n : Nat) :
    ∀ {xs ys : List Val} (j : Nat), ValsRel ρ xs ys →
      ValsRel ρ (xs.set j (.imm n)) (ys.set j (.imm n))
  | [], [], _, _ => trivial
  | _ :: _xs, _ :: _ys, 0, ⟨_, hvs⟩ => ⟨rfl, hvs⟩
  | _ :: _xs, _ :: _ys, j + 1, ⟨hv, hvs⟩ => ⟨hv, valsRel_set_imm n j hvs⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem list_set_eq_of_off {α : Type} {xs ys : List α} {idx : Nat} (v : α)
    (hlen : xs.length = ys.length)
    (hOff : ∀ k, k ≠ idx → xs[k]? = ys[k]?) :
    xs.set idx v = ys.set idx v := by
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k = idx
  · subst hk
    by_cases hlt : k < xs.length
    · rw [List.getElem?_set_self hlt, List.getElem?_set_self (hlen ▸ hlt)]
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hlt),
        List.set_eq_of_length_le (hlen ▸ Nat.le_of_not_lt hlt),
        List.getElem?_eq_none (Nat.le_of_not_lt hlt),
        List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hlt)]
  · rw [List.getElem?_set_ne (Ne.symm hk), List.getElem?_set_ne (Ne.symm hk), hOff k hk]

theorem shimsClear_find_none {decls : List Decl} {fn : String}
    (hc : shimsClear decls = true) (hmem : fn ∈ arraySyms) :
    decls.find? (·.name == fn) = none := by
  unfold shimsClear at hc
  simp only [Bool.not_eq_true', List.any_eq_false] at hc
  cases hf : decls.find? (·.name == fn) with
  | none => rfl
  | some d =>
    have hd := List.mem_of_find?_eq_some hf
    have hfb := List.find?_some hf
    simp only [beq_iff_eq] at hfb
    have hnot := hc d hd
    rw [hfb, List.contains_iff_mem.mpr hmem] at hnot
    exact absurd rfl hnot

theorem runDecl_name (clear : Bool) (d : Decl) : (runDecl clear d).name = d.name := by
  unfold runDecl; split <;> rfl

theorem runDecl_params (clear : Bool) (d : Decl) : (runDecl clear d).params = d.params := by
  unfold runDecl; split <;> rfl

theorem find_decls_map (clear : Bool) {decls : List Decl} {fn : String} {d : Decl}
    (hf : decls.find? (·.name == fn) = some d) :
    (decls.map (runDecl clear)).find? (·.name == fn) = some (runDecl clear d) := by
  induction decls with
  | nil => simp at hf
  | cons hd tl ih =>
    simp only [List.find?_cons, List.map_cons, runDecl_name] at hf ⊢
    split at hf
    · injection hf with hEq; subst hEq; rfl
    · exact ih hf

theorem find_decls_map_none (clear : Bool) {decls : List Decl} {fn : String}
    (hf : decls.find? (·.name == fn) = none) :
    (decls.map (runDecl clear)).find? (·.name == fn) = none := by
  induction decls with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.find?_cons, List.map_cons, runDecl_name] at hf ⊢
    split at hf
    · cases hf
    · exact ih hf

theorem bindParamList_lookup_ne {x : VarId} :
    ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv},
      x ∉ ps.map (·.id) → bindParamList ps vs env = some env' →
      env'.lookup? x = env.lookup? x
  | [], [], env, env', _, h => by simp [bindParamList] at h; subst h; rfl
  | p :: ps, v :: vs, env, env', hnot, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [bindParamList] at h
    rw [bindParamList_lookup_ne hnot.2 h, lookup_bind_ne _ _ hnot.1]
  | [], _ :: _, _, _, _, h => by simp [bindParamList] at h
  | _ :: _, [], _, _, _, h => by simp [bindParamList] at h

theorem valsRel_getElem?_imm {ρ : AMap} {m : Nat} :
    ∀ {vs ws : List Val} {idx : Nat},
      ValsRel ρ vs ws → vs[idx]? = some (.imm m) → ws[idx]? = some (.imm m)
  | [], _, _, _, he => by simp at he
  | _ :: _, [], _, hvs, _ => hvs.elim
  | _ :: _, _ :: _, 0, hvs, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he
    have ho := hvs.1
    simp only [ValRel] at ho
    subst ho
    rfl
  | _ :: _, _ :: _, i + 1, hvs, he => by
    simp only [List.getElem?_cons_succ] at he ⊢
    exact valsRel_getElem?_imm hvs.2 he

/-! ## Environment & Array Invariants (`ImmsOK`, `BoxesOK`, `FwdOK`, `ArrFacts`) -/

def ImmsOK (imms : List (VarId × Nat)) (env : VarEnv) : Prop :=
  ∀ x n, (x, n) ∈ imms → env.lookup? x = some (.imm n)

def BoxesOK (boxes : List (VarId × ScalarTy × VarId)) (env : VarEnv) : Prop :=
  ∀ b s src, (b, s, src) ∈ boxes →
    s.bits ≤ 32 ∧ ∃ bv, env.lookup? src = some (.word s bv) ∧
      env.lookup? b = some (.imm (s.clamp bv).toNat)

def FwdOK (fwd : List VarId) (env : VarEnv) : Prop :=
  ∀ x, x ∈ fwd → ∃ n, env.lookup? x = some (.imm n)

def ArrInfoOK (info : ArrInfo) (env : VarEnv) (h : Heap) : Prop :=
  ∃ a rc elems pers,
    env.lookup? info.id = some (.ptr a) ∧
    a < h.nextAddr ∧
    h.lookup? a = some ⟨rc, arrTag, elems, [], pers⟩ ∧
    (info.exclusive = true → rc = 1 ∧ pers = false) ∧
    (∀ len, info.len? = some len → elems.length = len ∧ len ≤ maxElems ∧ AllImm elems) ∧
    ∀ idx s raw, (idx, s, raw) ∈ info.slots →
      s.bits ≤ 32 ∧ ∃ bv, env.lookup? raw = some (.word s bv) ∧
        SlotRepOK elems idx s bv

structure ArrFacts (u : ArrEnv) (env : VarEnv) (h : Heap) : Prop where
  imms   : ImmsOK u.imms env
  boxes  : BoxesOK u.boxes env
  fwd    : FwdOK u.forwardedImms env
  arrays : ∀ info ∈ u.arrays, ArrInfoOK info env h

theorem arrFacts_empty (env : VarEnv) (h : Heap) : ArrFacts {} env h where
  imms _ _ hm := absurd hm List.not_mem_nil
  boxes _ _ _ hm := absurd hm List.not_mem_nil
  fwd _ hm := absurd hm List.not_mem_nil
  arrays _ hm := absurd hm List.not_mem_nil

theorem lookupImmList?_ok {imms : List (VarId × Nat)} {env : VarEnv} {x : VarId} {n : Nat}
    (hI : ImmsOK imms env) (hl : lookupImmList? imms x = some n) :
    env.lookup? x = some (.imm n) := by
  unfold lookupImmList? at hl
  obtain ⟨⟨x', n'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hmem := List.mem_of_find?_eq_some hf
  have hfb := List.find?_some hf
  simp only [beq_iff_eq] at hfb
  subst hfb
  exact hI x' n' hmem

theorem lookupBoxList?_ok {boxes : List (VarId × ScalarTy × VarId)} {env : VarEnv}
    {x : VarId} {s : ScalarTy} {src : VarId}
    (hB : BoxesOK boxes env) (hl : lookupBoxList? boxes x = some (s, src)) :
    s.bits ≤ 32 ∧ ∃ bv, env.lookup? src = some (.word s bv) ∧
      env.lookup? x = some (.imm (s.clamp bv).toNat) := by
  unfold lookupBoxList? at hl
  obtain ⟨⟨b', s', src'⟩, hf, hinj⟩ := Option.map_eq_some_iff.mp hl
  injection hinj with hsEq hsrcEq
  subst hsEq; subst hsrcEq
  have hmem := List.mem_of_find?_eq_some hf
  have hfb := List.find?_some hf
  simp only [beq_iff_eq] at hfb
  subst hfb
  exact hB b' s' src' hmem

theorem lookupArray?_ok {u : ArrEnv} {env : VarEnv} {h : Heap} {arr : VarId} {info : ArrInfo}
    (hF : ArrFacts u env h) (hl : u.lookupArray? arr = some info) :
    info.id = arr ∧ ArrInfoOK info env h := by
  unfold ArrEnv.lookupArray? at hl
  have hfb := List.find?_some hl
  simp only [beq_iff_eq] at hfb
  exact ⟨hfb, hF.arrays info (List.mem_of_find?_eq_some hl)⟩

theorem lookupLen?_ok {u : ArrEnv} {env : VarEnv} {h : Heap} {arr : VarId} {len : Nat}
    (hF : ArrFacts u env h) (hl : u.lookupLen? arr = some len) :
    ∃ a rc elems pers, env.lookup? arr = some (.ptr a) ∧
      h.lookup? a = some ⟨rc, arrTag, elems, [], pers⟩ ∧
      elems.length = len ∧ len ≤ maxElems := by
  unfold ArrEnv.lookupLen? at hl
  obtain ⟨info, hArr, hLen⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨rfl, a, rc, elems, pers, hlId, _, hlH, _, hlen, _⟩ := lookupArray?_ok hF hArr
  obtain ⟨heq, hle, _⟩ := hlen len hLen
  exact ⟨a, rc, elems, pers, hlId, hlH, heq, hle⟩

theorem lookupSlot?_ok {u : ArrEnv} {env : VarEnv} {h : Heap} {arr : VarId} {idx : Nat}
    {s : ScalarTy} {raw : VarId}
    (hF : ArrFacts u env h) (hl : u.lookupSlot? arr idx = some (s, raw)) :
    ∃ a rc elems pers bv, env.lookup? arr = some (.ptr a) ∧
      h.lookup? a = some ⟨rc, arrTag, elems, [], pers⟩ ∧
      s.bits ≤ 32 ∧ env.lookup? raw = some (.word s bv) ∧
      SlotRepOK elems idx s bv := by
  unfold ArrEnv.lookupSlot? at hl
  obtain ⟨info, hArr, hRest⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨⟨i', s', raw'⟩, hFind, hEq⟩ := Option.bind_eq_some_iff.mp hRest
  injection hEq with hPair
  injection hPair with hsEq hrawEq
  subst hsEq; subst hrawEq
  have hi := List.find?_some hFind
  simp only [beq_iff_eq] at hi
  subst hi
  obtain ⟨rfl, a, rc, elems, pers, hlId, _, hlH, _, _, hslots⟩ := lookupArray?_ok hF hArr
  obtain ⟨hsb, bv, hraw, hRep⟩ := hslots i' s' raw' (List.mem_of_find?_eq_some hFind)
  exact ⟨a, rc, elems, pers, bv, hlId, hlH, hsb, hraw, hRep⟩

theorem hasExclusiveImmSlot_ok {u : ArrEnv} {env : VarEnv} {h : Heap} {arr : VarId} {idx : Nat}
    (hF : ArrFacts u env h) (he : u.hasExclusiveImmSlot arr idx = true) :
    ∃ a elems old, env.lookup? arr = some (.ptr a) ∧ a < h.nextAddr ∧
      h.lookup? a = some ⟨1, arrTag, elems, [], false⟩ ∧ elems[idx]? = some (.imm old) := by
  unfold ArrEnv.hasExclusiveImmSlot at he
  cases hArr : u.lookupArray? arr with
  | none => rw [hArr] at he; cases he
  | some info =>
    rw [hArr] at he
    simp only [Bool.and_eq_true, List.any_eq_true] at he
    obtain ⟨hexcl, ⟨i', s', raw'⟩, hmem, hi⟩ := he
    have hiEq : i' = idx := beq_iff_eq.mp hi
    subst hiEq
    obtain ⟨rfl, a, rc, elems, pers, hlId, hlt, hlH, hrc1, _, hslots⟩ := lookupArray?_ok hF hArr
    obtain ⟨hsb, bv, _, hRep⟩ := hslots i' s' raw' hmem
    obtain ⟨hrcEq, hpersEq⟩ := hrc1 hexcl
    rw [hrcEq, hpersEq] at hlH
    exact ⟨a, elems, (s'.clamp bv).toNat, hlId, hlt, hlH, (slotRepOK_read hsb h hRep).1⟩

theorem immsOK_erase {imms : List (VarId × Nat)} {env : VarEnv}
    (hI : ImmsOK imms env) (d : VarId) (v : Val) :
    ImmsOK (eraseImms imms d) (env.bind d v) := by
  intro x n hm
  obtain ⟨hm', hne⟩ := List.mem_filter.mp hm
  rw [lookup_bind_ne _ _ (bne_iff_ne.mp hne)]
  exact hI x n hm'

theorem boxesOK_erase {boxes : List (VarId × ScalarTy × VarId)} {env : VarEnv}
    (hB : BoxesOK boxes env) (d : VarId) (v : Val) :
    BoxesOK (eraseBoxes boxes d) (env.bind d v) := by
  intro b s src hm
  obtain ⟨hm', hne⟩ := List.mem_filter.mp hm
  simp only [Bool.and_eq_true, bne_iff_ne] at hne
  obtain ⟨hsb, bv, hsrc, hb⟩ := hB b s src hm'
  exact ⟨hsb, bv, by rw [lookup_bind_ne _ _ hne.2]; exact hsrc,
    by rw [lookup_bind_ne _ _ hne.1]; exact hb⟩

theorem fwdOK_erase {fwd : List VarId} {env : VarEnv}
    (hF : FwdOK fwd env) (d : VarId) (v : Val) :
    FwdOK (fwd.filter (· != d)) (env.bind d v) := by
  intro x hm
  obtain ⟨hm', hne⟩ := List.mem_filter.mp hm
  rw [lookup_bind_ne _ _ (bne_iff_ne.mp hne)]
  exact hF x hm'

theorem immsOK_bindLit {imms : List (VarId × Nat)} {env : VarEnv}
    (hI : ImmsOK imms env) (d : VarId) (ty : LNIRType) (lit : Lit) :
    ImmsOK (bindLitImms imms d ty lit) (env.bind d (evalLit lit)) := by
  have he := immsOK_erase hI d (evalLit lit)
  unfold bindLitImms
  cases ty <;> cases lit <;> try exact he
  intro x m hm
  rcases List.mem_cons.mp hm with h1 | h2
  · injection h1 with hx hm'; subst hx; subst hm'
    simp [lookup_bind, evalLit]
  · exact he x m h2

theorem boxesOK_bindOp {boxes : List (VarId × ScalarTy × VarId)} {env : VarEnv} {h : Heap}
    (d : VarId) (ty : LNIRType) {op : PrimOp} {args : List VarId} {argVals : List Val} {v : Val}
    (hB : BoxesOK boxes env)
    (hm : args.mapM env.lookup? = some argVals)
    (he : evalPrimOp op argVals h = some v) :
    BoxesOK (bindOpBoxes boxes d ty op args) (env.bind d v) := by
  have hE := boxesOK_erase hB d v
  unfold bindOpBoxes
  cases ty with
  | scalar _ | unit => exact hE
  | obj =>
    cases op <;> try exact hE
    rename_i s
    cases args with
    | nil => exact hE
    | cons src rest =>
      cases rest with
      | cons _ _ => exact hE
      | nil =>
        simp only []
        by_cases hc : (s.bits ≤ 32 && d != src) = true
        · simp only [hc, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
          obtain ⟨vSrc, vs', hSrc, hNil, rfl⟩ := mapM_cons_some hm
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hNil
          subst hNil
          cases vSrc with
          | word s1 bv =>
            simp only [evalPrimOp] at he
            by_cases hs : (s == s1 && decide (s.bits ≤ 32)) = true
            · simp only [hs, ↓reduceIte] at he
              have hsEq : s = s1 := scalarTy_eq_of_beq (Bool.and_eq_true_iff.mp hs).1
              subst hsEq
              injection he with hvEq; subst hvEq
              intro b' s' src' hmem
              rcases List.mem_cons.mp hmem with h1 | h2
              · simp only [Prod.mk.injEq] at h1
                rcases h1 with ⟨rfl, rfl, rfl⟩
                exact ⟨hc.1, bv,
                  by rw [lookup_bind_ne _ _ (Ne.symm hc.2)]; exact hSrc,
                  by simp [lookup_bind]⟩
              · exact hE b' s' src' h2
            · simp [hs] at he
          | _ => simp [evalPrimOp] at he
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hE

theorem arrFacts_erase_bind {u : ArrEnv} {env : VarEnv} {h : Heap}
    (hF : ArrFacts u env h) (d : VarId) (v : Val) :
    ArrFacts (u.erase d) (env.bind d v) h where
  imms := immsOK_erase hF.imms d v
  boxes := boxesOK_erase hF.boxes d v
  fwd := fwdOK_erase hF.fwd d v
  arrays info hmem := by
    simp only [ArrEnv.erase, List.mem_map, List.mem_filter] at hmem
    obtain ⟨info0, ⟨hmem0, hneId⟩, rfl⟩ := hmem
    have hid : info0.id ≠ d := bne_iff_ne.mp hneId
    obtain ⟨a, rc, elems, pers, hlId, hlt, hlH, hexcl, hlen, hslots⟩ := hF.arrays info0 hmem0
    refine ⟨a, rc, elems, pers, by rw [lookup_bind_ne _ _ hid]; exact hlId, hlt, hlH, hexcl, hlen, ?_⟩
    intro idx s raw hsl
    obtain ⟨hsl0, hneRaw⟩ := List.mem_filter.mp hsl
    have hraw : raw ≠ d := bne_iff_ne.mp hneRaw
    obtain ⟨hsb, bv, hrawL, helem⟩ := hslots idx s raw hsl0
    exact ⟨hsb, bv, by rw [lookup_bind_ne _ _ hraw]; exact hrawL, helem⟩

theorem arrFacts_clearArrays {u : ArrEnv} {env : VarEnv} {h h' : Heap}
    (hF : ArrFacts u env h) : ArrFacts u.clearArrays env h' where
  imms := hF.imms
  boxes := hF.boxes
  fwd := hF.fwd
  arrays _ hm := absurd hm List.not_mem_nil

theorem arrFacts_stepLit {u : ArrEnv} {env : VarEnv} {h : Heap}
    (hF : ArrFacts u env h) (d : VarId) (ty : LNIRType) (lit : Lit) :
    ArrFacts (stepLit u d ty lit) (env.bind d (evalLit lit)) h := by
  have he := arrFacts_erase_bind hF d (evalLit lit)
  have hi := immsOK_bindLit hF.imms d ty lit
  unfold stepLit bindLitImms at *
  cases ty <;> cases lit <;> exact ⟨hi, he.boxes, he.fwd, he.arrays⟩

theorem arrFacts_stepOp {u : ArrEnv} {env : VarEnv} {h : Heap}
    {d : VarId} {ty : LNIRType} {op : PrimOp} {args : List VarId} {argVals : List Val} {v : Val}
    (hF : ArrFacts u env h)
    (hm : args.mapM env.lookup? = some argVals)
    (he : evalPrimOp op argVals h = some v) :
    ArrFacts (stepOp u d ty op args) (env.bind d v) h := by
  have hE := arrFacts_erase_bind hF d v
  have hB := boxesOK_bindOp d ty hF.boxes hm he
  unfold stepOp bindOpBoxes at *
  cases ty with
  | scalar _ | unit => exact hE
  | obj =>
    cases op <;> try exact hE
    cases args with
    | nil => exact hE
    | cons src rest =>
      cases rest with
      | cons _ _ => exact hE
      | nil =>
        rename_i s
        by_cases hc : (s.bits ≤ 32 && d != src) = true
        · simp only [hc, ↓reduceIte] at hB ⊢
          exact ⟨hE.imms, hB, hE.fwd, hE.arrays⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hB ⊢
          exact ⟨hE.imms, hB, hE.fwd, hE.arrays⟩

theorem arrFacts_stepForwardedBox {u : ArrEnv} {env : VarEnv} {h : Heap}
    {dst rawVar : VarId} {s : ScalarTy} {bv : BitVec 64}
    (hF : ArrFacts u env h) (hsb : s.bits ≤ 32)
    (hRaw : env.lookup? rawVar = some (.word s bv)) :
    ArrFacts (stepForwardedBox u dst s rawVar) (env.bind dst (.imm (s.clamp bv).toNat)) h := by
  have hE := arrFacts_erase_bind hF dst (.imm (s.clamp bv).toNat)
  unfold stepForwardedBox
  refine ⟨hE.imms, ?_, ?_, hE.arrays⟩
  · by_cases hne : (dst != rawVar) = true
    · simp only [hne, ↓reduceIte]
      intro b' s' src' hmem
      rcases List.mem_cons.mp hmem with h1 | h2
      · simp only [Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl⟩
        exact ⟨hsb, bv,
          by rw [lookup_bind_ne _ _ (Ne.symm (bne_iff_ne.mp hne))]; exact hRaw,
          by simp [lookup_bind]⟩
      · exact hE.boxes b' s' src' h2
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hE.boxes
  · intro x hmem
    rcases List.mem_cons.mp hmem with rfl | h2
    · exact ⟨(s.clamp bv).toNat, by simp [lookup_bind]⟩
    · exact hE.fwd x h2

theorem arrFacts_stepForwardedImm {u : ArrEnv} {env : VarEnv} {h : Heap}
    (hF : ArrFacts u env h) (dst : VarId) (len : Nat) :
    ArrFacts (stepForwardedImm u dst len) (env.bind dst (.imm len)) h := by
  have hE := arrFacts_erase_bind hF dst (.imm len)
  unfold stepForwardedImm
  refine ⟨?_, hE.boxes, ?_, hE.arrays⟩
  · intro x n hmem
    rcases List.mem_cons.mp hmem with h1 | h2
    · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
      simp [lookup_bind]
    · exact hE.imms x n h2
  · intro x hmem
    rcases List.mem_cons.mp hmem with rfl | h2
    · exact ⟨len, by simp [lookup_bind]⟩
    · exact hE.fwd x h2

theorem arrFacts_alloc {u : ArrEnv} {env : VarEnv} {h h' : Heap}
    {d : VarId} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)} {v : Val}
    (hF : ArrFacts u env h) (ha : heapAlloc h tag objs scs = some (v, h')) :
    ArrFacts (u.erase d) (env.bind d v) h' := by
  have hE := arrFacts_erase_bind hF d v
  unfold heapAlloc at ha
  split at ha
  · cases ha
  · simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    refine ⟨hE.imms, hE.boxes, hE.fwd, fun info hmem => ?_⟩
    obtain ⟨a, rc, elems, pers, hlId, hlt, hlH, hexcl, hlen, hslots⟩ := hE.arrays info hmem
    have hne : a ≠ h.nextAddr := Nat.ne_of_lt hlt
    exact ⟨a, rc, elems, pers, hlId, Nat.lt_succ_of_lt hlt,
      by show (h.writeCell h.nextAddr _).lookup? a = _; rw [lookup_writeCell_ne' _ _ _ _ hne]; exact hlH,
      hexcl, hlen, hslots⟩

theorem arrFacts_rcInc_demote {u : ArrEnv} {env : VarEnv} {h h' : Heap}
    {v : Val} {n : Nat} (hF : ArrFacts u env h) (hi : heapRcInc h v n = some h') :
    ArrFacts u.demoteExclusive env h' where
  imms := hF.imms
  boxes := hF.boxes
  fwd := hF.fwd
  arrays info hmem := by
    simp only [ArrEnv.demoteExclusive, List.mem_map] at hmem
    obtain ⟨info0, hmem0, rfl⟩ := hmem
    obtain ⟨a, rc, elems, pers, hlId, hlt, hlH, _, hlen, hslots⟩ := hF.arrays info0 hmem0
    have hFalse : ({ info0 with exclusive := false }).exclusive = true → False := by
      intro h; cases h
    unfold heapRcInc at hi
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte] at hi
      split at hi
      · injection hi with hi'; subst hi'
        exact ⟨a, rc, elems, pers, hlId, hlt, hlH, fun h => (hFalse h).elim, hlen, hslots⟩
      · cases hi
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hi
      cases v with
      | word _ _ | imm _ | unit =>
        injection hi with hi'; subst hi'
        exact ⟨a, rc, elems, pers, hlId, hlt, hlH, fun h => (hFalse h).elim, hlen, hslots⟩
      | ptr b =>
        cases hlb : h.lookup? b with
        | none => simp [hlb] at hi
        | some ob =>
          simp only [hlb] at hi
          cases hpers : ob.pers with
          | true =>
            simp only [hpers, ↓reduceIte, Option.some.injEq] at hi
            subst hi
            exact ⟨a, rc, elems, pers, hlId, hlt, hlH, fun h => (hFalse h).elim, hlen, hslots⟩
          | false =>
            simp only [hpers, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hi
            subst hi
            by_cases hab : a = b
            · subst hab
              rw [hlH] at hlb
              injection hlb with hObj; subst hObj
              dsimp only at hpers
              subst hpers
              have hrcPos : 1 ≤ rc := Heap.lookup?_pos hlH
              exact ⟨a, rc + n, elems, false, hlId, hlt,
                lookup_writeCell_pos h a _ (by simp; omega),
                fun h => (hFalse h).elim, hlen, hslots⟩
            · exact ⟨a, rc, elems, pers, hlId, hlt,
                by rw [lookup_writeCell_ne' _ _ _ _ hab]; exact hlH,
                fun h => (hFalse h).elim, hlen, hslots⟩

def ArrEnvNoVar (u : ArrEnv) (y : VarId) : Prop :=
  (∀ n, (y, n) ∉ u.imms) ∧
  (∀ s src, (y, s, src) ∉ u.boxes) ∧
  (∀ b s, (b, s, y) ∉ u.boxes) ∧
  y ∉ u.forwardedImms ∧
  ∀ info ∈ u.arrays, info.id ≠ y ∧ ∀ i s, (i, s, y) ∉ info.slots

theorem erase_noVar (u : ArrEnv) (y : VarId) : ArrEnvNoVar (u.erase y) y := by
  refine ⟨fun n hm => ?_, fun s src hm => ?_, fun b s hm => ?_, fun hm => ?_, fun info hm => ?_⟩
  · exact bne_iff_ne.mp (List.mem_filter.mp hm).2 rfl
  · exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).1 |> bne_iff_ne.mp <| rfl
  · exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).2 |> bne_iff_ne.mp <| rfl
  · exact bne_iff_ne.mp (List.mem_filter.mp hm).2 rfl
  · simp only [ArrEnv.erase, List.mem_map, List.mem_filter] at hm
    obtain ⟨i0, ⟨_, hne⟩, rfl⟩ := hm
    exact ⟨bne_iff_ne.mp hne, fun _ _ hs => bne_iff_ne.mp (List.mem_filter.mp hs).2 rfl⟩

theorem erase_preserves_noVar {u : ArrEnv} {y z : VarId} (h : ArrEnvNoVar u z) :
    ArrEnvNoVar (u.erase y) z := by
  refine ⟨fun n hm => h.1 n (List.mem_filter.mp hm).1,
    fun s src hm => h.2.1 s src (List.mem_filter.mp hm).1,
    fun b s hm => h.2.2.1 b s (List.mem_filter.mp hm).1,
    fun hm => h.2.2.2.1 (List.mem_filter.mp hm).1,
    fun info hm => ?_⟩
  simp only [ArrEnv.erase, List.mem_map, List.mem_filter] at hm
  obtain ⟨i0, ⟨hm0, _⟩, rfl⟩ := hm
  obtain ⟨hid, hsl⟩ := h.2.2.2.2 i0 hm0
  exact ⟨hid, fun i s hs => hsl i s (List.mem_filter.mp hs).1⟩

theorem erase_sub_facts {u : ArrEnv} {env : VarEnv} {h : Heap} (hF : ArrFacts u env h) (y : VarId) :
    ArrFacts (u.erase y) env h where
  imms x n hm := hF.imms x n (List.mem_filter.mp hm).1
  boxes b s src hm := hF.boxes b s src (List.mem_filter.mp hm).1
  fwd x hm := hF.fwd x (List.mem_filter.mp hm).1
  arrays info hm := by
    simp only [ArrEnv.erase, List.mem_map, List.mem_filter] at hm
    obtain ⟨i0, ⟨hm0, _⟩, rfl⟩ := hm
    obtain ⟨a, rc, el, pers, h1, h2, h3, h4, h5, h6⟩ := hF.arrays i0 hm0
    exact ⟨a, rc, el, pers, h1, h2, h3, h4, h5,
      fun i s r hs => h6 i s r (List.mem_filter.mp hs).1⟩

theorem foldl_erase_facts_noVar {env : VarEnv} {h : Heap} :
    ∀ (xs : List VarId) {u : ArrEnv}, ArrFacts u env h →
      ArrFacts (xs.foldl ArrEnv.erase u) env h ∧
      ∀ y ∈ xs, ArrEnvNoVar (xs.foldl ArrEnv.erase u) y
  | [], u, hF => ⟨hF, fun _ hy => absurd hy List.not_mem_nil⟩
  | x :: xs, u, hF => by
    simp only [List.foldl_cons]
    obtain ⟨hF', hNo⟩ := foldl_erase_facts_noVar xs (erase_sub_facts hF x)
    refine ⟨hF', fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hmem
    · have h0 : ArrEnvNoVar (u.erase y) y := erase_noVar u y
      clear hF hF' hNo
      induction xs generalizing u with
      | nil => exact h0
      | cons w ws ih =>
        have hw : ArrEnvNoVar ((u.erase y).erase w) y := erase_preserves_noVar h0
        -- generalize `u.erase y` via an auxiliary lemma:
        exact (by
          have aux : ∀ (ws : List VarId) (v : ArrEnv), ArrEnvNoVar v y →
              ArrEnvNoVar (ws.foldl ArrEnv.erase v) y := by
            intro ws
            induction ws with
            | nil => intro v hv; exact hv
            | cons z zs ihz => intro v hv; exact ihz (v.erase z) (erase_preserves_noVar hv)
          exact aux (w :: ws) (u.erase y) h0)
    · exact hNo y hmem

theorem arrFacts_erase_unchanged {u : ArrEnv} {env env' : VarEnv} {h : Heap}
    (xs : List VarId) (hF : ArrFacts u env h)
    (hSame : ∀ x, x ∉ xs → env'.lookup? x = env.lookup? x) :
    ArrFacts (xs.foldl ArrEnv.erase u) env' h := by
  obtain ⟨hFs, hNo⟩ := foldl_erase_facts_noVar xs hF
  refine ⟨fun x n hm => ?_, fun b s src hm => ?_, fun x hm => ?_, fun info hm => ?_⟩
  · have hx : x ∉ xs := fun hx => (hNo x hx).1 n hm
    rw [hSame x hx]; exact hFs.imms x n hm
  · have hb : b ∉ xs := fun hb => (hNo b hb).2.1 s src hm
    have hs : src ∉ xs := fun hs => (hNo src hs).2.2.1 b s hm
    obtain ⟨hsb, bv, h1, h2⟩ := hFs.boxes b s src hm
    exact ⟨hsb, bv, by rw [hSame src hs]; exact h1, by rw [hSame b hb]; exact h2⟩
  · have hx : x ∉ xs := fun hx => (hNo x hx).2.2.2.1 hm
    rw [hSame x hx]; exact hFs.fwd x hm
  · have hid : info.id ∉ xs := fun hx => ((hNo info.id hx).2.2.2.2 info hm).1 rfl
    obtain ⟨a, rc, el, pers, h1, h2, h3, h4, h5, h6⟩ := hFs.arrays info hm
    refine ⟨a, rc, el, pers, by rw [hSame info.id hid]; exact h1, h2, h3, h4, h5, fun i s r hs => ?_⟩
    have hr : r ∉ xs := fun hx => ((hNo r hx).2.2.2.2 info hm).2 i s hs
    obtain ⟨hsb, bv, hrl, hel⟩ := h6 i s r hs
    exact ⟨hsb, bv, by rw [hSame r hr]; exact hrl, hel⟩

/-! ## Sub-Proof 1: Overwritten-Store Coalescing (`laterOverwrites_sound` & `coalesceOverwrite_sound`) -/

theorem laterOverwrites_sound {prog : ProgEnv}
    (hS : ArrayShimSpec prog.extCall)
    (hNoFset : prog.decls.find? (·.name == "lean_native_rt_array_fset") = none)
    {base : Heap} {a : Addr} {targetIdx : Nat} {immSlots : List Nat} :
    ∀ (fuel : Nat) {cur : VarId} {imms : List (VarId × Nat)}
      {boxes : List (VarId × ScalarTy × VarId)} {c : Code}
      {env : VarEnv} {jps : JPEnv} {elems1 elems2 : List Val} {Q : Val → Heap → Prop},
      laterOverwrites cur targetIdx immSlots fuel imms boxes c = true →
      env.lookup? cur = some (.ptr a) →
      ImmsOK imms env →
      BoxesOK boxes env →
      elems1.length = elems2.length →
      (∀ k, k ≠ targetIdx → elems1[k]? = elems2[k]?) →
      (∀ k ∈ immSlots, ∃ m, elems1[k]? = some (.imm m)) →
      (∃ m1, elems1[targetIdx]? = some (.imm m1)) →
      (∃ m2, elems2[targetIdx]? = some (.imm m2)) →
      OmniEval prog env jps (base.writeCell a ⟨1, arrTag, elems1, [], false⟩) c Q →
      OmniEval prog env jps (base.writeCell a ⟨1, arrTag, elems2, [], false⟩) c Q
  | 0, _, _, _, _, _, _, _, _, _, hL, _, _, _, _, _, _, _, _, _ => by
    simp [laterOverwrites] at hL
  | fuel + 1, cur, imms, boxes, c, env, jps, elems1, elems2, Q,
      hL, hCur, hImms, hBoxes, hlen, hOff, hImm1, hT1, hT2, hEv => by
    cases c with
    | letLit d ty lit rest =>
      simp only [laterOverwrites] at hL
      cases hdc : (d == cur) with
      | true => rw [hdc] at hL; simp at hL
      | false =>
        rw [hdc] at hL; simp only [Bool.false_eq_true, ↓reduceIte] at hL
        have hne : cur ≠ d := fun e => by rw [e, beq_self_eq_true] at hdc; cases hdc
        cases hEv with
        | letLit hk =>
          exact .letLit (laterOverwrites_sound hS hNoFset fuel hL
            (by rw [lookup_bind_ne _ _ hne]; exact hCur)
            (immsOK_bindLit hImms d ty lit)
            (boxesOK_erase hBoxes d (evalLit lit))
            hlen hOff hImm1 hT1 hT2 hk)
    | letOp d ty op args rest =>
      simp only [laterOverwrites] at hL
      cases hc : (d == cur || args.contains cur || opReadsHeapCell op) with
      | true => rw [hc] at hL; simp at hL
      | false =>
        rw [hc] at hL; simp only [Bool.false_eq_true, ↓reduceIte] at hL
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
        have hne : cur ≠ d := Ne.symm hc.1.1
        cases hEv with
        | letOp hm he hk =>
          have hLive : ∀ addr,
              (base.writeCell a ⟨1, arrTag, elems2, [], false⟩).isLive addr =
                (base.writeCell a ⟨1, arrTag, elems1, [], false⟩).isLive addr := by
            intro addr
            by_cases ha : addr = a
            · subst ha
              have hp1 := lookup_writeCell_pos base addr ⟨1, arrTag, elems1, [], false⟩ (by simp)
              have hp2 := lookup_writeCell_pos base addr ⟨1, arrTag, elems2, [], false⟩ (by simp)
              simp [Heap.isLive, hp1, hp2]
            · simp [Heap.isLive, lookup_writeCell_ne' _ _ _ _ ha]
          have he2 : evalPrimOp op _ (base.writeCell a ⟨1, arrTag, elems2, [], false⟩) = some _ :=
            evalPrimOp_sameLive_some hc.2 hLive he
          exact .letOp hm he2 (laterOverwrites_sound hS hNoFset fuel hL
            (by rw [lookup_bind_ne _ _ hne]; exact hCur)
            (immsOK_erase hImms d _)
            (boxesOK_bindOp d ty hBoxes hm he)
            hlen hOff hImm1 hT1 hT2 hk)
    | call d ty fn args rest =>
      cases ty with
      | scalar _ | unit => simp [laterOverwrites] at hL
      | obj =>
        by_cases hfn : fn = "lean_native_rt_array_fset"
        · subst hfn
          cases args with
          | nil => simp [laterOverwrites] at hL
          | cons aArg r1 =>
            cases r1 with
            | nil => simp [laterOverwrites] at hL
            | cons idxArg r2 =>
              cases r2 with
              | nil => simp [laterOverwrites] at hL
              | cons boxArg r3 =>
                cases r3 with
                | cons _ _ => simp [laterOverwrites] at hL
                | nil =>
                  simp only [laterOverwrites] at hL
                  cases hg : (aArg != cur || d == cur || idxArg == cur ||
                      boxArg == cur || rest.usesVar cur) with
                  | true => rw [hg] at hL; simp at hL
                  | false =>
                    rw [hg] at hL; simp only [Bool.false_eq_true, ↓reduceIte] at hL
                    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hg
                    have haEq : aArg = cur := hg.1.1.1.1
                    subst haEq
                    cases hIdx : lookupImmList? imms idxArg with
                    | none => rw [hIdx] at hL; simp at hL
                    | some j =>
                      cases hBox : lookupBoxList? boxes boxArg with
                      | none => rw [hIdx, hBox] at hL; simp at hL
                      | some pBox =>
                        rw [hIdx, hBox] at hL
                        obtain ⟨s, raw⟩ := pBox
                        dsimp only at hL
                        cases hjSlot : immSlots.contains j with
                        | false => rw [hjSlot] at hL; simp at hL
                        | true =>
                          simp only [hjSlot, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hL
                          have hjMem : j ∈ immSlots := List.contains_iff_mem.mp hjSlot
                          obtain ⟨old1, he1⟩ := hImm1 j hjMem
                          have ⟨old2, he2⟩ : ∃ m2, elems2[j]? = some (.imm m2) := by
                            by_cases hjk : j = targetIdx
                            · subst hjk; exact hT2
                            · exact ⟨old1, (hOff j hjk).symm.trans he1⟩
                          have hlIdx := lookupImmList?_ok hImms hIdx
                          obtain ⟨_, bv, _, hlBox⟩ := lookupBoxList?_ok hBoxes hBox
                          cases hEv with
                          | callInternal _ hf _ _ => rw [hNoFset] at hf; cases hf
                          | callExtern hm _ hx ihk =>
                            have hm2 : [aArg, idxArg, boxArg].mapM env.lookup? =
                                some [.ptr a, .imm j, .imm (s.clamp bv).toNat] := by
                              simp [hCur, hlIdx, hlBox]
                            have hArgsEq := Option.some.inj (hm.symm.trans hm2)
                            subst hArgsEq
                            have hl1 := lookup_writeCell_pos base a ⟨1, arrTag, elems1, [], false⟩ (by simp)
                            have hl2 := lookup_writeCell_pos base a ⟨1, arrTag, elems2, [], false⟩ (by simp)
                            obtain ⟨hlt, hQ1, hRep⟩ :=
                              hS.fsetReplaceImm a elems1 elems2 j old1 old2 (s.clamp bv).toNat _ _ _
                                hl1 hl2 hlen he1 he2 hx
                            rw [writeCell_writeCell_self] at hQ1 hRep
                            by_cases hjt : (j == targetIdx) = true
                            · have hjEq : j = targetIdx := beq_iff_eq.mp hjt
                              subst hjEq
                              have hSetEq := list_set_eq_of_off (.imm (s.clamp bv).toNat) hlen hOff
                              refine .callExtern hm2 hNoFset
                                (hRep (fun v h' => v = .ptr a ∧
                                  h' = base.writeCell a ⟨1, arrTag, elems2.set j (.imm (s.clamp bv).toNat), [], false⟩)
                                  ⟨rfl, rfl⟩) ?_
                              rintro _ _ ⟨rfl, rfl⟩
                              rw [← hSetEq]
                              exact ihk _ _ hQ1
                            · simp only [hjt, Bool.false_eq_true, ↓reduceIte] at hL
                              have hjNe : j ≠ targetIdx := fun e => hjt (beq_iff_eq.mpr e)
                              refine .callExtern hm2 hNoFset
                                (hRep (fun v h' => v = .ptr a ∧
                                  h' = base.writeCell a ⟨1, arrTag, elems2.set j (.imm (s.clamp bv).toNat), [], false⟩)
                                  ⟨rfl, rfl⟩) ?_
                              rintro _ _ ⟨rfl, rfl⟩
                              have hlt2 : j < elems2.length := hlen ▸ hlt
                              refine laterOverwrites_sound hS hNoFset fuel
                                (elems1 := elems1.set j (.imm (s.clamp bv).toNat))
                                (elems2 := elems2.set j (.imm (s.clamp bv).toNat))
                                hL
                                (by simp [lookup_bind])
                                (immsOK_erase hImms d (.ptr a))
                                (boxesOK_erase hBoxes d (.ptr a))
                                (by simp [List.length_set, hlen])
                                (fun k hk => ?_)
                                (fun k hkMem => by
                                  by_cases hkj : k = j
                                  · subst hkj
                                    exact ⟨_, List.getElem?_set_self hlt⟩
                                  · rw [List.getElem?_set_ne (Ne.symm hkj)]
                                    exact hImm1 k hkMem)
                                (by rw [List.getElem?_set_ne hjNe]; exact hT1)
                                (by rw [List.getElem?_set_ne hjNe]; exact hT2)
                                (ihk _ _ hQ1)
                              by_cases hkj : k = j
                              · subst hkj
                                rw [List.getElem?_set_self hlt, List.getElem?_set_self hlt2]
                              · rw [List.getElem?_set_ne (Ne.symm hkj),
                                  List.getElem?_set_ne (Ne.symm hkj), hOff k hk]
        · unfold laterOverwrites at hL
          split at hL <;> simp_all
    | _ => simp [laterOverwrites] at hL

theorem coalesceOverwrite_sound {n₀ : Nat} {prog : ProgEnv}
    (hX : ExtRename n₀ prog)
    (hS : ArrayShimSpec prog.extCall)
    (hNoFset : prog.decls.find? (·.name == "lean_native_rt_array_fset") = none)
    {h0 : Heap} {a : Addr} {elems0 : List Val} {targetIdx old0 n0 : Nat} {immSlots : List Nat}
    (H0 : HeapRel n₀ (idBelow h0.nextAddr) h0 h0)
    (haLt : a < h0.nextAddr)
    (hl0 : h0.lookup? a = some ⟨1, arrTag, elems0, [], false⟩)
    (he0 : elems0[targetIdx]? = some (.imm old0))
    (hImm0 : ∀ k ∈ immSlots, ∃ m, elems0[k]? = some (.imm m)) :
    ∀ (fuel : Nat) {dst origArr : VarId} {imms : List (VarId × Nat)}
      {boxes : List (VarId × ScalarTy × VarId)} {c kCoal : Code}
      {env1 envO : VarEnv} {jps1 jpsO : JPEnv} {Q : Val → Heap → Prop},
      coalesceOverwrite dst origArr targetIdx immSlots fuel imms boxes c = some kCoal →
      EnvRel (idBelow h0.nextAddr) [dst] env1 envO →
      RJpsRel (idBelow h0.nextAddr) jps1 jpsO →
      env1.lookup? dst = some (.ptr a) →
      envO.lookup? origArr = some (.ptr a) →
      ImmsOK imms env1 →
      BoxesOK boxes env1 →
      OmniEval prog env1 jps1 (h0.writeCell a ⟨1, arrTag, elems0.set targetIdx (.imm n0), [], false⟩) c Q →
      OmniEval prog envO jpsO h0 kCoal (Lift n₀ (idBelow h0.nextAddr) Q)
  | 0, _, _, _, _, _, _, _, _, _, _, _, hC, _, _, _, _, _, _, _ => by
    simp [coalesceOverwrite] at hC
  | fuel + 1, dst, origArr, imms, boxes, c, kCoal, env1, envO, jps1, jpsO, Q,
      hC, hEnv, hJ, hDst, hOrig, hImms, hBoxes, hEv => by
    have hlt0 : targetIdx < elems0.length := (List.getElem?_eq_some_iff.mp he0).1
    cases c with
    | letLit d ty lit rest =>
      simp only [coalesceOverwrite] at hC
      cases hg : (d == dst || d == origArr) with
      | true => rw [hg] at hC; simp at hC
      | false =>
        rw [hg] at hC; simp only [Bool.false_eq_true, ↓reduceIte] at hC
        cases hRest : coalesceOverwrite dst origArr targetIdx immSlots fuel
            (bindLitImms imms d ty lit) (eraseBoxes boxes d) rest with
        | none => rw [hRest] at hC; cases hC
        | some rest' =>
          rw [hRest] at hC
          injection hC with hCEq; subst hCEq
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hg
          cases hEv with
          | letLit hk =>
            have hEnv' := envRel_bind d (valRel_refl_nonptr (evalLit_ne_ptr lit)) hEnv
            have hFilt : ([dst] : List VarId).filter (· != d) = [dst] := by
              simp [Ne.symm hg.1]
            rw [hFilt] at hEnv'
            exact .letLit (coalesceOverwrite_sound hX hS hNoFset H0 haLt hl0 he0 hImm0 fuel hRest
              hEnv' hJ
              (by rw [lookup_bind_ne _ _ (Ne.symm hg.1)]; exact hDst)
              (by rw [lookup_bind_ne _ _ (Ne.symm hg.2)]; exact hOrig)
              (immsOK_bindLit hImms d ty lit)
              (boxesOK_erase hBoxes d (evalLit lit))
              hk)
    | letOp d ty op args rest =>
      simp only [coalesceOverwrite] at hC
      cases hg : (d == dst || d == origArr || args.contains dst || opReadsHeapCell op) with
      | true => rw [hg] at hC; simp at hC
      | false =>
        rw [hg] at hC; simp only [Bool.false_eq_true, ↓reduceIte] at hC
        cases hRest : coalesceOverwrite dst origArr targetIdx immSlots fuel
            (eraseImms imms d) (bindOpBoxes boxes d ty op args) rest with
        | none => rw [hRest] at hC; cases hC
        | some rest' =>
          rw [hRest] at hC
          injection hC with hCEq; subst hCEq
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hg
          cases hEv with
          | letOp hm he hk =>
            have hargs : ∀ y ∈ args, y ∉ ([dst] : List VarId) := fun y hy hm' => by
              simp only [List.mem_singleton] at hm'
              subst hm'
              have := List.contains_iff_mem.mpr hy
              rw [hg.1.2] at this; cases this
            obtain ⟨ws, hmO, hvs⟩ := mapM_rel hEnv hargs hm
            have hwsEq : ws = _ := valsRel_id_eq hvs
            subst hwsEq
            have hLive : ∀ addr,
                h0.isLive addr =
                  (h0.writeCell a ⟨1, arrTag, elems0.set targetIdx (.imm n0), [], false⟩).isLive addr := by
              intro addr
              by_cases ha : addr = a
              · subst ha
                have hp := lookup_writeCell_pos h0 addr
                  ⟨1, arrTag, elems0.set targetIdx (.imm n0), [], false⟩ (by simp)
                simp [Heap.isLive, hl0, hp]
              · simp [Heap.isLive, lookup_writeCell_ne' _ _ _ _ ha]
            have heO : evalPrimOp op _ h0 = some _ :=
              evalPrimOp_sameLive_some hg.2 hLive he
            obtain ⟨wOp, he', hvw⟩ := evalPrimOp_rel H0 (valsRel_self (idBelow_bound _) hvs) heO
            rw [heO] at he'; injection he' with hEqOp; subst hEqOp
            have hEnv' := envRel_bind d hvw hEnv
            have hFilt : ([dst] : List VarId).filter (· != d) = [dst] := by
              simp [Ne.symm hg.1.1.1]
            rw [hFilt] at hEnv'
            exact .letOp hmO heO (coalesceOverwrite_sound hX hS hNoFset H0 haLt hl0 he0 hImm0 fuel hRest
              hEnv' hJ
              (by rw [lookup_bind_ne _ _ (Ne.symm hg.1.1.1)]; exact hDst)
              (by rw [lookup_bind_ne _ _ (Ne.symm hg.1.1.2)]; exact hOrig)
              (immsOK_erase hImms d _)
              (boxesOK_bindOp d ty hBoxes hm he)
              hk)
    | call d ty fn args rest =>
      cases ty with
      | scalar _ | unit => simp [coalesceOverwrite] at hC
      | obj =>
        by_cases hfn : fn = "lean_native_rt_array_fset"
        · subst hfn
          cases args with
          | nil => simp [coalesceOverwrite] at hC
          | cons aArg r1 =>
            cases r1 with
            | nil => simp [coalesceOverwrite] at hC
            | cons idxArg r2 =>
              cases r2 with
              | nil => simp [coalesceOverwrite] at hC
              | cons boxArg r3 =>
                cases r3 with
                | cons _ _ => simp [coalesceOverwrite] at hC
                | nil =>
                  simp only [coalesceOverwrite] at hC
                  cases hg : (aArg != dst || d == dst || d == origArr ||
                      idxArg == dst || boxArg == dst || rest.usesVar dst) with
                  | true => rw [hg] at hC; simp at hC
                  | false =>
                    rw [hg] at hC; simp only [Bool.false_eq_true, ↓reduceIte] at hC
                    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hg
                    have haEq : aArg = dst := hg.1.1.1.1.1
                    subst haEq
                    cases hIdx : lookupImmList? imms idxArg with
                    | none => rw [hIdx] at hC; simp at hC
                    | some j =>
                      cases hBox : lookupBoxList? boxes boxArg with
                      | none => rw [hIdx, hBox] at hC; simp at hC
                      | some pBox =>
                        rw [hIdx, hBox] at hC
                        obtain ⟨s, raw⟩ := pBox
                        dsimp only at hC
                        cases hFullCond : (immSlots.contains j &&
                            (j == targetIdx ||
                            laterOverwrites d targetIdx immSlots fuel
                              (eraseImms imms d) (eraseBoxes boxes d) rest)) with
                        | false => rw [hFullCond] at hC; simp at hC
                        | true =>
                          rw [hFullCond] at hC
                          simp only [↓reduceIte, Option.some.injEq] at hC
                          subst hC
                          obtain ⟨hjSlot, hCond⟩ := Bool.and_eq_true_iff.mp hFullCond
                          have hjMem : j ∈ immSlots := List.contains_iff_mem.mp hjSlot
                          obtain ⟨oldJ0, heJ0⟩ := hImm0 j hjMem
                          have hlIdx := lookupImmList?_ok hImms hIdx
                          obtain ⟨_, bv, _, hlBox⟩ := lookupBoxList?_ok hBoxes hBox
                          have hlIdxO : envO.lookup? idxArg = some (.imm j) := by
                            obtain ⟨w, hlw, hvw⟩ := envRel_lookup hEnv
                              (by simp [hg.1.1.2]) hlIdx
                            rw [valRel_id_eq hvw] at hlw; exact hlw
                          have hlBoxO : envO.lookup? boxArg = some (.imm (s.clamp bv).toNat) := by
                            obtain ⟨w, hlw, hvw⟩ := envRel_lookup hEnv
                              (by simp [hg.1.2]) hlBox
                            rw [valRel_id_eq hvw] at hlw; exact hlw
                          cases hEv with
                          | callInternal _ hf _ _ => rw [hNoFset] at hf; cases hf
                          | callExtern hm _ hx ihk =>
                            have hm1 : [aArg, idxArg, boxArg].mapM env1.lookup? =
                                some [.ptr a, .imm j, .imm (s.clamp bv).toNat] := by
                              simp [hDst, hlIdx, hlBox]
                            have hArgsEq := Option.some.inj (hm.symm.trans hm1)
                            subst hArgsEq
                            let elems1 := elems0.set targetIdx (.imm n0)
                            have hl1 := lookup_writeCell_pos h0 a ⟨1, arrTag, elems1, [], false⟩ (by simp)
                            have hlen : elems1.length = elems0.length := List.length_set
                            have hOff : ∀ k, k ≠ targetIdx → elems1[k]? = elems0[k]? :=
                              fun k hk => List.getElem?_set_ne (Ne.symm hk)
                            have hT1 : ∃ m1, elems1[targetIdx]? = some (.imm m1) :=
                              ⟨n0, List.getElem?_set_self hlt0⟩
                            have hT0 : ∃ m0, elems0[targetIdx]? = some (.imm m0) := ⟨old0, he0⟩
                            have ⟨oldJ1, heJ1⟩ : ∃ m1, elems1[j]? = some (.imm m1) := by
                              by_cases hjk : j = targetIdx
                              · subst hjk; exact hT1
                              · exact ⟨oldJ0, (hOff j hjk).trans heJ0⟩
                            obtain ⟨hltJ, hQ1, hRep⟩ :=
                              hS.fsetReplaceImm a elems1 elems0 j oldJ1 oldJ0 (s.clamp bv).toNat _ _ _
                                hl1 hl0 hlen heJ1 heJ0 hx
                            rw [writeCell_writeCell_self] at hQ1
                            have hmO : [origArr, idxArg, boxArg].mapM envO.lookup? =
                                some [.ptr a, .imm j, .imm (s.clamp bv).toNat] := by
                              simp [hOrig, hlIdxO, hlBoxO]
                            let h2' := h0.writeCell a
                              ⟨1, arrTag, elems0.set j (.imm (s.clamp bv).toNat), [], false⟩
                            have hCorr := H0.corr a a (idBelow_of_lt haLt)
                            rw [hl0] at hCorr
                            have H2' : HeapRel n₀ (idBelow h0.nextAddr) h2' h2' :=
                              heapRel_write H0 (idBelow_of_lt haLt) HeapObj.minRc_new
                                ⟨rfl, rfl, rfl, valsRel_set_imm _ j hCorr.2.2.2.1, rfl⟩
                            have hPtrRel : ValRel (idBelow h0.nextAddr) (.ptr a) (.ptr a) :=
                              ⟨a, idBelow_of_lt haLt, rfl⟩
                            have hEnv' := envRel_bind d hPtrRel hEnv
                            have hFilt : ([aArg] : List VarId).filter (· != d) = [aArg] := by
                              simp [Ne.symm hg.1.1.1.1.2]
                            rw [hFilt] at hEnv'
                            refine .callExtern hmO hNoFset
                              (hRep (fun v h' => v = .ptr a ∧ h' = h2') ⟨rfl, rfl⟩) ?_
                            rintro _ _ ⟨rfl, rfl⟩
                            have hEv2 : OmniEval prog (env1.bind d (.ptr a)) jps1 h2' rest Q := by
                              by_cases hjt : (j == targetIdx) = true
                              · have hjEq : j = targetIdx := beq_iff_eq.mp hjt
                                subst hjEq
                                have hSetEq := list_set_eq_of_off (.imm (s.clamp bv).toNat) hlen hOff
                                have hQ1' := hQ1
                                dsimp only [h2', elems1] at hQ1' ⊢
                                rw [hSetEq] at hQ1'
                                exact ihk _ _ hQ1'
                              · simp only [hjt, Bool.false_or] at hCond
                                have hjNe : j ≠ targetIdx := fun e => hjt (beq_iff_eq.mpr e)
                                have hltJ0 : j < elems0.length := hlen ▸ hltJ
                                exact laterOverwrites_sound hS hNoFset fuel
                                  (elems1 := elems1.set j (.imm (s.clamp bv).toNat))
                                  (elems2 := elems0.set j (.imm (s.clamp bv).toNat))
                                  hCond
                                  (by simp [lookup_bind])
                                  (immsOK_erase hImms d (.ptr a))
                                  (boxesOK_erase hBoxes d (.ptr a))
                                  (by simp [List.length_set, hlen])
                                  (fun k hk => by
                                    by_cases hkj : k = j
                                    · subst hkj
                                      rw [List.getElem?_set_self hltJ, List.getElem?_set_self hltJ0]
                                    · rw [List.getElem?_set_ne (Ne.symm hkj),
                                        List.getElem?_set_ne (Ne.symm hkj), hOff k hk])
                                  (fun k hkMem => by
                                    by_cases hkj : k = j
                                    · subst hkj
                                      exact ⟨_, List.getElem?_set_self hltJ⟩
                                    · rw [List.getElem?_set_ne (Ne.symm hkj)]
                                      by_cases hkt : k = targetIdx
                                      · subst hkt; exact hT1
                                      · rw [hOff k hkt]; exact hImm0 k hkMem)
                                  (by rw [List.getElem?_set_ne hjNe]; exact hT1)
                                  (by rw [List.getElem?_set_ne hjNe]; exact hT0)
                                  (ihk _ _ hQ1)
                            exact omniEval_rename hX hEv2 H2' hEnv'
                              (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hg.2)
                              hJ
        · have hneFn : (fn == "lean_native_rt_array_fset") = false := beq_eq_false_iff_ne.mpr hfn
          unfold coalesceOverwrite at hC
          split at hC <;> simp_all
    | _ => simp [coalesceOverwrite] at hC

/-! ## Sub-Proof 2: Non-Escaping Local Scalar Array Elimination (`dropLocalChain_sound`) -/

theorem freshArr_writeCell_self (hO : Heap) (elems1 elems2 : List Val) :
    (freshArr hO elems1).writeCell hO.nextAddr ⟨1, arrTag, elems2, [], false⟩ = freshArr hO elems2 := by
  simp [freshArr, Heap.writeCell, List.filter_filter]

theorem freshArr_ghostRel {n₀ : Nat} {hO : Heap}
    (S : HeapRel n₀ (idBelow hO.nextAddr) hO hO) (elems : List Val) :
    GhostRel hO.nextAddr ⟨1, arrTag, elems, [], false⟩ (freshArr hO elems) hO := by
  refine ⟨fun a hne => lookup_writeCell_ne' hO hO.nextAddr a _ hne,
    lookup_writeCell_pos hO hO.nextAddr _ (by simp),
    Nat.le_succ _,
    cellsPos_writeCell S.posO hO.nextAddr (Nat.le_refl 1),
    keysNodup_writeCell S.nodupO hO.nextAddr _,
    Nat.lt_succ_self _⟩

theorem heapRcDecList_allImm (f : Nat) (h : Heap) :
    ∀ {elems : List Val}, AllImm elems → heapRcDecList f h elems = some h
  | [], _ => by simp [heapRcDecList]
  | e :: es, hAll => by
    obtain ⟨k, rfl⟩ := hAll e List.mem_cons_self
    simp only [heapRcDecList, heapRcDecAux, Option.bind_eq_bind, Option.bind_some]
    exact heapRcDecList_allImm f h (fun x hx => hAll x (List.mem_cons_of_mem _ hx))

theorem ghostHole_writeSelf {n₀ : Nat} {g : Addr} {cell' : HeapObj}
    {h1 hO : Heap} (hgGe : hO.nextAddr ≤ g) (hrc : cell'.minRc ≤ cell'.rc)
    (hRel : HeapRel n₀ (idBelow hO.nextAddr) (h1.eraseCell g) hO)
    (hgLt : g < h1.nextAddr) (hPos : CellsPos h1) (hNod : KeysNodup h1) :
    GhostHoleRel n₀ (idBelow hO.nextAddr) g cell' (h1.writeCell g cell') hO := by
  have hIdNone : idBelow hO.nextAddr g = none := by
    unfold idBelow; simp [Nat.not_lt.mpr hgGe]
  have hSame : ∀ x, ((h1.writeCell g cell').eraseCell g).lookup? x = (h1.eraseCell g).lookup? x := by
    intro x
    by_cases hx : x = g
    · subst hx; rw [lookup_eraseCell_self, lookup_eraseCell_self]
    · rw [lookup_eraseCell_ne _ (Ne.symm hx), lookup_writeCell_ne' _ _ _ _ hx,
        lookup_eraseCell_ne _ (Ne.symm hx)]
  have hPos' : CellsPos (h1.writeCell g cell') := cellsPos_writeCell hPos g hrc
  have hNodup' : KeysNodup (h1.writeCell g cell') := keysNodup_writeCell hNod g cell'
  obtain ⟨hInj, hFix, hnR, hnO, hBnd, hLR, hLO, hCorr, _, hPosO, _, hNodO⟩ := hRel
  have hRel' : HeapRel n₀ (idBelow hO.nextAddr) ((h1.writeCell g cell').eraseCell g) hO :=
    ⟨hInj, hFix, hnR, hnO, hBnd,
      fun a hl => hLR a (by simpa [Heap.isLive, hSame a] using hl),
      hLO,
      fun a b hab => by rw [hSame a]; exact hCorr a b hab,
      cellsPos_eraseCell hPos' g, hPosO,
      keysNodup_eraseCell hNodup' g, hNodO⟩
  exact ⟨hRel', hIdNone, lookup_writeCell_pos h1 g cell' hrc, hgLt, hPos', hNodup'⟩

theorem ghostHole_relocate {n₀ : Nat} {g : Addr} {cell : HeapObj} {elems' : List Val}
    {h1 hO : Heap} (hgGe : hO.nextAddr ≤ g)
    (G : GhostHoleRel n₀ (idBelow hO.nextAddr) g cell h1 hO) :
    GhostHoleRel n₀ (idBelow hO.nextAddr) h1.nextAddr ⟨1, arrTag, elems', [], false⟩
      (freshArr (h1.eraseCell g) elems') hO := by
  let hE := h1.eraseCell g
  let c' : HeapObj := ⟨1, arrTag, elems', [], false⟩
  let h1' := freshArr hE elems'
  have hLtNext : hO.nextAddr < h1.nextAddr := Nat.lt_of_le_of_lt hgGe G.2.2.2.1
  have hIdNone : idBelow hO.nextAddr h1.nextAddr = none := by
    unfold idBelow; simp [Nat.not_lt.mpr (Nat.le_of_lt hLtNext)]
  have hNoneAtNext : hE.lookup? h1.nextAddr = none := by
    cases hLk : hE.lookup? h1.nextAddr with
    | none => rfl
    | some _ =>
      have hLive : hE.isLive h1.nextAddr = true := by simp [Heap.isLive, hLk]
      obtain ⟨b, hb⟩ := G.1.2.2.2.2.2.1 h1.nextAddr hLive
      rw [hIdNone] at hb; cases hb
  have hSame : ∀ x, (h1'.eraseCell h1.nextAddr).lookup? x = hE.lookup? x := by
    intro x
    by_cases hx : x = h1.nextAddr
    · subst hx; rw [lookup_eraseCell_self, hNoneAtNext]
    · rw [lookup_eraseCell_ne _ (Ne.symm hx)]
      show (hE.writeCell h1.nextAddr c').lookup? x = hE.lookup? x
      exact lookup_writeCell_ne' hE h1.nextAddr x c' hx
  have hPos' : CellsPos h1' :=
    cellsPos_writeCell (cellsPos_eraseCell G.2.2.2.2.1 g) h1.nextAddr (Nat.le_refl 1)
  have hNodup' : KeysNodup h1' :=
    keysNodup_writeCell (keysNodup_eraseCell G.2.2.2.2.2 g) h1.nextAddr c'
  obtain ⟨hInj, hFix, hnR, hnO, hBnd, hLR, hLO, hCorr, _, hPosO, _, hNodO⟩ := G.1
  have hRel' : HeapRel n₀ (idBelow hO.nextAddr) (h1'.eraseCell h1.nextAddr) hO :=
    ⟨hInj, hFix, Nat.le_trans hnR (Nat.le_succ _), hnO,
      fun a b hab => ⟨Nat.lt_succ_of_lt (hBnd a b hab).1, (hBnd a b hab).2⟩,
      fun a hl => hLR a (by simpa [Heap.isLive, hSame a] using hl),
      hLO,
      fun a b hab => by rw [hSame a]; exact hCorr a b hab,
      cellsPos_eraseCell hPos' h1.nextAddr, hPosO,
      keysNodup_eraseCell hNodup' h1.nextAddr, hNodO⟩
  exact ⟨hRel', hIdNone, lookup_writeCell_pos hE h1.nextAddr c' (by simp [c']),
    Nat.lt_succ_self h1.nextAddr, hPos', hNodup'⟩

theorem dropLocalChain_sound_aux {n₀ : Nat} {prog : ProgEnv}
    (hX : ExtRename n₀ prog)
    (hS : ArrayShimSpec prog.extCall)
    (hNoPush : prog.decls.find? (·.name == "lean_native_rt_array_push") = none)
    (hNoFset : prog.decls.find? (·.name == "lean_native_rt_array_fset") = none)
    {hO : Heap} :
    ∀ (fuel : Nat) {cur : VarId} {len : Nat} {g : Addr} {h1 : Heap} {elems : List Val}
      {imms : List (VarId × Nat)} {boxes : List (VarId × ScalarTy × VarId)}
      {c kDrop : Code} {env1 envO : VarEnv} {jps1 jpsO : JPEnv} {D₀ : List VarId}
      {Q : Val → Heap → Prop},
      dropLocalChain cur len fuel imms boxes c = some kDrop →
      hO.nextAddr ≤ g →
      GhostHoleRel n₀ (idBelow hO.nextAddr) g ⟨1, arrTag, elems, [], false⟩ h1 hO →
      AllImm elems →
      elems.length = len →
      EnvRel (idBelow hO.nextAddr) (cur :: D₀) env1 envO →
      (∀ x ∈ D₀, c.usesVar x = false) →
      RJpsRel (idBelow hO.nextAddr) jps1 jpsO →
      env1.lookup? cur = some (.ptr g) →
      ImmsOK imms env1 →
      BoxesOK boxes env1 →
      OmniEval prog env1 jps1 h1 c Q →
      OmniEval prog envO jpsO hO kDrop (Lift n₀ (idBelow hO.nextAddr) Q)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hD, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [dropLocalChain] at hD
  | fuel + 1, cur, len, g, h1, elems, imms, boxes, c, kDrop, env1, envO, jps1, jpsO, D₀, Q,
      hD, hgGe, G, hAll, hLen, hEnv, hUnused, hJ, hCur, hImms, hBoxes, hEv => by
    cases c with
    | letLit d ty lit rest =>
      simp only [dropLocalChain] at hD
      cases hdc : (d == cur) with
      | true => rw [hdc] at hD; simp at hD
      | false =>
        rw [hdc] at hD; simp only [Bool.false_eq_true, ↓reduceIte] at hD
        cases hRest : dropLocalChain cur len fuel
            (bindLitImms imms d ty lit) (eraseBoxes boxes d) rest with
        | none => rw [hRest] at hD; cases hD
        | some rest' =>
          rw [hRest] at hD
          injection hD with hDEq; subst hDEq
          have hne : d ≠ cur := beq_eq_false_iff_ne.mp hdc
          cases hEv with
          | letLit hk =>
            have hEnv' := envRel_bind d (valRel_refl_nonptr (evalLit_ne_ptr lit)) hEnv
            rw [filter_cons_ne hne] at hEnv'
            refine .letLit (dropLocalChain_sound_aux hX hS hNoPush hNoFset fuel hRest hgGe G
              hAll hLen hEnv' (fun x hx => ?_) hJ
              (by rw [lookup_bind_ne _ _ (Ne.symm hne)]; exact hCur)
              (immsOK_bindLit hImms d ty lit)
              (boxesOK_erase hBoxes d (evalLit lit))
              hk)
            obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
            have hu := hUnused x hx1
            have hdx : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm (bne_iff_ne.mp hx2))
            simp only [Code.usesVar, hdx] at hu
            exact hu
    | letOp d ty op args rest =>
      simp only [dropLocalChain] at hD
      cases hg : (d == cur || args.contains cur || opReadsHeapCell op) with
      | true => rw [hg] at hD; simp at hD
      | false =>
        rw [hg] at hD; simp only [Bool.false_eq_true, ↓reduceIte] at hD
        cases hRest : dropLocalChain cur len fuel
            (eraseImms imms d) (bindOpBoxes boxes d ty op args) rest with
        | none => rw [hRest] at hD; cases hD
        | some rest' =>
          rw [hRest] at hD
          injection hD with hDEq; subst hDEq
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hg
          cases hEv with
          | letOp hm he hk =>
            have hargs : ∀ y ∈ args, y ∉ cur :: D₀ := fun y hy hm' => by
              rcases List.mem_cons.mp hm' with rfl | hD0
              · have := List.contains_iff_mem.mpr hy; rw [hg.1.2] at this; cases this
              · have := hUnused y hD0; simp [Code.usesVar, hy] at this
            obtain ⟨ws, hmO, hvs⟩ := mapM_rel hEnv hargs hm
            obtain ⟨w, heO, hvw⟩ := evalPrimOp_look (ghostHole_look G) hvs he
            have hEnv' := envRel_bind d hvw hEnv
            rw [filter_cons_ne hg.1.1] at hEnv'
            refine .letOp hmO heO (dropLocalChain_sound_aux hX hS hNoPush hNoFset fuel hRest
              hgGe G hAll hLen hEnv' (fun x hx => ?_) hJ
              (by rw [lookup_bind_ne _ _ (Ne.symm hg.1.1)]; exact hCur)
              (immsOK_erase hImms d _)
              (boxesOK_bindOp d ty hBoxes hm he)
              hk)
            obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
            have hu := hUnused x hx1
            have hdx : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm (bne_iff_ne.mp hx2))
            simp only [Code.usesVar, Bool.or_eq_false_iff, hdx] at hu
            exact hu.2
    | rcDec y cnt rest =>
      simp only [dropLocalChain] at hD
      cases hg : (y == cur && cnt == 1 && !rest.usesVar cur) with
      | false => rw [hg] at hD; simp at hD
      | true =>
        rw [hg] at hD
        simp only [↓reduceIte, Option.some.injEq] at hD
        subst hD
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hg
        rcases hg with ⟨⟨rfl, rfl⟩, hNotCur⟩
        cases hEv with
        | rcDec hl hd hk =>
          rw [hCur] at hl; injection hl with hv; subst hv
          unfold heapRcDec at hd
          have hpos : 0 < h1.cells.length := by
            cases hCells : h1.cells with
            | nil => have := G.2.2.1; simp [Heap.lookup?, hCells] at this
            | cons _ _ => simp
          obtain ⟨f', hf'⟩ : ∃ f', h1.cells.length = f' + 1 :=
            ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
          rw [hf'] at hd
          simp only [heapRcDecAux, G.2.2.1, Option.bind_eq_bind, Option.bind_some,
            Bool.false_eq_true, Nat.lt_irrefl, ↓reduceIte] at hd
          rw [heapRcDecList_allImm f' _ hAll] at hd
          simp only [Option.some.injEq] at hd
          subst hd
          exact omniEval_rename hX hk G.1 hEnv (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hD0
            · exact hNotCur
            · have := hUnused x hD0
              simp only [Code.usesVar, Bool.or_eq_false_iff] at this
              exact this.2) hJ
    | call d ty fn args rest =>
      cases ty with
      | scalar _ | unit => simp [dropLocalChain] at hD
      | obj =>
        by_cases hPush : fn = "lean_native_rt_array_push"
        · subst hPush
          cases args with
          | nil => simp [dropLocalChain] at hD
          | cons aArg r1 =>
            cases r1 with
            | nil => simp [dropLocalChain] at hD
            | cons boxArg r2 =>
              cases r2 with
              | cons _ _ => simp [dropLocalChain] at hD
              | nil =>
                simp only [dropLocalChain] at hD
                cases hg : (aArg != cur || d == cur || boxArg == cur ||
                    rest.usesVar cur || !(len < maxElems)) with
                | true => rw [hg] at hD; simp at hD
                | false =>
                  rw [hg] at hD; simp only [Bool.false_eq_true, ↓reduceIte] at hD
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
                    Bool.not_eq_false', decide_eq_true_eq] at hg
                  have haEq : aArg = cur := hg.1.1.1.1
                  subst haEq
                  cases hBox : lookupBoxList? boxes boxArg with
                  | none => rw [hBox] at hD; simp at hD
                  | some pBox =>
                    rw [hBox] at hD
                    obtain ⟨s, raw⟩ := pBox
                    obtain ⟨_, bv, _, hlBox⟩ := lookupBoxList?_ok hBoxes hBox
                    cases hEv with
                    | callInternal _ hf _ _ => rw [hNoPush] at hf; cases hf
                    | callExtern hm _ hx ihk =>
                      have hm1 : [aArg, boxArg].mapM env1.lookup? =
                          some [.ptr g, .imm (s.clamp bv).toNat] := by
                        simp [hCur, hlBox]
                      have hArgsEq := Option.some.inj (hm.symm.trans hm1)
                      subst hArgsEq
                      obtain ⟨⟨vPush, hPush1, hOut, hQ1⟩, _⟩ :=
                        hS.pushImm g elems (s.clamp bv).toNat _ _ G.2.2.1 hAll hx
                      have hAll' : AllImm (elems ++ [.imm (s.clamp bv).toNat]) := fun e he => by
                        rcases List.mem_append.mp he with h1 | h2
                        · exact hAll e h1
                        · simp only [List.mem_singleton] at h2; exact ⟨_, h2⟩
                      have hUnused' : ∀ x ∈ (aArg :: D₀).filter (· != d), rest.usesVar x = false := by
                        intro x hx
                        obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
                        have hdx : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm (bne_iff_ne.mp hx2))
                        rcases List.mem_cons.mp hx1 with rfl | hD0
                        · exact hg.1.2
                        · have hu := hUnused x hD0
                          simp only [Code.usesVar, Bool.or_eq_false_iff, hdx] at hu
                          exact hu.2
                      rcases hOut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · have hEnv' : EnvRel (idBelow hO.nextAddr)
                            (d :: (aArg :: D₀).filter (· != d))
                            (env1.bind d (.ptr g)) envO := by
                          intro x hx
                          have hxd : x ≠ d := fun e => by subst e; exact hx List.mem_cons_self
                          have hxOld : x ∉ aArg :: D₀ := fun hm' =>
                            hx (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hm', bne_iff_ne.mpr hxd⟩))
                          rw [lookup_bind_ne _ _ hxd]
                          exact hEnv x hxOld
                        exact dropLocalChain_sound_aux hX hS hNoPush hNoFset fuel hD hgGe
                          (ghostHole_writeSelf hgGe (Nat.le_refl 1) G.1 G.2.2.2.1 G.2.2.2.2.1 G.2.2.2.2.2)
                          hAll' (by simp [hLen])
                          hEnv' hUnused' hJ (by simp [lookup_bind])
                          (immsOK_erase hImms d (.ptr g))
                          (boxesOK_erase hBoxes d (.ptr g))
                          (ihk _ _ hQ1)
                      · have hEnv' : EnvRel (idBelow hO.nextAddr)
                            (d :: (aArg :: D₀).filter (· != d))
                            (env1.bind d (.ptr h1.nextAddr)) envO := by
                          intro x hx
                          have hxd : x ≠ d := fun e => by subst e; exact hx List.mem_cons_self
                          have hxOld : x ∉ aArg :: D₀ := fun hm' =>
                            hx (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hm', bne_iff_ne.mpr hxd⟩))
                          rw [lookup_bind_ne _ _ hxd]
                          exact hEnv x hxOld
                        exact dropLocalChain_sound_aux hX hS hNoPush hNoFset fuel hD
                          (Nat.le_of_lt (Nat.lt_of_le_of_lt hgGe G.2.2.2.1))
                          (ghostHole_relocate hgGe G) hAll' (by simp [hLen])
                          hEnv' hUnused' hJ (by simp [lookup_bind])
                          (immsOK_erase hImms d (.ptr h1.nextAddr))
                          (boxesOK_erase hBoxes d (.ptr h1.nextAddr))
                          (ihk _ _ hQ1)
        · by_cases hFset : fn = "lean_native_rt_array_fset"
          · subst hFset
            cases args with
            | nil => simp [dropLocalChain] at hD
            | cons aArg r1 =>
              cases r1 with
              | nil => simp [dropLocalChain] at hD
              | cons idxArg r2 =>
                cases r2 with
                | nil => simp [dropLocalChain] at hD
                | cons boxArg r3 =>
                  cases r3 with
                  | cons _ _ => simp [dropLocalChain] at hD
                  | nil =>
                    simp only [dropLocalChain] at hD
                    cases hg : (aArg != cur || d == cur || idxArg == cur ||
                        boxArg == cur || rest.usesVar cur) with
                    | true => rw [hg] at hD; simp at hD
                    | false =>
                      rw [hg] at hD; simp only [Bool.false_eq_true, ↓reduceIte] at hD
                      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hg
                      have haEq : aArg = cur := hg.1.1.1.1
                      subst haEq
                      cases hIdx : lookupImmList? imms idxArg with
                      | none => rw [hIdx] at hD; simp at hD
                      | some idx =>
                        cases hBox : lookupBoxList? boxes boxArg with
                        | none => rw [hIdx, hBox] at hD; simp at hD
                        | some pBox =>
                          rw [hIdx, hBox] at hD
                          obtain ⟨s, raw⟩ := pBox
                          by_cases hlt : idx < len
                          · simp only [hlt, ↓reduceIte] at hD
                            have hlIdx := lookupImmList?_ok hImms hIdx
                            obtain ⟨_, bv, _, hlBox⟩ := lookupBoxList?_ok hBoxes hBox
                            cases hEv with
                            | callInternal _ hf _ _ => rw [hNoFset] at hf; cases hf
                            | callExtern hm _ hx ihk =>
                              have hm1 : [aArg, idxArg, boxArg].mapM env1.lookup? =
                                  some [.ptr g, .imm idx, .imm (s.clamp bv).toNat] := by
                                simp [hCur, hlIdx, hlBox]
                              have hArgsEq := Option.some.inj (hm.symm.trans hm1)
                              subst hArgsEq
                              have hltE : idx < elems.length := hLen ▸ hlt
                              obtain ⟨oldVal, heOld⟩ := hAll (elems[idx]'hltE) (List.getElem_mem _)
                              have heOld? : elems[idx]? = some (.imm oldVal) := by
                                rw [List.getElem?_eq_getElem hltE, heOld]
                              obtain ⟨_, hQ1⟩ := hS.fsetExcl g elems idx oldVal
                                (s.clamp bv).toNat _ _ G.2.2.1 heOld? hx
                              have hAll' : AllImm (elems.set idx (.imm (s.clamp bv).toNat)) := fun e he => by
                                rcases List.mem_or_eq_of_mem_set he with h1 | rfl
                                · exact hAll e h1
                                · exact ⟨_, rfl⟩
                              have hEnv' : EnvRel (idBelow hO.nextAddr)
                                  (d :: (aArg :: D₀).filter (· != d))
                                  (env1.bind d (.ptr g)) envO := by
                                intro x hx
                                have hxd : x ≠ d := fun e => by subst e; exact hx List.mem_cons_self
                                have hxOld : x ∉ aArg :: D₀ := fun hm' =>
                                  hx (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hm', bne_iff_ne.mpr hxd⟩))
                                rw [lookup_bind_ne _ _ hxd]
                                exact hEnv x hxOld
                              refine dropLocalChain_sound_aux hX hS hNoPush hNoFset fuel hD hgGe
                                (ghostHole_writeSelf hgGe (Nat.le_refl 1) G.1 G.2.2.2.1 G.2.2.2.2.1 G.2.2.2.2.2)
                                hAll'
                                (by simp [hLen]) hEnv' (fun x hx => ?_) hJ
                                (by simp [lookup_bind])
                                (immsOK_erase hImms d (.ptr g))
                                (boxesOK_erase hBoxes d (.ptr g))
                                (ihk _ _ hQ1)
                              obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
                              have hdx : (d == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm (bne_iff_ne.mp hx2))
                              rcases List.mem_cons.mp hx1 with rfl | hD0
                              · exact hg.2
                              · have hu := hUnused x hD0
                                simp only [Code.usesVar, Bool.or_eq_false_iff, hdx] at hu
                                exact hu.2
                          · simp only [hlt, ↓reduceIte] at hD; cases hD
          · unfold dropLocalChain at hD
            split at hD <;> simp_all
    | _ => simp [dropLocalChain] at hD

theorem dropLocalChain_sound {n₀ : Nat} {prog : ProgEnv}
    (hX : ExtRename n₀ prog)
    (hS : ArrayShimSpec prog.extCall)
    (hNoPush : prog.decls.find? (·.name == "lean_native_rt_array_push") = none)
    (hNoFset : prog.decls.find? (·.name == "lean_native_rt_array_fset") = none)
    {hO : Heap}
    (S : HeapRel n₀ (idBelow hO.nextAddr) hO hO) :
    ∀ (fuel : Nat) {cur : VarId} {len : Nat} {elems : List Val}
      {imms : List (VarId × Nat)} {boxes : List (VarId × ScalarTy × VarId)}
      {c kDrop : Code} {env1 envO : VarEnv} {jps1 jpsO : JPEnv} {D₀ : List VarId}
      {Q : Val → Heap → Prop},
      dropLocalChain cur len fuel imms boxes c = some kDrop →
      AllImm elems →
      elems.length = len →
      EnvRel (idBelow hO.nextAddr) (cur :: D₀) env1 envO →
      (∀ x ∈ D₀, c.usesVar x = false) →
      RJpsRel (idBelow hO.nextAddr) jps1 jpsO →
      env1.lookup? cur = some (.ptr hO.nextAddr) →
      ImmsOK imms env1 →
      BoxesOK boxes env1 →
      OmniEval prog env1 jps1 (freshArr hO elems) c Q →
      OmniEval prog envO jpsO hO kDrop (Lift n₀ (idBelow hO.nextAddr) Q) := by
  intro fuel cur len elems imms boxes c kDrop env1 envO jps1 jpsO D₀ Q
    hD hAll hLen hEnv hUnused hJ hCur hImms hBoxes hEv
  exact dropLocalChain_sound_aux hX hS hNoPush hNoFset fuel hD (Nat.le_refl _)
    (ghostHole_init (freshArr_ghostRel S elems) S)
    hAll hLen hEnv hUnused hJ hCur hImms hBoxes hEv

/-! ## Main Simulation Theorem (`rewrite_sim`) -/

mutual
def AJPRel (ρ : AMap) : JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO =>
    i = i' ∧ ps = ps' ∧ EnvRel ρ [] capR capO ∧
    AJpsRel ρ cjR cjO ∧
    ∃ uJ, uJ.arrays = [] ∧
      ImmsOK uJ.imms capR ∧ BoxesOK uJ.boxes capR ∧ FwdOK uJ.forwardedImms capR ∧
      (∀ y ∈ ps.map (·.id), ArrEnvNoVar uJ y) ∧
      bO = rewrite uJ bR

def AJpsRel (ρ : AMap) : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => AJPRel ρ a b ∧ AJpsRel ρ r s
  | _, _ => False
end

mutual
theorem ajpRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {a b : JPEntry}, AJPRel ρ a b → AJPRel ρ' a b
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [AJPRel] at h ⊢
    obtain ⟨h1, h2, hE, hJ, hU⟩ := h
    exact ⟨h1, h2, envRel_mono he (fun _ hm => hm) hE, ajpsRel_mono he hJ, hU⟩

theorem ajpsRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {l1 l2 : List JPEntry}, AJpsRel ρ l1 l2 → AJpsRel ρ' l1 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨ajpRel_mono he h.1, ajpsRel_mono he h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

mutual
theorem ajpRel_self_rjp {N : Nat} {ρ : AMap} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {a b : JPEntry}, AJPRel ρ a b → RJPRel (idBelow N) b b
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [AJPRel] at h
    obtain ⟨_, _, hE, hJ, _⟩ := h
    exact ⟨rfl, rfl, rfl, ajpsRel_self_rjp hb hJ, [], envRel_bound_self hb hE,
      fun _ hx => absurd hx List.not_mem_nil⟩

theorem ajpsRel_self_rjp {N : Nat} {ρ : AMap} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {l1 l2 : List JPEntry}, AJpsRel ρ l1 l2 → RJpsRel (idBelow N) l2 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨ajpRel_self_rjp hb h.1, ajpsRel_self_rjp hb h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

theorem ajpRel_id {ρ : AMap} : ∀ {a b : JPEntry}, AJPRel ρ a b → a.id = b.id
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by simp only [AJPRel] at h; simp [JPEntry.id, h.1]

theorem ajpsRel_filter {ρ : AMap} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry}, AJpsRel ρ l1 l2 →
      AJpsRel ρ (l1.filter (fun e => e.id != id)) (l2.filter (fun e => e.id != id))
  | [], [], _ => trivial
  | a :: r, b :: s, h => by
    have hid := ajpRel_id h.1
    simp only [List.filter_cons, hid]
    split
    · exact ⟨h.1, ajpsRel_filter id h.2⟩
    · exact ajpsRel_filter id h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem ajpsRel_find {ρ : AMap} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry} {e1 : JPEntry}, AJpsRel ρ l1 l2 →
      l1.find? (fun e => e.id == id) = some e1 →
      ∃ e2, l2.find? (fun e => e.id == id) = some e2 ∧ AJPRel ρ e1 e2
  | [], _, _, _, h => by simp at h
  | a :: r, b :: s, e1, hR, h => by
    have hid := ajpRel_id hR.1
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← hid]
    split at h
    · cases h; exact ⟨b, rfl, hR.1⟩
    · exact ajpsRel_find id hR.2 h
  | _ :: _, [], _, hR, _ => hR.elim

theorem samePat_rewriteAlt (u : ArrEnv) : ∀ a : Alt Code, SamePat a (rewriteAlt u a)
  | .ctorAlt _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | .litAlt _ _ => rfl

theorem altsRel_rewriteAlts (u : ArrEnv) :
    ∀ alts : List (Alt Code), AltsRel (fun a a' => a' = rewriteAlt u a) alts (rewriteAlts u alts)
  | [] => trivial
  | a :: rest => ⟨samePat_rewriteAlt u a, rfl, altsRel_rewriteAlts u rest⟩

theorem envRel_nil_bind {ρ : AMap} {envR envO : VarEnv} (dst : VarId) {v w : Val}
    (hv : ValRel ρ v w) (hE : EnvRel ρ [] envR envO) :
    EnvRel ρ [] (envR.bind dst v) (envO.bind dst w) :=
  envRel_bind dst hv hE

theorem immsOK_rel {ρ : AMap} {imms : List (VarId × Nat)} {envR envO : VarEnv}
    (hE : EnvRel ρ [] envR envO) (hI : ImmsOK imms envR) : ImmsOK imms envO := by
  intro x n hm
  obtain ⟨w, hlw, hvw⟩ := envRel_lookup hE List.not_mem_nil (hI x n hm)
  simp only [ValRel] at hvw; subst hvw; exact hlw

theorem boxesOK_rel {ρ : AMap} {boxes : List (VarId × ScalarTy × VarId)} {envR envO : VarEnv}
    (hE : EnvRel ρ [] envR envO) (hB : BoxesOK boxes envR) : BoxesOK boxes envO := by
  intro b s src hm
  obtain ⟨hsb, bv, hsrc, hb⟩ := hB b s src hm
  obtain ⟨w1, hlw1, hvw1⟩ := envRel_lookup hE List.not_mem_nil hsrc
  obtain ⟨w2, hlw2, hvw2⟩ := envRel_lookup hE List.not_mem_nil hb
  simp only [ValRel] at hvw1 hvw2; subst hvw1; subst hvw2
  exact ⟨hsb, bv, hlw1, hlw2⟩

private theorem sim_callExtern_clear {n₀ : Nat} {progO : ProgEnv}
    (hX : ExtRename n₀ progO)
    {envR envO : VarEnv} {jpsR jpsO : JPEnv} {hR hO : Heap} {ρ : AMap}
    {dst : VarId} {ty : LNIRType} {fn : String} {args : List VarId}
    {argVals ws : List Val} {k : Code} {Q Qmid : Val → Heap → Prop}
    {u : ArrEnv}
    (H : HeapRel n₀ ρ hR hO) (hE : EnvRel ρ [] envR envO)
    (hF : ArrFacts u envR hR) (hJ : AJpsRel ρ jpsR jpsO)
    (hm' : args.mapM envO.lookup? = some ws)
    (hvs : ValsRel ρ argVals ws)
    (hfO : progO.decls.find? (·.name == fn) = none)
    (hxO : progO.extCall fn argVals hR Qmid)
    (ihk : ∀ v h', Qmid v h' →
      ∀ (u : ArrEnv) (ρ : AMap) (envO : VarEnv) (jpsO : JPEnv) (hO : Heap),
        HeapRel n₀ ρ h' hO → EnvRel ρ [] (envR.bind dst v) envO →
        ArrFacts u (envR.bind dst v) h' → AJpsRel ρ jpsR jpsO →
        OmniEval progO envO jpsO hO (rewrite u k) (Lift n₀ ρ Q)) :
    OmniEval progO envO jpsO hO (.call dst ty fn args (rewrite (u.erase dst).clearArrays k))
      (Lift n₀ ρ Q) := by
  refine .callExtern hm' hfO (hX fn argVals ws hR hO ρ Qmid hxO H hvs) ?_
  rintro w hMidO ⟨ρ', hext, v, hMidR, hq, hv, H'⟩
  exact OmniEval.mono
    (ihk v hMidR hq (u.erase dst).clearArrays ρ' (envO.bind dst w) jpsO hMidO H'
      (envRel_nil_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
      (arrFacts_clearArrays (arrFacts_erase_bind hF dst v))
      (ajpsRel_mono hext hJ))
    (fun _ _ hL => lift_mono hext hL)

private theorem sim_callExtern_pureQuery {n₀ : Nat} {progO : ProgEnv}
    (hX : ExtRename n₀ progO) (hSO : ArrayShimSpec progO.extCall)
    {envR envO : VarEnv} {jpsR jpsO : JPEnv} {hR hO : Heap} {ρ : AMap}
    {dst : VarId} {ty : LNIRType} {fn : String} {args : List VarId}
    {argVals ws : List Val} {k : Code} {Q Qmid : Val → Heap → Prop}
    {u : ArrEnv}
    (hPureFn : fn = "lean_native_rt_array_fget_borrowed" ∨
      fn = "lean_native_rt_array_size" ∨ fn = "lean_native_rt_array_get_size")
    (H : HeapRel n₀ ρ hR hO) (hE : EnvRel ρ [] envR envO)
    (hF : ArrFacts u envR hR) (hJ : AJpsRel ρ jpsR jpsO)
    (hm' : args.mapM envO.lookup? = some ws)
    (hvs : ValsRel ρ argVals ws)
    (hfO : progO.decls.find? (·.name == fn) = none)
    (hxO : progO.extCall fn argVals hR Qmid)
    (ihk : ∀ v h', Qmid v h' →
      ∀ (u : ArrEnv) (ρ : AMap) (envO : VarEnv) (jpsO : JPEnv) (hO : Heap),
        HeapRel n₀ ρ h' hO → EnvRel ρ [] (envR.bind dst v) envO →
        ArrFacts u (envR.bind dst v) h' → AJpsRel ρ jpsR jpsO →
        OmniEval progO envO jpsO hO (rewrite u k) (Lift n₀ ρ Q)) :
    OmniEval progO envO jpsO hO (.call dst ty fn args (rewrite (u.erase dst) k))
      (Lift n₀ ρ Q) := by
  have hxP := hSO.pureQuery fn argVals hR Qmid hPureFn hxO
  refine .callExtern hm' hfO (hX fn argVals ws hR hO ρ _ hxP H hvs) ?_
  rintro w hMidO ⟨ρ', hext, v, _, ⟨hq, rfl⟩, hv, H'⟩
  exact OmniEval.mono
    (ihk v _ hq (u.erase dst) ρ' (envO.bind dst w) jpsO hMidO H'
      (envRel_nil_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
      (arrFacts_erase_bind hF dst v)
      (ajpsRel_mono hext hJ))
    (fun _ _ hL => lift_mono hext hL)

theorem rewrite_sim {n₀ : Nat} {progR progO : ProgEnv}
    (hClear : shimsClear progR.decls = true)
    (hDecls : progO.decls = progR.decls.map (runDecl true))
    (hExtEq : progO.extCall = progR.extCall)
    (hX : ExtRename n₀ progO)
    (hS : ArrayShimSpec progR.extCall)
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval progR envR jpsR hR c Q) :
    ∀ (u : ArrEnv) (ρ : AMap) (envO : VarEnv) (jpsO : JPEnv) (hO : Heap),
      HeapRel n₀ ρ hR hO →
      EnvRel ρ [] envR envO →
      ArrFacts u envR hR →
      AJpsRel ρ jpsR jpsO →
      OmniEval progO envO jpsO hO (rewrite u c) (Lift n₀ ρ Q) := by
  have hSO : ArrayShimSpec progO.extCall := hExtEq ▸ hS
  have hNoPushO : progO.decls.find? (·.name == "lean_native_rt_array_push") = none := by
    rw [hDecls]
    exact find_decls_map_none true (shimsClear_find_none hClear (by simp [arraySyms]))
  have hNoFsetO : progO.decls.find? (·.name == "lean_native_rt_array_fset") = none := by
    rw [hDecls]
    exact find_decls_map_none true (shimsClear_find_none hClear (by simp [arraySyms]))
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    intro u ρ envO jpsO hO H hE _ _
    simp only [rewrite]
    obtain ⟨w, hlw, hv⟩ := envRel_lookup hE List.not_mem_nil hl
    exact .ret hlw ((valWellFormed_rel H hv).trans hw) ⟨ρ, aext_refl ρ, v, h, hq, hv, H⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro u ρ envO jpsO hO H hE hF hJ
    simp only [rewrite]
    exact .letLit (ih (stepLit u dst ty lit) ρ _ jpsO hO H
      (envRel_nil_bind dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE)
      (arrFacts_stepLit hF dst ty lit) hJ)
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    intro u ρ envO jpsO hO H hE hF hJ
    simp only [rewrite]
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    obtain ⟨w, he', hv⟩ := evalPrimOp_rel H hvs he
    exact .letOp hm' he' (ih (stepOp u dst ty op args) ρ _ jpsO hO H
      (envRel_nil_bind dst hv hE) (arrFacts_stepOp hF hm he) hJ)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hs ha _ ih =>
    intro u ρ envO jpsO hO H hE hF hJ
    simp only [rewrite]
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    have hs' := scalars_rel hE (fun _ _ => List.not_mem_nil) hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapAlloc_rel' H hvs ha
    exact .alloc hm' hs' ha' (OmniEval.mono
      (ih (u.erase dst) ρ' _ jpsO hO' H'
        (envRel_nil_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
        (arrFacts_alloc hF ha) (ajpsRel_mono hext hJ))
      (fun _ _ hq => lift_mono hext hq))
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hs ha _ ih =>
    intro u ρ envO jpsO hO H hE hF hJ
    simp only [rewrite]
    obtain ⟨sw, hsl', hsv⟩ := envRel_lookup hE List.not_mem_nil hsl
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    have hs' := scalars_rel hE (fun _ _ => List.not_mem_nil) hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapReuse_rel H hsv hvs ha
    exact .reuse hsl' hm' hs' ha' (OmniEval.mono
      (ih (u.erase dst).clearArrays ρ' _ jpsO hO' H'
        (envRel_nil_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
        (arrFacts_clearArrays (arrFacts_erase_bind hF dst v)) (ajpsRel_mono hext hJ))
      (fun _ _ hq => lift_mono hext hq))
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    intro u ρ envO jpsO hO H hE hF hJ
    simp only [rewrite]
    by_cases hFwd : u.forwardedImms.contains src = true
    · simp only [hFwd, ↓reduceIte]
      obtain ⟨mImm, hlImm⟩ := hF.fwd src (List.contains_iff_mem.mp hFwd)
      rw [hlImm] at hl; injection hl with hvEq; subst hvEq
      have hhEq : h' = h := by
        unfold heapRcInc at hi
        by_cases hn0 : (n == 0) = true <;> simp [hn0, valWellFormed] at hi <;> exact hi.symm
      subst hhEq
      exact ih u ρ envO jpsO hO H hE hF hJ
    · simp only [hFwd, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w, hl', hv⟩ := envRel_lookup hE List.not_mem_nil hl
      obtain ⟨hO', hi', H'⟩ := heapRcInc_rel H hv hi
      exact .rcInc hl' hi' (ih u.demoteExclusive ρ envO jpsO hO' H' hE
        (arrFacts_rcInc_demote hF hi) hJ)
  | @rcDec env jps h h' src v n k Q hl hi _ ih =>
    intro u ρ envO jpsO hO H hE hF hJ
    simp only [rewrite]
    by_cases hFwd : u.forwardedImms.contains src = true
    · simp only [hFwd, ↓reduceIte]
      obtain ⟨mImm, hlImm⟩ := hF.fwd src (List.contains_iff_mem.mp hFwd)
      rw [hlImm] at hl; injection hl with hvEq; subst hvEq
      have hhEq : h' = h := by
        cases n with
        | zero => simp [heapRcDec, heapRcDecAux, valWellFormed] at hi; exact hi.symm
        | succ n' => simp [heapRcDec, heapRcDecAux] at hi; exact hi.symm
      subst hhEq
      exact ih u ρ envO jpsO hO H hE hF hJ
    · simp only [hFwd, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w, hl', hv⟩ := envRel_lookup hE List.not_mem_nil hl
      obtain ⟨hO', hi', H'⟩ := heapRcDec_rel H hv hi
      exact .rcDec hl' hi' (ih u.clearArrays ρ envO jpsO hO' H' hE
        (arrFacts_clearArrays hF) hJ)
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro u ρ envO jpsO hO H hE hF hJ
    simp only [rewrite]
    obtain ⟨sw, hl', hsv⟩ := envRel_lookup hE List.not_mem_nil hl
    obtain ⟨envO', br', hmc', hor⟩ := matchCases_look (dO := rewriteOpt u default?) H.look hE hsv
      (fun a a' => a' = rewriteAlt u a)
      (fun c c' => c' = rewrite u c)
      (altsRel_rewriteAlts u alts)
      (fun c hc => ⟨rewrite u c, by rw [hc]; rfl, rfl⟩)
      hmc
    rcases hor with ⟨a, a', _, rfl, rfl, rfl, hE', hSame⟩ | ⟨rfl, hE', rfl⟩
    · have hEnil : EnvRel ρ [] env' envO' := hE'
      cases a with
      | litAlt lit body =>
        dsimp only [rewriteAlt, altBody, altBinders] at hSame ⊢
        have hF' : ArrFacts u env' h := arrFacts_erase_unchanged [] hF (fun x _ => hSame x List.not_mem_nil)
        exact .cases hl' hmc' (ih u ρ envO' jpsO hO H hEnil hF' hJ)
      | ctorAlt tag ob sb body =>
        dsimp only [rewriteAlt, altBody, altBinders] at hSame ⊢
        exact .cases hl' hmc' (ih ((ob ++ sb.map Prod.fst).foldl ArrEnv.erase u) ρ envO' jpsO hO
          H hEnil (arrFacts_erase_unchanged (ob ++ sb.map Prod.fst) hF hSame) hJ)
    · exact .cases hl' hmc' (ih u ρ envO' jpsO hO H hE' hF hJ)
  | @jp env jps h id params body k Q _ ih =>
    intro u ρ envO jpsO hO H hE hF hJ
    simp only [rewrite]
    let uBody := (params.foldl (fun acc p => acc.erase p.id) u).clearArrays
    have hFoldEq : params.foldl (fun acc p => acc.erase p.id) u =
        (params.map (·.id)).foldl ArrEnv.erase u := by rw [List.foldl_map]
    obtain ⟨hF0, hNo0⟩ := foldl_erase_facts_noVar (params.map (·.id)) hF
    have hFBody : ArrFacts uBody env h := by
      show ArrFacts (params.foldl (fun acc p => acc.erase p.id) u).clearArrays env h
      rw [hFoldEq]; exact arrFacts_clearArrays hF0
    have hNoBody : ∀ y ∈ params.map (·.id), ArrEnvNoVar uBody y := by
      intro y hy
      show ArrEnvNoVar (params.foldl (fun acc p => acc.erase p.id) u).clearArrays y
      rw [hFoldEq]
      have h0 := hNo0 y hy
      exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun _ hm => absurd hm List.not_mem_nil⟩
    refine .jp (ih u ρ envO _ hO H hE hF
      ⟨⟨rfl, rfl, hE, hJ, uBody, rfl, hFBody.imms, hFBody.boxes, hFBody.fwd, hNoBody, rfl⟩,
        ajpsRel_filter id hJ⟩)
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro u ρ envO jpsO hO H hE _ hJ
    simp only [rewrite]
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    obtain ⟨⟨i', ps', capO, cjO, bO⟩, hf', hrel⟩ := ajpsRel_find id hJ hf
    simp only [AJPRel] at hrel
    obtain ⟨rfl, rfl, hEc, hJc, uJ, hNoArr, hImmsJ, hBoxesJ, hFwdJ, hNoVarJ, rfl⟩ := hrel
    obtain ⟨envO', hb', hE'⟩ := bindParamList_rel hvs hEc hb
    have hFJ : ArrFacts uJ env' h := by
      refine ⟨fun x n hmI => ?_, fun b s src hmB => ?_, fun x hmF => ?_,
        fun info hmA => by rw [hNoArr] at hmA; exact absurd hmA List.not_mem_nil⟩
      · have hx : x ∉ params.map (·.id) := fun hx => (hNoVarJ x hx).1 n hmI
        rw [bindParamList_lookup_ne hx hb]; exact hImmsJ x n hmI
      · have hbNot : b ∉ params.map (·.id) := fun hx => (hNoVarJ b hx).2.1 s src hmB
        have hsNot : src ∉ params.map (·.id) := fun hx => (hNoVarJ src hx).2.2.1 b s hmB
        obtain ⟨hsb, bv, h1, h2⟩ := hBoxesJ b s src hmB
        exact ⟨hsb, bv,
          by rw [bindParamList_lookup_ne hsNot hb]; exact h1,
          by rw [bindParamList_lookup_ne hbNot hb]; exact h2⟩
      · have hx : x ∉ params.map (·.id) := fun hx => (hNoVarJ x hx).2.2.2.1 hmF
        rw [bindParamList_lookup_ne hx hb]; exact hFwdJ x hmF
    exact .jmp hm' hf' hb' (ih uJ ρ envO' _ hO H hE' hFJ
      ⟨⟨rfl, rfl, hEc, hJc, uJ, hNoArr, hImmsJ, hBoxesJ, hFwdJ, hNoVarJ, rfl⟩,
        ajpsRel_filter id hJc⟩)
  | @guardTrue env jps h cond fast slow Q hg _ ih =>
    intro u ρ envO jpsO hO H hE hF hJ
    simp only [rewrite]
    exact .guardTrue ((evalGuard_rel H hE cond (fun _ _ => List.not_mem_nil)).trans hg)
      (ih u ρ envO jpsO hO H hE hF hJ)
  | @guardFalse env jps h cond fast slow Q hg _ ih =>
    intro u ρ envO jpsO hO H hE hF hJ
    simp only [rewrite]
    exact .guardFalse ((evalGuard_rel H hE cond (fun _ _ => List.not_mem_nil)).trans hg)
      (ih u ρ envO jpsO hO H hE hF hJ)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    intro u ρ envO jpsO hO H hE hF hJ
    have hNotSym : ∀ s ∈ arraySyms, (fn == s) = false := fun s hs => by
      cases hEq : fn == s
      · rfl
      · have hfnEq := beq_iff_eq.mp hEq
        rw [← hfnEq] at hs
        rw [shimsClear_find_none hClear hs] at hf
        cases hf
    have h1 := hNotSym "lean_native_rt_array_fget_borrowed" (by simp [arraySyms])
    have h2 := hNotSym "lean_native_rt_array_fget" (by simp [arraySyms])
    have h3 := hNotSym "lean_native_rt_array_size" (by simp [arraySyms])
    have h4 := hNotSym "lean_native_rt_array_get_size" (by simp [arraySyms])
    have h5 := hNotSym "lean_native_rt_mk_empty_array_with_capacity" (by simp [arraySyms])
    have h6 := hNotSym "lean_native_rt_mk_array" (by simp [arraySyms])
    have h7 := hNotSym "lean_native_rt_array_push" (by simp [arraySyms])
    have h8 := hNotSym "lean_native_rt_array_fset" (by simp [arraySyms])
    simp only [rewrite, classifyCall, h1, h2, h3, h4, h5, h6, h7, h8, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    have hfO : progO.decls.find? (·.name == fn) = some (runDecl true d) := by
      rw [hDecls]; exact find_decls_map true hf
    obtain ⟨cO, hb', hEc⟩ := bindParamList_rel hvs (envRel_nil ρ) hb
    refine .callInternal hm' hfO (by simpa [runDecl] using hb')
      (ihb {} ρ cO [] hO H hEc (arrFacts_empty _ _) trivial) ?_
    rintro w hMidO ⟨ρ', hext, v, hMidR, hq, hv, H'⟩
    exact OmniEval.mono
      (ihk v hMidR hq (u.erase dst).clearArrays ρ' (envO.bind dst w) jpsO hMidO H'
        (envRel_nil_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
        (arrFacts_clearArrays (arrFacts_erase_bind hF dst v))
        (ajpsRel_mono hext hJ))
      (fun _ _ hL => lift_mono hext hL)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    intro u ρ envO jpsO hO H hE hF hJ
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun _ _ => List.not_mem_nil) hm
    have hfO : progO.decls.find? (·.name == fn) = none := by
      rw [hDecls]; exact find_decls_map_none true hf
    have hxO : progO.extCall fn argVals h Qmid := hExtEq ▸ hx
    simp only [rewrite, classifyCall]
    by_cases hFget : (fn == "lean_native_rt_array_fget_borrowed" ||
        fn == "lean_native_rt_array_fget") = true
    · simp only [hFget, ↓reduceIte]
      have hFgetOr : fn = "lean_native_rt_array_fget_borrowed" ∨
          fn = "lean_native_rt_array_fget" := by
        simpa [Bool.or_eq_true, beq_iff_eq] using hFget
      cases ty with
      | scalar _ | unit => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
      | obj =>
        cases args with
        | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
        | cons arr r1 =>
          cases r1 with
          | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
          | cons idxVar r2 =>
            cases r2 with
            | cons _ _ => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
            | nil =>
              cases hIdx : u.lookupImm? idxVar with
              | none =>
                simp only [hIdx]
                by_cases hB : (fn == "lean_native_rt_array_fget_borrowed") = true
                · simp only [hB, ↓reduceIte]
                  exact sim_callExtern_pureQuery hX hSO (Or.inl (beq_iff_eq.mp hB))
                    H hE hF hJ hm' hvs hfO hxO ihk
                · simp only [hB, Bool.false_eq_true, ↓reduceIte]
                  exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
              | some idx =>
                simp only [hIdx]
                cases hSlot : u.lookupSlot? arr idx with
                | none =>
                  by_cases hB : (fn == "lean_native_rt_array_fget_borrowed") = true
                  · simp only [hB, ↓reduceIte]
                    exact sim_callExtern_pureQuery hX hSO (Or.inl (beq_iff_eq.mp hB))
                      H hE hF hJ hm' hvs hfO hxO ihk
                  · simp only [hB, Bool.false_eq_true, ↓reduceIte]
                    exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                | some pSlot =>
                  obtain ⟨s, rawVar⟩ := pSlot
                  have hlIdx := lookupImmList?_ok hF.imms hIdx
                  obtain ⟨a, rc, elems, _, bv, hlArr, hlH, hsb, hlRaw, hRep⟩ :=
                    lookupSlot?_ok hF hSlot
                  obtain ⟨helem, heBox⟩ := slotRepOK_read hsb hO hRep
                  have hArgsEq : argVals = [.ptr a, .imm idx] := by
                    simp only [List.mapM_cons, hlArr, hlIdx, List.mapM_nil,
                      Option.pure_def, Option.bind_eq_bind, Option.bind_some,
                      Option.some.injEq] at hm
                    exact hm.symm
                  subst hArgsEq
                  have hQmid := hS.fgetImm fn a rc elems idx (s.clamp bv).toNat h Qmid
                    hFgetOr hlH helem hx
                  obtain ⟨wRaw, hlRawO, hvRaw⟩ := envRel_lookup hE List.not_mem_nil hlRaw
                  simp only [ValRel] at hvRaw; subst hvRaw
                  have hmBox : [rawVar].mapM envO.lookup? = some [.word s bv] := by
                    simp [hlRawO]
                  exact .letOp hmBox heBox
                    (ihk (.imm (s.clamp bv).toNat) h hQmid (stepForwardedBox u dst s rawVar)
                      ρ (envO.bind dst (.imm (s.clamp bv).toNat)) jpsO hO H
                      (envRel_nil_bind dst rfl hE)
                      (arrFacts_stepForwardedBox hF hsb hlRaw) hJ)
    · simp only [hFget, Bool.false_eq_true, ↓reduceIte]
      by_cases hSize : (fn == "lean_native_rt_array_size") = true
      · simp only [hSize, ↓reduceIte]
        have hfnEq := beq_iff_eq.mp hSize
        cases ty with
        | obj | unit => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
        | scalar sTy =>
          cases sTy with
          | i1 | i8 | i16 | i32 | i64 =>
            exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
          | usize =>
            cases args with
            | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
            | cons arr r1 =>
              cases r1 with
              | cons _ _ => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
              | nil =>
                cases hLen : u.lookupLen? arr with
                | none =>
                  simp only [hLen]
                  exact sim_callExtern_pureQuery hX hSO (Or.inr (Or.inl hfnEq))
                    H hE hF hJ hm' hvs hfO hxO ihk
                | some len =>
                  simp only [hLen]
                  obtain ⟨a, rc, elems, _, hlArr, hlH, hLenEq, hLeMax⟩ := lookupLen?_ok hF hLen
                  have hArgsEq : argVals = [.ptr a] := by
                    simp only [List.mapM_cons, hlArr, List.mapM_nil, Option.pure_def,
                      Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
                    exact hm.symm
                  subst hArgsEq
                  subst hfnEq
                  have hLt63 : elems.length < 2 ^ 63 := by
                    unfold maxElems at hLeMax; omega
                  have hQmid := hS.arraySize a rc elems h Qmid hlH hLt63 hx
                  rw [hLenEq] at hQmid
                  have hLitEq : evalLit (.word .usize (BitVec.ofNat 64 len)) =
                      .word .usize (BitVec.ofNat 64 len) := by
                    show Val.word .usize (ScalarTy.usize.clamp (BitVec.ofNat 64 len)) = _
                    congr 1
                    exact AiPccJoinProofs.i64_clamp _
                  refine .letLit ?_
                  rw [hLitEq]
                  exact ihk (.word .usize (BitVec.ofNat 64 len)) h hQmid (u.erase dst) ρ
                    (envO.bind dst (.word .usize (BitVec.ofNat 64 len))) jpsO hO H
                    (envRel_nil_bind dst rfl hE)
                    (arrFacts_erase_bind hF dst _) hJ
      · simp only [hSize, Bool.false_eq_true, ↓reduceIte]
        by_cases hGetSize : (fn == "lean_native_rt_array_get_size") = true
        · simp only [hGetSize, ↓reduceIte]
          have hfnEq := beq_iff_eq.mp hGetSize
          cases ty with
          | scalar _ | unit => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
          | obj =>
            cases args with
            | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
            | cons arr r1 =>
              cases r1 with
              | cons _ _ => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
              | nil =>
                cases hLen : u.lookupLen? arr with
                | none =>
                  simp only [hLen]
                  exact sim_callExtern_pureQuery hX hSO (Or.inr (Or.inr hfnEq))
                    H hE hF hJ hm' hvs hfO hxO ihk
                | some len =>
                  simp only [hLen]
                  obtain ⟨a, rc, elems, _, hlArr, hlH, hLenEq, hLeMax⟩ := lookupLen?_ok hF hLen
                  have hArgsEq : argVals = [.ptr a] := by
                    simp only [List.mapM_cons, hlArr, List.mapM_nil, Option.pure_def,
                      Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
                    exact hm.symm
                  subst hArgsEq
                  subst hfnEq
                  have hLt63 : elems.length < 2 ^ 63 := by
                    unfold maxElems at hLeMax; omega
                  have hQmid := hS.arrayGetSize a rc elems h Qmid hlH hLt63 hx
                  rw [hLenEq] at hQmid
                  exact .letLit (lit := .imm len)
                    (ihk (.imm len) h hQmid (stepForwardedImm u dst len) ρ
                      (envO.bind dst (.imm len)) jpsO hO H
                      (envRel_nil_bind dst rfl hE)
                      (arrFacts_stepForwardedImm hF dst len) hJ)
        · simp only [hGetSize, Bool.false_eq_true, ↓reduceIte]
          by_cases hMkEmpty : (fn == "lean_native_rt_mk_empty_array_with_capacity") = true
          · simp only [hMkEmpty, ↓reduceIte]
            have hfnEq := beq_iff_eq.mp hMkEmpty
            cases ty with
            | scalar _ | unit => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
            | obj =>
              cases args with
              | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
              | cons capVar r1 =>
                cases r1 with
                | cons _ _ => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                | nil =>
                  cases hCap : u.lookupImm? capVar with
                  | none =>
                    simp only [hCap]
                    exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                  | some cap =>
                    simp only [hCap]
                    have hlCap := lookupImmList?_ok hF.imms hCap
                    have hArgsEq : argVals = [.imm cap] := by
                      simp only [List.mapM_cons, hlCap, List.mapM_nil, Option.pure_def,
                        Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
                      exact hm.symm
                    subst hArgsEq
                    subst hfnEq
                    let uNext := (u.erase dst).bindArray
                      { id := dst, exclusive := true, len? := some 0, slots := [] }
                    have hFNext : ArrFacts uNext (env.bind dst (.ptr h.nextAddr)) (freshArr h []) := by
                      have hA := arrFacts_alloc (d := dst) hF (freshArr_eq_alloc h [] rfl)
                      refine ⟨hA.imms, hA.boxes, hA.fwd, fun info hmem => ?_⟩
                      simp only [uNext, ArrEnv.bindArray, List.mem_cons] at hmem
                      rcases hmem with rfl | hrest
                      · exact ⟨h.nextAddr, 1, [], false, by simp [lookup_bind], Nat.lt_succ_self _,
                          lookup_writeCell_pos h h.nextAddr _ (by simp), fun _ => ⟨rfl, rfl⟩,
                          fun l hl => by
                            injection hl with e; subst e
                            exact ⟨rfl, Nat.zero_le _, fun _ hm => absurd hm List.not_mem_nil⟩,
                          fun _ _ _ hs => absurd hs List.not_mem_nil⟩
                      · exact hA.arrays info (List.mem_filter.mp hrest).1
                    obtain ⟨hQ1, hxPost⟩ := hS.mkEmpty cap h Qmid hx
                    cases hDrop : dropLocalChain dst 0 searchFuel uNext.imms uNext.boxes (rewrite uNext k) with
                    | some kDrop =>
                      obtain ⟨ρ', w, hO1, haO, hext, hw, H1⟩ :=
                        heapAlloc_rel' H (objs := []) (objs' := []) trivial (freshArr_eq_alloc h [] rfl)
                      rw [freshArr_eq_alloc hO [] rfl] at haO
                      injection haO with hPair; cases hPair
                      have hEvK := ihk (.ptr h.nextAddr) (freshArr h []) hQ1 uNext ρ'
                        (envO.bind dst (.ptr hO.nextAddr)) jpsO (freshArr hO [])
                        H1 (envRel_nil_bind dst hw (envRel_mono hext (fun _ hm => hm) hE))
                        hFNext (ajpsRel_mono hext hJ)
                      have hbBound : ∀ a' b', ρ a' = some b' → b' < hO.nextAddr :=
                        fun a' b' h' => (H.bound a' b' h').2
                      have hfix : ∀ a' b', ρ a' = some b' → idBelow hO.nextAddr b' = some b' :=
                        fun a' b' h' => idBelow_of_lt (hbBound a' b' h')
                      have hSelf := heapRel_self H
                      have hEnvD : EnvRel (idBelow hO.nextAddr) [dst]
                          (envO.bind dst (.ptr hO.nextAddr)) envO := by
                        intro x hx
                        have hxd : x ≠ dst := fun e => hx (by simp [e])
                        rw [lookup_bind_ne _ _ hxd]
                        exact (envRel_self H hE) x List.not_mem_nil
                      have hImmsO := immsOK_rel (envRel_nil_bind dst hw
                        (envRel_mono hext (fun _ hm => hm) hE)) hFNext.imms
                      have hBoxesO := boxesOK_rel (envRel_nil_bind dst hw
                        (envRel_mono hext (fun _ hm => hm) hE)) hFNext.boxes
                      have hDropped := dropLocalChain_sound hX hSO hNoPushO hNoFsetO hSelf
                        searchFuel hDrop (fun _ he => absurd he List.not_mem_nil) rfl
                        hEnvD (fun _ hx => absurd hx List.not_mem_nil)
                        (ajpsRel_self_rjp hbBound hJ) (by simp [lookup_bind])
                        hImmsO hBoxesO
                        (OmniEval.mono hEvK (fun _ _ hL => lift_mono hext hL))
                      exact OmniEval.mono hDropped (fun _ _ hL => lift_comp hfix hL)
                    | none =>
                      refine .callExtern hm' hfO
                        (hX _ _ ws h hO ρ _ (hExtEq ▸ hxPost) H hvs) ?_
                      rintro w hMidO ⟨ρ', hext, v, hMidR, ⟨hq, rfl, rfl⟩, hv, H'⟩
                      exact OmniEval.mono
                        (ihk _ _ hq uNext ρ' (envO.bind dst w) jpsO hMidO H'
                          (envRel_nil_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
                          hFNext (ajpsRel_mono hext hJ))
                        (fun _ _ hL => lift_mono hext hL)
          · simp only [hMkEmpty, Bool.false_eq_true, ↓reduceIte]
            by_cases hMkArr : (fn == "lean_native_rt_mk_array") = true
            · simp only [hMkArr, ↓reduceIte]
              have hfnEq := beq_iff_eq.mp hMkArr
              cases ty with
              | scalar _ | unit => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
              | obj =>
                cases args with
                | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                | cons lenVar r1 =>
                  cases r1 with
                  | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                  | cons initBox r2 =>
                    cases r2 with
                    | cons _ _ => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                    | nil =>
                      cases hLen : u.lookupImm? lenVar with
                      | none =>
                        simp only [hLen]
                        exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                      | some len =>
                        simp only [hLen]
                        cases hBox : u.lookupBox? initBox with
                        | none =>
                          exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                        | some pBox =>
                          obtain ⟨s, rawVar⟩ := pBox
                          by_cases hLeNat : len ≤ maxElems
                          · simp only [hLeNat, ↓reduceIte]
                            have hlLen := lookupImmList?_ok hF.imms hLen
                            obtain ⟨hsb, bv, hlRaw, hlBox⟩ := lookupBoxList?_ok hF.boxes hBox
                            let n := (s.clamp bv).toNat
                            have hArgsEq : argVals = [.imm len, .imm n] := by
                              simp only [List.mapM_cons, hlLen, hlBox, List.mapM_nil,
                                Option.pure_def, Option.bind_eq_bind, Option.bind_some,
                                Option.some.injEq] at hm
                              exact hm.symm
                            subst hArgsEq
                            subst hfnEq
                            let initSlots :=
                              if dst == rawVar then []
                              else (List.range len).map (fun i => (i, s, rawVar))
                            let uNext := (u.erase dst).bindArray
                              { id := dst, exclusive := true, len? := some len, slots := initSlots }
                            have hAllRep := allImm_replicate len n
                            have hFNext : ArrFacts uNext
                                (env.bind dst (.ptr h.nextAddr))
                                (freshArr h (List.replicate len (.imm n))) := by
                              have hA := arrFacts_alloc (d := dst) hF
                                (freshArr_eq_alloc h _ (allImm_wellFormed h hAllRep))
                              refine ⟨hA.imms, hA.boxes, hA.fwd, fun info hmem => ?_⟩
                              simp only [uNext, ArrEnv.bindArray, List.mem_cons] at hmem
                              rcases hmem with rfl | hrest
                              · refine ⟨h.nextAddr, 1, List.replicate len (.imm n), false,
                                  by simp [lookup_bind], Nat.lt_succ_self _,
                                  lookup_writeCell_pos h h.nextAddr _ (by simp),
                                  fun _ => ⟨rfl, rfl⟩,
                                  fun l hl => by
                                    injection hl with e; subst e
                                    exact ⟨List.length_replicate, hLeNat, hAllRep⟩,
                                  fun idx s' raw' hsl => ?_⟩
                                dsimp only [initSlots] at hsl
                                by_cases hdr : (dst == rawVar) = true
                                · simp [hdr] at hsl
                                · simp only [hdr, Bool.false_eq_true, ↓reduceIte,
                                    List.mem_map, List.mem_range] at hsl
                                  obtain ⟨i, hiLt, hinj⟩ := hsl
                                  simp only [Prod.mk.injEq] at hinj
                                  rcases hinj with ⟨rfl, rfl, rfl⟩
                                  have hne : rawVar ≠ dst := fun e => hdr (beq_iff_eq.mpr e.symm)
                                  exact ⟨hsb, bv,
                                    by rw [lookup_bind_ne _ _ hne]; exact hlRaw,
                                    slotRepOK_of_write (by rw [List.getElem?_replicate, ite_eq_left hiLt])⟩
                              · exact hA.arrays info (List.mem_filter.mp hrest).1
                            obtain ⟨hQ1, hxPost⟩ := hS.mkArray len n h Qmid hx
                            cases hDrop : dropLocalChain dst len searchFuel uNext.imms uNext.boxes
                                (rewrite uNext k) with
                            | some kDrop =>
                              obtain ⟨ρ', w, hO1, haO, hext, hw, H1⟩ :=
                                heapAlloc_rel' H
                                  (objs := List.replicate len (.imm n))
                                  (objs' := List.replicate len (.imm n))
                                  (valsRel_allImm_refl ρ hAllRep)
                                  (freshArr_eq_alloc h _ (allImm_wellFormed h hAllRep))
                              rw [freshArr_eq_alloc hO _ (allImm_wellFormed hO hAllRep)] at haO
                              injection haO with hPair; cases hPair
                              have hEvK := ihk (.ptr h.nextAddr) _ hQ1 uNext ρ'
                                (envO.bind dst (.ptr hO.nextAddr)) jpsO _
                                H1 (envRel_nil_bind dst hw (envRel_mono hext (fun _ hm => hm) hE))
                                hFNext (ajpsRel_mono hext hJ)
                              have hbBound : ∀ a' b', ρ a' = some b' → b' < hO.nextAddr :=
                                fun a' b' h' => (H.bound a' b' h').2
                              have hfix : ∀ a' b', ρ a' = some b' → idBelow hO.nextAddr b' = some b' :=
                                fun a' b' h' => idBelow_of_lt (hbBound a' b' h')
                              have hSelf := heapRel_self H
                              have hEnvD : EnvRel (idBelow hO.nextAddr) [dst]
                                  (envO.bind dst (.ptr hO.nextAddr)) envO := by
                                intro x hx
                                have hxd : x ≠ dst := fun e => hx (by simp [e])
                                rw [lookup_bind_ne _ _ hxd]
                                exact (envRel_self H hE) x List.not_mem_nil
                              have hImmsO := immsOK_rel (envRel_nil_bind dst hw
                                (envRel_mono hext (fun _ hm => hm) hE)) hFNext.imms
                              have hBoxesO := boxesOK_rel (envRel_nil_bind dst hw
                                (envRel_mono hext (fun _ hm => hm) hE)) hFNext.boxes
                              have hDropped := dropLocalChain_sound hX hSO hNoPushO hNoFsetO hSelf
                                searchFuel hDrop hAllRep List.length_replicate
                                hEnvD (fun _ hx => absurd hx List.not_mem_nil)
                                (ajpsRel_self_rjp hbBound hJ) (by simp [lookup_bind])
                                hImmsO hBoxesO
                                (OmniEval.mono hEvK (fun _ _ hL => lift_mono hext hL))
                              exact OmniEval.mono hDropped (fun _ _ hL => lift_comp hfix hL)
                            | none =>
                              refine .callExtern hm' hfO
                                (hX _ _ ws h hO ρ _ (hExtEq ▸ hxPost) H hvs) ?_
                              rintro w hMidO ⟨ρ', hext, v, hMidR, ⟨hq, rfl, rfl⟩, hv, H'⟩
                              exact OmniEval.mono
                                (ihk _ _ hq uNext ρ' (envO.bind dst w) jpsO hMidO H'
                                  (envRel_nil_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
                                  hFNext (ajpsRel_mono hext hJ))
                                (fun _ _ hL => lift_mono hext hL)
                          · simp only [hLeNat, ↓reduceIte]
                            exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
            · simp only [hMkArr, Bool.false_eq_true, ↓reduceIte]
              by_cases hPush : (fn == "lean_native_rt_array_push") = true
              · simp only [hPush, ↓reduceIte]
                have hfnEq := beq_iff_eq.mp hPush
                cases ty with
                | scalar _ | unit => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                | obj =>
                  cases args with
                  | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                  | cons arr r1 =>
                    cases r1 with
                    | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                    | cons boxVar r2 =>
                      cases r2 with
                      | cons _ _ => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                      | nil =>
                        cases hArr : u.lookupArray? arr with
                        | none =>
                          simp only [hArr]
                          exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                        | some info =>
                          simp only [hArr]
                          cases hBox : u.lookupBox? boxVar with
                          | none =>
                            dsimp only
                            exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                          | some pBox =>
                            obtain ⟨s, rawVar⟩ := pBox
                            dsimp only
                            cases hInfoLen : info.len? with
                            | none =>
                              dsimp only
                              exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                            | some len =>
                              dsimp only
                              cases hLt : (info.exclusive && decide (len < maxElems)) with
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                              | true =>
                                simp only [↓reduceIte]
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hLt
                                obtain ⟨hExcl, hLtNat⟩ := hLt
                                obtain ⟨hIdEq, a, rc, elems, pers, hlArr, haLt, hlH, hrc1, hlenFn, hslots⟩ :=
                                  lookupArray?_ok hF hArr
                                rw [hIdEq] at hlArr
                                obtain ⟨hrcEq, hpersEq⟩ := hrc1 hExcl
                                rw [hrcEq, hpersEq] at hlH
                                obtain ⟨hElemsLen, _, hAllElems⟩ := hlenFn len hInfoLen
                                obtain ⟨hsb, bv, hlRaw, hlBox⟩ := lookupBoxList?_ok hF.boxes hBox
                                let n := (s.clamp bv).toNat
                                have hArgsEq : argVals = [.ptr a, .imm n] := by
                                  simp only [List.mapM_cons, hlArr, hlBox, List.mapM_nil,
                                    Option.pure_def, Option.bind_eq_bind, Option.bind_some,
                                    Option.some.injEq] at hm
                                  exact hm.symm
                                subst hArgsEq
                                subst hfnEq
                                obtain ⟨_, hxPost⟩ := hS.pushImm a elems n h Qmid hlH hAllElems hx
                                let u1 := u.clearArrays.erase dst
                                let kept := info.slots.filter (fun (_, _, v) => v != dst)
                                let newSlots := if dst == rawVar then kept else (len, s, rawVar) :: kept
                                let uNext := u1.bindArray
                                  { id := dst, exclusive := true, len? := some (len + 1), slots := newSlots }
                                have hAllPush : AllImm (elems ++ [.imm n]) := fun e he => by
                                  rcases List.mem_append.mp he with h1 | h2
                                  · exact hAllElems e h1
                                  · simp only [List.mem_singleton] at h2; exact ⟨n, h2⟩
                                have hFNextOf : ∀ (a' : Addr) (hMidR : Heap),
                                    a' < hMidR.nextAddr →
                                    hMidR.lookup? a' = some ⟨1, arrTag, elems ++ [.imm n], [], false⟩ →
                                    ArrFacts uNext (env.bind dst (.ptr a')) hMidR := by
                                  intro a' hMidR ha'Lt hlMid
                                  have hE1 := arrFacts_clearArrays (h' := hMidR)
                                    (arrFacts_erase_bind hF dst (.ptr a'))
                                  refine ⟨hE1.imms, hE1.boxes, hE1.fwd, fun info' hmem => ?_⟩
                                  simp only [uNext, u1, ArrEnv.bindArray, ArrEnv.erase,
                                    ArrEnv.clearArrays, List.map_nil, List.filter_nil,
                                    List.mem_cons, List.not_mem_nil, or_false] at hmem
                                  subst hmem
                                  refine ⟨a', 1, elems ++ [.imm n], false,
                                    by simp [lookup_bind], ha'Lt, hlMid,
                                    fun _ => ⟨rfl, rfl⟩,
                                    fun l hl => by
                                      injection hl with e; subst e
                                      exact ⟨by simp [hElemsLen], Nat.succ_le_of_lt hLtNat, hAllPush⟩,
                                    fun idx s' raw' hsl => ?_⟩
                                  have hKept : ∀ i0 s0 r0, (i0, s0, r0) ∈ kept →
                                      s0.bits ≤ 32 ∧ ∃ bv0,
                                        (env.bind dst (.ptr a')).lookup? r0 = some (.word s0 bv0) ∧
                                        SlotRepOK (elems ++ [.imm n]) i0 s0 bv0 := by
                                    intro i0 s0 r0 hkMem
                                    obtain ⟨hOrig, hneR⟩ := List.mem_filter.mp hkMem
                                    obtain ⟨hs0, bv0, hr0, hRep0⟩ := hslots i0 s0 r0 hOrig
                                    have he0 := (slotRepOK_read hs0 h hRep0).1
                                    have hi0Lt : i0 < elems.length := (List.getElem?_eq_some_iff.mp he0).1
                                    exact ⟨hs0, bv0,
                                      by rw [lookup_bind_ne _ _ (bne_iff_ne.mp hneR)]; exact hr0,
                                      slotRepOK_of_getElem?_eq (List.getElem?_append_left hi0Lt) hRep0⟩
                                  dsimp only [newSlots] at hsl
                                  by_cases hdr : (dst == rawVar) = true
                                  · simp only [hdr, ↓reduceIte] at hsl
                                    exact hKept idx s' raw' hsl
                                  · simp only [hdr, Bool.false_eq_true, ↓reduceIte,
                                      List.mem_cons] at hsl
                                    rcases hsl with hinj | hkMem
                                    · simp only [Prod.mk.injEq] at hinj
                                      rcases hinj with ⟨rfl, rfl, rfl⟩
                                      have hne : raw' ≠ dst := fun e => hdr (beq_iff_eq.mpr e.symm)
                                      refine ⟨hsb, bv,
                                        by rw [lookup_bind_ne _ _ hne]; exact hlRaw,
                                        slotRepOK_of_write ?_⟩
                                      rw [← hElemsLen,
                                        List.getElem?_append_right (Nat.le_refl elems.length),
                                        Nat.sub_self, List.getElem?_cons_zero]
                                    · exact hKept idx s' raw' hkMem
                                refine .callExtern hm' hfO
                                  (hX _ _ ws h hO ρ _ (hExtEq ▸ hxPost) H hvs) ?_
                                rintro w hMidO ⟨ρ', hext, v, hMidR, ⟨hq, hOut⟩, hv, H'⟩
                                rcases hOut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                · exact OmniEval.mono
                                    (ihk _ _ hq uNext ρ' (envO.bind dst w) jpsO hMidO H'
                                      (envRel_nil_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
                                      (hFNextOf a _ haLt (lookup_writeCell_pos h a _ (by simp)))
                                      (ajpsRel_mono hext hJ))
                                    (fun _ _ hL => lift_mono hext hL)
                                · exact OmniEval.mono
                                    (ihk _ _ hq uNext ρ' (envO.bind dst w) jpsO hMidO H'
                                      (envRel_nil_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
                                      (hFNextOf h.nextAddr _ (Nat.lt_succ_self _)
                                        (lookup_writeCell_pos (h.eraseCell a) h.nextAddr _ (by simp)))
                                      (ajpsRel_mono hext hJ))
                                    (fun _ _ hL => lift_mono hext hL)
              · simp only [hPush, Bool.false_eq_true, ↓reduceIte]
                by_cases hFset : (fn == "lean_native_rt_array_fset") = true
                · simp only [hFset, ↓reduceIte]
                  have hfnEq := beq_iff_eq.mp hFset
                  cases ty with
                  | scalar _ | unit => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                  | obj =>
                    cases args with
                    | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                    | cons arr r1 =>
                      cases r1 with
                      | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                      | cons idxVar r2 =>
                        cases r2 with
                        | nil => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                        | cons boxVar r3 =>
                          cases r3 with
                          | cons _ _ => exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                          | nil =>
                            cases hIdx : u.lookupImm? idxVar with
                            | none =>
                              simp only [hIdx]
                              exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                            | some idx =>
                              simp only [hIdx]
                              cases hBox : u.lookupBox? boxVar with
                              | none =>
                                dsimp only
                                exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                              | some pBox =>
                                obtain ⟨s, rawVar⟩ := pBox
                                dsimp only
                                let prev? := u.lookupArray? arr
                                let prevLen? := prev?.bind (·.len?)
                                cases hInB : (((u.lookupArray? arr).bind (·.len?)).map
                                    (fun len => decide (idx < len))).getD true with
                                | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte]
                                  exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk
                                | true =>
                                  simp only [↓reduceIte]
                                  have hlIdx := lookupImmList?_ok hF.imms hIdx
                                  obtain ⟨hsb, bv, hlRaw, hlBox⟩ := lookupBoxList?_ok hF.boxes hBox
                                  let n := (s.clamp bv).toNat
                                  obtain ⟨arrVal, hRestVals, hlArrAny, hTailVals, rfl⟩ := mapM_cons_some hm
                                  have hTailEq : hRestVals = [.imm idx, .imm n] := by
                                    simp only [List.mapM_cons, hlIdx, hlBox, List.mapM_nil,
                                      Option.pure_def, Option.bind_eq_bind, Option.bind_some,
                                      Option.some.injEq] at hTailVals
                                    exact hTailVals.symm
                                  subst hTailEq
                                  subst hfnEq
                                  let canCoalesce := dst != arr && u.hasExclusiveImmSlot arr idx
                                  let prevSlots := (prev?.map (·.slots)).getD []
                                  let prevImmSlots := prevSlots.map (·.1)
                                  let u1 := u.clearArrays.erase dst
                                  let kept := prevSlots.filter (fun (j, _, v) => j != idx && v != dst)
                                  let newSlots := if dst == rawVar then kept else (idx, s, rawVar) :: kept
                                  let uNext := u1.bindArray
                                    { id := dst, exclusive := true, len? := prevLen?, slots := newSlots }
                                  have hFNextOf : ∀ (a' : Addr) (elems' : List Val) (hMidR : Heap),
                                      a' < hMidR.nextAddr →
                                      hMidR.lookup? a' = some ⟨1, arrTag, elems', [], false⟩ →
                                      elems'[idx]? = some (.imm n) →
                                      (∀ a0 rc0 elems0 pers0, arrVal = .ptr a0 →
                                        h.lookup? a0 = some ⟨rc0, arrTag, elems0, [], pers0⟩ →
                                        elems'.length = elems0.length ∧
                                        ∀ j, j ≠ idx → elems'[j]? = elems0[j]?) →
                                      ArrFacts uNext (env.bind dst (.ptr a')) hMidR := by
                                    intro a' elems' hMidR ha'Lt hlMid heIdx hFrame
                                    have hE1 := arrFacts_clearArrays (h' := hMidR)
                                      (arrFacts_erase_bind hF dst (.ptr a'))
                                    refine ⟨hE1.imms, hE1.boxes, hE1.fwd, fun info' hmem => ?_⟩
                                    simp only [uNext, u1, ArrEnv.bindArray, ArrEnv.erase,
                                      ArrEnv.clearArrays, List.map_nil, List.filter_nil,
                                      List.mem_cons, List.not_mem_nil, or_false] at hmem
                                    subst hmem
                                    refine ⟨a', 1, elems', false, by simp [lookup_bind], ha'Lt, hlMid,
                                      fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
                                    · intro l hl
                                      dsimp only [prevLen?, prev?] at hl
                                      obtain ⟨info0, hArr0, hLen0⟩ := Option.bind_eq_some_iff.mp hl
                                      obtain ⟨hId0, a0, rc0, elems0, pers0, hlArr0, _, hlH0, _, hlen0, _⟩ :=
                                        lookupArray?_ok hF hArr0
                                      rw [hId0] at hlArr0
                                      rw [hlArr0] at hlArrAny
                                      injection hlArrAny with hvEq
                                      obtain ⟨hLenEq', hFrameOff⟩ := hFrame a0 rc0 elems0 pers0 hvEq.symm hlH0
                                      obtain ⟨hLen0Eq, hLeMax0, hAll0⟩ := hlen0 l hLen0
                                      refine ⟨hLenEq'.trans hLen0Eq, hLeMax0, fun e he => ?_⟩
                                      obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem he
                                      by_cases hki : k = idx
                                      · subst hki
                                        rw [List.getElem?_eq_getElem hkLt] at heIdx
                                        injection heIdx with heEq
                                        exact ⟨n, hkEq.symm.trans heEq⟩
                                      · have hGet := hFrameOff k hki
                                        rw [List.getElem?_eq_getElem hkLt, hkEq] at hGet
                                        have hkLt0 : k < elems0.length := hLenEq' ▸ hkLt
                                        rw [List.getElem?_eq_getElem hkLt0] at hGet
                                        injection hGet with heEq
                                        rw [heEq]
                                        exact hAll0 _ (List.getElem_mem _)
                                    · intro j s' raw' hsl
                                      have hKept : ∀ j0 s0 r0, (j0, s0, r0) ∈ kept →
                                          s0.bits ≤ 32 ∧ ∃ bv0,
                                            (env.bind dst (.ptr a')).lookup? r0 = some (.word s0 bv0) ∧
                                            SlotRepOK elems' j0 s0 bv0 := by
                                        intro j0 s0 r0 hkMem
                                        obtain ⟨hOrig, hNePair⟩ := List.mem_filter.mp hkMem
                                        simp only [Bool.and_eq_true, bne_iff_ne] at hNePair
                                        dsimp only [prevSlots, prev?] at hOrig
                                        cases hArr0 : u.lookupArray? arr with
                                        | none => simp [hArr0] at hOrig
                                        | some info0 =>
                                          simp only [hArr0, Option.map_some, Option.getD_some] at hOrig
                                          obtain ⟨hId0, a0, rc0, elems0, pers0, hlArr0, _, hlH0, _, _, hsl0⟩ :=
                                            lookupArray?_ok hF hArr0
                                          rw [hId0] at hlArr0
                                          rw [hlArr0] at hlArrAny
                                          injection hlArrAny with hvEq
                                          obtain ⟨_, hFrameOff⟩ := hFrame a0 rc0 elems0 pers0 hvEq.symm hlH0
                                          obtain ⟨hs0, bv0, hr0, hRep0⟩ := hsl0 j0 s0 r0 hOrig
                                          exact ⟨hs0, bv0,
                                            by rw [lookup_bind_ne _ _ hNePair.2]; exact hr0,
                                            slotRepOK_of_getElem?_eq (hFrameOff j0 hNePair.1) hRep0⟩
                                      dsimp only [newSlots] at hsl
                                      by_cases hdr : (dst == rawVar) = true
                                      · simp only [hdr, ↓reduceIte] at hsl
                                        exact hKept j s' raw' hsl
                                      · simp only [hdr, Bool.false_eq_true, ↓reduceIte,
                                          List.mem_cons] at hsl
                                        rcases hsl with hinj | hkMem
                                        · simp only [Prod.mk.injEq] at hinj
                                          rcases hinj with ⟨rfl, rfl, rfl⟩
                                          have hne : raw' ≠ dst := fun e => hdr (beq_iff_eq.mpr e.symm)
                                          exact ⟨hsb, bv,
                                            by rw [lookup_bind_ne _ _ hne]; exact hlRaw,
                                            slotRepOK_of_write heIdx⟩
                                        · exact hKept j s' raw' hkMem
                                  cases hCanC : (dst != arr && u.hasExclusiveImmSlot arr idx) with
                                  | true =>
                                    simp only [↓reduceIte]
                                    cases hCoal : coalesceOverwrite dst arr idx prevImmSlots searchFuel
                                        uNext.imms uNext.boxes (rewrite uNext k) with
                                    | some kCoal =>
                                      dsimp only [uNext, u1, newSlots, kept, prevImmSlots, prevSlots, prevLen?, prev?] at hCoal
                                      dsimp only
                                      have hCanC' := hCanC
                                      simp only [Bool.and_eq_true, bne_iff_ne] at hCanC'
                                      obtain ⟨_, hExclSlot⟩ := hCanC'
                                      obtain ⟨a, elems0, old0, hlArr, haLt, hlH0, he0⟩ :=
                                        hasExclusiveImmSlot_ok hF hExclSlot
                                      rw [hlArr] at hlArrAny
                                      injection hlArrAny with hvEq; subst hvEq
                                      obtain ⟨hltIdx, hQ1⟩ := hS.fsetExcl a elems0 idx old0 n h Qmid hlH0 he0 hx
                                      obtain ⟨wArr, hlArrO, hvArr⟩ := envRel_lookup hE List.not_mem_nil hlArr
                                      obtain ⟨b, hab, rfl⟩ := hvArr
                                      obtain ⟨⟨rcO, tgO, objs0, fsO, persO⟩, hlHO0, hrcO, htgO, hfsO, hvs0, hpersO⟩ :=
                                        H.look a b _ hab hlH0
                                      subst hrcO; subst htgO; subst hfsO; subst hpersO
                                      have heO0 := valsRel_getElem?_imm hvs0 he0
                                      have hImmO0 : ∀ k' ∈ prevImmSlots, ∃ m, objs0[k']? = some (.imm m) := by
                                        intro k' hkMem
                                        dsimp only [prevImmSlots, prevSlots, prev?] at hkMem
                                        cases hArr0 : u.lookupArray? arr with
                                        | none => simp [hArr0] at hkMem
                                        | some info0 =>
                                          simp only [hArr0, Option.map_some, Option.getD_some,
                                            List.mem_map] at hkMem
                                          obtain ⟨⟨j0, s0, r0⟩, hSlMem, rfl⟩ := hkMem
                                          obtain ⟨hId0, a0, _, elems0', _, hlArr0, _, hlH0', _, _, hsl0⟩ :=
                                            lookupArray?_ok hF hArr0
                                          rw [hId0] at hlArr0
                                          rw [hlArr] at hlArr0
                                          injection hlArr0 with hv0Eq
                                          injection hv0Eq with ha0Eq
                                          subst ha0Eq
                                          rw [hlH0] at hlH0'
                                          injection hlH0' with ho0Eq; cases ho0Eq
                                          obtain ⟨hs0, bv0, _, hRepSl⟩ := hsl0 j0 s0 r0 hSlMem
                                          exact ⟨_, valsRel_getElem?_imm hvs0 (slotRepOK_read hs0 h hRepSl).1⟩
                                      have H1 : HeapRel n₀ ρ
                                          (h.writeCell a ⟨1, arrTag, elems0.set idx (.imm n), [], false⟩)
                                          (hO.writeCell b ⟨1, arrTag, objs0.set idx (.imm n), [], false⟩) :=
                                        heapRel_write H hab HeapObj.minRc_new
                                          ⟨rfl, rfl, rfl, valsRel_set_imm n idx hvs0, rfl⟩
                                      have hFNext1 : ArrFacts uNext
                                          (env.bind dst (.ptr a))
                                          (h.writeCell a ⟨1, arrTag, elems0.set idx (.imm n), [], false⟩) :=
                                        hFNextOf a (elems0.set idx (.imm n)) _ haLt
                                          (lookup_writeCell_pos h a _ (by simp))
                                          (List.getElem?_set_self hltIdx)
                                          (fun a0 _ elems0' _ hptr hl0' => by
                                            injection hptr with haEq; subst haEq
                                            rw [hlH0] at hl0'
                                            injection hl0' with hoEq; cases hoEq
                                            exact ⟨List.length_set,
                                              fun j hj => List.getElem?_set_ne (Ne.symm hj)⟩)
                                      have hPtrRel : ValRel ρ (.ptr a) (.ptr b) := ⟨b, hab, rfl⟩
                                      have hEvK := ihk (.ptr a) _ hQ1 uNext ρ
                                        (envO.bind dst (.ptr b)) jpsO _
                                        H1 (envRel_nil_bind dst hPtrRel hE) hFNext1 hJ
                                      have hbBound : ∀ a' b', ρ a' = some b' → b' < hO.nextAddr :=
                                        fun a' b' h' => (H.bound a' b' h').2
                                      have hfix : ∀ a' b', ρ a' = some b' → idBelow hO.nextAddr b' = some b' :=
                                        fun a' b' h' => idBelow_of_lt (hbBound a' b' h')
                                      have hSelf := heapRel_self H
                                      have hEnvD : EnvRel (idBelow hO.nextAddr) [dst]
                                          (envO.bind dst (.ptr b)) envO := by
                                        intro x hx
                                        have hxd : x ≠ dst := fun e => hx (by simp [e])
                                        rw [lookup_bind_ne _ _ hxd]
                                        exact (envRel_self H hE) x List.not_mem_nil
                                      have hImmsO := immsOK_rel (envRel_nil_bind dst hPtrRel hE) hFNext1.imms
                                      have hBoxesO := boxesOK_rel (envRel_nil_bind dst hPtrRel hE) hFNext1.boxes
                                      have hCoalesced := coalesceOverwrite_sound hX hSO hNoFsetO
                                        hSelf (hbBound a b hab) hlHO0 heO0 hImmO0 searchFuel hCoal
                                        hEnvD (ajpsRel_self_rjp hbBound hJ)
                                        (by simp [lookup_bind]) hlArrO hImmsO hBoxesO hEvK
                                      exact OmniEval.mono hCoalesced (fun _ _ hL => lift_comp hfix hL)
                                    | none =>
                                      dsimp only [uNext, u1, newSlots, kept, prevImmSlots, prevSlots, prevLen?, prev?] at hCoal
                                      dsimp only
                                      have hxPost := hS.fsetPost arrVal idx n h Qmid hx
                                      refine .callExtern hm' hfO
                                        (hX _ _ ws h hO ρ _ (hExtEq ▸ hxPost) H hvs) ?_
                                      rintro w hMidO ⟨ρ', hext, v, hMidR,
                                        ⟨hq, a', elems', rfl, hlMid, _, heIdx, hFrame⟩, hv, H'⟩
                                      obtain ⟨b', hab'⟩ := H'.liveR a' (by simp [Heap.isLive, hlMid])
                                      exact OmniEval.mono
                                        (ihk _ _ hq uNext ρ' (envO.bind dst w) jpsO hMidO H'
                                          (envRel_nil_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
                                          (hFNextOf a' elems' hMidR (H'.bound a' b' hab').1 hlMid heIdx hFrame)
                                          (ajpsRel_mono hext hJ))
                                        (fun _ _ hL => lift_mono hext hL)
                                  | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte]
                                    have hxPost := hS.fsetPost arrVal idx n h Qmid hx
                                    refine .callExtern hm' hfO
                                      (hX _ _ ws h hO ρ _ (hExtEq ▸ hxPost) H hvs) ?_
                                    rintro w hMidO ⟨ρ', hext, v, hMidR,
                                      ⟨hq, a', elems', rfl, hlMid, _, heIdx, hFrame⟩, hv, H'⟩
                                    obtain ⟨b', hab'⟩ := H'.liveR a' (by simp [Heap.isLive, hlMid])
                                    exact OmniEval.mono
                                      (ihk _ _ hq uNext ρ' (envO.bind dst w) jpsO hMidO H'
                                        (envRel_nil_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
                                        (hFNextOf a' elems' hMidR (H'.bound a' b' hab').1 hlMid heIdx hFrame)
                                        (ajpsRel_mono hext hJ))
                                      (fun _ _ hL => lift_mono hext hL)
                · simp only [hFset, Bool.false_eq_true, ↓reduceIte]
                  exact sim_callExtern_clear hX H hE hF hJ hm' hvs hfO hxO ihk

/-! ## Top-Level `PassSound`, `PassContract`, `RepIso` Connection & Two-Sided Witnesses -/

/-- `UnboxScalarArray.runModule` is `PassSound` from address floor `N` under `ArrayShimSpec`
    and `ExtRename`. -/
theorem unboxScalarArray_passSoundFrom {ext : ExtOracle} {N : Nat}
    (hX : ∀ n₀, N ≤ n₀ → ∀ m, ExtRename n₀ (progOf ext m))
    (hS : ArrayShimSpec ext) :
    PassSound ext (startsFrom N unboxAdm) (fun _ => True)
      LeanNative.Transform.UnboxScalarArray.runModule := by
  intro m _
  refine ⟨trivial, ?_⟩
  by_cases hClear : shimsClear m.decls = true
  · intro fn d hd
    refine ⟨runDecl (shimsClear m.decls) d, find_decls_map (shimsClear m.decls) hd,
      runDecl_params _ d, ?_⟩
    rintro roots env h Q ⟨⟨hW, henv, hroots, _, _⟩, hle⟩ hQ hE
    have hDecls : (progOf ext (runModule m)).decls = (progOf ext m).decls.map (runDecl true) := by
      simp [progOf, runModule, hClear]
    have hBody : (runDecl (shimsClear m.decls) d).body = rewrite {} d.body := by
      simp [runDecl, hClear]
    rw [hBody]
    have hSim := rewrite_sim (progR := progOf ext m) (progO := progOf ext (runModule m))
      hClear hDecls rfl (hX h.nextAddr hle _) hS hE {} (idBelow h.nextAddr) env [] h
      (heapRel_init hW) (envRel_init henv) (arrFacts_empty env h) trivial
    exact OmniEval.mono hSim (fun _ _ hL => lift_obsClosed hQ hroots hL)
  · have hMapId : ∀ (ds : List Decl), ds.map (runDecl false) = ds := by
      intro ds
      induction ds with
      | nil => rfl
      | cons d0 ds0 ih => simp [runDecl, ih]
    have hId : runModule m = m := by
      cases m with
      | mk nm decls sigs consts =>
        have hF : shimsClear decls = false := Bool.eq_false_iff.mpr hClear
        simp [runModule, hF, hMapId]
    rw [hId]
    exact ModRefines.refl _ _ _

/-- `UnboxScalarArray.runModule` is `PassSound` on `unboxAdm` under `ArrayShimSpec` and `ExtRename`. -/
theorem unboxScalarArray_passSound {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m))
    (hS : ArrayShimSpec ext) :
    PassSound ext unboxAdm (fun _ => True)
      LeanNative.Transform.UnboxScalarArray.runModule :=
  fun m hm =>
    ⟨trivial, fun fn d hd =>
      have ⟨d', hd', hp, hr⟩ :=
        (unboxScalarArray_passSoundFrom (N := 0) (fun n₀ _ => hX n₀) hS m hm).2 fn d hd
      ⟨d', hd', hp, fun roots env h Q hA => hr roots env h Q ⟨hA, Nat.zero_le _⟩⟩⟩

/-- `PassContract` (`ModRefines`) for `UnboxScalarArray.runModule`. -/
theorem unboxScalarArray_contract {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m))
    (hS : ArrayShimSpec ext)
    (WF : Module → Prop := fun _ => True) :
    PassContract ext unboxAdm WF (fun _ => True)
      LeanNative.Transform.UnboxScalarArray.runModule :=
  PassContract.weaken (fun _ _ _ _ _ h => h) (fun _ _ => trivial) (fun _ h => h)
    (PassContract.ofPassSound (unboxScalarArray_passSound hX hS))

/-- `PassContract` from address floor `N`. -/
theorem unboxScalarArray_contractFrom {ext : ExtOracle} {N : Nat}
    (hX : ∀ n₀, N ≤ n₀ → ∀ m, ExtRename n₀ (progOf ext m))
    (hS : ArrayShimSpec ext) :
    PassContract ext (startsFrom N unboxAdm) (fun _ => True) (fun _ => True)
      LeanNative.Transform.UnboxScalarArray.runModule :=
  PassContract.ofPassSound (unboxScalarArray_passSoundFrom hX hS)

/-- `PassContractUp` (`ModRefinesUp`) for `UnboxScalarArray.runModule`. -/
theorem unboxScalarArray_up_contract {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m))
    (hS : ArrayShimSpec ext)
    (WF : Module → Prop := fun _ => True) :
    PassContractUp ext unboxAdm WF (fun _ => True)
      LeanNative.Transform.UnboxScalarArray.runModule :=
  PassContract.up (unboxScalarArray_contract hX hS WF)

/-- Explicit `RepIso` instantiation: forwarding an in-bounds `s.bits ≤ 32` slot commutes with
    `(leBytesIso s 1 hs).encode` and `leBytesGet` from `LeanNative.Semantics.RepIso`. -/
theorem forwardSlot_leBytesIso_roundtrip (s : ScalarTy)
    (hs : isByteAlignedScalar s = true) (hsb : s.bits ≤ 32) (bv : BitVec 64) (h : Heap) :
    evalPrimOp (.box s) [.word s (leBytesGet s ((leBytesIso s 1 hs).encode [s.clamp bv]) 0)] h =
      evalPrimOp (.box s) [.word s bv] h := by
  have hget : leBytesGet s ((leBytesIso s 1 hs).encode [s.clamp bv]) 0 = s.clamp bv := by
    simp only [leBytesIso, encodeScalarWords, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, leBytesGet, Nat.zero_mul, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq (wordToLEBytes_length s.byteSize _))]
    exact leBytes_word_roundtrip s hs (s.clamp bv) (clamp_clamp s bv)
  rw [hget]
  simp [evalPrimOp, scalarTy_beq_refl, hsb, clamp_clamp]

/-- Concrete non-vacuity instance on `ArrayShim.arrayModel` (which genuinely allocates, pushes,
    reads, and mutates `tag = 246` arrays). -/
theorem unboxScalarArray_passSound_arrayModel :
    PassSound arrayModel unboxAdm (fun _ => True)
      LeanNative.Transform.UnboxScalarArray.runModule :=
  unboxScalarArray_passSound arrayModel_extRename arrayModel_spec

/-- Direct `LNIR0` `OmniEval` instantiation of `RepIso.equivOn_of_repIso` on `leBytesIso .i32 2`:
    a 2-slot boxed `Array UInt32` (`objs := [box w0, box w1]`, `projObj 1` + `unbox .i32`) is
    observationally equivalent (`EquivOn`) to a flat 8-byte little-endian scalar buffer
    (`scalars := [(0, .i32), (1, .i32)]`, `projScalar 4 .i32`) for all clamped 32-bit words `w0, w1`. -/
def leBytesRefCode : Code :=
  .letOp 2 .obj (.box .i32) [0] <|
  .letOp 3 .obj (.box .i32) [1] <|
  .alloc 4 arrTag [2, 3] [] <|
  .letOp 5 .obj (.projObj 1) [4] <|
  .letOp 6 (.scalar .i32) (.unbox .i32) [5] <|
  .rcDec 4 1 <|
  .ret 6

def leBytesOptCode : Code :=
  .alloc 4 arrTag [] [(0, .i32), (1, .i32)] <|
  .letOp 6 (.scalar .i32) (.projScalar 4 .i32) [4] <|
  .rcDec 4 1 <|
  .ret 6

def leBytesAdmitted (w0 w1 : BitVec 64) (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [] ∧ h = {} ∧
  env.lookup? 0 = some (.word .i32 w0) ∧
  env.lookup? 1 = some (.word .i32 w1)

theorem leBytesIso_lnir_refinesOn (w0 w1 : BitVec 64)
    (hw0 : ScalarTy.i32.clamp w0 = w0) (hw1 : ScalarTy.i32.clamp w1 = w1) :
    EquivOn {} {} (leBytesAdmitted w0 w1) leBytesRefCode leBytesOptCode := by
  have hBelow0 : ∀ h' : Heap, BelowPreserved ({} : Heap).nextAddr {} h' :=
    fun _ _ ha => absurd ha (Nat.not_lt_zero _)
  refine equivOn_of_repIso
    (leBytesIso .i32 2 (by decide))
    (leBytes_set_sim .i32 2 (by decide))
    (leBytes_get_sim .i32 2 (by decide))
    (fun _ _ => [0#64, 0#64])
    (fun _ _ => [(0, w0), (1, w1)])
    (fun _ _ => 1)
    (fun w => Val.word .i32 w)
    (fun _ => trivial)
    (fun _ _ _ ⟨hR, hH, _, _⟩ => by
      subst hR; subst hH
      exact ⟨⟨rfl, fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> decide⟩,
       fun _ hr => absurd hr List.not_mem_nil⟩)
    (fun _ _ _ _ h => False.elim h)
    (fun _ _ _ _ _ h => False.elim h)
    (fun _ _ _ _ h => False.elim h)
    (fun _ _ _ _ _ h => False.elim h)
    (fun _ env _ ⟨hR, hH, h0, h1⟩ => by
      subst hR; subst hH
      have hm0 : [0].mapM env.lookup? = some [.word .i32 w0] := by simp [h0]
      have he0 : evalPrimOp (.box .i32) [.word .i32 w0] {} = some (.imm w0.toNat) := by
        simp [evalPrimOp, hw0]; decide
      let env2 := env.bind 2 (.imm w0.toNat)
      have hm1 : [1].mapM env2.lookup? = some [.word .i32 w1] := by
        simp [env2, lookup_bind_ne _ _ (by decide : (1 : VarId) ≠ 2), h1]
      have he1 : evalPrimOp (.box .i32) [.word .i32 w1] {} = some (.imm w1.toNat) := by
        simp [evalPrimOp, hw1]; decide
      let env3 := env2.bind 3 (.imm w1.toNat)
      have hmA : [2, 3].mapM env3.lookup? = some [.imm w0.toNat, .imm w1.toNat] := by
        simp [env3, env2, lookup_bind]
      let hA : Heap := { cells := [(0, ⟨1, arrTag, [.imm w0.toNat, .imm w1.toNat], [], false⟩)], nextAddr := 1 }
      have haA : heapAlloc {} arrTag [.imm w0.toNat, .imm w1.toNat] (layoutScalars []) =
          some (.ptr 0, hA) := rfl
      let env4 := env3.bind 4 (.ptr 0)
      have hmP : [4].mapM env4.lookup? = some [.ptr 0] := by simp [env4, lookup_bind]
      have heP : evalPrimOp (.projObj 1) [.ptr 0] hA = some (.imm w1.toNat) := rfl
      let env5 := env4.bind 5 (.imm w1.toNat)
      have hmU : [5].mapM env5.lookup? = some [.imm w1.toNat] := by simp [env5, lookup_bind]
      have heU : evalPrimOp (.unbox .i32) [.imm w1.toNat] hA = some (.word .i32 w1) := by
        simp [evalPrimOp, ScalarTy.bits]; exact hw1
      let env6 := env5.bind 6 (.word .i32 w1)
      have hl4 : env6.lookup? 4 = some (.ptr 0) := by
        simp [env6, env5, env4, lookup_bind]
      have hd4 : heapRcDec hA (.ptr 0) 1 = some { cells := [], nextAddr := 1 } := by
        simp [hA, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell]
      have hl6 : env6.lookup? 6 = some (.word .i32 w1) := by simp [env6, lookup_bind]
      refine .letOp hm0 he0 (.letOp hm1 he1 (.alloc hmA rfl haA
        (.letOp hmP heP (.letOp hmU heU (.rcDec hl4 hd4 (.ret hl6 rfl ⟨?_, hBelow0 _⟩))))))
      simp [List.foldl, hw1])
    (fun _ env _ ⟨hR, hH, h0, h1⟩ => by
      subst hR; subst hH
      have hsA : [(0, ScalarTy.i32), (1, ScalarTy.i32)].mapM (fun (x, s) => do
          match ← env.lookup? x with
          | .word s' bv => if s == s' then some (s, s.clamp bv) else none
          | _ => none) = some [(.i32, w0), (.i32, w1)] := by
        simp [h0, h1, hw0, hw1, scalarTy_beq_refl]
      let hB : Heap :=
        { cells := [(0, ⟨1, arrTag, [], layoutScalars [(.i32, w0), (.i32, w1)], false⟩)], nextAddr := 1 }
      have haB : heapAlloc {} arrTag [] (layoutScalars [(.i32, w0), (.i32, w1)]) =
          some (.ptr 0, hB) := rfl
      let env4 := env.bind 4 (.ptr 0)
      have hmP : [4].mapM env4.lookup? = some [.ptr 0] := by simp [env4, lookup_bind]
      have hLook4 : lookupScalarAtByte? 4 .i32 (layoutScalars [(.i32, w0), (.i32, w1)]) = some w1 := by
        have hLay : layoutScalars [(.i32, w0), (.i32, w1)] =
            slotBytes (.i32, w0) ++ (slotBytes (.i32, w1) ++ []) := by
          simp [layoutScalars]
        rw [hLay, show (4 : Nat) = (ScalarTy.i32, w0).1.byteSize + 0 from rfl,
          lookup_drop _ _ _ _ _ (drop_slotBytes (.i32, w0) _), lookup_slotBytes, hw1]
      have hlB0 : hB.lookup? 0 = some ⟨1, arrTag, [], layoutScalars [(.i32, w0), (.i32, w1)], false⟩ := rfl
      have heP : evalPrimOp (.projScalar 4 .i32) [.ptr 0] hB = some (.word .i32 w1) := by
        simp only [evalPrimOp, hlB0, Option.bind_eq_bind, Option.bind_some,
          List.length_nil, Nat.zero_mul, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hLook4]
      let env6 := env4.bind 6 (.word .i32 w1)
      have hl4 : env6.lookup? 4 = some (.ptr 0) := by simp [env6, env4, lookup_bind]
      have hd4 : heapRcDec hB (.ptr 0) 1 = some { cells := [], nextAddr := 1 } := by
        simp [hB, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell]
      have hl6 : env6.lookup? 6 = some (.word .i32 w1) := by simp [env6, lookup_bind]
      refine .alloc rfl hsA haB (.letOp hmP heP (.rcDec hl4 hd4 (.ret hl6 rfl ⟨?_, hBelow0 _⟩)))
      have hEqQ := QuerySim.after_foldl (leBytes_set_sim .i32 2 (by decide))
        (leBytes_get_sim .i32 2 (by decide)) [(0, w0), (1, w1)] 1
        (a₀ := [0#64, 0#64])
        ⟨rfl, fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> decide⟩
      rw [hEqQ]
      simp [List.foldl, hw1])

/-- Reachable mixed-array protection witness: on an external array `param 0 : .obj` where only
    slot `0` is known to hold a boxed scalar (`prevImmSlots = [0]`), an intervening `array_fset`
    at unknown slot `1` (which could hold a live pointer needing `lean_dec`!) prevents
    `coalesceOverwrite` from skipping the intermediate state. -/
def mixedSlotUnknownModule : Module :=
  { moduleName := "mixedSlotUnknown"
    decls := [{
      name := "h"
      params := [{ id := 0, ty := .obj }, { id := 1, ty := .scalar .i32 }, { id := 2, ty := .scalar .i32 }]
      retTy := .obj
      body :=
        .letLit 3 .obj (.imm 0) <|
        .letLit 4 .obj (.imm 1) <|
        .letOp 5 .obj (.box .i32) [1] <|
        .letOp 6 .obj (.box .i32) [2] <|
        .call 7 .obj "lean_native_rt_array_fset" [0, 3, 5] <|
        .call 8 .obj "lean_native_rt_array_fset" [7, 3, 6] <|
        .call 9 .obj "lean_native_rt_array_fset" [8, 4, 6] <|
        .call 10 .obj "lean_native_rt_array_fset" [9, 3, 5] <|
        .ret 10 }] }

theorem witness_mixedSlot_preserves_unknown_slot_fset :
    (runModule mixedSlotUnknownModule).decls.map (·.body) =
      [ .letLit 3 .obj (.imm 0) <|
        .letLit 4 .obj (.imm 1) <|
        .letOp 5 .obj (.box .i32) [1] <|
        .letOp 6 .obj (.box .i32) [2] <|
        .call 7 .obj "lean_native_rt_array_fset" [0, 3, 5] <|
        .call 8 .obj "lean_native_rt_array_fset" [7, 3, 6] <|
        .call 9 .obj "lean_native_rt_array_fset" [8, 4, 6] <|
        .call 10 .obj "lean_native_rt_array_fset" [9, 3, 5] <|
        .ret 10 ] := rfl

/-- Faithful mixed-array C-style `array_fset` oracle: on `lean_native_rt_array_fset [.ptr a, .imm idx, .imm n]`,
    decrements the displaced element `elems[idx]` via `heapRcDec` (`lean_dec(*it); *it = v;`) even
    when the array holds live heap pointers in arbitrary slots. -/
def cFsetMixedExt (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  if fn == "lean_native_rt_array_fset" then
    ∃ a idx n elems old hDec,
      args = [.ptr a, .imm idx, .imm n] ∧
      h.lookup? a = some ⟨1, arrTag, elems, [], false⟩ ∧
      elems[idx]? = some old ∧
      heapRcDec h old 1 = some hDec ∧
      hDec.lookup? a = some ⟨1, arrTag, elems, [], false⟩ ∧
      Q (.ptr a) (hDec.writeCell a ⟨1, arrTag, elems.set idx (.imm n), [], false⟩)
  else
    arrayModel fn args h Q

theorem cFsetMixedExt_spec : ArrayShimSpec cFsetMixedExt where
  mkEmpty cap h Q hc := arrayModel_spec.mkEmpty cap h Q hc
  mkArray len n h Q hc := arrayModel_spec.mkArray len n h Q hc
  pushImm a elems n h Q hl hAll hc := arrayModel_spec.pushImm a elems n h Q hl hAll hc
  fgetImm fn a rc elems {_} idx v h Q hfn hl he hc := by
    rcases hfn with rfl | rfl <;>
      exact arrayModel_spec.fgetImm _ a rc elems idx v h Q (by simp) hl he hc
  ugetImm fn a rc elems {_} idxVal h Q hfn hl hAll hc := by
    rcases hfn with rfl | rfl <;>
      exact arrayModel_spec.ugetImm _ a rc elems idxVal h Q (by simp) hl hAll hc
  fsetPost arrVal idx n h Q hc := by
    simp only [cFsetMixedExt, beq_self_eq_true, ↓reduceIte] at hc ⊢
    obtain ⟨a, idx', n', elems, old, hDec, hEq, hl, he, hRc, hlDec, hQ⟩ := hc
    simp only [List.cons.injEq, Val.imm.injEq, and_true] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    have hlt : idx < elems.length := (List.getElem?_eq_some_iff.mp he).1
    refine ⟨a, idx, n, elems, old, hDec, rfl, hl, he, hRc, hlDec, hQ,
      a, elems.set idx (.imm n), rfl, lookup_writeCell_pos hDec a _ (by simp),
      by simpa using hlt, List.getElem?_set_self hlt, ?_⟩
    intro a0 rc0 elems0 _ hptr hl0
    injection hptr with ha; subst ha
    rw [hl] at hl0; injection hl0 with ho; cases ho
    exact ⟨List.length_set, fun j hj => List.getElem?_set_ne (Ne.symm hj)⟩
  fsetReplaceImm a elems1 elems2 j old1 old2 n2 h1 h2 Q hl1 hl2 _ he1 he2 hc := by
    simp only [cFsetMixedExt, beq_self_eq_true, ↓reduceIte] at hc ⊢
    obtain ⟨a', j', n2', elems', old', hDec, hEq, hl1', he', hRc, _, hQ⟩ := hc
    simp only [List.cons.injEq, Val.ptr.injEq, Val.imm.injEq, and_true] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    rw [hl1] at hl1'; injection hl1' with ho; cases ho
    rw [he1] at he'; injection he' with hold; subst hold
    simp only [heapRcDec, heapRcDecAux, Option.some.injEq] at hRc
    subst hRc
    exact ⟨(List.getElem?_eq_some_iff.mp he1).1, hQ, fun P hP =>
      ⟨a, j, n2, elems2, .imm old2, h2, rfl, hl2, he2,
        by simp [heapRcDec, heapRcDecAux], hl2, hP⟩⟩
  usetExclImm a elems idxVal n h Q hl hAll hc := by
    change arrayModel _ _ _ _ at hc
    exact arrayModel_spec.usetExclImm a elems idxVal n h Q hl hAll hc
  arraySize a rc elems {_} h Q hl hb hc := by
    change arrayModel _ _ _ _ at hc
    exact arrayModel_spec.arraySize a rc elems h Q hl hb hc
  arrayGetSize a rc elems {_} h Q hl hb hc := by
    change arrayModel _ _ _ _ at hc
    exact arrayModel_spec.arrayGetSize a rc elems h Q hl hb hc
  pureQuery fn args h Q hfn hc := by
    rcases hfn with rfl | rfl | rfl <;>
      exact arrayModel_spec.pureQuery _ args h Q (by simp) hc

/-- Non-triviality witness for `fsetReplaceImm`'s immediate-slot premise: on a mixed pointer +
    immediate array `elems = [.imm 10, .ptr 0]`, overwriting slot `1` under `cFsetMixedExt`
    genuinely decrements and frees child cell `0` (`h'.isLive 0 = false`), which would be skipped
    if `fsetReplaceImm` omitted `elems[j]? = some (.imm old)`. -/
theorem cFsetMixedExt_displaced_ptr_frees_child :
    let hMixed : Heap :=
      { cells := [(1, ⟨1, arrTag, [.imm 10, .ptr 0], [], false⟩), (0, ⟨1, 0, [], [], false⟩)], nextAddr := 2 }
    cFsetMixedExt "lean_native_rt_array_fset" [.ptr 1, .imm 1, .imm 99] hMixed
      (fun v h' => v = .ptr 1 ∧ h'.isLive 0 = false) := by
  dsimp only [cFsetMixedExt]
  simp only [beq_self_eq_true, ↓reduceIte]
  refine ⟨1, 1, 99, [.imm 10, .ptr 0], .ptr 0,
    { cells := [(1, ⟨1, arrTag, [.imm 10, .ptr 0], [], false⟩)], nextAddr := 2 },
    rfl, rfl, rfl,
    by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell],
    rfl, rfl, rfl⟩

/-- Reachable positive witness 1: a local 2-element `UInt32` array (`mk_empty` + 2 `push` +
    `fget_borrowed` + `unbox` + `rcDec`) has 100% of array allocations, pushes, reads, and drops
    eliminated (`0` `.call` instructions remain!). -/
def localVec2Module : Module :=
  { moduleName := "localVec2"
    decls := [{
      name := "f"
      params := [{ id := 0, ty := .scalar .i32 }, { id := 1, ty := .scalar .i32 }]
      retTy := .scalar .i32
      body :=
        .letLit 2 .obj (.imm 2) <|
        .call 3 .obj "lean_native_rt_mk_empty_array_with_capacity" [2] <|
        .letOp 4 .obj (.box .i32) [0] <|
        .call 5 .obj "lean_native_rt_array_push" [3, 4] <|
        .letOp 6 .obj (.box .i32) [1] <|
        .call 7 .obj "lean_native_rt_array_push" [5, 6] <|
        .letLit 8 .obj (.imm 1) <|
        .call 9 .obj "lean_native_rt_array_fget_borrowed" [7, 8] <|
        .letOp 10 (.scalar .i32) (.unbox .i32) [9] <|
        .rcDec 7 1 <|
        .ret 10 }] }

theorem witness_localVec2_eliminates_all_calls :
    (runModule localVec2Module).decls.map (·.body) =
      [ .letLit 2 .obj (.imm 2) <|
        .letOp 4 .obj (.box .i32) [0] <|
        .letOp 6 .obj (.box .i32) [1] <|
        .letLit 8 .obj (.imm 1) <|
        .letOp 9 .obj (.box .i32) [1] <|
        .letOp 10 (.scalar .i32) (.unbox .i32) [9] <|
        .ret 10 ] := rfl

/-- Reachable positive witness 2: two consecutive `array_fset`s to slot `0` of an exclusive
    `mk_array` coalesce into a single `array_fset` on the initial array handle. -/
def overwriteSlotModule : Module :=
  { moduleName := "overwriteSlot"
    decls := [{
      name := "g"
      params := [{ id := 0, ty := .scalar .i32 }, { id := 1, ty := .scalar .i32 }]
      retTy := .obj
      body :=
        .letLit 2 .obj (.imm 2) <|
        .letLit 3 .obj (.imm 0) <|
        .letOp 4 .obj (.box .i32) [0] <|
        .call 5 .obj "lean_native_rt_mk_array" [2, 4] <|
        .call 6 .obj "lean_native_rt_array_fset" [5, 3, 4] <|
        .letOp 7 .obj (.box .i32) [1] <|
        .call 8 .obj "lean_native_rt_array_fset" [6, 3, 7] <|
        .ret 8 }] }

theorem witness_overwriteSlot_coalesces :
    (runModule overwriteSlotModule).decls.map (·.body) =
      [ .letLit 2 .obj (.imm 2) <|
        .letLit 3 .obj (.imm 0) <|
        .letOp 4 .obj (.box .i32) [0] <|
        .call 5 .obj "lean_native_rt_mk_array" [2, 4] <|
        .letOp 7 .obj (.box .i32) [1] <|
        .call 8 .obj "lean_native_rt_array_fset" [5, 3, 7] <|
        .ret 8 ] := rfl

/-- Two-sided mutant rejection: a buggy pass that forwards slot `0` instead of slot `1` on
    `localVec2Module` violates `ModRefines arrayModel unboxAdm`. -/
def buggySlot0Module : Module :=
  { localVec2Module with
    decls := [{
      name := "f"
      params := [{ id := 0, ty := .scalar .i32 }, { id := 1, ty := .scalar .i32 }]
      retTy := .scalar .i32
      body :=
        .letOp 9 .obj (.box .i32) [0] <|
        .letOp 10 (.scalar .i32) (.unbox .i32) [9] <|
        .ret 10 }] }

theorem buggySlot0_not_modRefines :
    ¬ ModRefines arrayModel unboxAdm localVec2Module buggySlot0Module := by
  intro hRef
  obtain ⟨d', hd', _, hSim⟩ := hRef "f" _ (show localVec2Module.decls.find? (·.name == "f") = some _ from rfl)
  simp only [buggySlot0Module, List.find?_cons, beq_self_eq_true, Option.some.injEq] at hd'
  subst hd'
  let env0 : VarEnv := [(0, .word .i32 11#64), (1, .word .i32 42#64)]
  have hAdm : unboxAdm "f" [{ id := 0, ty := .scalar .i32 }, { id := 1, ty := .scalar .i32 }] [] env0 {} := by
    refine ⟨⟨fun _ hm => absurd hm List.not_mem_nil, List.nodup_nil,
      fun _ hl => by simp [Heap.isLive, Heap.lookup?] at hl,
      fun _ _ hl => by simp [Heap.lookup?] at hl⟩,
      fun x a hl => ?_, fun _ hm => absurd hm List.not_mem_nil,
      fun p hp => ?_, fun _ hm => absurd hm List.not_mem_nil⟩
    · simp only [env0, VarEnv.lookup?] at hl
      rcases hx : (0 == x) with _ | _ <;> simp_all [List.find?]
      cases hy : (1 == x) <;> simp_all
    · rcases List.mem_cons.mp hp with rfl | h1
      · show ScalarTy.i32.clamp 11#64 = 11#64; decide
      · rcases List.mem_singleton.mp h1 with rfl
        show ScalarTy.i32.clamp 42#64 = 42#64; decide
  let Post : Val → Heap → Prop := fun v h => denote h v = some (.word .i32 42#64)
  have hObs : ObsClosed [] Post := by
    intro v1 h1 v2 h2 hEq hv1
    exact (congrArg Prod.fst hEq).symm.trans hv1
  have hSrc : OmniEval (progOf arrayModel localVec2Module) env0 [] {}
      (localVec2Module.decls.head!.body) Post := by
    refine .letLit ?_
    refine .callExtern rfl rfl (Qmid := fun v h => v = .ptr 0 ∧ h = freshArr {} [])
      (Or.inl ⟨rfl, 2, rfl, rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .letOp rfl rfl ?_
    refine .callExtern rfl rfl
      (Qmid := fun v h => IsPushOutcome (freshArr {} []) 0 [.imm 11] v h)
      (Or.inr (Or.inr (Or.inl ⟨rfl, 0, 11, [], rfl, fun _ hm => absurd hm List.not_mem_nil,
        rfl, fun _ _ hOut => hOut⟩))) ?_
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine .letOp rfl rfl ?_
      refine .callExtern rfl rfl
        (Qmid := fun v h =>
          IsPushOutcome ((freshArr {} []).writeCell 0 ⟨1, arrTag, [.imm 11], [], false⟩) 0
            [.imm 11, .imm 42] v h)
        (Or.inr (Or.inr (Or.inl ⟨rfl, 0, 42, [.imm 11], rfl,
          fun e he => by simp at he; exact ⟨11, he⟩,
          rfl, fun _ _ hOut => hOut⟩))) ?_
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine .letLit ?_
        refine .callExtern rfl rfl
          (Qmid := fun v h => v = .imm 42 ∧
            h = (((freshArr {} []).writeCell 0 ⟨1, arrTag, [.imm 11], [], false⟩).writeCell 0
              ⟨1, arrTag, [.imm 11, .imm 42], [], false⟩))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, 0, 1, 1, [.imm 11, .imm 42], 42, false,
            rfl, rfl, rfl, rfl, rfl⟩)))) ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact .letOp rfl rfl (.rcDec (v := .ptr 0) (h' := { cells := [], nextAddr := 1 }) rfl
          (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell,
            Heap.writeCell, freshArr])
          (.ret rfl rfl (by simp [Post, denote, denoteAux, ScalarTy.clamp, ScalarTy.mask64])))
      · refine .letLit ?_
        refine .callExtern rfl rfl
          (Qmid := fun v h => v = .imm 42 ∧
            h = freshArr (((freshArr {} []).writeCell 0 ⟨1, arrTag, [.imm 11], [], false⟩).eraseCell 0)
              [.imm 11, .imm 42])
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, 1, 1, 1, [.imm 11, .imm 42], 42, false,
            rfl, rfl, rfl, rfl, rfl⟩)))) ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact .letOp rfl rfl (.rcDec (v := .ptr 1) (h' := { cells := [], nextAddr := 2 }) rfl
          (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell,
            Heap.writeCell, freshArr])
          (.ret rfl rfl (by simp [Post, denote, denoteAux, ScalarTy.clamp, ScalarTy.mask64])))
    · refine .letOp rfl rfl ?_
      refine .callExtern rfl rfl
        (Qmid := fun v h =>
          IsPushOutcome (freshArr ((freshArr {} []).eraseCell 0) [.imm 11]) 1
            [.imm 11, .imm 42] v h)
        (Or.inr (Or.inr (Or.inl ⟨rfl, 1, 42, [.imm 11], rfl,
          fun e he => by simp at he; exact ⟨11, he⟩,
          rfl, fun _ _ hOut => hOut⟩))) ?_
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine .letLit ?_
        refine .callExtern rfl rfl
          (Qmid := fun v h => v = .imm 42 ∧
            h = (freshArr ((freshArr {} []).eraseCell 0) [.imm 11]).writeCell 1
              ⟨1, arrTag, [.imm 11, .imm 42], [], false⟩)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, 1, 1, 1, [.imm 11, .imm 42], 42, false,
            rfl, rfl, rfl, rfl, rfl⟩)))) ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact .letOp rfl rfl (.rcDec (v := .ptr 1) (h' := { cells := [], nextAddr := 2 }) rfl
          (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell,
            Heap.writeCell, freshArr])
          (.ret rfl rfl (by simp [Post, denote, denoteAux, ScalarTy.clamp, ScalarTy.mask64])))
      · refine .letLit ?_
        refine .callExtern rfl rfl
          (Qmid := fun v h => v = .imm 42 ∧
            h = freshArr ((freshArr ((freshArr {} []).eraseCell 0) [.imm 11]).eraseCell 1)
              [.imm 11, .imm 42])
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, 2, 1, 1, [.imm 11, .imm 42], 42, false,
            rfl, rfl, rfl, rfl, rfl⟩)))) ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact .letOp rfl rfl (.rcDec (v := .ptr 2) (h' := { cells := [], nextAddr := 3 }) rfl
          (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell,
            Heap.writeCell, freshArr])
          (.ret rfl rfl (by simp [Post, denote, denoteAux, ScalarTy.clamp, ScalarTy.mask64])))
  have hBug := hSim [] env0 {} Post hAdm hObs hSrc
  cases hBug with
  | letOp hA1 hO1 hk1 =>
    have hA1' : _ = [Val.word .i32 11#64] := Option.some.inj hA1.symm
    subst hA1'
    have hO1' : _ = Val.imm 11 := Option.some.inj hO1.symm
    subst hO1'
    cases hk1 with
    | letOp hA2 hO2 hk2 =>
      have hA2' : _ = [Val.imm 11] := Option.some.inj hA2.symm
      subst hA2'
      have hO2' : _ = Val.word .i32 11#64 := Option.some.inj hO2.symm
      subst hO2'
      cases hk2 with
      | ret hL _ hP =>
        have hL' : _ = Val.word .i32 11#64 := Option.some.inj hL.symm
        subst hL'
        simp only [Post, denote, denoteAux, Option.some.injEq, ValTree.word.injEq, true_and] at hP
        exact absurd hP (by decide)

end LeanNative.Proofs.Passes.UnboxScalarArrayProofs
