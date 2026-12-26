import LeanNative.Transform.Replace.Install
import LeanNative.Proofs.Par.ParCheck

/-! # `install` is right, and refuses no correct input -/

namespace LeanNative.Replace
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-- `m'` is `m` with `lower f k` in the place of its one declaration `f`, which has the interface of `k`. All else is
    unchanged and in its place; only the type entries of `f` are gone. -/
structure Installed (m : Module) (f : String) (k : K) (m' : Module) : Prop where
  replaced : ∃ pre d post, m.decls = pre ++ d :: post ∧ d.name = f ∧ (∀ e ∈ pre ++ post, e.name ≠ f) ∧
    sig d = k.sig ∧ d.retTy = .scalar .i64 ∧
    m' = { m with decls := pre ++ lower f k :: post, externSigs := m.externSigs.filter (·.1 ≠ f) }
  entries : ∀ s ∈ m.externSigs, s.1 = f → s.2 = (k.sig.map (·.1), .scalar .i64)
  calls_only : callsOnly f m' = true

theorem splitAtName_append {f : String} {d : Decl} {post : List Decl} (hd : d.name = f) :
    ∀ {pre : List Decl}, (∀ e ∈ pre, e.name ≠ f) → splitAtName f (pre ++ d :: post) = some (pre, d, post)
  | [], _ => by simp [splitAtName, hd]
  | a :: pre, h => by
    have h' := List.forall_mem_cons.mp h
    simp [splitAtName, h'.1, splitAtName_append hd h'.2]

theorem find_installed {f : String} {k : K} {post : List Decl} : ∀ {pre : List Decl}, (∀ e ∈ pre, e.name ≠ f) →
    (pre ++ lower f k :: post).find? (·.name == f) = some (lower f k)
  | [], _ => by simp [lower]
  | a :: pre, h => by
    have h' := List.forall_mem_cons.mp h
    simp [h'.1, find_installed (post := post) (k := k) h'.2]

/-- What an accepted module promises: it is the old one but for `f`, and every call of `f` that passes one word for each
    parameter returns the value of `k`. It says nothing about a caller that passes something else. -/
theorem install_ok {m m' : Module} {f : String} {k : K} (h : install m f k = some m') :
    Installed m f k m' ∧ ∀ P : ProgEnv, P.decls = m'.decls → CallOK P f k := by
  unfold install at h
  split at h
  · cases h
  · next pre d post hs =>
    obtain ⟨e, hd, hpre⟩ := splitAtName_some hs
    dsimp only at h
    split at h
    · next c =>
      obtain ⟨⟨wf, sc⟩, ⟨ps, rt⟩, hpost, sigs, only⟩ := c
      cases h
      refine ⟨⟨⟨pre, d, post, e, hd, ?_, ps, rt, rfl⟩, sigs, only⟩, fun P hP => (lower_ok f k wf sc).2 P ?_⟩
      · exact fun x hx => (List.mem_append.mp hx).elim (hpre x) (hpost x)
      · rw [hP]; exact find_installed hpre
    · cases h

/-- `install` answers whenever its answer exists. -/
theorem install_some {m m' : Module} {f : String} {k : K} (wf : k.wf = true) (sc : k.scalar = true)
    (h : Installed m f k m') : install m f k = some m' := by
  obtain ⟨⟨pre, d, post, e, hd, other, ps, rt, rfl⟩, sigs, only⟩ := h
  have o := fun x hx => other x (List.mem_append.mpr hx)
  unfold install
  rw [e, splitAtName_append hd fun x hx => o x (.inl hx)]
  exact ite_eq_left ⟨⟨wf, sc⟩, ⟨ps, rt⟩, fun x hx => o x (.inr hx), sigs, only⟩

/-! ## The value, in the terms of the equation the gate accepts -/

/-- A function over words applied to a list of them; too few or an array parameter give 0. -/
def apply : (ts : List Ty) → Fn ts → List UInt64 → UInt64
  | [], y, _ => y
  | .u64 :: ts, g, x :: xs => apply ts (g x) xs
  | _ :: _, _, _ => 0

theorem apply_curry : ∀ (ts : List Ty) (g : List Val → UInt64) (xs : List UInt64), ts.all (· == .u64) = true →
    xs.length = ts.length → apply ts (curry ts g) xs = g (xs.map .u64)
  | [], _, [], _, _ => rfl
  | .u64 :: ts, g, x :: xs, h, l => apply_curry ts _ xs (by simpa using h) (by simpa using l)
  | .arr64 :: _, _, _, h, _ | .bytes :: _, _, _, h, _ => by simp at h

/-- If the source function is `K.denote k`, every call of `f` with one word for each parameter, in the module that `install`
    returned, gives the value of the source function for the arguments in their order, in an unchanged heap. -/
theorem install_source {m m' : Module} {f : String} {k : K} (h : install m f k = some m') {g : Fn k.params}
    (accepted : g = K.denote k) {P : ProgEnv} (hP : P.decls = m'.decls) {env jps heap vars} {xs : List UInt64} {dst rest Q}
    (sc : k.scalar = true) (len : xs.length = k.params.length) (args : vars.mapM env.lookup? = some (xs.map word))
    (next : OmniEval P (env.bind dst (word (apply k.params g xs))) jps heap rest Q) :
    OmniEval P env jps heap (.call dst (.scalar .i64) f vars rest) Q := by
  refine (install_ok h).2 P hP env jps heap vars xs dst rest Q len args ?_
  rwa [accepted, K.denote, apply_curry _ _ _ sc len] at next

/-! ## The benchmark, and modules that are refused -/

/-- `divisor_sum` as native-benchmarks has it. -/
def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def divisorK : K where
  params := [.u64]
  count := .param 0
  init := .lit 0
  step := .ite .eq (.bin .mod (.param 0) (.bin .add .idx (.lit 1))) (.lit 0) (.bin .add .acc (.bin .add .idx (.lit 1))) .acc
  result := .acc

theorem divisorSum_eq : divisorSum = divisorK.denote := rfl

/-- A module as ingestion makes it: `f`, whose code does not matter, a caller, and entries for both. -/
def sample (ps : List Param) (more : List Decl) (entry : List LNIRType) : Module where
  moduleName := "Main"
  decls := { name := "l_f", params := ps, retTy := i64, body := .letLit 9 i64 (.word .i64 0#64) (.ret 9) } ::
    { name := "l_run", params := [{ id := 0, ty := i64 }], retTy := i64, body := .call 1 i64 "l_f" [0] (.ret 1) } :: more
  externSigs := [("l_f", entry, i64), ("l_g", [.obj], .obj)]

def wordParam : List Param := [{ id := 0, ty := i64 }]

/-- The caller of an accepted module gets the divisor sum. -/
theorem sample_run (n : UInt64) : ∃ m', install (sample wordParam [] [i64]) "l_f" divisorK = some m' ∧
    m'.externSigs = [("l_g", [.obj], .obj)] ∧ ∀ P : ProgEnv, P.decls = m'.decls → ∀ jps heap,
      OmniEval P [(0, word n)] jps heap (.call 1 i64 "l_f" [0] (.ret 1)) fun v t => v = word (divisorSum n) ∧ t = heap := by
  have h : (install (sample wordParam [] [i64]) "l_f" divisorK).isSome = true := by decide +kernel
  have kept : (sample wordParam [] [i64]).externSigs.filter (·.1 ≠ "l_f") = [("l_g", [.obj], .obj)] := by decide +kernel
  obtain ⟨m', h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_, _, _, _, _, _, _, _, e⟩ := (install_ok h).1.replaced
  exact ⟨m', h, by rw [e]; exact kept, fun P hP jps heap =>
    install_source h divisorSum_eq hP (xs := [n]) rfl rfl rfl (.ret rfl rfl ⟨rfl, rfl⟩)⟩

/-- Refused: a borrowed parameter, one parameter too many, a second `f`, an entry of `f` with another type, the address
    of `f` in a closure, no `f`, and a kernel with a variable out of scope. -/
theorem sample_refused :
    install (sample [{ id := 0, ty := i64, borrow := true }] [] [i64]) "l_f" divisorK = none ∧
    install (sample (wordParam ++ [{ id := 1, ty := i64 }]) [] [i64]) "l_f" divisorK = none ∧
    install (sample wordParam [lower "l_f" divisorK] [i64]) "l_f" divisorK = none ∧
    install (sample wordParam [] [.obj]) "l_f" divisorK = none ∧
    install (sample wordParam [{ name := "l_h", params := [], retTy := .obj, body := .letOp 0 .obj (.fnAddr "l_f") [] (.ret 0) }]
      [i64]) "l_f" divisorK = none ∧
    install (sample wordParam [] [i64]) "l_e" divisorK = none ∧
    install (sample wordParam [] [i64]) "l_f" { divisorK with init := .acc } = none := by
  decide +kernel

end LeanNative.Replace
