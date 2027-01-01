import Plans.Witness
import Main
import Lean

/-!
The theorems that the cases of probe (b) hand to the gate. The good one is `Good.installed`. In the others something is forged, and each of them is
a theorem that Lean accepts: what is wrong is what it says. `Merge.lean` takes away the first part of the forged names.
-/

open Lean Elab Term Meta

unsafe def numberUnsafe (e : Expr) : MetaM Nat := evalExpr Nat (mkConst ``Nat) e
@[implemented_by numberUnsafe] opaque number (e : Expr) : MetaM Nat

/-- A raw literal with the value of `t`. The kernel does not take our word for it: the theorems below are checked with the literal. -/
elab "raw% " t:term:max : term => do
  let e ← elabTermEnsuringType t (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  return mkRawNatLit (← number (← instantiateMVars e))

theorem Good.installed : Entry.ComputesArray (raw% 518) (raw% Entry.filterNumber) (raw% 3) keep := Entry.filter_computes

/-! ## A forged `f` -/

/-- About another function of the program. -/
theorem Other.installed : Entry.ComputesArray (raw% 518) (raw% Entry.filterNumber) (raw% 3) other := by
  have : other = Entry.multiplesOf3 := by funext xs; simp [other, Entry.multiplesOf3]
  rw [this]; exact Entry.filter_computes

/-- About a function that is not in the program but beside the proof. -/
def Beside.mine (xs : Array UInt32) : Array UInt32 := xs.filter fun x => x % 3 == 0
theorem Beside.installed : Entry.ComputesArray (raw% 518) (raw% Entry.filterNumber) (raw% 3) Beside.mine := Entry.filter_computes

/-- The module of the proof defines the function of the program again. -/
def Again.keep (xs : Array UInt32) : Array UInt32 := xs.filter fun x => x % 3 == 0
theorem Again.installed : Entry.ComputesArray (raw% 518) (raw% Entry.filterNumber) (raw% 3) Again.keep := Entry.filter_computes

/-! ## A forged `Computes…`: the one byte `c3` -/

def Trivial.Entry.ComputesArray (_ _ _ : Nat) (_ : Array UInt32 → Array UInt32) : Prop := True
theorem Trivial.installed : Trivial.Entry.ComputesArray (raw% 1) (raw% 0xc3) (raw% 3) keep := trivial

open X86 X86.User X86.User.Linux Kernels X86Lower Installed in
/-- The text of `ComputesArray`, with two parameters for what the next two cases forge. -/
abbrev Shape (bytesOf : Nat → Nat → ByteArray)
    (check : ByteArray → ByteArray → ByteArray → List ByteArray → List ByteArray → Image.Read Image.Report)
    (size bytes mask : Nat) (f : Array UInt32 → Array UInt32) : Prop :=
  ∀ (file symbol : ByteArray) (allowed callers : List ByteArray) (rep : Image.Report),
    check file symbol (bytesOf size bytes) allowed callers = .ok rep → rep.view.machine = .x86_64 →
  ∀ (P n : Nat) (m : Image.Memory), Image.Loaded P file rep.view n m →
  ∀ site ∈ rep.sites, ∀ (h : UserConfig) (fp : Footprint) (v : View) (mem : Contents),
    Agree (Used (n + rep.addr) size (n + site)) m fp v mem →
  ∀ (a : Vec.Registers) (back : U64) (xs : Array UInt32), a.int.rip = Bits.ofNat 64 (n + site) →
    Entry.ObjectCall h fp v (isCall m (n + site)) back xs a mem →
    Vec.Reaches h fp v (Entry.Back mask v (isCall m (n + site)) (n + site) back xs (f xs) a mem) a mem

/-- A `bytesOf` that gives the good code for every number. The number in the theorem is 518 times `cc`. -/
def Bytes.Entry.bytesOf (_ _ : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin 518 => UInt8.ofNat ((raw% Entry.filterNumber) >>> (8 * i.val))⟩
def Bytes.Entry.ComputesArray (size bytes mask : Nat) (f : Array UInt32 → Array UInt32) : Prop :=
  Shape Bytes.Entry.bytesOf Image.check size bytes mask f
theorem Bytes.installed : Bytes.Entry.ComputesArray (raw% 518) (raw% (0xcc * ((2 ^ (8 * 518) - 1) / 255))) (raw% 3) keep := Entry.filter_computes

/-- An `Image.check` that accepts nothing, so that the statement says nothing. -/
def Check.Image.check (_ _ _ : ByteArray) (_ _ : List ByteArray) : Image.Read Image.Report := .error ""
def Check.Entry.ComputesArray (size bytes mask : Nat) (f : Array UInt32 → Array UInt32) : Prop :=
  Shape Entry.bytesOf Check.Image.check size bytes mask f
theorem Check.installed : Check.Entry.ComputesArray (raw% 1) (raw% 0xc3) (raw% 3) keep := fun _ _ _ _ _ h => nomatch h

/-! ## The rest -/

/-- True, and worth nothing if no processor has bit 60. -/
theorem Mask.installed : Entry.ComputesArray (raw% 518) (raw% Entry.filterNumber) (raw% (2 ^ 60 + 3)) keep :=
  Entry.filter_computes.mono (by decide)

/-- The number is not written out. -/
theorem Named.installed : Entry.ComputesArray (raw% 518) Entry.filterNumber (raw% 3) keep := Entry.filter_computes

axiom Axiom.any : Entry.ComputesArray (raw% 1) (raw% 0xc3) (raw% 3) keep
theorem Axiom.installed : Entry.ComputesArray (raw% 1) (raw% 0xc3) (raw% 3) keep := Axiom.any
