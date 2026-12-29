import OptionC.Bytes
import Entry.CpuWordProof

/-! # The same for the code that makes the feature word

`MakesWord size bytes`: a call of these bytes returns a word for which `FeatureWordTrue` holds. The theorem names no function of the user,
so it is the same for every program. -/

namespace OptionC

open X86 X86.User X86.User.Linux Kernels Entry X86Lower

def MakesWord (size bytes : Nat) : Prop :=
  let code := Installed.bits (bytesOf size bytes)
  ∀ {h : UserConfig} {e : Evidence}, h.Valid e → ∀ {fp : Footprint} {v : X86Lower.View} {base : Nat} {ret : U64} {a : Vec.Registers} {m : Contents},
    PointsTo v.kernel.space fp m .execute base code → base + code.length < 2 ^ 47 → a.int.rip = Bits.ofNat 64 base →
    PointsTo v.kernel.space fp m .read (a.int.gpr.get .rsp).toNat ret.toBytes →
    (a.int.gpr.get .rsp).toNat < 2 ^ 47 → (a.int.gpr.get .rsp).toNat % 8 = 0 → ret.toNat < 2 ^ 47 →
    Vec.Reaches h fp v (WordBack h ret a m) a m

theorem makesWord {size bytes : Nat} (made : cpuWordBytes = some (Installed.bits (bytesOf size bytes))) : MakesWord size bytes :=
  fun valid _ _ _ _ _ _ text textLow rip slot slotLow slotAligned retLow =>
    cpuWord_true made valid text textLow rip slot slotLow slotAligned retLow

end OptionC
