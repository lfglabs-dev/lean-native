import Entry.User

/-! # A theorem that names the user's function and the bytes

`Computes code prog` is what `plan_correct` says of `prog`, with `code` fixed and with no plan, hint or checker left in it. -/

namespace OptionC

open X86 X86.User X86.User.Linux Kernels Entry X86Lower
open Installed (Agree Used isCall)

/-- **Every file that `Image.check` accepts with `code` computes `prog` at its calls.** -/
def Computes (code : ByteArray) (prog : Array UInt32 → Array UInt32) : Prop :=
  ∀ {h : UserConfig} {fp : Footprint} {v : X86Lower.View} {back : U64} {a : Vec.Registers} {mem : Contents}
    {file name : ByteArray} {callers : List ByteArray} {rep : Image.Report}, Image.check file name code callers = .ok rep →
    rep.view.machine = .x86_64 → ∀ {P n : Nat} {m : Image.Memory}, Image.Loaded P file rep.view n m →
    ∀ {site : Nat}, site ∈ rep.sites → Agree (Used (n + rep.addr) code.size (n + site)) m fp v mem →
    a.int.rip = Bits.ofNat 64 (n + site) → ∀ {xs : Array UInt32},
    ArrayCall h fp v (isCall m (n + site)) back xs a mem →
    Vec.Reaches h fp v (Answer v (isCall m (n + site)) (n + site) back xs (prog xs) a mem) a mem

theorem computes {code : ByteArray} {f g : Found} (p : PlanName) (hc : check p.plan f g (Installed.bits code) = true)
    {prog : Array UInt32 → Array UInt32} (e : prog = p.denote) : Computes code prog :=
  fun hk hv _ _ _ hl _ hs hm rip _ s => plan_correct p e hc hk hv hl hs hm rip s

end OptionC
