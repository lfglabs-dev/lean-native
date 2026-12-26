import Lean

/-!
# Kernel-Checked Certificate Algebra Lemmas (`LeanNative.Certs.WordCertLemmas`)

Eliminates raw string-emitted `private theorem lnir_*` preamble declarations from
`LeanNative/Driver/Optimize.lean` (Island #3). Every certificate rewrite rule is elaborated and
kernel-checked at `LeanNative` compile time via `#define_cert_simp_rules`, which both:
1. Elaborates and kernel-checks `<prf> : <ty>` in `LeanNative` (exposed alongside explicit
   kernel-checked theorems `cert_and_ones` .. `cert_disjoint_mask_or_eq_xor` audited in `AxiomAudit.lean`), and
2. Renders the checked syntax directly into an inline `(show <Prop> from <Term>)` `simp only`
   entry for standalone `Init`-only Stage-1 (`@[csimp]`) and Stage-2 (`_lnir_veir_cert`) replay.
-/

namespace LeanNative.Certs.WordCertLemmas

open Lean Elab Command

syntax certRuleItem := "| " ident " : " term " := " term

private def reprintCheckedShow (tyStx prfStx : Syntax) : CommandElabM String := do
  let some tyTxt := tyStx.reprint | throwError "cannot reprint checked certificate lemma type"
  let some prfTxt := prfStx.reprint | throwError "cannot reprint checked certificate lemma proof"
  let collapse (s : String) : String :=
    String.intercalate " " ((s.split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty))
  return s!"(show {collapse tyTxt} from {collapse prfTxt})"

elab "#define_cert_simp_rules " listId:ident items:certRuleItem+ : command => do
  let mut strs : Array (TSyntax `term) := #[]
  for item in items do
    match item with
    | `(certRuleItem| | $id:ident : $ty:term := $prf:term) =>
      elabCommand (← `(command| theorem $id : $ty := $prf))
      let entry ← reprintCheckedShow ty.raw prf.raw
      strs := strs.push (Syntax.mkStrLit entry)
    | _ => throwUnsupportedSyntax
  elabCommand (← `(command| def $listId : List String := [$[$strs],*]))

#define_cert_simp_rules certInlineSimpRules
  | cert_and_ones :
      ∀ a : BitVec 64, a &&& 18446744073709551615#64 = a :=
    fun _ => BitVec.and_allOnes
  | cert_ones_and :
      ∀ a : BitVec 64, 18446744073709551615#64 &&& a = a :=
    fun _ => BitVec.allOnes_and
  | cert_or_ones :
      ∀ a : BitVec 64, a ||| 18446744073709551615#64 = 18446744073709551615#64 :=
    fun _ => BitVec.or_allOnes
  | cert_ones_or :
      ∀ a : BitVec 64, 18446744073709551615#64 ||| a = 18446744073709551615#64 :=
    fun _ => BitVec.allOnes_or
  | cert_xor_left_comm :
      ∀ a b c : BitVec 64, a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) :=
    fun a b c =>
      (BitVec.xor_assoc a b c).symm.trans
        ((congrArg (· ^^^ c) (BitVec.xor_comm a b)).trans (BitVec.xor_assoc b a c))
  | cert_xor_cancel_left :
      ∀ a b : BitVec 64, a ^^^ (a ^^^ b) = b :=
    fun a b =>
      (BitVec.xor_assoc a a b).symm.trans
        ((congrArg (· ^^^ b) (BitVec.xor_self (x := a))).trans (BitVec.zero_xor (x := b)))
  | cert_shiftLeft_lit :
      ∀ (a : BitVec 64) (k : Nat), a <<< k = a * BitVec.ofNat 64 (2 ^ k) :=
    fun a k =>
      (BitVec.shiftLeft_eq_mul_twoPow a k).trans
        (congrArg (a * ·)
          (BitVec.eq_of_toNat_eq
            ((BitVec.toNat_twoPow 64 k).trans (BitVec.toNat_ofNat (2 ^ k) 64).symm)))
  | cert_ushiftRight_lit :
      ∀ (a : BitVec 64) (k : Nat), k < 64 → a >>> k = a / BitVec.ofNat 64 (2 ^ k) :=
    fun a k hk =>
      (BitVec.udiv_twoPow_eq_of_lt hk).symm.trans
        (congrArg (a / ·)
          (BitVec.eq_of_toNat_eq
            ((BitVec.toNat_twoPow 64 k).trans (BitVec.toNat_ofNat (2 ^ k) 64).symm)))
  | cert_umod_pow2 :
      ∀ (a : BitVec 64) (c : Nat), c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 →
        a % BitVec.ofNat 64 c = a &&& BitVec.ofNat 64 (c - 1) :=
    fun a _c h h0 hc =>
      Exists.elim ((Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt h0)).mp h) fun k hk =>
        hk ▸ BitVec.eq_of_toNat_eq (
          let hcPow : 2 ^ k < 2 ^ 64 := hk ▸ hc;
          let hcSub : 2 ^ k - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hcPow;
          (BitVec.toNat_umod (x := a) (y := BitVec.ofNat 64 (2 ^ k))).trans
            ((congrArg (a.toNat % ·)
                ((BitVec.toNat_ofNat (2 ^ k) 64).trans (Nat.mod_eq_of_lt hcPow))).trans
              ((Nat.and_two_pow_sub_one_eq_mod a.toNat k).symm.trans
                ((congrArg (a.toNat &&& ·)
                    ((Nat.mod_eq_of_lt hcSub).symm.trans
                      (BitVec.toNat_ofNat (2 ^ k - 1) 64).symm)).trans
                  (BitVec.toNat_and (x := a) (y := BitVec.ofNat 64 (2 ^ k - 1))).symm))))
  | cert_mba_or_and :
      ∀ a b : BitVec 64, (a ||| b) + (a &&& b) = a + b :=
    (by
      intro a b;
      have hc : ∀ i : Nat, BitVec.carry i (a ||| b) (a &&& b) false = BitVec.carry i a b false :=
        (by
          apply Nat.rec;
          { simp };
          { intro j ih;
            rw [BitVec.carry_succ, BitVec.carry_succ, ih, BitVec.getLsbD_or, BitVec.getLsbD_and];
            cases a.getLsbD j <;> cases b.getLsbD j <;> cases BitVec.carry j a b false <;> rfl });
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add hi, BitVec.getLsbD_or, BitVec.getLsbD_and, hc i];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b false <;> rfl)
  | cert_mba_and_or :
      ∀ a b : BitVec 64, (a &&& b) + (a ||| b) = a + b :=
    (by
      intro a b;
      have hc : ∀ i : Nat, BitVec.carry i (a ||| b) (a &&& b) false = BitVec.carry i a b false :=
        (by
          apply Nat.rec;
          { simp };
          { intro j ih;
            rw [BitVec.carry_succ, BitVec.carry_succ, ih, BitVec.getLsbD_or, BitVec.getLsbD_and];
            cases a.getLsbD j <;> cases b.getLsbD j <;> cases BitVec.carry j a b false <;> rfl });
      rw [BitVec.add_comm (a &&& b) (a ||| b)];
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add hi, BitVec.getLsbD_or, BitVec.getLsbD_and, hc i];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b false <;> rfl)
  | cert_mba_xor_shl :
      ∀ a b : BitVec 64, (a ^^^ b) + (a &&& b) * 2#64 = a + b :=
    (by
      intro a b;
      let z : BitVec 64 := a &&& b;
      let y : BitVec 64 := z + z;
      change (a ^^^ b) + z * 2#64 = a + b;
      rw [show z * 2#64 = y from BitVec.mul_two];
      have hinv : ∀ i : Nat, i < 64 →
          (y.getLsbD i && BitVec.carry i (a ^^^ b) y false) = false ∧
          (y.getLsbD i ^^ BitVec.carry i (a ^^^ b) y false) = BitVec.carry i a b false :=
        (by
          apply Nat.rec;
          { intro h0;
            have hy0 : y.getLsbD 0 = false :=
              (by rw [BitVec.getLsbD_add h0, BitVec.carry_zero]; cases z.getLsbD 0 <;> rfl);
            rw [hy0, BitVec.carry_zero, BitVec.carry_zero];
            exact ⟨rfl, rfl⟩ };
          { intro j ih hj;
            obtain ⟨hd, hx⟩ := ih (Nat.lt_of_succ_lt hj);
            have hdbl : y.getLsbD j.succ = (a.getLsbD j && b.getLsbD j) :=
              (by
                have h1 : y.getLsbD j.succ = z.getLsbD j :=
                  (by
                    rw [BitVec.getLsbD_add hj, BitVec.carry_succ];
                    cases z.getLsbD j.succ <;> cases z.getLsbD j <;> cases BitVec.carry j z z false <;> rfl);
                exact h1.trans (BitVec.getLsbD_and (x := a) (y := b) (i := j)));
            rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.getLsbD_xor, hdbl];
            revert hd hx;
            generalize y.getLsbD j = u;
            generalize BitVec.carry j (a ^^^ b) y false = c;
            generalize BitVec.carry j a b false = r;
            cases a.getLsbD j <;> cases b.getLsbD j <;> cases u <;> cases c <;> cases r <;>
              (intro h1 h2; cases h1 <;> cases h2 <;> exact ⟨rfl, rfl⟩) });
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_add hi (a ^^^ b) y, BitVec.getLsbD_add hi a b, BitVec.getLsbD_xor, (hinv i hi).2];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b false <;> rfl)
  | cert_mba_or_and_comm :
      ∀ a b : BitVec 64, (a ||| b) + (b &&& a) = a + b :=
    (by
      intro a b;
      have hc : ∀ i : Nat, BitVec.carry i (a ||| b) (b &&& a) false = BitVec.carry i a b false :=
        (by
          apply Nat.rec;
          { simp };
          { intro j ih;
            rw [BitVec.carry_succ, BitVec.carry_succ, ih, BitVec.getLsbD_or, BitVec.getLsbD_and];
            cases a.getLsbD j <;> cases b.getLsbD j <;> cases BitVec.carry j a b false <;> rfl });
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add hi, BitVec.getLsbD_or, BitVec.getLsbD_and, hc i];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b false <;> rfl)
  | cert_mba_and_or_comm :
      ∀ a b : BitVec 64, (a &&& b) + (b ||| a) = a + b :=
    (by
      intro a b;
      have hc : ∀ i : Nat, BitVec.carry i (b ||| a) (a &&& b) false = BitVec.carry i a b false :=
        (by
          apply Nat.rec;
          { simp };
          { intro j ih;
            rw [BitVec.carry_succ, BitVec.carry_succ, ih, BitVec.getLsbD_or, BitVec.getLsbD_and];
            cases a.getLsbD j <;> cases b.getLsbD j <;> cases BitVec.carry j a b false <;> rfl });
      rw [BitVec.add_comm (a &&& b) (b ||| a)];
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add hi, BitVec.getLsbD_or, BitVec.getLsbD_and, hc i];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b false <;> rfl)
  | cert_mba_xor_two_mul :
      ∀ a b : BitVec 64, (a ^^^ b) + 2#64 * (a &&& b) = a + b :=
    (by
      intro a b;
      let z : BitVec 64 := a &&& b;
      let y : BitVec 64 := z + z;
      change (a ^^^ b) + 2#64 * z = a + b;
      rw [BitVec.mul_comm 2#64 z, show z * 2#64 = y from BitVec.mul_two];
      have hinv : ∀ i : Nat, i < 64 →
          (y.getLsbD i && BitVec.carry i (a ^^^ b) y false) = false ∧
          (y.getLsbD i ^^ BitVec.carry i (a ^^^ b) y false) = BitVec.carry i a b false :=
        (by
          apply Nat.rec;
          { intro h0;
            have hy0 : y.getLsbD 0 = false :=
              (by rw [BitVec.getLsbD_add h0, BitVec.carry_zero]; cases z.getLsbD 0 <;> rfl);
            rw [hy0, BitVec.carry_zero, BitVec.carry_zero];
            exact ⟨rfl, rfl⟩ };
          { intro j ih hj;
            obtain ⟨hd, hx⟩ := ih (Nat.lt_of_succ_lt hj);
            have hdbl : y.getLsbD j.succ = (a.getLsbD j && b.getLsbD j) :=
              (by
                have h1 : y.getLsbD j.succ = z.getLsbD j :=
                  (by
                    rw [BitVec.getLsbD_add hj, BitVec.carry_succ];
                    cases z.getLsbD j.succ <;> cases z.getLsbD j <;> cases BitVec.carry j z z false <;> rfl);
                exact h1.trans (BitVec.getLsbD_and (x := a) (y := b) (i := j)));
            rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.getLsbD_xor, hdbl];
            revert hd hx;
            generalize y.getLsbD j = u;
            generalize BitVec.carry j (a ^^^ b) y false = c;
            generalize BitVec.carry j a b false = r;
            cases a.getLsbD j <;> cases b.getLsbD j <;> cases u <;> cases c <;> cases r <;>
              (intro h1 h2; cases h1 <;> cases h2 <;> exact ⟨rfl, rfl⟩) });
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_add hi (a ^^^ b) y, BitVec.getLsbD_add hi a b, BitVec.getLsbD_xor, (hinv i hi).2];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b false <;> rfl)
  | cert_mba_xor_two_mul_comm :
      ∀ a b : BitVec 64, (a ^^^ b) + 2#64 * (b &&& a) = b + a :=
    (by
      intro a b;
      let z : BitVec 64 := b &&& a;
      let y : BitVec 64 := z + z;
      change (a ^^^ b) + 2#64 * z = b + a;
      rw [BitVec.xor_comm a b, BitVec.mul_comm 2#64 z, show z * 2#64 = y from BitVec.mul_two];
      have hinv : ∀ i : Nat, i < 64 →
          (y.getLsbD i && BitVec.carry i (b ^^^ a) y false) = false ∧
          (y.getLsbD i ^^ BitVec.carry i (b ^^^ a) y false) = BitVec.carry i b a false :=
        (by
          apply Nat.rec;
          { intro h0;
            have hy0 : y.getLsbD 0 = false :=
              (by rw [BitVec.getLsbD_add h0, BitVec.carry_zero]; cases z.getLsbD 0 <;> rfl);
            rw [hy0, BitVec.carry_zero, BitVec.carry_zero];
            exact ⟨rfl, rfl⟩ };
          { intro j ih hj;
            obtain ⟨hd, hx⟩ := ih (Nat.lt_of_succ_lt hj);
            have hdbl : y.getLsbD j.succ = (b.getLsbD j && a.getLsbD j) :=
              (by
                have h1 : y.getLsbD j.succ = z.getLsbD j :=
                  (by
                    rw [BitVec.getLsbD_add hj, BitVec.carry_succ];
                    cases z.getLsbD j.succ <;> cases z.getLsbD j <;> cases BitVec.carry j z z false <;> rfl);
                exact h1.trans (BitVec.getLsbD_and (x := b) (y := a) (i := j)));
            rw [BitVec.carry_succ, BitVec.carry_succ, BitVec.getLsbD_xor, hdbl];
            revert hd hx;
            generalize y.getLsbD j = u;
            generalize BitVec.carry j (b ^^^ a) y false = c;
            generalize BitVec.carry j b a false = r;
            cases b.getLsbD j <;> cases a.getLsbD j <;> cases u <;> cases c <;> cases r <;>
              (intro h1 h2; cases h1 <;> cases h2 <;> exact ⟨rfl, rfl⟩) });
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_add hi (b ^^^ a) y, BitVec.getLsbD_add hi b a, BitVec.getLsbD_xor, (hinv i hi).2];
      cases b.getLsbD i <;> cases a.getLsbD i <;> cases BitVec.carry i b a false <;> rfl)
  | cert_and_or_distrib_right :
      ∀ a b c : BitVec 64, (a ||| b) &&& c = (a &&& c) ||| (b &&& c) :=
    (by
      intro a b c;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl)
  | cert_and_xor_distrib_right :
      ∀ a b c : BitVec 64, (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) :=
    (by
      intro a b c;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl)
  | cert_disjoint_mask_add_eq_or :
      ∀ (a b : BitVec 64) (m1 m2 : Nat), m1 &&& m2 = 0 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        (a &&& BitVec.ofNat 64 m1) + (b &&& BitVec.ofNat 64 m2) =
          (a &&& BitVec.ofNat 64 m1) ||| (b &&& BitVec.ofNat 64 m2) :=
    (by
      intro a b m1 m2 hm h1 h2;
      let k1 : BitVec 64 := BitVec.ofNat 64 m1;
      let k2 : BitVec 64 := BitVec.ofNat 64 m2;
      let x : BitVec 64 := a &&& k1;
      let y : BitVec 64 := b &&& k2;
      change x + y = x ||| y;
      have hk0 : k1 &&& k2 = 0#64 :=
        BitVec.eq_of_toNat_eq (
          (BitVec.toNat_and (x := k1) (y := k2)).trans
            ((congrArg (· &&& k2.toNat) ((BitVec.toNat_ofNat m1 64).trans (Nat.mod_eq_of_lt h1))).trans
              ((congrArg (m1 &&& ·) ((BitVec.toNat_ofNat m2 64).trans (Nat.mod_eq_of_lt h2))).trans hm)));
      have hdisj : ∀ j : Nat, (x.getLsbD j && y.getLsbD j) = false :=
        (by
          intro j;
          have hkj : (k1.getLsbD j && k2.getLsbD j) = false :=
            (by rw [← BitVec.getLsbD_and, hk0, BitVec.getLsbD_zero]);
          rw [BitVec.getLsbD_and (x := a) (y := k1), BitVec.getLsbD_and (x := b) (y := k2)];
          revert hkj;
          cases k1.getLsbD j <;> cases k2.getLsbD j <;> cases a.getLsbD j <;> cases b.getLsbD j <;>
            (intro h; cases h <;> rfl));
      have hc : ∀ j : Nat, BitVec.carry j x y false = false :=
        (by
          apply Nat.rec;
          { exact BitVec.carry_zero };
          { intro j ih;
            rw [BitVec.carry_succ, ih];
            have hdj := hdisj j;
            revert hdj;
            cases x.getLsbD j <;> cases y.getLsbD j <;> (intro h; cases h <;> rfl) });
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_add hi, hc i, BitVec.getLsbD_or];
      have hdi := hdisj i;
      revert hdi;
      cases x.getLsbD i <;> cases y.getLsbD i <;> (intro h; cases h <;> rfl))
  | cert_disjoint_mask_or_eq_xor :
      ∀ (a b : BitVec 64) (m1 m2 : Nat), m1 &&& m2 = 0 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        (a &&& BitVec.ofNat 64 m1) ||| (b &&& BitVec.ofNat 64 m2) =
          (a &&& BitVec.ofNat 64 m1) ^^^ (b &&& BitVec.ofNat 64 m2) :=
    (by
      intro a b m1 m2 hm h1 h2;
      let k1 : BitVec 64 := BitVec.ofNat 64 m1;
      let k2 : BitVec 64 := BitVec.ofNat 64 m2;
      let x : BitVec 64 := a &&& k1;
      let y : BitVec 64 := b &&& k2;
      change x ||| y = x ^^^ y;
      have hk0 : k1 &&& k2 = 0#64 :=
        BitVec.eq_of_toNat_eq (
          (BitVec.toNat_and (x := k1) (y := k2)).trans
            ((congrArg (· &&& k2.toNat) ((BitVec.toNat_ofNat m1 64).trans (Nat.mod_eq_of_lt h1))).trans
              ((congrArg (m1 &&& ·) ((BitVec.toNat_ofNat m2 64).trans (Nat.mod_eq_of_lt h2))).trans hm)));
      have hdisj : ∀ j : Nat, (x.getLsbD j && y.getLsbD j) = false :=
        (by
          intro j;
          have hkj : (k1.getLsbD j && k2.getLsbD j) = false :=
            (by rw [← BitVec.getLsbD_and, hk0, BitVec.getLsbD_zero]);
          rw [BitVec.getLsbD_and (x := a) (y := k1), BitVec.getLsbD_and (x := b) (y := k2)];
          revert hkj;
          cases k1.getLsbD j <;> cases k2.getLsbD j <;> cases a.getLsbD j <;> cases b.getLsbD j <;>
            (intro h; cases h <;> rfl));
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_or, BitVec.getLsbD_xor];
      have hdi := hdisj i;
      revert hdi;
      cases x.getLsbD i <;> cases y.getLsbD i <;> (intro h; cases h <;> rfl))

end LeanNative.Certs.WordCertLemmas
