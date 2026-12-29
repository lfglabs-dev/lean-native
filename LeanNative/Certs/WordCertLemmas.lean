import Lean

/-!
# Kernel-Checked Certificate Algebra Lemmas (`LeanNative.Certs.WordCertLemmas`)

Eliminates raw string-emitted `private theorem lnir_*` preamble declarations from
`LeanNative/Driver/Optimize.lean` (Island #3). Every certificate rewrite rule is elaborated and
kernel-checked at `LeanNative` compile time via `#define_cert_simp_rules`, which both:
1. Elaborates and kernel-checks `<prf> : <ty>` in `LeanNative` (exposed as explicit
   kernel-checked theorems audited in `AxiomAudit.lean`), and
2. Renders the checked syntax directly into a once-per-file `private theorem <id> : <ty> := <prf>`
   header declaration plus short rule identifier lists (`certUInt64RuleNames`, `certPass1RuleNames`,
   `certShiftNormRuleNames`, `certPass2RuleNames`) for standalone `Init`-only Stage-1 (`@[csimp]`)
   and Stage-2 (`_lnir_veir_cert`) three-phase `simp only` replay.
-/

namespace LeanNative.Certs.WordCertLemmas

open Lean Elab Command

syntax certRuleItem := "| " ident " : " term " := " term

private def reprintCheckedDecl (nm : Name) (tyStx prfStx : Syntax) : CommandElabM String := do
  let some tyTxt := tyStx.reprint | throwError "cannot reprint checked certificate lemma type"
  let some prfTxt := prfStx.reprint | throwError "cannot reprint checked certificate lemma proof"
  return s!"private theorem {nm} :\n{tyTxt.trimAscii}\n:=\n{prfTxt.trimAscii}\n"

elab "#define_cert_simp_rules " declsId:ident namesId:ident items:certRuleItem+ : command => do
  let mut declStrs : Array (TSyntax `term) := #[]
  let mut nameStrs : Array (TSyntax `term) := #[]
  for item in items do
    match item with
    | `(certRuleItem| | $id:ident : $ty:term := $prf:term) =>
      elabCommand (← `(command| theorem $id : $ty := $prf))
      let declEntry ← reprintCheckedDecl id.getId ty.raw prf.raw
      declStrs := declStrs.push (Syntax.mkStrLit declEntry)
      nameStrs := nameStrs.push (Syntax.mkStrLit id.getId.toString)
    | _ => throwUnsupportedSyntax
  elabCommand (← `(command| def $declsId : List String := [$[$declStrs],*]))
  elabCommand (← `(command| def $namesId : List String := [$[$nameStrs],*]))

/-! ## Stage-1 `UInt64 → BitVec 64` Transport Rules -/

#define_cert_simp_rules certUInt64HeaderDecls certUInt64RuleNames
  | cert_u64_toBitVec_cond :
      ∀ (b : Bool) (x y : UInt64), (cond b x y).toBitVec = cond b x.toBitVec y.toBitVec :=
    (by intro b _ _; cases b <;> rfl)
  | cert_u64_beq_toBitVec :
      ∀ (x y : UInt64), (x == y) = (x.toBitVec == y.toBitVec) :=
    (by
      intro x y;
      cases h1 : (x == y) <;> cases h2 : (x.toBitVec == y.toBitVec) <;> try rfl;
      { exact False.elim ((beq_eq_false_iff_ne.mp h1) (UInt64.toBitVec_inj.mp (beq_iff_eq.mp h2))) };
      { exact False.elim ((beq_eq_false_iff_ne.mp h2) (congrArg UInt64.toBitVec (beq_iff_eq.mp h1))) })
  | cert_u64_bne_toBitVec :
      ∀ (x y : UInt64), (x != y) = (x.toBitVec != y.toBitVec) :=
    (by
      intro x y;
      change (!(x == y)) = (!(x.toBitVec == y.toBitVec));
      exact congrArg Bool.not (cert_u64_beq_toBitVec x y))

/-! ## Phase-1 `BitVec 64` Rules (MBA, Disjoint-Mask/Lit, Power-of-2 & 2-Adic Hensel Odd Divisibility)
Runs before AC commutation / mask distribution so MBA `(p ||| z) + (p &&& z)` and disjoint-mask
patterns match intact even on compound Boolean operands `p = x ^^^ y` or `p = x ||| y`. -/

#define_cert_simp_rules certPass1HeaderDecls certPass1RuleNames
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
      rw [BitVec.add_comm (a &&& b) (a ||| b)];
      exact cert_mba_or_and a b)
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
      rw [BitVec.and_comm b a];
      exact cert_mba_or_and a b)
  | cert_mba_and_or_comm :
      ∀ a b : BitVec 64, (a &&& b) + (b ||| a) = a + b :=
    (by
      intro a b;
      rw [BitVec.or_comm b a];
      exact cert_mba_and_or a b)
  | cert_mba_xor_two_mul :
      ∀ a b : BitVec 64, (a ^^^ b) + 2#64 * (a &&& b) = a + b :=
    (by
      intro a b;
      rw [BitVec.mul_comm 2#64 (a &&& b)];
      exact cert_mba_xor_shl a b)
  | cert_mba_xor_two_mul_comm :
      ∀ a b : BitVec 64, (a ^^^ b) + 2#64 * (b &&& a) = b + a :=
    (by
      intro a b;
      rw [BitVec.xor_comm a b, BitVec.mul_comm 2#64 (b &&& a)];
      exact cert_mba_xor_shl b a)
  | cert_mba_xor_shl1 :
      ∀ a b : BitVec 64, (a ^^^ b) + ((a &&& b) <<< 1) = a + b :=
    (by
      intro a b;
      have h1 : (a &&& b) <<< 1 = (a &&& b) * 2#64 :=
        (BitVec.shiftLeft_eq_mul_twoPow (a &&& b) 1).trans rfl;
      rw [h1];
      exact cert_mba_xor_shl a b)
  | cert_mba_xor_shl1_comm :
      ∀ a b : BitVec 64, (a ^^^ b) + ((b &&& a) <<< 1) = b + a :=
    (by
      intro a b;
      rw [BitVec.xor_comm a b];
      exact cert_mba_xor_shl1 b a)
  | cert_mba_shl1_xor :
      ∀ a b : BitVec 64, ((a &&& b) <<< 1) + (a ^^^ b) = a + b :=
    (by
      intro a b;
      rw [BitVec.add_comm ((a &&& b) <<< 1) (a ^^^ b)];
      exact cert_mba_xor_shl1 a b)
  | cert_mba_shl1_xor_comm :
      ∀ a b : BitVec 64, ((b &&& a) <<< 1) + (a ^^^ b) = b + a :=
    (by
      intro a b;
      rw [BitVec.add_comm ((b &&& a) <<< 1) (a ^^^ b)];
      exact cert_mba_xor_shl1_comm a b)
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
  | cert_disjoint_mask_lit_add_eq_or :
      ∀ (a : BitVec 64) (m1 m2 : Nat), m1 &&& m2 = 0 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        (a &&& BitVec.ofNat 64 m1) + BitVec.ofNat 64 m2 =
          (a &&& BitVec.ofNat 64 m1) ||| BitVec.ofNat 64 m2 :=
    (by
      intro a m1 m2 hm h1 h2;
      have h := cert_disjoint_mask_add_eq_or a 18446744073709551615#64 m1 m2 hm h1 h2;
      rw [cert_ones_and] at h;
      exact h)
  | cert_disjoint_lit_mask_add_eq_or :
      ∀ (b : BitVec 64) (m1 m2 : Nat), m1 &&& m2 = 0 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        BitVec.ofNat 64 m1 + (b &&& BitVec.ofNat 64 m2) =
          BitVec.ofNat 64 m1 ||| (b &&& BitVec.ofNat 64 m2) :=
    (by
      intro b m1 m2 hm h1 h2;
      have h := cert_disjoint_mask_add_eq_or 18446744073709551615#64 b m1 m2 hm h1 h2;
      rw [cert_ones_and] at h;
      exact h)
  | cert_disjoint_mask_lit_or_eq_xor :
      ∀ (a : BitVec 64) (m1 m2 : Nat), m1 &&& m2 = 0 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        (a &&& BitVec.ofNat 64 m1) ||| BitVec.ofNat 64 m2 =
          (a &&& BitVec.ofNat 64 m1) ^^^ BitVec.ofNat 64 m2 :=
    (by
      intro a m1 m2 hm h1 h2;
      have h := cert_disjoint_mask_or_eq_xor a 18446744073709551615#64 m1 m2 hm h1 h2;
      rw [cert_ones_and] at h;
      exact h)
  | cert_disjoint_lit_mask_or_eq_xor :
      ∀ (b : BitVec 64) (m1 m2 : Nat), m1 &&& m2 = 0 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        BitVec.ofNat 64 m1 ||| (b &&& BitVec.ofNat 64 m2) =
          BitVec.ofNat 64 m1 ^^^ (b &&& BitVec.ofNat 64 m2) :=
    (by
      intro b m1 m2 hm h1 h2;
      have h := cert_disjoint_mask_or_eq_xor 18446744073709551615#64 b m1 m2 hm h1 h2;
      rw [cert_ones_and] at h;
      exact h)
  | cert_urem_odd_eq_zero :
      ∀ (x : BitVec 64) (d : Nat), d % 2 = 1 → 1 < d → d < 2 ^ 64 →
        (x % BitVec.ofNat 64 d == 0#64) =
          BitVec.ule
            (x *
              (let dv := BitVec.ofNat 64 d;
               let u := 1#64 - dv;
               let u2 := u * u;
               let u4 := u2 * u2;
               let u8 := u4 * u4;
               let u16 := u8 * u8;
               let u32 := u16 * u16;
               (1#64 + u) * (1#64 + u2) * (1#64 + u4) * (1#64 + u8) * (1#64 + u16) * (1#64 + u32)))
            (BitVec.ofNat 64 ((2 ^ 64 - 1) / d)) :=
    (by
      intro x d hodd h1 hd;
      let dv : BitVec 64 := BitVec.ofNat 64 d;
      let u : BitVec 64 := 1#64 - dv;
      let u2 : BitVec 64 := u * u;
      let u4 : BitVec 64 := u2 * u2;
      let u8 : BitVec 64 := u4 * u4;
      let u16 : BitVec 64 := u8 * u8;
      let u32 : BitVec 64 := u16 * u16;
      let inv : BitVec 64 :=
        (1#64 + u) * (1#64 + u2) * (1#64 + u4) * (1#64 + u8) * (1#64 + u16) * (1#64 + u32);
      change (x % dv == 0#64) = BitVec.ule (x * inv) (BitVec.ofNat 64 ((2 ^ 64 - 1) / d));
      rw [BitVec.mul_comm x inv];
      have hneg_mul : ∀ a b : BitVec 64, (-a) * b = -(a * b) :=
        (by
          intro a b;
          have h0 : (a + (-a)) * b = 0#64 := by rw [BitVec.add_right_neg, BitVec.zero_mul];
          rw [BitVec.add_mul] at h0;
          have h2 := congrArg (-(a * b) + ·) h0;
          simp only [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add, BitVec.add_zero] at h2;
          exact h2);
      have hsq : ∀ z : BitVec 64, (1#64 - z) * (1#64 + z) = 1#64 - z * z :=
        (by
          intro z;
          simp only [BitVec.sub_eq_add_neg, BitVec.add_mul, BitVec.one_mul, BitVec.mul_add,
            BitVec.mul_one, hneg_mul];
          rw [BitVec.add_assoc 1#64 (-z) (z + -(z * z)),
              ← BitVec.add_assoc (-z) z (-(z * z)), BitVec.add_left_neg, BitVec.zero_add]);
      have h1u : 1#64 - u = dv :=
        (by
          change 1#64 - (1#64 - dv) = dv;
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, ← BitVec.add_assoc,
            BitVec.add_right_neg, BitVec.zero_add]);
      have htele : dv * inv = 1#64 - u32 * u32 :=
        (by rw [← h1u]; simp only [inv, ← BitVec.mul_assoc, hsq, u2, u4, u8, u16, u32]);
      have hu_even : ∃ q : BitVec 64, u = 2#64 * q :=
        (by
          refine ⟨BitVec.ofNat 64 ((2 ^ 64 + 1 - d) / 2), ?_⟩;
          apply BitVec.eq_of_toNat_eq;
          simp only [u, dv, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat];
          omega);
      have hu64 : u32 * u32 = 0#64 :=
        (by
          obtain ⟨q, hq⟩ := hu_even;
          have hstep : ∀ (c w : BitVec 64), (c * w) * (c * w) = (c * c) * (w * w) :=
            (by
              intro c w;
              rw [BitVec.mul_assoc c w (c * w), ← BitVec.mul_assoc w c w, BitVec.mul_comm w c,
                  BitVec.mul_assoc c w w, ← BitVec.mul_assoc c c (w * w)]);
          let q2 := q * q;
          let q4 := q2 * q2;
          let q8 := q4 * q4;
          let q16 := q8 * q8;
          have h2 : u2 = 4#64 * q2 := by change u * u = _; rw [hq, hstep]; rfl;
          have h4 : u4 = 16#64 * q4 := by change u2 * u2 = _; rw [h2, hstep]; rfl;
          have h8 : u8 = 256#64 * q8 := by change u4 * u4 = _; rw [h4, hstep]; rfl;
          have h16 : u16 = 65536#64 * q16 := by change u8 * u8 = _; rw [h8, hstep]; rfl;
          have h32 : u32 = 4294967296#64 * (q16 * q16) := by change u16 * u16 = _; rw [h16, hstep]; rfl;
          rw [h32, hstep];
          have hz : (4294967296#64 : BitVec 64) * 4294967296#64 = 0#64 := rfl;
          rw [hz, BitVec.zero_mul]);
      have h1' : dv * inv = 1#64 := by rw [htele, hu64, BitVec.sub_zero];
      have hd_toNat : dv.toNat = d := by simp [dv, Nat.mod_eq_of_lt hd];
      have hinv : (d * (inv * x).toNat) % (2 ^ 64) = x.toNat :=
        (by
          have hmul : dv * (inv * x) = x := by rw [← BitVec.mul_assoc, h1', BitVec.one_mul];
          have htn := congrArg BitVec.toNat hmul;
          rw [BitVec.toNat_mul, hd_toNat] at htn;
          exact htn);
      have hbnd_lt : (2 ^ 64 - 1) / d < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self (2 ^ 64 - 1) d) (by omega);
      have hbnd_toNat : (BitVec.ofNat 64 ((2 ^ 64 - 1) / d)).toNat = (2 ^ 64 - 1) / d := by
        simp [Nat.mod_eq_of_lt hbnd_lt];
      cases hL : (x % dv == 0#64) <;> cases hR : BitVec.ule (inv * x) (BitVec.ofNat 64 ((2 ^ 64 - 1) / d)) <;> try rfl;
      { exfalso;
        have hmod_ne : x.toNat % d ≠ 0 :=
          (by
            intro h0;
            have heq : x % dv = 0#64 := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_umod, hd_toNat, h0];
            exact (beq_eq_false_iff_ne.mp hL) heq);
        have hle : (inv * x).toNat ≤ (2 ^ 64 - 1) / d :=
          (by
            have hle_bv : (inv * x).toNat ≤ (BitVec.ofNat 64 ((2 ^ 64 - 1) / d)).toNat := by
              simpa [BitVec.ule] using hR;
            simpa [hbnd_toNat] using hle_bv);
        have hprod_le : d * (inv * x).toNat ≤ 2 ^ 64 - 1 :=
          Nat.le_trans (Nat.mul_le_mul_left d hle) (Nat.mul_div_le (2 ^ 64 - 1) d);
        have hprod_lt : d * (inv * x).toNat < 2 ^ 64 := by omega;
        rw [Nat.mod_eq_of_lt hprod_lt] at hinv;
        rw [← hinv, Nat.mul_mod_right] at hmod_ne;
        exact hmod_ne rfl };
      { exfalso;
        have hmod0 : x.toNat % d = 0 :=
          (by
            have heq : x % dv = 0#64 := beq_iff_eq.mp hL;
            have htn := congrArg BitVec.toNat heq;
            simpa [BitVec.toNat_umod, hd_toNat] using htn);
        have hgt : (2 ^ 64 - 1) / d < (inv * x).toNat :=
          (by
            have hnot : ¬ (inv * x).toNat ≤ (BitVec.ofNat 64 ((2 ^ 64 - 1) / d)).toNat := by
              simpa [BitVec.ule] using hR;
            rw [hbnd_toNat] at hnot;
            omega);
        let q := x.toNat / d;
        have hxq : x.toNat = d * q := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod0)).symm;
        have hq_le : q ≤ (2 ^ 64 - 1) / d := Nat.div_le_div_right (by have := x.isLt; omega);
        have hq_lt : q < 2 ^ 64 := Nat.lt_of_le_of_lt hq_le hbnd_lt;
        have hinv_eq_q : (inv * x).toNat = q :=
          (by
            have hx_bv : x = dv * BitVec.ofNat 64 q :=
              (by
                apply BitVec.eq_of_toNat_eq;
                simp [BitVec.toNat_mul, hd_toNat, Nat.mod_eq_of_lt hq_lt, ← hxq, Nat.mod_eq_of_lt x.isLt]);
            have hq_bv : inv * x = BitVec.ofNat 64 q :=
              (by
                rw [hx_bv, ← BitVec.mul_assoc inv dv (BitVec.ofNat 64 q),
                    BitVec.mul_comm inv dv, h1', BitVec.one_mul]);
            have htn := congrArg BitVec.toNat hq_bv;
            simpa [Nat.mod_eq_of_lt hq_lt] using htn);
        omega })
  | cert_zero_eq_urem_odd :
      ∀ (x : BitVec 64) (d : Nat), d % 2 = 1 → 1 < d → d < 2 ^ 64 →
        (0#64 == x % BitVec.ofNat 64 d) =
          BitVec.ule
            (x *
              (let dv := BitVec.ofNat 64 d;
               let u := 1#64 - dv;
               let u2 := u * u;
               let u4 := u2 * u2;
               let u8 := u4 * u4;
               let u16 := u8 * u8;
               let u32 := u16 * u16;
               (1#64 + u) * (1#64 + u2) * (1#64 + u4) * (1#64 + u8) * (1#64 + u16) * (1#64 + u32)))
            (BitVec.ofNat 64 ((2 ^ 64 - 1) / d)) :=
    (by
      intro x d hodd h1 hd;
      have hcomm : (0#64 == x % BitVec.ofNat 64 d) = (x % BitVec.ofNat 64 d == 0#64) :=
        (by
          cases h1' : (0#64 == x % BitVec.ofNat 64 d) <;> cases h2' : (x % BitVec.ofNat 64 d == 0#64) <;> try rfl;
          { exact False.elim ((beq_eq_false_iff_ne.mp h1') (beq_iff_eq.mp h2').symm) };
          { exact False.elim ((beq_eq_false_iff_ne.mp h2') (beq_iff_eq.mp h1').symm) });
      exact hcomm.trans (cert_urem_odd_eq_zero x d hodd h1 hd))
  | cert_urem_odd_ne_zero :
      ∀ (x : BitVec 64) (d : Nat), d % 2 = 1 → 1 < d → d < 2 ^ 64 →
        (x % BitVec.ofNat 64 d != 0#64) =
          BitVec.ult
            (BitVec.ofNat 64 ((2 ^ 64 - 1) / d))
            (x *
              (let dv := BitVec.ofNat 64 d;
               let u := 1#64 - dv;
               let u2 := u * u;
               let u4 := u2 * u2;
               let u8 := u4 * u4;
               let u16 := u8 * u8;
               let u32 := u16 * u16;
               (1#64 + u) * (1#64 + u2) * (1#64 + u4) * (1#64 + u8) * (1#64 + u16) * (1#64 + u32))) :=
    (by
      intro x d hodd h1 hd;
      let bnd := BitVec.ofNat 64 ((2 ^ 64 - 1) / d);
      let prod :=
        x *
          (let dv := BitVec.ofNat 64 d;
           let u := 1#64 - dv;
           let u2 := u * u;
           let u4 := u2 * u2;
           let u8 := u4 * u4;
           let u16 := u8 * u8;
           let u32 := u16 * u16;
           (1#64 + u) * (1#64 + u2) * (1#64 + u4) * (1#64 + u8) * (1#64 + u16) * (1#64 + u32));
      have heq := cert_urem_odd_eq_zero x d hodd h1 hd;
      change (!(x % BitVec.ofNat 64 d == 0#64)) = BitVec.ult bnd prod;
      rw [heq];
      change (!(BitVec.ule prod bnd)) = BitVec.ult bnd prod;
      cases h1' : BitVec.ule prod bnd <;> cases h2' : BitVec.ult bnd prod <;> try rfl;
      { exfalso;
        have hnot1 : ¬ prod.toNat ≤ bnd.toNat := by simpa [BitVec.ule] using h1';
        have hnot2 : ¬ bnd.toNat < prod.toNat := by simpa [BitVec.ult] using h2';
        omega };
      { exfalso;
        have hle : prod.toNat ≤ bnd.toNat := by simpa [BitVec.ule] using h1';
        have hlt : bnd.toNat < prod.toNat := by simpa [BitVec.ult] using h2';
        omega })
  | cert_zero_ne_urem_odd :
      ∀ (x : BitVec 64) (d : Nat), d % 2 = 1 → 1 < d → d < 2 ^ 64 →
        (0#64 != x % BitVec.ofNat 64 d) =
          BitVec.ult
            (BitVec.ofNat 64 ((2 ^ 64 - 1) / d))
            (x *
              (let dv := BitVec.ofNat 64 d;
               let u := 1#64 - dv;
               let u2 := u * u;
               let u4 := u2 * u2;
               let u8 := u4 * u4;
               let u16 := u8 * u8;
               let u32 := u16 * u16;
               (1#64 + u) * (1#64 + u2) * (1#64 + u4) * (1#64 + u8) * (1#64 + u16) * (1#64 + u32))) :=
    (by
      intro x d hodd h1 hd;
      have hcomm : (0#64 != x % BitVec.ofNat 64 d) = (x % BitVec.ofNat 64 d != 0#64) :=
        (by
          change (!(0#64 == x % BitVec.ofNat 64 d)) = (!(x % BitVec.ofNat 64 d == 0#64));
          apply congrArg Bool.not;
          cases h1' : (0#64 == x % BitVec.ofNat 64 d) <;> cases h2' : (x % BitVec.ofNat 64 d == 0#64) <;> try rfl;
          { exact False.elim ((beq_eq_false_iff_ne.mp h1') (beq_iff_eq.mp h2').symm) };
          { exact False.elim ((beq_eq_false_iff_ne.mp h2') (beq_iff_eq.mp h1').symm) });
      exact hcomm.trans (cert_urem_odd_ne_zero x d hodd h1 hd))

/-! ## Phase-2 `BitVec 64` Shift-over-Bitwise Homomorphism & Shift-Composition Rules
Pushes shifts across `&&&`, `|||`, `^^^` and composes nested shifts before Phase-3 converts shifts
into power-of-2 multiplication/division, enabling multi-hop `Tnum64` mask-shift-mask replay. -/

#define_cert_simp_rules certShiftNormHeaderDecls certShiftNormRuleNames
  | cert_and_const_ushiftRight :
      ∀ (a : BitVec 64) (m k : Nat),
        (a &&& BitVec.ofNat 64 m) >>> k = (a >>> k) &&& (BitVec.ofNat 64 m >>> k) :=
    (by
      intro a m k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_and,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight])
  | cert_const_and_ushiftRight :
      ∀ (m : Nat) (a : BitVec 64) (k : Nat),
        (BitVec.ofNat 64 m &&& a) >>> k = (BitVec.ofNat 64 m >>> k) &&& (a >>> k) :=
    (by
      intro m a k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_and,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight])
  | cert_or_const_ushiftRight :
      ∀ (a : BitVec 64) (m k : Nat),
        (a ||| BitVec.ofNat 64 m) >>> k = (a >>> k) ||| (BitVec.ofNat 64 m >>> k) :=
    (by
      intro a m k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_or,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight])
  | cert_const_or_ushiftRight :
      ∀ (m : Nat) (a : BitVec 64) (k : Nat),
        (BitVec.ofNat 64 m ||| a) >>> k = (BitVec.ofNat 64 m >>> k) ||| (a >>> k) :=
    (by
      intro m a k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_or,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight])
  | cert_xor_const_ushiftRight :
      ∀ (a : BitVec 64) (m k : Nat),
        (a ^^^ BitVec.ofNat 64 m) >>> k = (a >>> k) ^^^ (BitVec.ofNat 64 m >>> k) :=
    (by
      intro a m k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight])
  | cert_const_xor_ushiftRight :
      ∀ (m : Nat) (a : BitVec 64) (k : Nat),
        (BitVec.ofNat 64 m ^^^ a) >>> k = (BitVec.ofNat 64 m >>> k) ^^^ (a >>> k) :=
    (by
      intro m a k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight])
  | cert_and_const_shiftLeft :
      ∀ (a : BitVec 64) (m k : Nat),
        (a &&& BitVec.ofNat 64 m) <<< k = (a <<< k) &&& (BitVec.ofNat 64 m <<< k) :=
    (by
      intro a m k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_and,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft];
      by_cases hik : i < k <;> simp [hi, hik])
  | cert_const_and_shiftLeft :
      ∀ (m : Nat) (a : BitVec 64) (k : Nat),
        (BitVec.ofNat 64 m &&& a) <<< k = (BitVec.ofNat 64 m <<< k) &&& (a <<< k) :=
    (by
      intro m a k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_and,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft];
      by_cases hik : i < k <;> simp [hi, hik])
  | cert_or_const_shiftLeft :
      ∀ (a : BitVec 64) (m k : Nat),
        (a ||| BitVec.ofNat 64 m) <<< k = (a <<< k) ||| (BitVec.ofNat 64 m <<< k) :=
    (by
      intro a m k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft];
      by_cases hik : i < k <;> simp [hi, hik])
  | cert_const_or_shiftLeft :
      ∀ (m : Nat) (a : BitVec 64) (k : Nat),
        (BitVec.ofNat 64 m ||| a) <<< k = (BitVec.ofNat 64 m <<< k) ||| (a <<< k) :=
    (by
      intro m a k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft];
      by_cases hik : i < k <;> simp [hi, hik])
  | cert_xor_const_shiftLeft :
      ∀ (a : BitVec 64) (m k : Nat),
        (a ^^^ BitVec.ofNat 64 m) <<< k = (a <<< k) ^^^ (BitVec.ofNat 64 m <<< k) :=
    (by
      intro a m k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft];
      by_cases hik : i < k <;> simp [hi, hik])
  | cert_const_xor_shiftLeft :
      ∀ (m : Nat) (a : BitVec 64) (k : Nat),
        (BitVec.ofNat 64 m ^^^ a) <<< k = (BitVec.ofNat 64 m <<< k) ^^^ (a <<< k) :=
    (by
      intro m a k;
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft];
      by_cases hik : i < k <;> simp [hi, hik])
  | cert_shiftLeft_shiftLeft :
      ∀ (a : BitVec 64) (k1 k2 : Nat), (a <<< k1) <<< k2 = a <<< (k1 + k2) :=
    (by
      intro a k1 k2;
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft];
      by_cases h2 : i < k2;
      { have h12 : i < k1 + k2 := by omega;
        simp [hi, h2, h12] };
      { by_cases h1 : i - k2 < k1;
        { have h12 : i < k1 + k2 := by omega;
          simp [hi, h2, h1, h12] };
        { have h12 : ¬ i < k1 + k2 := by omega;
          have hsub : i - k2 - k1 = i - (k1 + k2) := by omega;
          have hi2 : i - k2 < 64 := by omega;
          simp [hi, hi2, h2, h1, h12, hsub] } })
  | cert_ushiftRight_ushiftRight :
      ∀ (a : BitVec 64) (k1 k2 : Nat), (a >>> k1) >>> k2 = a >>> (k1 + k2) :=
    (by
      intro a k1 k2;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight];
      congr 1;
      omega)

/-! ## Phase-3 `BitVec 64` `Tnum64` / DemandedBits / AC / Shift-Mask / De Morgan / Select Rules
Runs on any goal remaining after Phase 1 & Phase 2 via `all_goals try simp only [...]`. -/

#define_cert_simp_rules certPass2HeaderDecls certPass2RuleNames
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
  | cert_and_left_comm :
      ∀ a b c : BitVec 64, a &&& (b &&& c) = b &&& (a &&& c) :=
    fun a b c =>
      (BitVec.and_assoc a b c).symm.trans
        ((congrArg (· &&& c) (BitVec.and_comm a b)).trans (BitVec.and_assoc b a c))
  | cert_or_left_comm :
      ∀ a b c : BitVec 64, a ||| (b ||| c) = b ||| (a ||| c) :=
    fun a b c =>
      (BitVec.or_assoc a b c).symm.trans
        ((congrArg (· ||| c) (BitVec.or_comm a b)).trans (BitVec.or_assoc b a c))
  | cert_and_cancel_left :
      ∀ a b : BitVec 64, a &&& (a &&& b) = a &&& b :=
    fun a b => (BitVec.and_assoc a a b).symm.trans (congrArg (· &&& b) (BitVec.and_self (x := a)))
  | cert_or_cancel_left :
      ∀ a b : BitVec 64, a ||| (a ||| b) = a ||| b :=
    fun a b => (BitVec.or_assoc a a b).symm.trans (congrArg (· ||| b) (BitVec.or_self (x := a)))
  | cert_and_consts_left :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        BitVec.ofNat 64 c1 &&& (BitVec.ofNat 64 c2 &&& a) = BitVec.ofNat 64 (c1 &&& c2) &&& a :=
    (by
      intro c1 c2 a;
      rw [← BitVec.and_assoc];
      apply congrArg (· &&& a);
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      simp [hi])
  | cert_or_consts_left :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        BitVec.ofNat 64 c1 ||| (BitVec.ofNat 64 c2 ||| a) = BitVec.ofNat 64 (c1 ||| c2) ||| a :=
    (by
      intro c1 c2 a;
      rw [← BitVec.or_assoc];
      apply congrArg (· ||| a);
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      simp [hi])
  | cert_and_consts_split :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        BitVec.ofNat 64 c1 &&& (a &&& BitVec.ofNat 64 c2) = BitVec.ofNat 64 (c1 &&& c2) &&& a :=
    (by
      intro c1 c2 a;
      rw [BitVec.and_comm a (BitVec.ofNat 64 c2)];
      exact cert_and_consts_left c1 c2 a)
  | cert_or_consts_split :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        BitVec.ofNat 64 c1 ||| (a ||| BitVec.ofNat 64 c2) = BitVec.ofNat 64 (c1 ||| c2) ||| a :=
    (by
      intro c1 c2 a;
      rw [BitVec.or_comm a (BitVec.ofNat 64 c2)];
      exact cert_or_consts_left c1 c2 a)
  | cert_and_or_distrib_right :
      ∀ (a b : BitVec 64) (m : Nat),
        (a ||| b) &&& BitVec.ofNat 64 m = (a &&& BitVec.ofNat 64 m) ||| (b &&& BitVec.ofNat 64 m) :=
    (by
      intro a b m;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases (BitVec.ofNat 64 m).getLsbD i <;> rfl)
  | cert_mask_and_or_distrib :
      ∀ (m : Nat) (a b : BitVec 64),
        BitVec.ofNat 64 m &&& (a ||| b) = (BitVec.ofNat 64 m &&& a) ||| (BitVec.ofNat 64 m &&& b) :=
    (by
      intro m a b;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and];
      cases (BitVec.ofNat 64 m).getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl)
  | cert_and_xor_distrib_right :
      ∀ (a b : BitVec 64) (m : Nat),
        (a ^^^ b) &&& BitVec.ofNat 64 m = (a &&& BitVec.ofNat 64 m) ^^^ (b &&& BitVec.ofNat 64 m) :=
    (by
      intro a b m;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases (BitVec.ofNat 64 m).getLsbD i <;> rfl)
  | cert_mask_and_xor_distrib :
      ∀ (m : Nat) (a b : BitVec 64),
        BitVec.ofNat 64 m &&& (a ^^^ b) = (BitVec.ofNat 64 m &&& a) ^^^ (BitVec.ofNat 64 m &&& b) :=
    (by
      intro m a b;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and];
      cases (BitVec.ofNat 64 m).getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl)
  | cert_or_and_absorb_self :
      ∀ a b : BitVec 64, a ||| (a &&& b) = a :=
    (by
      intro a b;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_or, BitVec.getLsbD_and];
      cases a.getLsbD i <;> cases b.getLsbD i <;> rfl)
  | cert_or_and_absorb_self_comm :
      ∀ a b : BitVec 64, a ||| (b &&& a) = a :=
    fun a b => (congrArg (a ||| ·) (BitVec.and_comm b a)).trans (cert_or_and_absorb_self a b)
  | cert_and_or_absorb_self :
      ∀ a b : BitVec 64, a &&& (a ||| b) = a :=
    (by
      intro a b;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_or];
      cases a.getLsbD i <;> cases b.getLsbD i <;> rfl)
  | cert_and_or_absorb_self_comm :
      ∀ a b : BitVec 64, a &&& (b ||| a) = a :=
    fun a b => (congrArg (a &&& ·) (BitVec.or_comm b a)).trans (cert_and_or_absorb_self a b)
  | cert_or_mask_and_subsumed :
      ∀ (m1 m2 : Nat) (a : BitVec 64), m2 &&& m1 = m2 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        BitVec.ofNat 64 m1 ||| (BitVec.ofNat 64 m2 &&& a) = BitVec.ofNat 64 m1 :=
    (by
      intro m1 m2 a hsub _ _;
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_or, BitVec.getLsbD_and];
      have hbit : (m2 &&& m1).testBit i = m2.testBit i := congrArg (·.testBit i) hsub;
      rw [Nat.testBit_and] at hbit;
      rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat];
      simp only [hi];
      revert hbit;
      cases m2.testBit i <;> cases m1.testBit i <;> cases a.getLsbD i <;> (intro h; cases h <;> rfl))
  | cert_or_and_mask_subsumed :
      ∀ (m1 m2 : Nat) (a : BitVec 64), m2 &&& m1 = m2 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        BitVec.ofNat 64 m1 ||| (a &&& BitVec.ofNat 64 m2) = BitVec.ofNat 64 m1 :=
    fun m1 m2 a hsub h1 h2 =>
      (congrArg (BitVec.ofNat 64 m1 ||| ·) (BitVec.and_comm a (BitVec.ofNat 64 m2))).trans
        (cert_or_mask_and_subsumed m1 m2 a hsub h1 h2)
  | cert_and_mask_or_subsumed :
      ∀ (m1 m2 : Nat) (a : BitVec 64), m2 &&& m1 = m2 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        (a &&& BitVec.ofNat 64 m2) ||| BitVec.ofNat 64 m1 = BitVec.ofNat 64 m1 :=
    fun m1 m2 a hsub h1 h2 =>
      (BitVec.or_comm _ _).trans (cert_or_and_mask_subsumed m1 m2 a hsub h1 h2)
  | cert_mask_and_or_subsumed :
      ∀ (m1 m2 : Nat) (a : BitVec 64), m2 &&& m1 = m2 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        (BitVec.ofNat 64 m2 &&& a) ||| BitVec.ofNat 64 m1 = BitVec.ofNat 64 m1 :=
    fun m1 m2 a hsub h1 h2 =>
      (BitVec.or_comm _ _).trans (cert_or_mask_and_subsumed m1 m2 a hsub h1 h2)
  | cert_or_mask_and_subsumed_left :
      ∀ (m1 m2 : Nat) (a b : BitVec 64), m2 &&& m1 = m2 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        BitVec.ofNat 64 m1 ||| ((BitVec.ofNat 64 m2 &&& a) ||| b) = BitVec.ofNat 64 m1 ||| b :=
    fun m1 m2 a b hsub h1 h2 =>
      (BitVec.or_assoc _ _ b).symm.trans
        (congrArg (· ||| b) (cert_or_mask_and_subsumed m1 m2 a hsub h1 h2))
  | cert_or_and_mask_subsumed_left :
      ∀ (m1 m2 : Nat) (a b : BitVec 64), m2 &&& m1 = m2 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        BitVec.ofNat 64 m1 ||| ((a &&& BitVec.ofNat 64 m2) ||| b) = BitVec.ofNat 64 m1 ||| b :=
    fun m1 m2 a b hsub h1 h2 =>
      (BitVec.or_assoc _ _ b).symm.trans
        (congrArg (· ||| b) (cert_or_and_mask_subsumed m1 m2 a hsub h1 h2))
  | cert_or_mask_and_subsumed_right :
      ∀ (m1 m2 : Nat) (a b : BitVec 64), m2 &&& m1 = m2 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        BitVec.ofNat 64 m1 ||| (b ||| (BitVec.ofNat 64 m2 &&& a)) = BitVec.ofNat 64 m1 ||| b :=
    (by
      intro m1 m2 a b hsub h1 h2;
      rw [cert_or_left_comm (BitVec.ofNat 64 m1) b (BitVec.ofNat 64 m2 &&& a),
          cert_or_mask_and_subsumed m1 m2 a hsub h1 h2, BitVec.or_comm])
  | cert_or_and_mask_subsumed_right :
      ∀ (m1 m2 : Nat) (a b : BitVec 64), m2 &&& m1 = m2 → m1 < 2 ^ 64 → m2 < 2 ^ 64 →
        BitVec.ofNat 64 m1 ||| (b ||| (a &&& BitVec.ofNat 64 m2)) = BitVec.ofNat 64 m1 ||| b :=
    (by
      intro m1 m2 a b hsub h1 h2;
      rw [cert_or_left_comm (BitVec.ofNat 64 m1) b (a &&& BitVec.ofNat 64 m2),
          cert_or_and_mask_subsumed m1 m2 a hsub h1 h2, BitVec.or_comm])
  | cert_not_or :
      ∀ a b : BitVec 64, ~~~(a ||| b) = ~~~a &&& ~~~b :=
    (by intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
  | cert_not_and :
      ∀ a b : BitVec 64, ~~~(a &&& b) = ~~~a ||| ~~~b :=
    (by intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
  | cert_and_not_self :
      ∀ a : BitVec 64, a &&& ~~~a = 0#64 :=
    (by intro a; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
  | cert_not_and_self :
      ∀ a : BitVec 64, ~~~a &&& a = 0#64 :=
    fun a => (BitVec.and_comm (~~~a) a).trans (cert_and_not_self a)
  | cert_and_not_self_left :
      ∀ a b : BitVec 64, a &&& (~~~a &&& b) = 0#64 :=
    fun a b => (BitVec.and_assoc a (~~~a) b).symm.trans
      ((congrArg (· &&& b) (cert_and_not_self a)).trans (BitVec.zero_and (x := b)))
  | cert_not_and_self_left :
      ∀ a b : BitVec 64, ~~~a &&& (a &&& b) = 0#64 :=
    fun a b => (BitVec.and_assoc (~~~a) a b).symm.trans
      ((congrArg (· &&& b) (cert_not_and_self a)).trans (BitVec.zero_and (x := b)))
  | cert_or_not_self :
      ∀ a : BitVec 64, a ||| ~~~a = 18446744073709551615#64 :=
    (by
      intro a;
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      have hall : (18446744073709551615#64).getLsbD i = true := by
        simpa [hi] using (BitVec.getLsbD_allOnes (v := 64) (i := i));
      rw [hall, BitVec.getLsbD_or, BitVec.getLsbD_not];
      simp [hi])
  | cert_not_or_self :
      ∀ a : BitVec 64, ~~~a ||| a = 18446744073709551615#64 :=
    fun a => (BitVec.or_comm (~~~a) a).trans (cert_or_not_self a)
  | cert_or_not_self_left :
      ∀ a b : BitVec 64, a ||| (~~~a ||| b) = 18446744073709551615#64 :=
    fun a b => (BitVec.or_assoc a (~~~a) b).symm.trans
      ((congrArg (· ||| b) (cert_or_not_self a)).trans (BitVec.allOnes_or (x := b)))
  | cert_not_or_self_left :
      ∀ a b : BitVec 64, ~~~a ||| (a ||| b) = 18446744073709551615#64 :=
    fun a b => (BitVec.or_assoc (~~~a) a b).symm.trans
      ((congrArg (· ||| b) (cert_not_or_self a)).trans (BitVec.allOnes_or (x := b)))
  | cert_mask_and_mul_pow2_zero :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < c →
          BitVec.ofNat 64 m &&& (BitVec.ofNat 64 c * a) = 0#64 :=
    (by
      intro m c a hpow h0 _ hmc;
      obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt h0)).mp hpow;
      subst hk;
      have hshl : BitVec.ofNat 64 (2 ^ k) * a = a <<< k :=
        (BitVec.mul_comm _ a).trans
          (((congrArg (a * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ k) 64).trans (BitVec.toNat_twoPow 64 k).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow a k).symm);
      rw [hshl];
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft];
      by_cases hik : i < k;
      { simp [hi, hik] };
      { have hmi : (BitVec.ofNat 64 m).getLsbD i = false :=
          (by
            rw [BitVec.getLsbD_ofNat];
            simp only [hi];
            apply Nat.testBit_lt_two_pow;
            exact Nat.lt_of_lt_of_le hmc (Nat.pow_le_pow_right (by omega) (by omega)));
        simp [hmi] })
  | cert_mask_and_mul_pow2_zero_comm :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < c →
          BitVec.ofNat 64 m &&& (a * BitVec.ofNat 64 c) = 0#64 :=
    fun m c a hpow h0 hc hmc =>
      (congrArg (BitVec.ofNat 64 m &&& ·) (BitVec.mul_comm a (BitVec.ofNat 64 c))).trans
        (cert_mask_and_mul_pow2_zero m c a hpow h0 hc hmc)
  | cert_mask_and_mul_pow2_zero_left :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < c →
          BitVec.ofNat 64 m &&& ((BitVec.ofNat 64 c * a) &&& b) = 0#64 :=
    fun m c a b hpow h0 hc hmc =>
      (BitVec.and_assoc _ _ b).symm.trans
        ((congrArg (· &&& b) (cert_mask_and_mul_pow2_zero m c a hpow h0 hc hmc)).trans
          (BitVec.zero_and (x := b)))
  | cert_mask_and_mul_pow2_zero_comm_left :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < c →
          BitVec.ofNat 64 m &&& ((a * BitVec.ofNat 64 c) &&& b) = 0#64 :=
    fun m c a b hpow h0 hc hmc =>
      (BitVec.and_assoc _ _ b).symm.trans
        ((congrArg (· &&& b) (cert_mask_and_mul_pow2_zero_comm m c a hpow h0 hc hmc)).trans
          (BitVec.zero_and (x := b)))
  | cert_mask_and_mul_pow2_zero_right :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < c →
          BitVec.ofNat 64 m &&& (b &&& (BitVec.ofNat 64 c * a)) = 0#64 :=
    fun m c a b hpow h0 hc hmc =>
      (cert_and_left_comm (BitVec.ofNat 64 m) b _).trans
        ((congrArg (b &&& ·) (cert_mask_and_mul_pow2_zero m c a hpow h0 hc hmc)).trans
          (BitVec.and_zero (x := b)))
  | cert_mask_and_mul_pow2_zero_comm_right :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < c →
          BitVec.ofNat 64 m &&& (b &&& (a * BitVec.ofNat 64 c)) = 0#64 :=
    fun m c a b hpow h0 hc hmc =>
      (cert_and_left_comm (BitVec.ofNat 64 m) b _).trans
        ((congrArg (b &&& ·) (cert_mask_and_mul_pow2_zero_comm m c a hpow h0 hc hmc)).trans
          (BitVec.and_zero (x := b)))
  | cert_mask_and_mul_pow2_cover :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          BitVec.ofNat 64 m &&& (BitVec.ofNat 64 c * a) = BitVec.ofNat 64 c * a :=
    (by
      intro m c a hpow h0 hc _ hcov;
      obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt h0)).mp hpow;
      subst hk;
      have hk64 : k < 64 :=
        Nat.lt_of_not_le (fun hge =>
          have hle : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hshl : BitVec.ofNat 64 (2 ^ k) * a = a <<< k :=
        (BitVec.mul_comm _ a).trans
          (((congrArg (a * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ k) 64).trans (BitVec.toNat_twoPow 64 k).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow a k).symm);
      rw [hshl];
      have hdiff_eq : 2 ^ 64 - 2 ^ k = (2 ^ (64 - k) - 1) <<< k :=
        (by
          rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add,
              show 64 - k + k = 64 by omega]);
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft];
      by_cases hik : i < k;
      { simp [hi, hik] };
      { have hhi_bit : (2 ^ 64 - 2 ^ k).testBit i = true :=
          (by
            rw [hdiff_eq, Nat.testBit_shiftLeft];
            simp [show k ≤ i by omega, Nat.testBit_two_pow_sub_one, show i - k < 64 - k by omega]);
        have hm_bit : m.testBit i = true :=
          (by
            have h := congrArg (·.testBit i) hcov;
            rw [Nat.testBit_and, hhi_bit, Bool.true_and] at h;
            exact h);
        have hmbv : (BitVec.ofNat 64 m).getLsbD i = true := by
          rw [BitVec.getLsbD_ofNat]; simp [hi, hm_bit];
        rw [hmbv, Bool.true_and] })
  | cert_mask_and_mul_pow2_cover_comm :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          BitVec.ofNat 64 m &&& (a * BitVec.ofNat 64 c) = a * BitVec.ofNat 64 c :=
    (by
      intro m c a hpow h0 hc hm hcov;
      rw [BitVec.mul_comm a (BitVec.ofNat 64 c)];
      exact cert_mask_and_mul_pow2_cover m c a hpow h0 hc hm hcov)
  | cert_mask_or_mul_pow2_subsumed :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          BitVec.ofNat 64 m ||| (BitVec.ofNat 64 c * a) = BitVec.ofNat 64 m :=
    (by
      intro m c a hpow h0 hc hm hcov;
      rw [← cert_mask_and_mul_pow2_cover m c a hpow h0 hc hm hcov];
      exact cert_or_and_absorb_self (BitVec.ofNat 64 m) (BitVec.ofNat 64 c * a))
  | cert_mask_or_mul_pow2_subsumed_comm :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          BitVec.ofNat 64 m ||| (a * BitVec.ofNat 64 c) = BitVec.ofNat 64 m :=
    (by
      intro m c a hpow h0 hc hm hcov;
      rw [BitVec.mul_comm a (BitVec.ofNat 64 c)];
      exact cert_mask_or_mul_pow2_subsumed m c a hpow h0 hc hm hcov)
  | cert_mul_pow2_and_mask_cover :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          (BitVec.ofNat 64 c * a) &&& BitVec.ofNat 64 m = BitVec.ofNat 64 c * a :=
    (by
      intro m c a hpow h0 hc hm hcov;
      rw [BitVec.and_comm _ (BitVec.ofNat 64 m)];
      exact cert_mask_and_mul_pow2_cover m c a hpow h0 hc hm hcov)
  | cert_mul_pow2_comm_and_mask_cover :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          (a * BitVec.ofNat 64 c) &&& BitVec.ofNat 64 m = a * BitVec.ofNat 64 c :=
    (by
      intro m c a hpow h0 hc hm hcov;
      rw [BitVec.and_comm _ (BitVec.ofNat 64 m)];
      exact cert_mask_and_mul_pow2_cover_comm m c a hpow h0 hc hm hcov)
  | cert_mask_and_udiv_pow2_cover :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        ((2 ^ 64 - 1) / c) &&& m = (2 ^ 64 - 1) / c →
          BitVec.ofNat 64 m &&& (a / BitVec.ofNat 64 c) = a / BitVec.ofNat 64 c :=
    (by
      intro m c a hpow h0 hc _ hcov;
      obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt h0)).mp hpow;
      subst hk;
      have hk64 : k < 64 :=
        Nat.lt_of_not_le (fun hge =>
          have hle : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hlshr : a / BitVec.ofNat 64 (2 ^ k) = a >>> k :=
        ((congrArg (a / ·)
            (BitVec.eq_of_toNat_eq
              ((BitVec.toNat_ofNat (2 ^ k) 64).trans (BitVec.toNat_twoPow 64 k).symm)))).trans
          (BitVec.udiv_twoPow_eq_of_lt hk64);
      rw [hlshr];
      have hq_eq : (2 ^ 64 - 1) / 2 ^ k = 2 ^ (64 - k) - 1 :=
        (by
          have hsplit : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega;
          rw [hsplit];
          have hpos : 0 < 2 ^ (64 - k) := Nat.two_pow_pos (64 - k);
          have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k;
          have hrew : 2 ^ (64 - k) * 2 ^ k - 1 = (2 ^ (64 - k) - 1) * 2 ^ k + (2 ^ k - 1) :=
            (by
              have h1 : (2 ^ (64 - k) - 1 + 1) * 2 ^ k = (2 ^ (64 - k) - 1) * 2 ^ k + 2 ^ k :=
                Nat.succ_mul _ _;
              rw [Nat.sub_add_cancel hpos] at h1;
              omega);
          rw [hrew, Nat.add_comm, Nat.add_mul_div_right _ _ hkpos,
              Nat.div_eq_of_lt (by omega), Nat.zero_add]);
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight];
      by_cases hik : k + i < 64;
      { have hi_lt : i < 64 - k := by omega;
        have hq_bit : ((2 ^ 64 - 1) / 2 ^ k).testBit i = true :=
          (by rw [hq_eq, Nat.testBit_two_pow_sub_one]; simp [hi_lt]);
        have hm_bit : m.testBit i = true :=
          (by
            have h := congrArg (·.testBit i) hcov;
            rw [Nat.testBit_and, hq_bit, Bool.true_and] at h;
            exact h);
        have hmbv : (BitVec.ofNat 64 m).getLsbD i = true := by
          rw [BitVec.getLsbD_ofNat]; simp [hi, hm_bit];
        rw [hmbv, Bool.true_and] };
      { have ha : a.getLsbD (k + i) = false := BitVec.getLsbD_of_ge a (k + i) (by omega);
        simp [ha] })
  | cert_mask_or_udiv_pow2_subsumed :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        ((2 ^ 64 - 1) / c) &&& m = (2 ^ 64 - 1) / c →
          BitVec.ofNat 64 m ||| (a / BitVec.ofNat 64 c) = BitVec.ofNat 64 m :=
    (by
      intro m c a hpow h0 hc hm hcov;
      rw [← cert_mask_and_udiv_pow2_cover m c a hpow h0 hc hm hcov];
      exact cert_or_and_absorb_self (BitVec.ofNat 64 m) (a / BitVec.ofNat 64 c))
  | cert_mask_and_udiv_pow2_zero :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        ((2 ^ 64 - 1) / c) &&& m = 0 →
          BitVec.ofNat 64 m &&& (a / BitVec.ofNat 64 c) = 0#64 :=
    (by
      intro m c a hpow h0 hc _ hdisj;
      obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt h0)).mp hpow;
      subst hk;
      have hk64 : k < 64 :=
        Nat.lt_of_not_le (fun hge =>
          have hle : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hlshr : a / BitVec.ofNat 64 (2 ^ k) = a >>> k :=
        ((congrArg (a / ·)
            (BitVec.eq_of_toNat_eq
              ((BitVec.toNat_ofNat (2 ^ k) 64).trans (BitVec.toNat_twoPow 64 k).symm)))).trans
          (BitVec.udiv_twoPow_eq_of_lt hk64);
      rw [hlshr];
      have hq_eq : (2 ^ 64 - 1) / 2 ^ k = 2 ^ (64 - k) - 1 :=
        (by
          have hsplit : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega;
          rw [hsplit];
          have hpos : 0 < 2 ^ (64 - k) := Nat.two_pow_pos (64 - k);
          have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k;
          have hrew : 2 ^ (64 - k) * 2 ^ k - 1 = (2 ^ (64 - k) - 1) * 2 ^ k + (2 ^ k - 1) :=
            (by
              have h1 : (2 ^ (64 - k) - 1 + 1) * 2 ^ k = (2 ^ (64 - k) - 1) * 2 ^ k + 2 ^ k :=
                Nat.succ_mul _ _;
              rw [Nat.sub_add_cancel hpos] at h1;
              omega);
          rw [hrew, Nat.add_comm, Nat.add_mul_div_right _ _ hkpos,
              Nat.div_eq_of_lt (by omega), Nat.zero_add]);
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_ushiftRight];
      by_cases hik : k + i < 64;
      { have hi_lt : i < 64 - k := by omega;
        have hq_bit : ((2 ^ 64 - 1) / 2 ^ k).testBit i = true :=
          (by rw [hq_eq, Nat.testBit_two_pow_sub_one]; simp [hi_lt]);
        have hm_bit : m.testBit i = false :=
          (by
            have h := congrArg (·.testBit i) hdisj;
            rw [Nat.testBit_and, hq_bit, Bool.true_and, Nat.zero_testBit] at h;
            exact h);
        have hmbv : (BitVec.ofNat 64 m).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat]; simp [hi, hm_bit];
        rw [hmbv, Bool.false_and] };
      { have ha : a.getLsbD (k + i) = false := BitVec.getLsbD_of_ge a (k + i) (by omega);
        simp [ha] })
  | cert_mask_and_udiv_pow2_zero_left :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        ((2 ^ 64 - 1) / c) &&& m = 0 →
          BitVec.ofNat 64 m &&& ((a / BitVec.ofNat 64 c) &&& b) = 0#64 :=
    fun m c a b hpow h0 hc hm hdisj =>
      (BitVec.and_assoc _ _ b).symm.trans
        ((congrArg (· &&& b) (cert_mask_and_udiv_pow2_zero m c a hpow h0 hc hm hdisj)).trans
          (BitVec.zero_and (x := b)))
  | cert_mask_and_udiv_pow2_zero_right :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        ((2 ^ 64 - 1) / c) &&& m = 0 →
          BitVec.ofNat 64 m &&& (b &&& (a / BitVec.ofNat 64 c)) = 0#64 :=
    fun m c a b hpow h0 hc hm hdisj =>
      (cert_and_left_comm (BitVec.ofNat 64 m) b _).trans
        ((congrArg (b &&& ·) (cert_mask_and_udiv_pow2_zero m c a hpow h0 hc hm hdisj)).trans
          (BitVec.and_zero (x := b)))
  | cert_and_mask_udiv_zero :
      ∀ (a : BitVec 64) (m d : Nat), m < d → d < 2 ^ 64 →
        (a &&& BitVec.ofNat 64 m) / BitVec.ofNat 64 d = 0#64 :=
    (by
      intro a m d hmd hd;
      apply BitVec.eq_of_toNat_eq;
      rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd];
      have hle : (a &&& BitVec.ofNat 64 m).toNat ≤ m :=
        (by
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hmd hd)];
          exact Nat.and_le_right);
      exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hle hmd))
  | cert_mask_and_udiv_zero :
      ∀ (a : BitVec 64) (m d : Nat), m < d → d < 2 ^ 64 →
        (BitVec.ofNat 64 m &&& a) / BitVec.ofNat 64 d = 0#64 :=
    fun a m d hmd hd =>
      (congrArg (· / BitVec.ofNat 64 d) (BitVec.and_comm (BitVec.ofNat 64 m) a)).trans
        (cert_and_mask_udiv_zero a m d hmd hd)
  | cert_mul_consts_left :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        BitVec.ofNat 64 c1 * (BitVec.ofNat 64 c2 * a) =
          (BitVec.ofNat 64 c1 * BitVec.ofNat 64 c2) * a :=
    fun _c1 _c2 a => (BitVec.mul_assoc _ _ a).symm
  | cert_mul_consts_right :
      ∀ (a : BitVec 64) (c1 c2 : Nat),
        (a * BitVec.ofNat 64 c1) * BitVec.ofNat 64 c2 =
          a * (BitVec.ofNat 64 c1 * BitVec.ofNat 64 c2) :=
    fun a _c1 _c2 => BitVec.mul_assoc a _ _
  | cert_mul_consts_split :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        BitVec.ofNat 64 c1 * (a * BitVec.ofNat 64 c2) =
          (BitVec.ofNat 64 c1 * BitVec.ofNat 64 c2) * a :=
    (by
      intro c1 c2 a;
      rw [BitVec.mul_comm a (BitVec.ofNat 64 c2), ← BitVec.mul_assoc])
  | cert_mul_consts_split_right :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        (BitVec.ofNat 64 c1 * a) * BitVec.ofNat 64 c2 =
          (BitVec.ofNat 64 c1 * BitVec.ofNat 64 c2) * a :=
    (by
      intro c1 c2 a;
      rw [BitVec.mul_assoc, BitVec.mul_comm a (BitVec.ofNat 64 c2), ← BitVec.mul_assoc])
  | cert_udiv_udiv_zero :
      ∀ (a : BitVec 64) (c1 c2 : Nat), 0 < c1 → c1 < 2 ^ 64 → c2 < 2 ^ 64 → (2 ^ 64 - 1) / c1 < c2 →
        (a / BitVec.ofNat 64 c1) / BitVec.ofNat 64 c2 = 0#64 :=
    (by
      intro a c1 c2 _ hc1 hc2 hlt;
      apply BitVec.eq_of_toNat_eq;
      rw [BitVec.toNat_udiv, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc1,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc2];
      have hle : a.toNat / c1 ≤ (2 ^ 64 - 1) / c1 := Nat.div_le_div_right (by have := a.isLt; omega);
      exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hle hlt))
  | cert_mul_pow2_and_udiv_zero :
      ∀ (c1 c2 : Nat) (a b : BitVec 64),
        c1 &&& (c1 - 1) = 0 → 0 < c1 → c1 < 2 ^ 64 → 0 < c2 → c2 < 2 ^ 64 → (2 ^ 64 - 1) / c2 < c1 →
          (BitVec.ofNat 64 c1 * a) &&& (b / BitVec.ofNat 64 c2) = 0#64 :=
    (by
      intro c1 c2 a b hpow h0 _ _ hc2 hlt;
      obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt h0)).mp hpow;
      subst hk;
      have hshl : BitVec.ofNat 64 (2 ^ k) * a = a <<< k :=
        (BitVec.mul_comm _ a).trans
          (((congrArg (a * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ k) 64).trans (BitVec.toNat_twoPow 64 k).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow a k).symm);
      rw [hshl];
      have hbv_lt : (b / BitVec.ofNat 64 c2).toNat < 2 ^ k :=
        (by
          rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc2];
          exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (by have := b.isLt; omega)) hlt);
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft];
      by_cases hik : i < k;
      { simp [hi, hik] };
      { have hbi : (b / BitVec.ofNat 64 c2).getLsbD i = false :=
          (by
            rw [BitVec.getLsbD_eq_getElem hi];
            change (b / BitVec.ofNat 64 c2).toNat.testBit i = false;
            apply Nat.testBit_lt_two_pow;
            exact Nat.lt_of_lt_of_le hbv_lt (Nat.pow_le_pow_right (by omega) (by omega)));
        simp [hbi] })
  | cert_mul_pow2_comm_and_udiv_zero :
      ∀ (c1 c2 : Nat) (a b : BitVec 64),
        c1 &&& (c1 - 1) = 0 → 0 < c1 → c1 < 2 ^ 64 → 0 < c2 → c2 < 2 ^ 64 → (2 ^ 64 - 1) / c2 < c1 →
          (a * BitVec.ofNat 64 c1) &&& (b / BitVec.ofNat 64 c2) = 0#64 :=
    fun c1 c2 a b hpow h0 hc1 h02 hc2 hlt =>
      (congrArg (· &&& (b / BitVec.ofNat 64 c2)) (BitVec.mul_comm a (BitVec.ofNat 64 c1))).trans
        (cert_mul_pow2_and_udiv_zero c1 c2 a b hpow h0 hc1 h02 hc2 hlt)
  | cert_udiv_and_mul_pow2_zero :
      ∀ (c1 c2 : Nat) (a b : BitVec 64),
        c1 &&& (c1 - 1) = 0 → 0 < c1 → c1 < 2 ^ 64 → 0 < c2 → c2 < 2 ^ 64 → (2 ^ 64 - 1) / c2 < c1 →
          (b / BitVec.ofNat 64 c2) &&& (BitVec.ofNat 64 c1 * a) = 0#64 :=
    fun c1 c2 a b hpow h0 hc1 h02 hc2 hlt =>
      (BitVec.and_comm _ _).trans (cert_mul_pow2_and_udiv_zero c1 c2 a b hpow h0 hc1 h02 hc2 hlt)
  | cert_udiv_and_mul_pow2_comm_zero :
      ∀ (c1 c2 : Nat) (a b : BitVec 64),
        c1 &&& (c1 - 1) = 0 → 0 < c1 → c1 < 2 ^ 64 → 0 < c2 → c2 < 2 ^ 64 → (2 ^ 64 - 1) / c2 < c1 →
          (b / BitVec.ofNat 64 c2) &&& (a * BitVec.ofNat 64 c1) = 0#64 :=
    fun c1 c2 a b hpow h0 hc1 h02 hc2 hlt =>
      (BitVec.and_comm _ _).trans (cert_mul_pow2_comm_and_udiv_zero c1 c2 a b hpow h0 hc1 h02 hc2 hlt)
  | cert_cond_self :
      ∀ (b : Bool) (a : BitVec 64), cond b a a = a :=
    fun b _ => by cases b <;> rfl
  | cert_cond_one_zero_bne :
      ∀ (b : Bool), ((cond b 1#64 0#64) != 0#64) = b :=
    fun b => by cases b <;> rfl
  | cert_or_pos_bne_zero :
      ∀ (m : Nat) (a : BitVec 64), 0 < m → m < 2 ^ 64 →
        ((BitVec.ofNat 64 m ||| a) != 0#64) = true :=
    (by
      intro m a hm0 hm;
      change (!(BitVec.ofNat 64 m ||| a == 0#64)) = true;
      cases h : (BitVec.ofNat 64 m ||| a == 0#64);
      { rfl };
      { exfalso;
        have heq : BitVec.ofNat 64 m ||| a = 0#64 := beq_iff_eq.mp h;
        have htn := congrArg BitVec.toNat heq;
        rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
            show (0#64).toNat = 0 from rfl] at htn;
        have hle : m ≤ m ||| a.toNat := Nat.left_le_or;
        omega })
  | cert_or_pos_bne_zero_comm :
      ∀ (m : Nat) (a : BitVec 64), 0 < m → m < 2 ^ 64 →
        ((a ||| BitVec.ofNat 64 m) != 0#64) = true :=
    fun m a hm0 hm =>
      (congrArg (· != 0#64) (BitVec.or_comm a (BitVec.ofNat 64 m))).trans
        (cert_or_pos_bne_zero m a hm0 hm)
  | cert_or_pos_bne_zero_mid :
      ∀ (m : Nat) (a b : BitVec 64), 0 < m → m < 2 ^ 64 →
        ((a ||| (BitVec.ofNat 64 m ||| b)) != 0#64) = true :=
    fun m a b hm0 hm =>
      (congrArg (· != 0#64) (cert_or_left_comm a (BitVec.ofNat 64 m) b)).trans
        (cert_or_pos_bne_zero m (a ||| b) hm0 hm)
  | cert_ofNat_bne_zero :
      ∀ (m : Nat), 0 < m → m < 2 ^ 64 →
        (BitVec.ofNat 64 m != 0#64) = true :=
    (by
      intro m hm0 hm;
      have h := cert_or_pos_bne_zero m 0#64 hm0 hm;
      rw [BitVec.or_zero] at h;
      exact h)
  | cert_ofNat_beq_zero :
      ∀ (m : Nat), 0 < m → m < 2 ^ 64 →
        (BitVec.ofNat 64 m == 0#64) = false :=
    (by
      intro m hm0 hm;
      have h := cert_ofNat_bne_zero m hm0 hm;
      change (!(BitVec.ofNat 64 m == 0#64)) = true at h;
      cases hq : (BitVec.ofNat 64 m == 0#64);
      { rfl };
      { rw [hq] at h; cases h })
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
  | cert_and_or_distrib_all_left :
      ∀ a b c : BitVec 64, a &&& (b ||| c) = (a &&& b) ||| (a &&& c) :=
    (by
      intro a b c;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl)
  | cert_and_or_distrib_all_right :
      ∀ a b c : BitVec 64, (a ||| b) &&& c = (a &&& c) ||| (b &&& c) :=
    (by
      intro a b c;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and];
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl)
  | cert_and_or_absorb_right :
      ∀ a b : BitVec 64, (a &&& b) ||| a = a :=
    fun a b => (BitVec.or_comm _ a).trans (cert_or_and_absorb_self a b)
  | cert_and_comm_or_absorb_right :
      ∀ a b : BitVec 64, (b &&& a) ||| a = a :=
    fun a b => (BitVec.or_comm _ a).trans (cert_or_and_absorb_self_comm a b)
  | cert_or_and_absorb_mid1 :
      ∀ a b c : BitVec 64, a ||| ((a &&& b) ||| c) = a ||| c :=
    fun a b c => (BitVec.or_assoc a _ c).symm.trans (congrArg (· ||| c) (cert_or_and_absorb_self a b))
  | cert_or_and_absorb_mid2 :
      ∀ a b c : BitVec 64, a ||| ((b &&& a) ||| c) = a ||| c :=
    fun a b c => (BitVec.or_assoc a _ c).symm.trans (congrArg (· ||| c) (cert_or_and_absorb_self_comm a b))
  | cert_or_and_absorb_mid3 :
      ∀ a b c : BitVec 64, (a &&& b) ||| (a ||| c) = a ||| c :=
    fun a b c => (BitVec.or_assoc _ a c).symm.trans (congrArg (· ||| c) (cert_and_or_absorb_right a b))
  | cert_or_and_absorb_mid4 :
      ∀ a b c : BitVec 64, (b &&& a) ||| (a ||| c) = a ||| c :=
    fun a b c => (BitVec.or_assoc _ a c).symm.trans (congrArg (· ||| c) (cert_and_comm_or_absorb_right a b))
  | cert_or_and_absorb_mid5 :
      ∀ a b c : BitVec 64, a ||| (c ||| (a &&& b)) = a ||| c :=
    (by
      intro a b c;
      rw [cert_or_left_comm a c (a &&& b), cert_or_and_absorb_self a b, BitVec.or_comm])
  | cert_or_and_absorb_mid6 :
      ∀ a b c : BitVec 64, a ||| (c ||| (b &&& a)) = a ||| c :=
    (by
      intro a b c;
      rw [cert_or_left_comm a c (b &&& a), cert_or_and_absorb_self_comm a b, BitVec.or_comm])
  | cert_and_not_self_right :
      ∀ a b : BitVec 64, a &&& (b &&& ~~~a) = 0#64 :=
    fun a b =>
      (cert_and_left_comm a b (~~~a)).trans
        ((congrArg (b &&& ·) (cert_and_not_self a)).trans (BitVec.and_zero (x := b)))
  | cert_not_and_self_right :
      ∀ a b : BitVec 64, ~~~a &&& (b &&& a) = 0#64 :=
    fun a b =>
      (cert_and_left_comm (~~~a) b a).trans
        ((congrArg (b &&& ·) (cert_not_and_self a)).trans (BitVec.and_zero (x := b)))
  | cert_or_not_self_right :
      ∀ a b : BitVec 64, a ||| (b ||| ~~~a) = 18446744073709551615#64 :=
    fun a b =>
      (cert_or_left_comm a b (~~~a)).trans
        ((congrArg (b ||| ·) (cert_or_not_self a)).trans (BitVec.or_allOnes (x := b)))
  | cert_not_or_self_right :
      ∀ a b : BitVec 64, ~~~a ||| (b ||| a) = 18446744073709551615#64 :=
    fun a b =>
      (cert_or_left_comm (~~~a) b a).trans
        ((congrArg (b ||| ·) (cert_not_or_self a)).trans (BitVec.or_allOnes (x := b)))
  | cert_udiv_pow2_and_distrib :
      ∀ (c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 →
          (a &&& b) / BitVec.ofNat 64 c = (a / BitVec.ofNat 64 c) &&& (b / BitVec.ofNat 64 c) :=
    (by
      intro c a b hpow h0 hc;
      obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt h0)).mp hpow;
      subst hk;
      have hk64 : k < 64 :=
        Nat.lt_of_not_le (fun hge =>
          have hle : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hl (u : BitVec 64) : u / BitVec.ofNat 64 (2 ^ k) = u >>> k :=
        ((congrArg (u / ·)
            (BitVec.eq_of_toNat_eq
              ((BitVec.toNat_ofNat (2 ^ k) 64).trans (BitVec.toNat_twoPow 64 k).symm)))).trans
          (BitVec.udiv_twoPow_eq_of_lt hk64);
      rw [hl (a &&& b), hl a, hl b];
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_and,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight])
  | cert_udiv_pow2_or_distrib :
      ∀ (c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 →
          (a ||| b) / BitVec.ofNat 64 c = (a / BitVec.ofNat 64 c) ||| (b / BitVec.ofNat 64 c) :=
    (by
      intro c a b hpow h0 hc;
      obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt h0)).mp hpow;
      subst hk;
      have hk64 : k < 64 :=
        Nat.lt_of_not_le (fun hge =>
          have hle : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hl (u : BitVec 64) : u / BitVec.ofNat 64 (2 ^ k) = u >>> k :=
        ((congrArg (u / ·)
            (BitVec.eq_of_toNat_eq
              ((BitVec.toNat_ofNat (2 ^ k) 64).trans (BitVec.toNat_twoPow 64 k).symm)))).trans
          (BitVec.udiv_twoPow_eq_of_lt hk64);
      rw [hl (a ||| b), hl a, hl b];
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_or,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight])
  | cert_mul_pow2_and_distrib_left :
      ∀ (c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 →
          BitVec.ofNat 64 c * (a &&& b) = (BitVec.ofNat 64 c * a) &&& (BitVec.ofNat 64 c * b) :=
    (by
      intro c a b hpow h0 _;
      obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt h0)).mp hpow;
      subst hk;
      have hs (u : BitVec 64) : BitVec.ofNat 64 (2 ^ k) * u = u <<< k :=
        (BitVec.mul_comm _ u).trans
          (((congrArg (u * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ k) 64).trans (BitVec.toNat_twoPow 64 k).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow u k).symm);
      rw [hs (a &&& b), hs a, hs b];
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_and,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft];
      by_cases hik : i < k <;> simp [hi, hik])
  | cert_mul_pow2_and_distrib_right :
      ∀ (c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 →
          (a &&& b) * BitVec.ofNat 64 c = (BitVec.ofNat 64 c * a) &&& (BitVec.ofNat 64 c * b) :=
    fun c a b hpow h0 hc =>
      (BitVec.mul_comm _ _).trans (cert_mul_pow2_and_distrib_left c a b hpow h0 hc)
  | cert_mul_pow2_or_distrib_left :
      ∀ (c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 →
          BitVec.ofNat 64 c * (a ||| b) = (BitVec.ofNat 64 c * a) ||| (BitVec.ofNat 64 c * b) :=
    (by
      intro c a b hpow h0 _;
      obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt h0)).mp hpow;
      subst hk;
      have hs (u : BitVec 64) : BitVec.ofNat 64 (2 ^ k) * u = u <<< k :=
        (BitVec.mul_comm _ u).trans
          (((congrArg (u * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ k) 64).trans (BitVec.toNat_twoPow 64 k).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow u k).symm);
      rw [hs (a ||| b), hs a, hs b];
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft];
      by_cases hik : i < k <;> simp [hi, hik])
  | cert_mul_pow2_or_distrib_right :
      ∀ (c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 →
          (a ||| b) * BitVec.ofNat 64 c = (BitVec.ofNat 64 c * a) ||| (BitVec.ofNat 64 c * b) :=
    fun c a b hpow h0 hc =>
      (BitVec.mul_comm _ _).trans (cert_mul_pow2_or_distrib_left c a b hpow h0 hc)
  | cert_not_udiv_pow2 :
      ∀ (c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 1 < c → c < 2 ^ 64 →
          ~~~(a / BitVec.ofNat 64 c) =
            (~~~a / BitVec.ofNat 64 c) ||| BitVec.ofNat 64 (2 ^ 64 - 1 - (2 ^ 64 - 1) / c) :=
    (by
      intro c a hpow h1 hc;
      obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hpow;
      subst hk;
      have hk64 : k < 64 :=
        Nat.lt_of_not_le (fun hge =>
          have hle : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hl (u : BitVec 64) : u / BitVec.ofNat 64 (2 ^ k) = u >>> k :=
        ((congrArg (u / ·)
            (BitVec.eq_of_toNat_eq
              ((BitVec.toNat_ofNat (2 ^ k) 64).trans (BitVec.toNat_twoPow 64 k).symm)))).trans
          (BitVec.udiv_twoPow_eq_of_lt hk64);
      rw [hl a, hl (~~~a)];
      have hq_eq : (2 ^ 64 - 1) / 2 ^ k = 2 ^ (64 - k) - 1 :=
        (by
          have hsp : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega;
          rw [hsp];
          have hpos : 0 < 2 ^ (64 - k) := Nat.two_pow_pos (64 - k);
          have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k;
          have hrew : 2 ^ (64 - k) * 2 ^ k - 1 = (2 ^ (64 - k) - 1) * 2 ^ k + (2 ^ k - 1) :=
            (by
              have hm : (2 ^ (64 - k) - 1 + 1) * 2 ^ k = (2 ^ (64 - k) - 1) * 2 ^ k + 2 ^ k :=
                Nat.succ_mul _ _;
              rw [Nat.sub_add_cancel hpos] at hm;
              omega);
          rw [hrew, Nat.add_comm, Nat.add_mul_div_right _ _ hkpos,
              Nat.div_eq_of_lt (by omega), Nat.zero_add]);
      have hhi_eq : 2 ^ 64 - 1 - (2 ^ (64 - k) - 1) = (2 ^ k - 1) <<< (64 - k) :=
        (by
          rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add,
              show k + (64 - k) = 64 by omega];
          have hle2 : 1 ≤ 2 ^ (64 - k) := Nat.two_pow_pos (64 - k);
          have hle64 : 2 ^ (64 - k) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega);
          omega);
      rw [hq_eq, hhi_eq];
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft];
      by_cases hik : k + i < 64;
      { have hnle : ¬ (64 - k ≤ i) := by omega;
        rw [BitVec.getLsbD_not];
        simp [hi, hik, hnle] };
      { have hle : 64 - k ≤ i := by omega;
        have hilt : i - (64 - k) < k := by omega;
        have hge1 : a.getLsbD (k + i) = false := BitVec.getLsbD_of_ge a _ (by omega);
        have hge2 : (~~~a).getLsbD (k + i) = false := BitVec.getLsbD_of_ge (~~~a) _ (by omega);
        simp [hi, hle, hilt, hge1, hge2, Nat.testBit_two_pow_sub_one] })
  | cert_not_mul_pow2_left :
      ∀ (c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 1 < c → c < 2 ^ 64 →
          ~~~(BitVec.ofNat 64 c * a) = (BitVec.ofNat 64 c * ~~~a) ||| BitVec.ofNat 64 (c - 1) :=
    (by
      intro c a hpow h1 _;
      obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hpow;
      subst hk;
      have hs (u : BitVec 64) : BitVec.ofNat 64 (2 ^ k) * u = u <<< k :=
        (BitVec.mul_comm _ u).trans
          (((congrArg (u * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ k) 64).trans (BitVec.toNat_twoPow 64 k).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow u k).symm);
      rw [hs a, hs (~~~a)];
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat];
      by_cases hik : i < k;
      { simp [hi, hik, Nat.testBit_two_pow_sub_one] };
      { have hi_sub : i - k < 64 := by omega;
        rw [BitVec.getLsbD_not];
        simp [hi, hi_sub, hik, Nat.testBit_two_pow_sub_one] })
  | cert_not_mul_pow2_right :
      ∀ (c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 1 < c → c < 2 ^ 64 →
          ~~~(a * BitVec.ofNat 64 c) = (BitVec.ofNat 64 c * ~~~a) ||| BitVec.ofNat 64 (c - 1) :=
    fun c a hpow h1 hc =>
      (congrArg (~~~·) (BitVec.mul_comm a (BitVec.ofNat 64 c))).trans
        (cert_not_mul_pow2_left c a hpow h1 hc)
  | cert_udiv_udiv_combine :
      ∀ (a : BitVec 64) (c1 c2 : Nat),
        0 < c1 → c1 < 2 ^ 64 → 0 < c2 → c2 < 2 ^ 64 → c1 * c2 < 2 ^ 64 →
          (a / BitVec.ofNat 64 c1) / BitVec.ofNat 64 c2 = a / BitVec.ofNat 64 (c1 * c2) :=
    (by
      intro a c1 c2 _ hc1 _ hc2 hc12;
      apply BitVec.eq_of_toNat_eq;
      rw [BitVec.toNat_udiv, BitVec.toNat_udiv, BitVec.toNat_udiv,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc1,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc2,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc12,
          Nat.div_div_eq_div_mul])
  | cert_mul_udiv_pow2_le :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        c1 &&& (c1 - 1) = 0 → c2 &&& (c2 - 1) = 0 → 1 < c1 → c1 < c2 + 1 → c2 < 2 ^ 64 →
          (BitVec.ofNat 64 c1 * a) / BitVec.ofNat 64 c2 =
            BitVec.ofNat 64 ((2 ^ 64 - c1) / c2) &&& (a / BitVec.ofNat 64 (c2 / c1)) :=
    (by
      intro c1 c2 a hpow1 hpow2 h1 hle1 hc2;
      have hle : c1 ≤ c2 := by omega;
      obtain ⟨k1, hk1⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hpow1;
      obtain ⟨k2, hk2⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hpow2;
      subst hk1; subst hk2;
      have hk2_64 : k2 < 64 :=
        Nat.lt_of_not_le (fun hge =>
          have hle64 : 2 ^ 64 ≤ 2 ^ k2 := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hk1_le : k1 ≤ k2 :=
        Nat.le_of_not_lt (fun hlt =>
          have hlt2 : 2 ^ k2 < 2 ^ k1 := Nat.pow_lt_pow_right (by omega) hlt;
          by omega);
      have hdiv_pow : 2 ^ k2 / 2 ^ k1 = 2 ^ (k2 - k1) :=
        (by
          have hsp : 2 ^ k2 = 2 ^ (k2 - k1) * 2 ^ k1 := by rw [← Nat.pow_add]; congr 1; omega;
          rw [hsp, Nat.mul_div_cancel _ (Nat.two_pow_pos k1)]);
      rw [hdiv_pow];
      have hshl1 : BitVec.ofNat 64 (2 ^ k1) * a = a <<< k1 :=
        (BitVec.mul_comm _ a).trans
          (((congrArg (a * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ k1) 64).trans (BitVec.toNat_twoPow 64 k1).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow a k1).symm);
      have hlshr2 : (a <<< k1) / BitVec.ofNat 64 (2 ^ k2) = (a <<< k1) >>> k2 :=
        ((congrArg ((a <<< k1) / ·)
            (BitVec.eq_of_toNat_eq
              ((BitVec.toNat_ofNat (2 ^ k2) 64).trans (BitVec.toNat_twoPow 64 k2).symm)))).trans
          (BitVec.udiv_twoPow_eq_of_lt hk2_64);
      have hlshr_d : a / BitVec.ofNat 64 (2 ^ (k2 - k1)) = a >>> (k2 - k1) :=
        ((congrArg (a / ·)
            (BitVec.eq_of_toNat_eq
              ((BitVec.toNat_ofNat (2 ^ (k2 - k1)) 64).trans (BitVec.toNat_twoPow 64 (k2 - k1)).symm)))).trans
          (BitVec.udiv_twoPow_eq_of_lt (by omega));
      rw [hshl1, hlshr2, hlshr_d];
      have hM_eq : (2 ^ 64 - 2 ^ k1) / 2 ^ k2 = 2 ^ (64 - k2) - 1 :=
        (by
          have hsp : 2 ^ 64 = 2 ^ (64 - k2) * 2 ^ k2 := by rw [← Nat.pow_add]; congr 1; omega;
          rw [hsp];
          have hpos : 0 < 2 ^ (64 - k2) := Nat.two_pow_pos (64 - k2);
          have hk2pos : 0 < 2 ^ k2 := Nat.two_pow_pos k2;
          have h1pos : 0 < 2 ^ k1 := Nat.two_pow_pos k1;
          have hrew : 2 ^ (64 - k2) * 2 ^ k2 - 2 ^ k1 = (2 ^ (64 - k2) - 1) * 2 ^ k2 + (2 ^ k2 - 2 ^ k1) :=
            (by
              have hm : (2 ^ (64 - k2) - 1 + 1) * 2 ^ k2 = (2 ^ (64 - k2) - 1) * 2 ^ k2 + 2 ^ k2 :=
                Nat.succ_mul _ _;
              rw [Nat.sub_add_cancel hpos] at hm;
              omega);
          rw [hrew, Nat.add_comm, Nat.add_mul_div_right _ _ hk2pos,
              Nat.div_eq_of_lt (by omega), Nat.zero_add]);
      rw [hM_eq];
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ushiftRight];
      by_cases hik2 : k2 + i < 64;
      { have hi_lt : i < 64 - k2 := by omega;
        rw [BitVec.getLsbD_shiftLeft];
        have hnk : ¬ (k2 + i < k1) := by omega;
        have hsub : k2 + i - k1 = k2 - k1 + i := by omega;
        simp [hi, hik2, hi_lt, hnk, hsub, Nat.testBit_two_pow_sub_one] };
      { have hi_nlt : ¬ (i < 64 - k2) := by omega;
        have hge : (a <<< k1).getLsbD (k2 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega);
        simp [hi, hi_nlt, hge, Nat.testBit_two_pow_sub_one] })
  | cert_mul_udiv_pow2_le_comm :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        c1 &&& (c1 - 1) = 0 → c2 &&& (c2 - 1) = 0 → 1 < c1 → c1 < c2 + 1 → c2 < 2 ^ 64 →
          (a * BitVec.ofNat 64 c1) / BitVec.ofNat 64 c2 =
            BitVec.ofNat 64 ((2 ^ 64 - c1) / c2) &&& (a / BitVec.ofNat 64 (c2 / c1)) :=
    fun c1 c2 a hpow1 hpow2 h1 hle hc2 =>
      (congrArg (· / BitVec.ofNat 64 c2) (BitVec.mul_comm a (BitVec.ofNat 64 c1))).trans
        (cert_mul_udiv_pow2_le c1 c2 a hpow1 hpow2 h1 hle hc2)
  | cert_mul_udiv_pow2_gt :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        c1 &&& (c1 - 1) = 0 → c2 &&& (c2 - 1) = 0 → 1 < c2 → c2 < c1 → c1 < 2 ^ 64 →
          (BitVec.ofNat 64 c1 * a) / BitVec.ofNat 64 c2 =
            BitVec.ofNat 64 ((2 ^ 64 - c1) / c2) &&& (BitVec.ofNat 64 (c1 / c2) * a) :=
    (by
      intro c1 c2 a hpow1 hpow2 h2 hlt hc1;
      obtain ⟨k1, hk1⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hpow1;
      obtain ⟨k2, hk2⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hpow2;
      subst hk1; subst hk2;
      have hk1_64 : k1 < 64 :=
        Nat.lt_of_not_le (fun hge =>
          have hle64 : 2 ^ 64 ≤ 2 ^ k1 := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hk2_lt : k2 < k1 :=
        Nat.lt_of_not_le (fun hge =>
          have hle2 : 2 ^ k1 ≤ 2 ^ k2 := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hdiv_pow : 2 ^ k1 / 2 ^ k2 = 2 ^ (k1 - k2) :=
        (by
          have hsp : 2 ^ k1 = 2 ^ (k1 - k2) * 2 ^ k2 := by rw [← Nat.pow_add]; congr 1; omega;
          rw [hsp, Nat.mul_div_cancel _ (Nat.two_pow_pos k2)]);
      rw [hdiv_pow];
      have hshl1 : BitVec.ofNat 64 (2 ^ k1) * a = a <<< k1 :=
        (BitVec.mul_comm _ a).trans
          (((congrArg (a * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ k1) 64).trans (BitVec.toNat_twoPow 64 k1).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow a k1).symm);
      have hlshr2 : (a <<< k1) / BitVec.ofNat 64 (2 ^ k2) = (a <<< k1) >>> k2 :=
        ((congrArg ((a <<< k1) / ·)
            (BitVec.eq_of_toNat_eq
              ((BitVec.toNat_ofNat (2 ^ k2) 64).trans (BitVec.toNat_twoPow 64 k2).symm)))).trans
          (BitVec.udiv_twoPow_eq_of_lt (by omega));
      have hshl_d : BitVec.ofNat 64 (2 ^ (k1 - k2)) * a = a <<< (k1 - k2) :=
        (BitVec.mul_comm _ a).trans
          (((congrArg (a * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ (k1 - k2)) 64).trans (BitVec.toNat_twoPow 64 (k1 - k2)).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow a (k1 - k2)).symm);
      rw [hshl1, hlshr2, hshl_d];
      have hM_eq : (2 ^ 64 - 2 ^ k1) / 2 ^ k2 = (2 ^ (64 - k1) - 1) <<< (k1 - k2) :=
        (by
          rw [Nat.shiftLeft_eq];
          have hsp1 : 2 ^ 64 = (2 ^ (64 - k1) * 2 ^ (k1 - k2)) * 2 ^ k2 := by
            rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega;
          have hsp2 : 2 ^ k1 = 2 ^ (k1 - k2) * 2 ^ k2 := by rw [← Nat.pow_add]; congr 1; omega;
          rw [hsp1, hsp2, ← Nat.sub_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos k2),
              Nat.sub_mul, Nat.one_mul]);
      rw [hM_eq];
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft];
      by_cases hik2 : k2 + i < 64;
      { rw [BitVec.getLsbD_shiftLeft, Nat.testBit_shiftLeft];
        by_cases hlow : i < k1 - k2;
        { have hk1gt : k2 + i < k1 := by omega;
          have hnle : ¬ (k1 - k2 ≤ i) := by omega;
          simp [hi, hik2, hlow, hk1gt, hnle] };
        { have hnlt : ¬ (k2 + i < k1) := by omega;
          have hle : k1 - k2 ≤ i := by omega;
          have hilt : i - (k1 - k2) < 64 - k1 := by omega;
          have hsub : k2 + i - k1 = i - (k1 - k2) := by omega;
          simp [hi, hik2, hlow, hnlt, hle, hilt, hsub, Nat.testBit_two_pow_sub_one] } };
      { rw [Nat.testBit_shiftLeft];
        have hnlt : ¬ (i - (k1 - k2) < 64 - k1) := by omega;
        simp [hi, hik2, hnlt, Nat.testBit_two_pow_sub_one] })
  | cert_mul_udiv_pow2_gt_comm :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        c1 &&& (c1 - 1) = 0 → c2 &&& (c2 - 1) = 0 → 1 < c2 → c2 < c1 → c1 < 2 ^ 64 →
          (a * BitVec.ofNat 64 c1) / BitVec.ofNat 64 c2 =
            BitVec.ofNat 64 ((2 ^ 64 - c1) / c2) &&& (BitVec.ofNat 64 (c1 / c2) * a) :=
    fun c1 c2 a hpow1 hpow2 h2 hlt hc1 =>
      (congrArg (· / BitVec.ofNat 64 c2) (BitVec.mul_comm a (BitVec.ofNat 64 c1))).trans
        (cert_mul_udiv_pow2_gt c1 c2 a hpow1 hpow2 h2 hlt hc1)
  | cert_udiv_mul_pow2_le :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        c1 &&& (c1 - 1) = 0 → c2 &&& (c2 - 1) = 0 → 1 < c1 → c1 < c2 + 1 → c2 < 2 ^ 64 →
          BitVec.ofNat 64 c1 * (a / BitVec.ofNat 64 c2) =
            BitVec.ofNat 64 (((2 ^ 64 - 1) / c2) * c1) &&& (a / BitVec.ofNat 64 (c2 / c1)) :=
    (by
      intro c1 c2 a hpow1 hpow2 h1 hle1 hc2;
      have hle : c1 ≤ c2 := by omega;
      obtain ⟨k1, hk1⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hpow1;
      obtain ⟨k2, hk2⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hpow2;
      subst hk1; subst hk2;
      have hk2_64 : k2 < 64 :=
        Nat.lt_of_not_le (fun hge =>
          have hle64 : 2 ^ 64 ≤ 2 ^ k2 := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hk1_le : k1 ≤ k2 :=
        Nat.le_of_not_lt (fun hlt =>
          have hlt2 : 2 ^ k2 < 2 ^ k1 := Nat.pow_lt_pow_right (by omega) hlt;
          by omega);
      have hdiv_pow : 2 ^ k2 / 2 ^ k1 = 2 ^ (k2 - k1) :=
        (by
          have hsp : 2 ^ k2 = 2 ^ (k2 - k1) * 2 ^ k1 := by rw [← Nat.pow_add]; congr 1; omega;
          rw [hsp, Nat.mul_div_cancel _ (Nat.two_pow_pos k1)]);
      rw [hdiv_pow];
      have hlshr2 : a / BitVec.ofNat 64 (2 ^ k2) = a >>> k2 :=
        ((congrArg (a / ·)
            (BitVec.eq_of_toNat_eq
              ((BitVec.toNat_ofNat (2 ^ k2) 64).trans (BitVec.toNat_twoPow 64 k2).symm)))).trans
          (BitVec.udiv_twoPow_eq_of_lt hk2_64);
      have hshl1 : BitVec.ofNat 64 (2 ^ k1) * (a >>> k2) = (a >>> k2) <<< k1 :=
        (BitVec.mul_comm _ (a >>> k2)).trans
          (((congrArg ((a >>> k2) * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ k1) 64).trans (BitVec.toNat_twoPow 64 k1).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow (a >>> k2) k1).symm);
      have hlshr_d : a / BitVec.ofNat 64 (2 ^ (k2 - k1)) = a >>> (k2 - k1) :=
        ((congrArg (a / ·)
            (BitVec.eq_of_toNat_eq
              ((BitVec.toNat_ofNat (2 ^ (k2 - k1)) 64).trans (BitVec.toNat_twoPow 64 (k2 - k1)).symm)))).trans
          (BitVec.udiv_twoPow_eq_of_lt (by omega));
      rw [hlshr2, hshl1, hlshr_d];
      have hq_eq : (2 ^ 64 - 1) / 2 ^ k2 = 2 ^ (64 - k2) - 1 :=
        (by
          have hsp : 2 ^ 64 = 2 ^ (64 - k2) * 2 ^ k2 := by rw [← Nat.pow_add]; congr 1; omega;
          rw [hsp];
          have hpos : 0 < 2 ^ (64 - k2) := Nat.two_pow_pos (64 - k2);
          have hkpos : 0 < 2 ^ k2 := Nat.two_pow_pos k2;
          have hrew : 2 ^ (64 - k2) * 2 ^ k2 - 1 = (2 ^ (64 - k2) - 1) * 2 ^ k2 + (2 ^ k2 - 1) :=
            (by
              have hm : (2 ^ (64 - k2) - 1 + 1) * 2 ^ k2 = (2 ^ (64 - k2) - 1) * 2 ^ k2 + 2 ^ k2 :=
                Nat.succ_mul _ _;
              rw [Nat.sub_add_cancel hpos] at hm;
              omega);
          rw [hrew, Nat.add_comm, Nat.add_mul_div_right _ _ hkpos,
              Nat.div_eq_of_lt (by omega), Nat.zero_add]);
      rw [hq_eq, ← Nat.shiftLeft_eq];
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ushiftRight,
          Nat.testBit_shiftLeft];
      by_cases hik1 : i < k1;
      { have hnle : ¬ (k1 ≤ i) := by omega;
        simp [hi, hik1, hnle] };
      { have hle : k1 ≤ i := by omega;
        rw [BitVec.getLsbD_ushiftRight];
        by_cases hhi : i - k1 < 64 - k2;
        { have hsub : k2 + (i - k1) = k2 - k1 + i := by omega;
          simp [hi, hik1, hle, hhi, hsub, Nat.testBit_two_pow_sub_one] };
        { have hge : a.getLsbD (k2 + (i - k1)) = false := BitVec.getLsbD_of_ge a _ (by omega);
          simp [hi, hik1, hle, hhi, hge, Nat.testBit_two_pow_sub_one] } })
  | cert_udiv_mul_pow2_le_comm :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        c1 &&& (c1 - 1) = 0 → c2 &&& (c2 - 1) = 0 → 1 < c1 → c1 < c2 + 1 → c2 < 2 ^ 64 →
          (a / BitVec.ofNat 64 c2) * BitVec.ofNat 64 c1 =
            BitVec.ofNat 64 (((2 ^ 64 - 1) / c2) * c1) &&& (a / BitVec.ofNat 64 (c2 / c1)) :=
    fun c1 c2 a hpow1 hpow2 h1 hle hc2 =>
      (BitVec.mul_comm _ _).trans (cert_udiv_mul_pow2_le c1 c2 a hpow1 hpow2 h1 hle hc2)
  | cert_udiv_mul_pow2_gt :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        c1 &&& (c1 - 1) = 0 → c2 &&& (c2 - 1) = 0 → 1 < c2 → c2 < c1 → c1 < 2 ^ 64 →
          BitVec.ofNat 64 c1 * (a / BitVec.ofNat 64 c2) =
            BitVec.ofNat 64 (2 ^ 64 - c1) &&& (BitVec.ofNat 64 (c1 / c2) * a) :=
    (by
      intro c1 c2 a hpow1 hpow2 h2 hlt hc1;
      obtain ⟨k1, hk1⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hpow1;
      obtain ⟨k2, hk2⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hpow2;
      subst hk1; subst hk2;
      have hk1_64 : k1 < 64 :=
        Nat.lt_of_not_le (fun hge =>
          have hle64 : 2 ^ 64 ≤ 2 ^ k1 := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hk2_lt : k2 < k1 :=
        Nat.lt_of_not_le (fun hge =>
          have hle2 : 2 ^ k1 ≤ 2 ^ k2 := Nat.pow_le_pow_right (by omega) hge;
          by omega);
      have hdiv_pow : 2 ^ k1 / 2 ^ k2 = 2 ^ (k1 - k2) :=
        (by
          have hsp : 2 ^ k1 = 2 ^ (k1 - k2) * 2 ^ k2 := by rw [← Nat.pow_add]; congr 1; omega;
          rw [hsp, Nat.mul_div_cancel _ (Nat.two_pow_pos k2)]);
      rw [hdiv_pow];
      have hlshr2 : a / BitVec.ofNat 64 (2 ^ k2) = a >>> k2 :=
        ((congrArg (a / ·)
            (BitVec.eq_of_toNat_eq
              ((BitVec.toNat_ofNat (2 ^ k2) 64).trans (BitVec.toNat_twoPow 64 k2).symm)))).trans
          (BitVec.udiv_twoPow_eq_of_lt (by omega));
      have hshl1 : BitVec.ofNat 64 (2 ^ k1) * (a >>> k2) = (a >>> k2) <<< k1 :=
        (BitVec.mul_comm _ (a >>> k2)).trans
          (((congrArg ((a >>> k2) * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ k1) 64).trans (BitVec.toNat_twoPow 64 k1).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow (a >>> k2) k1).symm);
      have hshl_d : BitVec.ofNat 64 (2 ^ (k1 - k2)) * a = a <<< (k1 - k2) :=
        (BitVec.mul_comm _ a).trans
          (((congrArg (a * ·)
              (BitVec.eq_of_toNat_eq
                ((BitVec.toNat_ofNat (2 ^ (k1 - k2)) 64).trans (BitVec.toNat_twoPow 64 (k1 - k2)).symm)))).trans
            (BitVec.shiftLeft_eq_mul_twoPow a (k1 - k2)).symm);
      rw [hlshr2, hshl1, hshl_d];
      have hdiff_eq : 2 ^ 64 - 2 ^ k1 = (2 ^ (64 - k1) - 1) <<< k1 :=
        (by
          rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add,
              show 64 - k1 + k1 = 64 by omega]);
      rw [hdiff_eq];
      apply BitVec.eq_of_getLsbD_eq;
      intro i hi;
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft,
          Nat.testBit_shiftLeft];
      by_cases hik1 : i < k1;
      { have hnle : ¬ (k1 ≤ i) := by omega;
        simp [hi, hik1, hnle] };
      { have hle : k1 ≤ i := by omega;
        have hilt : i - k1 < 64 - k1 := by omega;
        have hnlt2 : ¬ (i < k1 - k2) := by omega;
        rw [BitVec.getLsbD_ushiftRight];
        have hsub : k2 + (i - k1) = i - (k1 - k2) := by omega;
        simp [hi, hik1, hle, hilt, hnlt2, hsub, Nat.testBit_two_pow_sub_one] })
  | cert_udiv_mul_pow2_gt_comm :
      ∀ (c1 c2 : Nat) (a : BitVec 64),
        c1 &&& (c1 - 1) = 0 → c2 &&& (c2 - 1) = 0 → 1 < c2 → c2 < c1 → c1 < 2 ^ 64 →
          (a / BitVec.ofNat 64 c2) * BitVec.ofNat 64 c1 =
            BitVec.ofNat 64 (2 ^ 64 - c1) &&& (BitVec.ofNat 64 (c1 / c2) * a) :=
    fun c1 c2 a hpow1 hpow2 h2 hlt hc1 =>
      (BitVec.mul_comm _ _).trans (cert_udiv_mul_pow2_gt c1 c2 a hpow1 hpow2 h2 hlt hc1)
  | cert_udiv_pow2_and_mask_cover :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        ((2 ^ 64 - 1) / c) &&& m = (2 ^ 64 - 1) / c →
          (a / BitVec.ofNat 64 c) &&& BitVec.ofNat 64 m = a / BitVec.ofNat 64 c :=
    fun m c a hpow h0 hc hm hcov =>
      (BitVec.and_comm _ (BitVec.ofNat 64 m)).trans
        (cert_mask_and_udiv_pow2_cover m c a hpow h0 hc hm hcov)
  | cert_udiv_pow2_or_mask_subsumed :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        ((2 ^ 64 - 1) / c) &&& m = (2 ^ 64 - 1) / c →
          (a / BitVec.ofNat 64 c) ||| BitVec.ofNat 64 m = BitVec.ofNat 64 m :=
    fun m c a hpow h0 hc hm hcov =>
      (BitVec.or_comm _ (BitVec.ofNat 64 m)).trans
        (cert_mask_or_udiv_pow2_subsumed m c a hpow h0 hc hm hcov)
  | cert_mask_or_udiv_pow2_subsumed_left :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        ((2 ^ 64 - 1) / c) &&& m = (2 ^ 64 - 1) / c →
          BitVec.ofNat 64 m ||| ((a / BitVec.ofNat 64 c) ||| b) = BitVec.ofNat 64 m ||| b :=
    fun m c a b hpow h0 hc hm hcov =>
      (BitVec.or_assoc _ _ b).symm.trans
        (congrArg (· ||| b) (cert_mask_or_udiv_pow2_subsumed m c a hpow h0 hc hm hcov))
  | cert_mask_or_udiv_pow2_subsumed_right :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        ((2 ^ 64 - 1) / c) &&& m = (2 ^ 64 - 1) / c →
          BitVec.ofNat 64 m ||| (b ||| (a / BitVec.ofNat 64 c)) = BitVec.ofNat 64 m ||| b :=
    (by
      intro m c a b hpow h0 hc hm hcov;
      rw [cert_or_left_comm (BitVec.ofNat 64 m) b (a / BitVec.ofNat 64 c),
          cert_mask_or_udiv_pow2_subsumed m c a hpow h0 hc hm hcov, BitVec.or_comm])
  | cert_udiv_pow2_and_mask_zero :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        ((2 ^ 64 - 1) / c) &&& m = 0 →
          (a / BitVec.ofNat 64 c) &&& BitVec.ofNat 64 m = 0#64 :=
    fun m c a hpow h0 hc hm hdisj =>
      (BitVec.and_comm _ (BitVec.ofNat 64 m)).trans
        (cert_mask_and_udiv_pow2_zero m c a hpow h0 hc hm hdisj)
  | cert_mul_pow2_or_mask_subsumed :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          (BitVec.ofNat 64 c * a) ||| BitVec.ofNat 64 m = BitVec.ofNat 64 m :=
    fun m c a hpow h0 hc hm hcov =>
      (BitVec.or_comm _ (BitVec.ofNat 64 m)).trans
        (cert_mask_or_mul_pow2_subsumed m c a hpow h0 hc hm hcov)
  | cert_mul_pow2_comm_or_mask_subsumed :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          (a * BitVec.ofNat 64 c) ||| BitVec.ofNat 64 m = BitVec.ofNat 64 m :=
    fun m c a hpow h0 hc hm hcov =>
      (BitVec.or_comm _ (BitVec.ofNat 64 m)).trans
        (cert_mask_or_mul_pow2_subsumed_comm m c a hpow h0 hc hm hcov)
  | cert_mask_or_mul_pow2_subsumed_left :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          BitVec.ofNat 64 m ||| ((BitVec.ofNat 64 c * a) ||| b) = BitVec.ofNat 64 m ||| b :=
    fun m c a b hpow h0 hc hm hcov =>
      (BitVec.or_assoc _ _ b).symm.trans
        (congrArg (· ||| b) (cert_mask_or_mul_pow2_subsumed m c a hpow h0 hc hm hcov))
  | cert_mask_or_mul_pow2_subsumed_comm_left :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          BitVec.ofNat 64 m ||| ((a * BitVec.ofNat 64 c) ||| b) = BitVec.ofNat 64 m ||| b :=
    fun m c a b hpow h0 hc hm hcov =>
      (BitVec.or_assoc _ _ b).symm.trans
        (congrArg (· ||| b) (cert_mask_or_mul_pow2_subsumed_comm m c a hpow h0 hc hm hcov))
  | cert_mask_or_mul_pow2_subsumed_right :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          BitVec.ofNat 64 m ||| (b ||| (BitVec.ofNat 64 c * a)) = BitVec.ofNat 64 m ||| b :=
    (by
      intro m c a b hpow h0 hc hm hcov;
      rw [cert_or_left_comm (BitVec.ofNat 64 m) b (BitVec.ofNat 64 c * a),
          cert_mask_or_mul_pow2_subsumed m c a hpow h0 hc hm hcov, BitVec.or_comm])
  | cert_mask_or_mul_pow2_subsumed_comm_right :
      ∀ (m c : Nat) (a b : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < 2 ^ 64 →
        (2 ^ 64 - c) &&& m = 2 ^ 64 - c →
          BitVec.ofNat 64 m ||| (b ||| (a * BitVec.ofNat 64 c)) = BitVec.ofNat 64 m ||| b :=
    (by
      intro m c a b hpow h0 hc hm hcov;
      rw [cert_or_left_comm (BitVec.ofNat 64 m) b (a * BitVec.ofNat 64 c),
          cert_mask_or_mul_pow2_subsumed_comm m c a hpow h0 hc hm hcov, BitVec.or_comm])
  | cert_mul_pow2_and_mask_zero :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < c →
          (BitVec.ofNat 64 c * a) &&& BitVec.ofNat 64 m = 0#64 :=
    fun m c a hpow h0 hc hmc =>
      (BitVec.and_comm _ (BitVec.ofNat 64 m)).trans
        (cert_mask_and_mul_pow2_zero m c a hpow h0 hc hmc)
  | cert_mul_pow2_comm_and_mask_zero :
      ∀ (m c : Nat) (a : BitVec 64),
        c &&& (c - 1) = 0 → 0 < c → c < 2 ^ 64 → m < c →
          (a * BitVec.ofNat 64 c) &&& BitVec.ofNat 64 m = 0#64 :=
    fun m c a hpow h0 hc hmc =>
      (BitVec.and_comm _ (BitVec.ofNat 64 m)).trans
        (cert_mask_and_mul_pow2_zero_comm m c a hpow h0 hc hmc)
  | cert_or_bne_zero :
      ∀ a b : BitVec 64, ((a ||| b) != 0#64) = ((a != 0#64) || (b != 0#64)) :=
    (by
      intro a b;
      have hzero : ∀ u v : BitVec 64, u ||| v = 0#64 → u = 0#64 ∧ v = 0#64 :=
        (by
          intro u v heq;
          refine ⟨BitVec.eq_of_getLsbD_eq fun i _ => ?_, BitVec.eq_of_getLsbD_eq fun i _ => ?_⟩;
          { have hi := congrArg (·.getLsbD i) heq;
            rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi;
            rw [BitVec.getLsbD_zero];
            revert hi;
            cases u.getLsbD i <;> cases v.getLsbD i <;> (intro h; cases h <;> rfl) };
          { have hi := congrArg (·.getLsbD i) heq;
            rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi;
            rw [BitVec.getLsbD_zero];
            revert hi;
            cases u.getLsbD i <;> cases v.getLsbD i <;> (intro h; cases h <;> rfl) });
      change (!(a ||| b == 0#64)) = ((!(a == 0#64)) || (!(b == 0#64)));
      cases hab : (a ||| b == 0#64) <;> cases ha : (a == 0#64) <;> cases hb : (b == 0#64) <;> try rfl;
      { have ha0 := beq_iff_eq.mp ha; have hb0 := beq_iff_eq.mp hb; subst ha0; subst hb0; cases hab };
      { exact False.elim ((beq_eq_false_iff_ne.mp ha) (hzero a b (beq_iff_eq.mp hab)).1) };
      { exact False.elim ((beq_eq_false_iff_ne.mp ha) (hzero a b (beq_iff_eq.mp hab)).1) };
      { exact False.elim ((beq_eq_false_iff_ne.mp hb) (hzero a b (beq_iff_eq.mp hab)).2) })
  | cert_or_beq_zero :
      ∀ a b : BitVec 64, ((a ||| b) == 0#64) = ((a == 0#64) && (b == 0#64)) :=
    (by
      intro a b;
      have h := cert_or_bne_zero a b;
      change (!(a ||| b == 0#64)) = ((!(a == 0#64)) || (!(b == 0#64))) at h;
      revert h;
      cases (a ||| b == 0#64) <;> cases (a == 0#64) <;> cases (b == 0#64) <;>
        (intro h; cases h <;> rfl))
  | cert_ushiftRight_ge64 :
      ∀ (a : BitVec 64) (k : Nat), 63 < k → a >>> k = 0#64 :=
    (by
      intro a k hk;
      apply BitVec.eq_of_getLsbD_eq;
      intro i _;
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero];
      exact BitVec.getLsbD_of_ge a (k + i) (by omega))

/-- All `BitVec 64` certificate header declarations emitted once per Stage-1/Stage-2 module. -/
def certBitVecHeaderDecls : List String :=
  certPass1HeaderDecls ++ certShiftNormHeaderDecls ++ certPass2HeaderDecls

/-- Combined certificate rule identifier inventory across Stage-1 transport and all `BitVec 64` phases. -/
def certInlineSimpRules : List String :=
  certUInt64RuleNames ++ certPass1RuleNames ++ certShiftNormRuleNames ++ certPass2RuleNames

end LeanNative.Certs.WordCertLemmas
