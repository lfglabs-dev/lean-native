import Lean
/-! # Inductive, Constructor, and Recursor Iota-Rule Table Export (`LeanNative.GPU.Meta.EnvRecursorExport`) -/

namespace LeanNative.GPU.Meta.EnvRecursorExport

structure InductiveEntry where
  name : Lean.Name
  numLevelParams : Nat
  numParams : Nat
  numIndices : Nat
  ctors : Array Lean.Name
  isRec : Bool
  isReflexive : Bool
  deriving Repr, DecidableEq, Inhabited, BEq
structure CtorEntry where
  name : Lean.Name
  inductName : Lean.Name
  cidx : Nat
  numParams : Nat
  numFields : Nat
  deriving Repr, DecidableEq, Inhabited, BEq
structure IotaRuleEntry where
  recName : Lean.Name
  ctorName : Lean.Name
  cidx : Nat
  numParams : Nat
  numMotives : Nat
  numMinors : Nat
  numFields : Nat
  expectedArity : Nat
  rhs : Lean.Expr
  deriving Repr, Inhabited, BEq
structure RecursorEntry where
  name : Lean.Name
  all : Array Lean.Name
  numLevelParams : Nat
  numParams : Nat
  numIndices : Nat
  numMotives : Nat
  numMinors : Nat
  rulesOff : Nat
  rulesLen : Nat
  isK : Bool
  deriving Repr, DecidableEq, Inhabited, BEq
structure RecursorExportTable where
  inductives : Array InductiveEntry := #[]
  ctors : Array CtorEntry := #[]
  recursors : Array RecursorEntry := #[]
  iotaRules : Array IotaRuleEntry := #[]
  inductMap : Std.HashMap Lean.Name Nat := {}
  ctorMap : Std.HashMap Lean.Name Nat := {}
  recMap : Std.HashMap Lean.Name Nat := {}
  deriving Inhabited

namespace RecursorExportTable
@[inline] def findInductive? (t : RecursorExportTable) (n : Lean.Name) : Option InductiveEntry :=
  match t.inductMap[n]? with | some i => t.inductives[i]? | Option.none => Option.none
@[inline] def findCtor? (t : RecursorExportTable) (n : Lean.Name) : Option CtorEntry :=
  match t.ctorMap[n]? with | some i => t.ctors[i]? | Option.none => Option.none
@[inline] def findRecursor? (t : RecursorExportTable) (n : Lean.Name) : Option RecursorEntry :=
  match t.recMap[n]? with | some i => t.recursors[i]? | Option.none => Option.none
def findIotaRule? (t : RecursorExportTable) (recName ctorName : Lean.Name) : Option IotaRuleEntry :=
  match t.findRecursor? recName with
  | Option.none => Option.none
  | some re => (t.iotaRules.extract re.rulesOff (re.rulesOff + re.rulesLen)).find? fun r => r.ctorName == ctorName
end RecursorExportTable

@[inline] def expectedRhsArity (numParams numMotives numMinors numFields : Nat) : Nat := numParams + numMotives + numMinors + numFields
def countLeadingLams : Lean.Expr → Nat
  | .lam _ _ b _ => 1 + countLeadingLams b | .mdata _ b => countLeadingLams b | _ => 0
def levelHasMVar : Lean.Level → Bool
  | .zero | .param _ => false | .succ u => levelHasMVar u | .max u v | .imax u v => levelHasMVar u || levelHasMVar v | .mvar _ => true
def exprLooseBVarBound : Lean.Expr → Nat
  | .bvar idx => idx + 1 | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 0
  | .app f a => Nat.max (exprLooseBVarBound f) (exprLooseBVarBound a)
  | .lam _ d b _ | .forallE _ d b _ => Nat.max (exprLooseBVarBound d) (exprLooseBVarBound b - 1)
  | .letE _ ty val body _ => Nat.max (Nat.max (exprLooseBVarBound ty) (exprLooseBVarBound val)) (exprLooseBVarBound body - 1)
  | .mdata _ i | .proj _ _ i => exprLooseBVarBound i
def exprHasFVar : Lean.Expr → Bool
  | .fvar _ => true | .bvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => false
  | .app f a => exprHasFVar f || exprHasFVar a | .lam _ d b _ | .forallE _ d b _ => exprHasFVar d || exprHasFVar b
  | .letE _ t v b _ => exprHasFVar t || exprHasFVar v || exprHasFVar b | .mdata _ i | .proj _ _ i => exprHasFVar i
def exprHasMVar : Lean.Expr → Bool
  | .mvar _ => true | .bvar _ | .fvar _ | .lit _ => false | .sort u => levelHasMVar u | .const _ us => us.any levelHasMVar
  | .app f a => exprHasMVar f || exprHasMVar a | .lam _ d b _ | .forallE _ d b _ => exprHasMVar d || exprHasMVar b
  | .letE _ t v b _ => exprHasMVar t || exprHasMVar v || exprHasMVar b | .mdata _ i | .proj _ _ i => exprHasMVar i
def exprClosedAt (depth : Nat) : Lean.Expr → Bool
  | .bvar idx => decide (idx < depth) | .fvar _ | .mvar _ => false
  | .sort u => !levelHasMVar u | .const _ us => us.all fun u => !levelHasMVar u | .lit _ => true
  | .app f a => exprClosedAt depth f && exprClosedAt depth a
  | .lam _ d b _ | .forallE _ d b _ => exprClosedAt depth d && exprClosedAt (depth + 1) b
  | .letE _ t v b _ => exprClosedAt depth t && exprClosedAt depth v && exprClosedAt (depth + 1) b
  | .mdata _ i | .proj _ _ i => exprClosedAt depth i

@[inline] def validateIotaRuleRhs (expectedArity : Nat) (rhs : Lean.Expr) : Bool := countLeadingLams rhs == expectedArity && exprClosedAt 0 rhs
def iotaRuleOK (rule : IotaRuleEntry) : Bool :=
  rule.expectedArity == expectedRhsArity rule.numParams rule.numMotives rule.numMinors rule.numFields && validateIotaRuleRhs rule.expectedArity rule.rhs
def sliceRulesOK (rules : Array IotaRuleEntry) (re : RecursorEntry) : Nat → Bool
  | 0 => true
  | k + 1 => match rules[re.rulesOff + k]? with
    | some r => r.recName == re.name && r.numParams == re.numParams && r.numMotives == re.numMotives && r.numMinors == re.numMinors && iotaRuleOK r && sliceRulesOK rules re k
    | Option.none => false
def recSliceOK (rulesSize : Nat) (rules : Array IotaRuleEntry) (re : RecursorEntry) : Bool :=
  re.rulesOff + re.rulesLen ≤ rulesSize && sliceRulesOK rules re re.rulesLen
def TableWF (t : RecursorExportTable) : Prop :=
  (∀ (i : Nat), i < t.iotaRules.size → match t.iotaRules[i]? with | some r => iotaRuleOK r = true | Option.none => False) ∧
  (∀ (i : Nat), i < t.recursors.size → match t.recursors[i]? with | some re => recSliceOK t.iotaRules.size t.iotaRules re = true | Option.none => False) ∧
  (∀ (n : Lean.Name), match t.recMap[n]? with | some i => ∃ re, t.recursors[i]? = some re ∧ re.name = n | Option.none => True)
def checkTableWF (t : RecursorExportTable) : Bool := t.iotaRules.all iotaRuleOK && t.recursors.all (recSliceOK t.iotaRules.size t.iotaRules)

def getRecVal? : Lean.ConstantInfo → Option Lean.RecursorVal | .recInfo rv => some rv | _ => Option.none
def getCtorVal? : Lean.ConstantInfo → Option Lean.ConstructorVal | .ctorInfo cv => some cv | _ => Option.none
def getIndVal? : Lean.ConstantInfo → Option Lean.InductiveVal | .inductInfo iv => some iv | _ => Option.none
private def pushCtorEntry (t : RecursorExportTable) (ce : CtorEntry) : RecursorExportTable :=
  match t.ctorMap[ce.name]? with | some _ => t | Option.none => { t with ctors := t.ctors.push ce, ctorMap := t.ctorMap.insert ce.name t.ctors.size }
private def pushCtors (t : RecursorExportTable) : List CtorEntry → RecursorExportTable
  | [] => t | ce :: cs => pushCtors (pushCtorEntry t ce) cs
private def exportInductCtors (env : Lean.Environment) (indName : Lean.Name) (numParams : Nat) : List Lean.Name → RecursorExportTable → Except String RecursorExportTable
  | [], t => .ok t
  | c :: cs, t => match env.find? c >>= getCtorVal? with
    | Option.none => .error "missing or non-constructor constant"
    | some cv => if cv.induct != indName || cv.numParams != numParams then .error "constructor mismatch"
      else exportInductCtors env indName numParams cs (pushCtorEntry t (CtorEntry.mk c indName cv.cidx cv.numParams cv.numFields))
def exportInductive (env : Lean.Environment) (t : RecursorExportTable) (indName : Lean.Name) : Except String RecursorExportTable := do
  if (t.inductMap[indName]?).isSome then return t
  let some iv := env.find? indName >>= getIndVal? | throw "missing or non-inductive constant"
  let cur ← exportInductCtors env indName iv.numParams iv.ctors t
  let entry := InductiveEntry.mk indName iv.levelParams.length iv.numParams iv.numIndices iv.ctors.toArray iv.isRec iv.isReflexive
  return { cur with inductives := cur.inductives.push entry, inductMap := cur.inductMap.insert indName cur.inductives.size }

private def buildIotaRules (env : Lean.Environment) (recName : Lean.Name) (rv : Lean.RecursorVal) :
    List Lean.RecursorRule → Array IotaRuleEntry → List CtorEntry → Except String (Array IotaRuleEntry × List CtorEntry)
  | [], rAcc, cAcc => .ok (rAcc, cAcc)
  | r :: rs, rAcc, cAcc => match env.find? r.ctor >>= getCtorVal? with
    | Option.none => .error "missing constructor in recursor rule"
    | some cv =>
      if !(rv.all.contains cv.induct) then .error "constructor not in recursor mutual block"
      else if cv.numParams != rv.numParams || cv.numFields != r.nfields then .error "constructor arity mismatch"
      else
        let expArity := expectedRhsArity rv.numParams rv.numMotives rv.numMinors r.nfields
        if !validateIotaRuleRhs expArity r.rhs then .error "invalid iota rule rhs"
        else
          let rule := IotaRuleEntry.mk recName r.ctor cv.cidx rv.numParams rv.numMotives rv.numMinors r.nfields expArity r.rhs
          let ce := CtorEntry.mk r.ctor cv.induct cv.cidx rv.numParams cv.numFields
          buildIotaRules env recName rv rs (rAcc.push rule) (ce :: cAcc)

def exportRecursor (env : Lean.Environment) (t : RecursorExportTable) (recName : Lean.Name) : Except String RecursorExportTable :=
  match env.find? recName >>= getRecVal? with
  | Option.none => .error "missing or non-recursor constant"
  | some rv =>
    if (t.recMap[recName]?).isSome then .error "duplicate recursor export"
    else match buildIotaRules env recName rv rv.rules #[] [] with
      | .error msg => .error msg
      | .ok (newRules, newCtors) =>
        if newRules.size ≠ rv.rules.length then .error "rule count mismatch"
        else
          let cur := pushCtors t newCtors
          let re := RecursorEntry.mk recName rv.all.toArray rv.levelParams.length rv.numParams rv.numIndices rv.numMotives rv.numMinors cur.iotaRules.size rv.rules.length rv.k
          .ok { cur with recursors := cur.recursors.push re, iotaRules := cur.iotaRules ++ newRules, recMap := cur.recMap.insert recName cur.recursors.size }

/-- Any closedness check `exprClosedAt d e = true` guarantees bounded loose bvars and zero free/meta variables. -/
theorem exprClosedAt_sound (e : Lean.Expr) (d : Nat) (h : exprClosedAt d e = true) :
    exprLooseBVarBound e ≤ d ∧ exprHasFVar e = false ∧ exprHasMVar e = false := by
  induction e generalizing d with
  | bvar idx => simp only [exprClosedAt, decide_eq_true_eq] at h; exact ⟨by simp [exprLooseBVarBound]; omega, rfl, rfl⟩
  | fvar _ | mvar _ => simp [exprClosedAt] at h
  | sort u => simp only [exprClosedAt, Bool.not_eq_true'] at h; exact ⟨by simp [exprLooseBVarBound], rfl, by simp [exprHasMVar, h]⟩
  | const _ us => simp only [exprClosedAt, List.all_eq_true, Bool.not_eq_true'] at h; exact ⟨by simp [exprLooseBVarBound], rfl, by simp [exprHasMVar]; exact h⟩
  | lit _ => exact ⟨by simp [exprLooseBVarBound], rfl, rfl⟩
  | app f a ihf iha =>
    simp only [exprClosedAt, Bool.and_eq_true] at h; have rf := ihf d h.1; have ra := iha d h.2
    exact ⟨Nat.max_le.mpr ⟨rf.1, ra.1⟩, by simp [exprHasFVar, rf.2.1, ra.2.1], by simp [exprHasMVar, rf.2.2, ra.2.2]⟩
  | lam _ dom body _ ihd ihb | forallE _ dom body _ ihd ihb =>
    simp only [exprClosedAt, Bool.and_eq_true] at h; have rd := ihd d h.1; have rb := ihb (d + 1) h.2
    exact ⟨Nat.max_le.mpr ⟨rd.1, by have := rb.1; omega⟩, by simp [exprHasFVar, rd.2.1, rb.2.1], by simp [exprHasMVar, rd.2.2, rb.2.2]⟩
  | letE _ ty val body _ iht ihv ihb =>
    simp only [exprClosedAt, Bool.and_eq_true] at h; have rt := iht d h.1.1; have rv := ihv d h.1.2; have rb := ihb (d + 1) h.2
    exact ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨rt.1, rv.1⟩, by have := rb.1; omega⟩, by simp [exprHasFVar, rt.2.1, rv.2.1, rb.2.1], by simp [exprHasMVar, rt.2.2, rv.2.2, rb.2.2]⟩
  | mdata _ i ih | proj _ _ i ih =>
    have ri := ih d h; exact ⟨by simpa [exprLooseBVarBound] using ri.1, by simpa [exprHasFVar] using ri.2.1, by simpa [exprHasMVar] using ri.2.2⟩
/-- Validated iota-rule right-hand sides have exact binder arity and zero loose/free/meta variables. -/
theorem validateIotaRuleRhs_sound (np nm nmin nf : Nat) (rhs : Lean.Expr)
    (h : validateIotaRuleRhs (expectedRhsArity np nm nmin nf) rhs = true) :
    countLeadingLams rhs = np + nm + nmin + nf ∧ exprLooseBVarBound rhs = 0 ∧ exprHasFVar rhs = false ∧ exprHasMVar rhs = false := by
  unfold validateIotaRuleRhs expectedRhsArity at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hc := exprClosedAt_sound rhs 0 h.2; exact ⟨h.1, Nat.le_zero.mp hc.1, hc.2.1, hc.2.2⟩
private theorem sliceRulesOK_append (rules newR : Array IotaRuleEntry) (re : RecursorEntry)
    (hb : re.rulesOff + re.rulesLen ≤ rules.size) (hok : sliceRulesOK rules re re.rulesLen = true) : sliceRulesOK (rules ++ newR) re re.rulesLen = true := by
  suffices ∀ n ≤ re.rulesLen, re.rulesOff + n ≤ rules.size → sliceRulesOK rules re n = true → sliceRulesOK (rules ++ newR) re n = true from this re.rulesLen (Nat.le_refl _) hb hok
  intro n hn hbn hs; induction n with
  | zero => rfl
  | succ k ih =>
    unfold sliceRulesOK at hs ⊢; have hlt : re.rulesOff + k < rules.size := by omega
    rw [Array.getElem?_append_left hlt]; cases hget : rules[re.rulesOff + k]? with
    | none => simp [hget] at hs
    | some r => simp only [hget, Bool.and_eq_true] at hs ⊢; exact ⟨hs.1, ih (by omega) (by omega) hs.2⟩
private theorem buildIotaRules_spec (env : Lean.Environment) (recName : Lean.Name) (rv : Lean.RecursorVal)
    (rs : List Lean.RecursorRule) (rAcc newR : Array IotaRuleEntry) (cAcc newC : List CtorEntry)
    (hacc : ∀ r ∈ rAcc, r.recName = recName ∧ r.numParams = rv.numParams ∧ r.numMotives = rv.numMotives ∧ r.numMinors = rv.numMinors ∧ iotaRuleOK r = true)
    (h : buildIotaRules env recName rv rs rAcc cAcc = .ok (newR, newC)) :
    newR.size = rAcc.size + rs.length ∧ ∀ r ∈ newR, r.recName = recName ∧ r.numParams = rv.numParams ∧ r.numMotives = rv.numMotives ∧ r.numMinors = rv.numMinors ∧ iotaRuleOK r = true := by
  induction rs generalizing rAcc cAcc newR newC with
  | nil => cases h; exact ⟨by simp, hacc⟩
  | cons r rs ih =>
    unfold buildIotaRules at h; cases hf : env.find? r.ctor >>= getCtorVal? with
    | none => rw [hf] at h; simp at h
    | some cv =>
      rw [hf] at h; dsimp only at h
      cases hc1 : rv.all.contains cv.induct
      · rw [hc1] at h; simp at h
      · rw [hc1] at h; cases hc2 : cv.numParams != rv.numParams || cv.numFields != r.nfields
        · rw [hc2] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true] at h
          cases hc3 : validateIotaRuleRhs (expectedRhsArity rv.numParams rv.numMotives rv.numMinors r.nfields) r.rhs
          · rw [hc3] at h; simp at h
          · rw [hc3] at h; simp only [Bool.not_true] at h
            have hnew : iotaRuleOK (IotaRuleEntry.mk recName r.ctor cv.cidx rv.numParams rv.numMotives rv.numMinors r.nfields
                (expectedRhsArity rv.numParams rv.numMotives rv.numMinors r.nfields) r.rhs) = true := by simp [iotaRuleOK, hc3]
            have rih := ih (rAcc.push _) newR (_ :: cAcc) newC (fun x hx => by
              rcases Array.mem_push.mp hx with hm2 | rfl
              · exact hacc x hm2
              · exact ⟨rfl, rfl, rfl, rfl, hnew⟩) h
            exact ⟨by simp [rih.1]; omega, rih.2⟩
        · rw [hc2] at h; simp at h
private theorem buildIotaRules_bad_fails (env : Lean.Environment) (recName : Lean.Name) (rv : Lean.RecursorVal)
    (rs : List Lean.RecursorRule) (rAcc : Array IotaRuleEntry) (cAcc : List CtorEntry)
    (hbad : ∃ r ∈ rs, !validateIotaRuleRhs (expectedRhsArity rv.numParams rv.numMotives rv.numMinors r.nfields) r.rhs = true) :
    (buildIotaRules env recName rv rs rAcc cAcc).isOk = false := by
  induction rs generalizing rAcc cAcc with
  | nil => rcases hbad with ⟨_, hm, _⟩; simp at hm
  | cons r rs ih =>
    unfold buildIotaRules; cases hf : env.find? r.ctor >>= getCtorVal? with
    | none => simp [Except.isOk, Except.toBool]
    | some cv =>
      dsimp only; cases hc1 : rv.all.contains cv.induct
      · simp [Except.isOk, Except.toBool]
      · simp only [Bool.not_true]; cases hc2 : cv.numParams != rv.numParams || cv.numFields != r.nfields
        · simp only [Bool.false_eq_true, ↓reduceIte]; cases hc3 : validateIotaRuleRhs (expectedRhsArity rv.numParams rv.numMotives rv.numMinors r.nfields) r.rhs
          · simp [Except.isOk, Except.toBool]
          · simp only [Bool.not_true]
            rcases hbad with ⟨x, hx, hxv⟩; rcases List.mem_cons.mp hx with rfl | hmem
            · simp [hc3] at hxv
            · exact ih _ _ ⟨x, hmem, hxv⟩
        · simp [Except.isOk, Except.toBool]
private theorem pushCtors_preserves (cs : List CtorEntry) (t : RecursorExportTable) :
    (pushCtors t cs).iotaRules = t.iotaRules ∧ (pushCtors t cs).recursors = t.recursors ∧ (pushCtors t cs).recMap = t.recMap := by
  induction cs generalizing t with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons c cs ih =>
    have hc : (pushCtorEntry t c).iotaRules = t.iotaRules ∧ (pushCtorEntry t c).recursors = t.recursors ∧ (pushCtorEntry t c).recMap = t.recMap := by
      unfold pushCtorEntry; split <;> exact ⟨rfl, rfl, rfl⟩
    have r := ih (pushCtorEntry t c); exact ⟨r.1.trans hc.1, r.2.1.trans hc.2.1, r.2.2.trans hc.2.2⟩
/-- Exporting a recursor preserves `TableWF`, writes a valid contiguous iota-rule slice, and certifies every rule's arity and closedness. -/
theorem exportRecursor_slice_bounds_and_arity_sound (env : Lean.Environment) (t t1 : RecursorExportTable) (recName : Lean.Name)
    (hwf : TableWF t) (h : exportRecursor env t recName = .ok t1) :
    TableWF t1 ∧ ∃ rv re, env.find? recName >>= getRecVal? = some rv ∧ t1.findRecursor? recName = some re ∧
      re.rulesOff + re.rulesLen ≤ t1.iotaRules.size ∧ re.rulesLen = rv.rules.length ∧
      ∀ k, k < re.rulesLen → ∃ rule, t1.iotaRules[re.rulesOff + k]? = some rule ∧ rule.recName = recName ∧
        countLeadingLams rule.rhs = rule.numParams + rule.numMotives + rule.numMinors + rule.numFields ∧
        exprLooseBVarBound rule.rhs = 0 ∧ exprHasFVar rule.rhs = false ∧ exprHasMVar rule.rhs = false := by
  unfold exportRecursor at h; cases hf : env.find? recName >>= getRecVal? with
  | none => rw [hf] at h; simp at h
  | some rv =>
    rw [hf] at h; dsimp only at h; by_cases hdup : (t.recMap[recName]?).isSome
    · simp [hdup] at h
    · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
      cases hb : buildIotaRules env recName rv rv.rules #[] [] with
      | error _ => rw [hb] at h; simp at h
      | ok pair =>
        rcases pair with ⟨newR, newC⟩; rw [hb] at h; dsimp only at h
        by_cases hlen : newR.size ≠ rv.rules.length
        · simp [hlen] at h
        · simp only [hlen, ↓reduceIte, Except.ok.injEq] at h
          have hbSpec := buildIotaRules_spec env recName rv rv.rules #[] newR [] newC (fun _ hm => by simp at hm) hb
          have hcur := pushCtors_preserves newC t
          have hsz : newR.size = rv.rules.length := by simpa using hbSpec.1
          rw [hcur.1, hcur.2.1, hcur.2.2] at h
          let re := RecursorEntry.mk recName rv.all.toArray rv.levelParams.length rv.numParams rv.numIndices rv.numMotives rv.numMinors t.iotaRules.size rv.rules.length rv.k
          have hsOK : sliceRulesOK (t.iotaRules ++ newR) re rv.rules.length = true := by
            suffices ∀ n ≤ rv.rules.length, sliceRulesOK (t.iotaRules ++ newR) re n = true from this rv.rules.length (Nat.le_refl _)
            intro n hn; induction n with
            | zero => rfl
            | succ k ihk =>
              unfold sliceRulesOK; have hkn : k < newR.size := by omega
              have hget : (t.iotaRules ++ newR)[t.iotaRules.size + k]? = some newR[k] := by
                rw [Array.getElem?_append_right (by omega), show t.iotaRules.size + k - t.iotaRules.size = k by omega, Array.getElem?_eq_getElem hkn]
              have hr := hbSpec.2 newR[k] (Array.getElem_mem hkn)
              rw [hget]; simp [re, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, ihk (by omega)]
          subst h; refine ⟨⟨?_, ?_, ?_⟩, rv, re, rfl, ?_, ?_, rfl, ?_⟩
          · intro i hi; simp only [Array.size_append] at hi; by_cases hlt : i < t.iotaRules.size
            · rw [Array.getElem?_append_left hlt]; exact hwf.1 i hlt
            · rw [Array.getElem?_append_right (by omega), Array.getElem?_eq_getElem (by omega)]; exact (hbSpec.2 _ (Array.getElem_mem (by omega))).2.2.2.2
          · intro i hi; simp only [Array.size_push] at hi; by_cases hlt : i < t.recursors.size
            · rw [Array.getElem?_push_lt hlt]; have h0 := hwf.2.1 i hlt; rw [Array.getElem?_eq_getElem hlt] at h0
              simp only [recSliceOK, Bool.and_eq_true, decide_eq_true_eq, Array.size_append] at h0 ⊢
              exact ⟨by omega, sliceRulesOK_append _ _ _ h0.1 h0.2⟩
            · have heq : i = t.recursors.size := by omega
              subst heq; rw [Array.getElem?_push_size]; simp [recSliceOK, hsz]; exact hsOK
          · intro n; rw [Std.HashMap.getElem?_insert]; by_cases heqn : recName == n
            · simp only [heqn, ↓reduceIte]; exact ⟨re, Array.getElem?_push_size, beq_iff_eq.mp heqn⟩
            · simp only [heqn, Bool.false_eq_true, ↓reduceIte]; have h0 := hwf.2.2 n
              cases hm : t.recMap[n]? with
              | none => trivial
              | some i =>
                rw [hm] at h0; rcases h0 with ⟨oldRe, hget, hn⟩
                have hlt : i < t.recursors.size := Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hget; contradiction
                exact ⟨oldRe, by rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact hget, hn⟩
          · simp [RecursorExportTable.findRecursor?]; rfl
          · simp [re, hsz]
          · intro k hk; have hkn : k < newR.size := by dsimp [re] at hk; omega
            have hget : (t.iotaRules ++ newR)[t.iotaRules.size + k]? = some newR[k] := by
              rw [Array.getElem?_append_right (by omega), show t.iotaRules.size + k - t.iotaRules.size = k by omega, Array.getElem?_eq_getElem hkn]
            have hr := hbSpec.2 newR[k] (Array.getElem_mem hkn); have hiota := hr.2.2.2.2
            unfold iotaRuleOK at hiota; simp only [Bool.and_eq_true, beq_iff_eq] at hiota
            exact ⟨newR[k], hget, hr.1, validateIotaRuleRhs_sound newR[k].numParams newR[k].numMotives newR[k].numMinors newR[k].numFields newR[k].rhs (hiota.1 ▸ hiota.2)⟩

/-- Exporting fails closed on missing constants, non-recursors, or recursors containing ill-formed iota-rule RHS terms. -/
theorem exportRecursor_missing_or_bad_rhs_fails_closed (env : Lean.Environment) (t : RecursorExportTable) (name : Lean.Name)
    (hbad : match env.find? name >>= getRecVal? with
      | some rv => (t.recMap[name]?).isSome = true ∨ ∃ r ∈ rv.rules, !validateIotaRuleRhs (expectedRhsArity rv.numParams rv.numMotives rv.numMinors r.nfields) r.rhs = true
      | Option.none => True) :
    (exportRecursor env t name).isOk = false := by
  unfold exportRecursor; cases hf : env.find? name >>= getRecVal? with
  | none => simp [Except.isOk, Except.toBool]
  | some rv =>
    simp only [hf] at hbad; by_cases hdup : (t.recMap[name]?).isSome
    · simp [hdup, Except.isOk, Except.toBool]
    · simp only [hdup, Bool.false_eq_true, false_or] at hbad
      have hfail := buildIotaRules_bad_fails env name rv rv.rules #[] [] hbad
      simp only [hdup, Bool.false_eq_true, ↓reduceIte]; cases hb : buildIotaRules env name rv rv.rules #[] [] with
      | error _ => simp [Except.isOk, Except.toBool]
      | ok _ => rw [hb] at hfail; simp [Except.isOk, Except.toBool] at hfail

end LeanNative.GPU.Meta.EnvRecursorExport
