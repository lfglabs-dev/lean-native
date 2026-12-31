import LeanNative.Semantics.OmniEval

/-!
# Dual Source/Target Big-Step Omni-Semantics (`LeanNative.Semantics.OmniEvalDual`)

Synchronized source (`progR`) + already-refined target (`progO`) big-step evaluation relation:
every internal call carries both the untransformed `progR` derivation (for peeling self-tail calls)
and the refined `progO` derivation (for executing external/helper calls in the optimized module).
-/

namespace LeanNative.Semantics

open LeanNative.IR
open LeanNative.IR.LNIR0

inductive OmniEvalDual (progR progO : ProgEnv) :
    VarEnv → JPEnv → Heap → Code → (Val → Heap → Prop) → Prop where
  | ret {env jps h x v Q} :
      env.lookup? x = some v →
      valWellFormed h v = true →
      Q v h →
      OmniEvalDual progR progO env jps h (.ret x) Q
  | letLit {env jps h dst ty lit k Q} :
      OmniEvalDual progR progO (env.bind dst (evalLit lit)) jps h k Q →
      OmniEvalDual progR progO env jps h (.letLit dst ty lit k) Q
  | letOp {env jps h dst ty op args argVals v k Q} :
      args.mapM env.lookup? = some argVals →
      evalPrimOp op argVals h = some v →
      OmniEvalDual progR progO (env.bind dst v) jps h k Q →
      OmniEvalDual progR progO env jps h (.letOp dst ty op args k) Q
  | alloc {env jps h h' dst tag objs scalars objVals scPairs v k Q} :
      objs.mapM env.lookup? = some objVals →
      scalars.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs →
      heapAlloc h tag objVals (layoutScalars scPairs) = some (v, h') →
      OmniEvalDual progR progO (env.bind dst v) jps h' k Q →
      OmniEvalDual progR progO env jps h (.alloc dst tag objs scalars k) Q
  | reuse {env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q} :
      env.lookup? slot = some slotVal →
      objs.mapM env.lookup? = some objVals →
      scalars.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs →
      heapReuse h slotVal tag objVals (layoutScalars scPairs) = some (v, h') →
      OmniEvalDual progR progO (env.bind dst v) jps h' k Q →
      OmniEvalDual progR progO env jps h (.reuse dst slot tag objs scalars k) Q
  | rcInc {env jps h h' src v n k Q} :
      env.lookup? src = some v →
      heapRcInc h v n = some h' →
      OmniEvalDual progR progO env jps h' k Q →
      OmniEvalDual progR progO env jps h (.rcInc src n k) Q
  | rcDec {env jps h h' src v n k Q} :
      env.lookup? src = some v →
      heapRcDec h v n = some h' →
      OmniEvalDual progR progO env jps h' k Q →
      OmniEvalDual progR progO env jps h (.rcDec src n k) Q
  | callInternal {env jps h dst ty fn args argVals dR cEnvR dO cEnvO k Q Qmid} :
      args.mapM env.lookup? = some argVals →
      progR.decls.find? (·.name == fn) = some dR →
      bindParamList dR.params argVals [] = some cEnvR →
      OmniEvalDual progR progO cEnvR [] h dR.body Qmid →
      progO.decls.find? (·.name == fn) = some dO →
      bindParamList dO.params argVals [] = some cEnvO →
      OmniEval progO cEnvO [] h dO.body Qmid →
      (∀ v hMid, Qmid v hMid → OmniEvalDual progR progO (env.bind dst v) jps hMid k Q) →
      OmniEvalDual progR progO env jps h (.call dst ty fn args k) Q
  | callExtern {env jps h dst ty fn args argVals k Q Qmid} :
      args.mapM env.lookup? = some argVals →
      progR.decls.find? (·.name == fn) = none →
      progO.decls.find? (·.name == fn) = none →
      progO.extCall fn argVals h Qmid →
      (∀ v hMid, Qmid v hMid → OmniEvalDual progR progO (env.bind dst v) jps hMid k Q) →
      OmniEvalDual progR progO env jps h (.call dst ty fn args k) Q
  | cases {env jps h scrut scrutVal alts default? env' branch Q} :
      env.lookup? scrut = some scrutVal →
      matchCases scrutVal h env alts default? = some (env', branch) →
      OmniEvalDual progR progO env' jps h branch Q →
      OmniEvalDual progR progO env jps h (.cases scrut alts default?) Q
  | jp {env jps h id params body k Q} :
      OmniEvalDual progR progO env
        (JPEntry.mk id params env jps body :: jps.filter (fun e => e.id != id)) h k Q →
      OmniEvalDual progR progO env jps h (.jp id params body k) Q
  | jmp {env jps h id args argVals params capEnv capJps body env' Q} :
      args.mapM env.lookup? = some argVals →
      jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body) →
      bindParamList params argVals capEnv = some env' →
      OmniEvalDual progR progO env'
        (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q →
      OmniEvalDual progR progO env jps h (.jmp id args) Q
  | guardTrue {env jps h cond fast refFallback Q} :
      evalGuard cond env h = some true →
      OmniEvalDual progR progO env jps h fast Q →
      OmniEvalDual progR progO env jps h (.guard cond fast refFallback) Q
  | guardFalse {env jps h cond fast refFallback Q} :
      evalGuard cond env h = some false →
      OmniEvalDual progR progO env jps h refFallback Q →
      OmniEvalDual progR progO env jps h (.guard cond fast refFallback) Q

end LeanNative.Semantics
