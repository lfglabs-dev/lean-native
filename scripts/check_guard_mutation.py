#!/usr/bin/env python3
"""Declarative single-guard mutation harness over fail-closed boundaries (LN-B2).

Every catalog entry weakens exactly one fail-closed guard in `LCNFIngest`, `RuntimeAbi`,
`VeIRValidator`, or `Lint/TrustedGate`. Each mutant is compiled in an isolated temp-dir overlay
(the working tree is never written) on top of the prebuilt `.lake` oleans, then
`LeanNative/Tests/GuardMutation/FailClosedGuards.lean` is elaborated against it: some `#guard`
must fail. A surviving mutant, a mutant that no longer compiles, or a stale/ambiguous guard
pattern fails the run.

Usage:
  python3 scripts/check_guard_mutation.py [--json] [-j N]
  python3 scripts/check_guard_mutation.py --self-test
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = "LeanNative/Tests/GuardMutation/FailClosedGuards.lean"
INGEST = "LeanNative/IR/LCNFIngest.lean"
ABI = "LeanNative/Backend/RuntimeAbi.lean"
VEIR = "LeanNative/Backend/VeIRValidator.lean"
GATE = "LeanNative/Lint/TrustedGate.lean"
TARGETS = (INGEST, ABI, VEIR, GATE)


@dataclass(frozen=True)
class Mutant:
    ident: str
    path: str
    find: str
    replace: str


ABI_CHECK = "abi.paramTys == argTys && abi.retTy == retTy"
SHIFT_OK = "if (clampWidth w b).ult (widthBound64 w) then\n          some (bindVeIR env dst (.bits w (clampWidth w "
SORRY_CHECK = 'if hasStrictWord line "sorry" || hasWord line "admit" || hasSubstr line "sorryAx" then'

CATALOG: tuple[Mutant, ...] = (
    Mutant("ingest-float-accepted", INGEST, "n == `Float || n == `Float32 then", "false then"),
    Mutant("ingest-float32-accepted", INGEST, "n == `Float || n == `Float32 then", "n == `Float then"),
    Mutant("ingest-policy-decl-accepted", INGEST, "if refusedUnsafe callees decl then", "if false then"),
    Mutant("ingest-while-copy-always", INGEST, "n == decl.name && info.whileCopy", "n == decl.name"),
    Mutant("ingest-while-copy-any-name", INGEST, "n == decl.name && info.whileCopy", "info.whileCopy"),
    Mutant("ingest-while-copy-unlisted", INGEST, "localNames.contains fn && loops.contains fn", "localNames.contains fn"),
    Mutant("ingest-large-nat-truncated", INGEST, "if n < 2 ^ 31 then", "if true then"),
    Mutant("ingest-nat-bound-off-by-one", INGEST, "if n < 2 ^ 31 then", "if n ≤ 2 ^ 31 then"),
    Mutant("ingest-unsafe-code-accepted", INGEST, "if !user.hasUnsafe && bad.isEmpty then return decls", "return decls"),
    Mutant("ingest-unsafe-exit-without-walk", INGEST, "!user.hasUnsafe && bad.isEmpty", "!user.hasUnsafe && !user.refuseAll"),
    Mutant("ingest-unsafe-made-name-accepted", INGEST, "isMadeName fn || bad.contains fn", "bad.contains fn"),
    Mutant("ingest-unsafe-copy-unreached", INGEST, "d.safe && (ok.contains d.name || wrapper)", "d.safe && (table.contains d.name || ok.contains d.name)"),
    Mutant("ingest-unsafe-part-of-refused", INGEST, " || (nameOwner? env fn).any refused then", " then"),
    Mutant("ingest-unsafe-any-wrapper", INGEST, "calls d == [d.name.getPrefix]", "true"),
    Mutant("ingest-unsafe-wrapper-of-refused", INGEST, " && ok.contains d.name.getPrefix &&", " &&"),
    Mutant("ingest-unsafe-implementation-ignored", INGEST, "(Compiler.getImplementedBy? env fn).toArray ++ ", ""),
    Mutant("ingest-unsafe-init-ignored", INGEST, " ++ (getInitFnNameFor? env fn).toArray)", ")"),
    Mutant("ingest-unsafe-csimp-ignored", INGEST, "IO.mkRef (user.equations.getD fn #[])", "IO.mkRef (user.equations.getD .anonymous #[])"),
    Mutant("ingest-unsafe-toolchain-csimp-ignored", INGEST, "(if user.isToolchain f then .anonymous else f)", "f"),
    Mutant("ingest-unsafe-forged-part-ignored", INGEST, "if isMadeName fn then user := link", "if false then user := link"),
    Mutant("ingest-unsafe-rec-body-ignored", INGEST, "#[Compiler.mkUnsafeRecName fn]", "#[]"),
    Mutant("ingest-unsafe-rec-name-kept", INGEST, " ++ (Compiler.isUnsafeRecName? fn).toArray)", ")"),
    Mutant("ingest-unsafe-forged-rec-accepted", INGEST, "refuseAll := user.refuseAll || forged", "refuseAll := user.refuseAll"),
    Mutant("ingest-unsafe-safe-rec-accepted", INGEST, "d.safety == .partial && !owner", "!owner"),
    Mutant("ingest-unsafe-rec-of-unsafe", INGEST, "!owner.isUnsafe && ", ""),
    Mutant("ingest-unsafe-rec-of-partial", INGEST, "!owner.isPartial && ", ""),
    Mutant("ingest-unsafe-rec-of-other-type", INGEST, " && same d.type owner.type)", ")"),
    Mutant("ingest-unsafe-rec-let-in-type-refused", INGEST, "same d.type owner.type", "owner.type == d.type"),
    Mutant("ingest-unsafe-rec-of-other-levels", INGEST, "owner.levelParams == d.levelParams && ", ""),
    Mutant("ingest-unsafe-rec-proof-refused", INGEST, "if isProposition env d.type then return true", "if false then return true"),
    Mutant("ingest-unsafe-rec-opaque-refused", INGEST, "guard (owner matches .opaqueInfo _)", "guard false"),
    Mutant("ingest-unsafe-rec-opaque-source-ignored", INGEST, "if let some source := ", "if let some source := if owner matches .opaqueInfo _ then none else "),
    Mutant("ingest-unsafe-rec-without-source", INGEST, "guard (owner matches .opaqueInfo _)", "pure ()"),
    Mutant("ingest-unsafe-rec-partial-body", INGEST, "!(env.find? n).any (·.isPartial)", "true"),
    Mutant("ingest-unsafe-rec-own-calls-refused", INGEST, "(Compiler.isUnsafeRecName? n).isSome || ", ""),
    Mutant("ingest-unsafe-rec-body-unread", INGEST, "then return same (plain d.value) source", "then return true"),
    Mutant("ingest-unsafe-rec-structural-refused", INGEST, "(Elab.Structural.eqnInfoExt.find? env f).map (·.value)", "none"),
    Mutant("ingest-unsafe-rec-wf-refused", INGEST, "(Elab.WF.eqnInfoExt.find? env f).map (·.value)", "none"),
    Mutant("ingest-unsafe-rec-fixpoint-refused", INGEST, "(Elab.PartialFixpoint.eqnInfoExt.find? env f).map (·.value)", "none"),
    Mutant("ingest-unsafe-rec-proofs-compared", INGEST, " || (b.getAppFn.constName?.bind env.find?) matches some (.thmInfo _)", ""),
    Mutant("ingest-unsafe-rec-proof-without-arguments", INGEST, "(b.getAppFn.constName?.bind", "(b.constName?.bind"),
    Mutant("ingest-unsafe-rec-marks-compared", INGEST, "| .mdata _ a, b | a, .mdata _ b => all [(a, b)]", "| .mdata _ a, .mdata _ b => all [(a, b)]"),
    Mutant("ingest-unsafe-rec-function-uncompared", INGEST, "all [(f, g), (x, y)]", "all [(x, y)]"),
    Mutant("ingest-unsafe-rec-argument-uncompared", INGEST, "all [(f, g), (x, y)]", "all [(f, g)]"),
    Mutant("ingest-unsafe-rec-binder-uncompared", INGEST, ".forallE _ u y _ => all [(t, u), (x, y)]", ".forallE _ u y _ => all [(x, y)]"),
    Mutant("ingest-unsafe-rec-binder-body-uncompared", INGEST, ".forallE _ u y _ => all [(t, u), (x, y)]", ".forallE _ u y _ => all [(t, u)]"),
    Mutant("ingest-unsafe-rec-let-type-uncompared", INGEST, "all [(t, u), (v, w), (x, y)]", "all [(v, w), (x, y)]"),
    Mutant("ingest-unsafe-rec-let-value-uncompared", INGEST, "all [(t, u), (v, w), (x, y)]", "all [(t, u), (x, y)]"),
    Mutant("ingest-unsafe-rec-let-body-uncompared", INGEST, "all [(t, u), (v, w), (x, y)]", "all [(t, u), (v, w)]"),
    Mutant("ingest-unsafe-rec-field-uncompared", INGEST, "s == t && i == j", "s == t"),
    Mutant("ingest-unsafe-rec-structure-uncompared", INGEST, "s == t && i == j", "i == j"),
    Mutant("ingest-unsafe-rec-other-form-accepted", INGEST, "| _, _ => pure false\n  if same", "| _, _ => pure true\n  if same"),
    Mutant("ingest-unsafe-rec-of-other-module", INGEST, " && env.getModuleIdxFor? f == env.getModuleIdxFor? d.name)", ")"),
    Mutant("ingest-unsafe-rec-beside-theorem", INGEST, "#[Compiler.mkUnsafeRecName fn].filter env.contains", "#[Compiler.mkUnsafeRecName fn].filter (fun g => env.contains g && !(info matches .thmInfo _))"),
    Mutant("ingest-unsafe-constructors-ignored", INGEST, "next.modify (· ++ i.ctors.toArray)", "pure ()"),
    Mutant("ingest-unsafe-opaque-value-ignored", INGEST, "info.value? (allowOpaque := true)", "info.value?"),
    Mutant("ingest-unsafe-of-toolchain-ignored", INGEST, "if toolchain && user.isUnsafe n then", "if false then"),
    Mutant("ingest-unsafe-ctor-index-refused", INGEST, "info.isUnsafe && !isCtorIdxImpl env info", "info.isUnsafe"),
    Mutant("ingest-unsafe-hidden-library-code", INGEST, "if isModule && (own.zip mine).any (· == (false, none)) then", "if false then"),
    Mutant("ingest-unsafe-hidden-library-bodies", INGEST, "environmentOf read imports", "environmentOf read imports .exported"),
    Mutant("ingest-unsafe-missing-library-part", INGEST, "      user := { user with refuseAll := true }\n      try", "      try"),
    Mutant("ingest-taken-forged-rec-accepted", INGEST, "let rivals := if forged then", "let rivals := if false then"),
    Mutant("ingest-taken-known-accepted", INGEST, "known.toList ++ owner?", "owner?"),
    Mutant("ingest-taken-own-module-refused", INGEST, "(fileOf fn).filter (some · != home) |>.map", "(fileOf fn).map"),
    Mutant("ingest-taken-owner-accepted", INGEST, "known.toList ++ owner?.toList.map", "known.toList ++ (none : Option Name).toList.map"),
    Mutant("ingest-taken-marks-ignored", INGEST, "let view := extractMacroScopes fn", "let view := { (extractMacroScopes `x) with name := fn }"),
    Mutant("ingest-taken-part-of-part-ignored", INGEST, "then some p else madeOwner? env p", "then some p else none"),
    Mutant("ingest-taken-proof-as-owner", INGEST, "(env.find? p).any (!isCodelessProof env ·)", "env.contains p"),
    Mutant("ingest-taken-copy-at-nothing", INGEST, "special (if p matches .str _ \"_at_\" then p.getPrefix else p)", "special p"),
    Mutant("ingest-taken-copy-ignored", INGEST, "(if s == \"_at_\" then owner? p else none) <|> special p", "special p"),
    Mutant("ingest-taken-copy-of-copy-ignored", INGEST, "else none) <|> special p", "else none)"),
    Mutant("ingest-taken-number-in-copy-ignored", INGEST, "| .num p _ => special p", "| .num _ _ => none"),
    Mutant("ingest-taken-any-end-of-copy", INGEST, "if isNumbered \"spec_\" s then", "if s.startsWith \"spec_\" then"),
    Mutant("ingest-taken-any-number", INGEST, "n.toNat?.any (toString · == n.toString)", "n.toNat?.isSome"),
    Mutant("ingest-taken-any-stem", INGEST, "(s.dropPrefix? stem).any fun n => n.toNat?.any (toString · == n.toString)", "s.startsWith stem"),
    Mutant("ingest-taken-redarg-ignored", INGEST, "if s == \"_redArg\" || ", "if "),
    Mutant("ingest-taken-boxed-ignored", INGEST, "s == \"_boxed\" || ", ""),
    Mutant("ingest-taken-lambda-ignored", INGEST, "[\"_lam_\", \"_elam_\", \"_closed_\", \"_boxed", "[\"_elam_\", \"_closed_\", \"_boxed"),
    Mutant("ingest-taken-lifted-lambda-ignored", INGEST, "\"_lam_\", \"_elam_\", \"_closed_\", \"_boxed", "\"_lam_\", \"_closed_\", \"_boxed"),
    Mutant("ingest-taken-closed-term-ignored", INGEST, "\"_elam_\", \"_closed_\", \"_boxed", "\"_elam_\", \"_boxed"),
    Mutant("ingest-taken-boxed-constant-ignored", INGEST, "\"_closed_\", \"_boxed_const_\"]", "\"_closed_\"]"),
    Mutant("ingest-taken-code-accepted", INGEST, "isProposition env info.type && !isExtern", "!isExtern"),
    Mutant("ingest-taken-proof-refused", INGEST, "!found.isEmpty && isCodelessProof", "false && isCodelessProof"),
    Mutant("ingest-taken-extern-proof-accepted", INGEST, " && !isExtern env info.name", ""),
    Mutant("ingest-taken-export-proof-accepted", INGEST, " && !isExport env info.name", ""),
    Mutant("ingest-taken-proof-by-definition-refused", INGEST, "isProposition env info.type && !isExtern", "info matches .thmInfo _ | .axiomInfo _ && !isExtern"),
    Mutant("ingest-taken-own-package-accepted", INGEST, "if package one == package other then return true", ""),
    Mutant("ingest-taken-other-package-refused", INGEST, "package one == package other", "true"),
    Mutant("ingest-taken-seen-module-accepted", INGEST, "pure (home.any reads.contains) <||> ", ""),
    Mutant("ingest-taken-hidden-name-in-code", INGEST, "naming.anyM fun m", "(naming.take 0).anyM fun m"),
    Mutant("ingest-taken-unread-code-refused", INGEST, "pure (reads.contains m) <&&>", "pure (reads.contains m || true) <&&>"),
    Mutant("ingest-taken-other-meaning-refused", INGEST, "means m home <&&>", "pure true <&&>"),
    Mutant("ingest-taken-hidden-code-refused", INGEST, "return namesInCode (← environmentOf read #[{ module := m }] .exported) m fn", "return true"),
    Mutant("ingest-taken-name-of-own-file-accepted", INGEST, "if file == home then return true", ""),
    Mutant("ingest-taken-library-clash-accepted", INGEST, "then some (some m) else none", "then none else none"),
    Mutant("ingest-taken-program-clash-accepted", INGEST, "let files := none :: ", "let files := "),
    Mutant("ingest-taken-private-import-read", INGEST, "if how == 0 && !i.isExported then continue", ""),
    Mutant("ingest-taken-meta-import-unread", INGEST, "how == 2 || i.isMeta", "how == 2"),
    Mutant("ingest-taken-whole-import-unread", INGEST, "how == 1 && i.importAll then 1", "false then 1"),
    Mutant("ingest-taken-plain-file-as-module", INGEST, "(if isModule then 1 else 2)", "1"),
    Mutant("ingest-taken-first-import-only", INGEST, "[i.module]?.all (· < next)", "[i.module]?.isNone"),
    Mutant("ingest-taken-implementation-unread", INGEST, "(Compiler.implementedByAttr.ext.getModuleEntries env i).any (·.2 == fn) ||", "false ||"),
    Mutant("ingest-taken-first-form-unread", INGEST, "[baseExt, monoExt].any", "[monoExt].any"),
    Mutant("ingest-taken-second-form-unread", INGEST, "[baseExt, monoExt].any", "[baseExt].any"),
    Mutant("ingest-taken-code-type-projection-unread", INGEST, ".const n _ | .proj n .. => n == fn", ".const n _ => n == fn"),
    Mutant("ingest-taken-code-field-type-unread", INGEST, "n == fn || ps.any (names ·.type)", "n == fn"),
    Mutant("ingest-taken-code-constructor-unread", INGEST, "n == fn || ps.any", "ps.any"),
    Mutant("ingest-taken-code-cases-type-unread", INGEST, "c.typeName == fn || ", ""),
    Mutant("ingest-taken-code-join-type-unread", INGEST, "| .fun d _ _ | .jp d _ => names d.type", "| .fun d _ _ => names d.type"),
    Mutant("ingest-taken-code-function-type-unread", INGEST, "| .fun d _ _ | .jp d _ => names d.type", "| .jp d _ => names d.type"),
    Mutant("ingest-taken-code-constant-unread", INGEST, "| .const n _ args _ => n == fn || anyArg args", "| .const _ _ args _ => anyArg args"),
    Mutant("ingest-taken-code-argument-unread", INGEST, "| .const n _ args _ => n == fn || anyArg args", "| .const n .. => n == fn"),
    Mutant("ingest-taken-code-projection-unread", INGEST, "      | .proj n .. => n == fn\n", ""),
    Mutant("ingest-taken-code-local-argument-unread", INGEST, "      | .fvar _ args => anyArg args\n", ""),
    Mutant("ingest-taken-code-result-type-unread", INGEST, " || names c.resultType || c.alts.any", " || c.alts.any"),
    Mutant("ingest-taken-code-jump-unread", INGEST, "    | .jmp _ args => anyArg args\n", ""),
    Mutant("ingest-taken-code-unreachable-unread", INGEST, "    | .unreach type => names type\n", ""),
    Mutant("ingest-taken-code-let-type-unread", INGEST, "| .let d _ => names d.type || match", "| .let d _ => match"),
    Mutant("ingest-taken-unreadable-library-accepted", INGEST, "catch e => user := { user with taken := some (.anonymous, s!\"a library cannot be checked for names of the compiler: {e}\") }", "catch _ => pure ()"),
    Mutant("ingest-taken-divided-library-skipped", INGEST, ":: (← imports.toList.flatMapM (libraryViews read ·.module))", ":: []"),
    Mutant("ingest-taken-dividing-library-skipped", INGEST, "return (own, own.header.moduleNames.map (some <| · != m)) ::", "return []  ++"),
    Mutant("ingest-taken-library-unread", INGEST, "unless rivals.isEmpty do", "unless rivals.isEmpty || home.isSome do"),
    Mutant("ingest-taken-compiled-program-as-library", INGEST, "(env.header.isModule, env.header.imports) fun d => (d.isModule, d.imports)", "(env.header.isModule, env.header.imports) fun d => (d.isModule, env.header.imports)"),
    Mutant("ingest-taken-compiled-module-as-plain-file", INGEST, "(env.header.isModule, env.header.imports) fun d => (d.isModule, d.imports)", "(env.header.isModule, env.header.imports) fun d => (false, d.imports)"),
    Mutant("ingest-taken-compiled-module-shown-all", INGEST, "1.isModule then .exported else .private", "1.isModule then .private else .private"),
    Mutant("ingest-taken-compiled-plain-file-shown-less", INGEST, "1.isModule then .exported else .private", "1.isModule then .exported else .exported"),
    Mutant("ingest-taken-compiled-environment-as-module", INGEST, "(loadExts := true) (isModule := false)", "(loadExts := true)"),
    Mutant("ingest-taken-compiled-program-unread", INGEST, "if compiled && m == env.mainModule then some false", "if false then some false"),
    Mutant("abi-unregistered-accepted", ABI, "| none => false", "| none => true"),
    Mutant("abi-params-unchecked", ABI, ABI_CHECK, "abi.retTy == retTy"),
    Mutant("abi-arity-only", ABI, ABI_CHECK, "abi.paramTys.length == argTys.length && abi.retTy == retTy"),
    Mutant("abi-ret-unchecked", ABI, ABI_CHECK, "abi.paramTys == argTys"),
    Mutant("veir-shl-overshift-wraps", VEIR, SHIFT_OK + "(a <<<", "if true then\n          some (bindVeIR env dst (.bits w (clampWidth w (a <<<"),
    Mutant("veir-lshr-overshift-wraps", VEIR, SHIFT_OK + "((clampWidth w a) >>>", "if true then\n          some (bindVeIR env dst (.bits w (clampWidth w ((clampWidth w a) >>>"),
    Mutant("veir-ashr-overshift-wraps", VEIR, SHIFT_OK + "((signExtendWidth", "if true then\n          some (bindVeIR env dst (.bits w (clampWidth w ((signExtendWidth"),
    Mutant("veir-poison-reg-defined", VEIR, "| .poison => some .poison", "| .poison => some (.bits w 0#64)"),
    Mutant("veir-poison-const-defined", VEIR, "if w.bits ≤ 64 then some .poison else none", "if w.bits ≤ 64 then some (.bits w 0#64) else none"),
    Mutant("veir-binop-poison-dropped", VEIR, "(f a b))))\n      | _, _ => some (bindVeIR env dst .poison)", "(f a b))))\n      | _, _ => some (bindVeIR env dst (.bits w 0#64))"),
    Mutant("veir-udiv-zero-defined", VEIR, "if clampWidth w b == 0#64 then none -- division by 0", "if false then none -- division by 0"),
    Mutant("veir-udiv-poison-divisor", VEIR, "| _, .poison => none --", "| _, .poison => some (bindVeIR env dst .poison) --"),
    Mutant("veir-urem-zero-defined", VEIR, "if clampWidth w b == 0#64 then none\n", "if false then none\n"),
    Mutant("gate-bare-sorry-missed", GATE, SORRY_CHECK, 'if hasWord line "admit" || hasSubstr line "sorryAx" then'),
    Mutant("gate-sorryax-missed", GATE, SORRY_CHECK, 'if hasStrictWord line "sorry" || hasWord line "admit" then'),
    Mutant("gate-forbidden-tcb-emptied", GATE, '["native_decide", "ofReduceBool", "ofReduceNat", "trustCompiler"]', "[]"),
    Mutant("gate-word-markers-dropped", GATE, '["partial", "unsafe", "axiom", "opaque", "extern", "implemented_by"]', '["axiom", "extern", "implemented_by"]'),
    Mutant("gate-bv-decide-unmarked", GATE, '["panic!", "panic", "unreachable!", "bv_decide"]', '["panic!", "panic", "unreachable!"]'),
    Mutant("gate-layering-disabled", GATE, "if !isCoreModulePath relPath then return []", "if true then return []"),
    Mutant("gate-layering-exact-only", GATE, 'modName == p || modName.startsWith (p ++ ".")', "modName == p"),
    Mutant("gate-cuda-import-allowed", GATE, '  , "LeanNative.CUDA"\n', ""),
)


def pattern_issues(root: Path, catalog: tuple[Mutant, ...]) -> list[str]:
    """Every guard pattern must match exactly one site, else the catalog is stale or ambiguous."""
    issues = []
    for m in catalog:
        src = root / m.path
        hits = src.read_text().count(m.find) if src.is_file() else 0
        if hits != 1:
            issues.append(f"{m.ident}: pattern matches {hits} sites in {m.path} (expected exactly 1)")
        elif m.find == m.replace:
            issues.append(f"{m.ident}: replacement is identical to the guard")
    return issues


def lean_toolchain(root: Path) -> tuple[str, str]:
    def lake_env(*cmd: str) -> str:
        return subprocess.run(["lake", "env", *cmd], cwd=root, check=True,
                              capture_output=True, text=True).stdout.strip()
    return lake_env("which", "lean"), lake_env("printenv", "LEAN_PATH")


def check_overlay(root: Path, lean: str, lean_path: str, overrides: dict[str, str]) -> tuple[str, str]:
    """Compile `overrides` into a temp overlay, then elaborate the fixture against it.

    Returns `(status, log)` with status `pass`, `fail` (some `#guard` failed), or `invalid`
    (the overlay module itself does not compile).
    """
    build = root / ".lake/build/lib/lean"
    with tempfile.TemporaryDirectory(prefix="ln-guard-mut-") as tmp:
        src, out = Path(tmp, "src"), Path(tmp, "out")
        # Lean resolves a package root from one search-path entry, so mirror the prebuilt
        # `LeanNative` oleans as symlinks and shadow only the overridden modules.
        for dirpath, _, names in os.walk(build):
            rel_dir = Path(dirpath).relative_to(build)
            (out / rel_dir).mkdir(parents=True, exist_ok=True)
            for name in names:
                (out / rel_dir / name).symlink_to(Path(dirpath, name))
        rest = [p for p in lean_path.split(os.pathsep) if Path(p).resolve() != build.resolve()]
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(out), *rest]))
        for rel, text in overrides.items():
            mod = src / rel
            mod.parent.mkdir(parents=True, exist_ok=True)
            mod.write_text(text)
            olean = (out / rel).with_suffix(".olean")
            for stale in olean.parent.glob(olean.stem + ".*"):
                stale.unlink()
            res = subprocess.run([lean, f"--root={src}", "-o", str(olean), str(mod)],
                                 env=env, capture_output=True, text=True)
            if res.returncode != 0:
                return "invalid", (res.stdout + res.stderr)[-2000:]
        res = subprocess.run([lean, str(root / FIXTURE)], env=env, capture_output=True, text=True)
        return ("pass" if res.returncode == 0 else "fail"), (res.stdout + res.stderr)[-2000:]


def run_mutant(root: Path, lean: str, lean_path: str, m: Mutant) -> dict:
    start = time.monotonic()
    original = (root / m.path).read_text()
    status, log = check_overlay(root, lean, lean_path, {m.path: original.replace(m.find, m.replace, 1)})
    verdict = {"fail": "killed", "pass": "survived", "invalid": "invalid"}[status]
    return {"id": m.ident, "path": m.path, "verdict": verdict,
            "seconds": round(time.monotonic() - start, 2), "log": "" if verdict == "killed" else log}


def summarize(total: int, stale: list[str], baseline: str, results: list[dict]) -> dict:
    """Single verdict rule: baseline passes, no stale pattern, and every mutant killed."""
    killed = sum(r["verdict"] == "killed" for r in results)
    survivors = [r["id"] for r in results if r["verdict"] != "killed"]
    ok = baseline == "pass" and not stale and killed == total and not survivors
    return {"ok": ok, "total": total, "killed": killed, "survivors": survivors,
            "stale": stale, "baseline": baseline, "mutants": results}


def sweep(root: Path, catalog: tuple[Mutant, ...], jobs: int) -> dict:
    start = time.monotonic()
    stale = pattern_issues(root, catalog)
    lean, lean_path = lean_toolchain(root)
    base_status, base_log = check_overlay(root, lean, lean_path, {p: (root / p).read_text() for p in TARGETS})
    results: list[dict] = []
    if base_status == "pass" and not stale:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(lambda m: run_mutant(root, lean, lean_path, m), catalog))
    report = summarize(len(catalog), stale, base_status, results)
    if base_status != "pass":
        report["baseline_log"] = base_log
    report["seconds"] = round(time.monotonic() - start, 2)
    return report


def self_test(root: Path) -> list[str]:
    errors = []
    files = {m.path for m in CATALOG}
    if len(CATALOG) < 12 or files != set(TARGETS):
        errors.append(f"catalog must hold >= 12 mutants over {TARGETS}; has {len(CATALOG)} over {sorted(files)}")
    if len({m.ident for m in CATALOG}) != len(CATALOG):
        errors.append("mutant identifiers are not unique")
    errors += pattern_issues(root, CATALOG)
    absent = Mutant("synthetic-stale", ABI, "-- guard pattern absent from the tree", "")
    ambiguous = Mutant("synthetic-ambiguous", ABI, "lean_native_rt_", "")
    if len(pattern_issues(root, (absent, ambiguous))) != 2:
        errors.append("stale/ambiguous guard patterns were not rejected")
    lean, lean_path = lean_toolchain(root)
    base_status, base_log = check_overlay(root, lean, lean_path, {p: (root / p).read_text() for p in TARGETS})
    if base_status != "pass":
        errors.append(f"baseline overlay does not pass: {base_status}\n{base_log}")
    survivor = Mutant("synthetic-survivor", ABI, "def toLLVMExtern", "-- inert edit\ndef toLLVMExtern")
    killer = next(m for m in CATALOG if m.ident == "abi-unregistered-accepted")
    results = [run_mutant(root, lean, lean_path, m) for m in (survivor, killer)]
    verdicts = [r["verdict"] for r in results]
    if verdicts != ["survived", "killed"]:
        errors.append(f"synthetic survivor/killer misclassified: {verdicts}")
    if exit_code(summarize(2, [], "pass", results)) == 0:
        errors.append("a surviving mutant did not produce a non-zero exit code")
    if exit_code(summarize(1, [], "pass", results[1:])) != 0:
        errors.append("an all-killed catalog did not produce a zero exit code")
    return errors


def exit_code(report: dict) -> int:
    return 0 if report["ok"] else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--self-test", action="store_true", help="validate catalog, baseline, and survivor detection")
    ap.add_argument("--json", action="store_true", help="emit a JSON report")
    ap.add_argument("-j", "--jobs", type=int, default=min(8, os.cpu_count() or 1))
    args = ap.parse_args()
    if args.self_test:
        errors = self_test(ROOT)
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        print("guard-mutation self-test:", "FAIL" if errors else "OK")
        return 1 if errors else 0
    report = sweep(ROOT, CATALOG, max(1, args.jobs))
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        for issue in report["stale"]:
            print(f"STALE {issue}")
        for r in report["mutants"]:
            print(f"{r['verdict'].upper():8} {r['id']:30} {r['path']} ({r['seconds']}s)")
        print(f"baseline: {report['baseline']}; killed {report['killed']}/{report['total']}; "
              f"survivors: {report['survivors'] or 'none'}; {report['seconds']}s")
    return exit_code(report)


if __name__ == "__main__":
    sys.exit(main())
