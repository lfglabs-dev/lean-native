#!/usr/bin/env python3
"""The second form of statement that the replacement gate takes, `fn = s` for a definition `s` of the caller: check.py [LIB].

Each case is a program of three or four modules, compiled here with `lean`: `Home` is the caller's, `Other` is nobody's, `Main` is the
user's program, `Proof` has the theorem. The gate must accept the good ones and refuse the others with the code that is named here.
`Forge.lean` makes the two proofs that no compiler writes. LIB is the compiled library of the root package. Run after `lake build` here."""
import concurrent.futures, hashlib, os, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = Path(sys.argv[1] if len(sys.argv) > 1 else HERE.parent.parent / ".lake/build/lib/lean").resolve()
GATE = HERE / ".lake/build/bin/gate-equation"

HOME = """
namespace Home
def step (x : Nat) : Nat := x + 1
def s (x : Nat) : Nat := step x + 1
def by_two (k x : Nat) : Nat := x + k
def level.{u} : Nat := (fun _ : PUnit.{u + 1} => 2) ⟨⟩
def two : Nat := 2
def pick : Nat → Nat → Nat
  | _ => fun x => x + 2
abbrev same := s
inductive T | a
theorem fact : s 0 = 2 := rfl
end Home
"""
OTHER = "def Other.s (x : Nat) : Nat := x + 2\n"
MAIN = """
def f (x : Nat) : Nat := x + 2
def g (x : Nat) : Nat := x + 2
def h : Nat := 2
"""
NAMED = "is not of the form f = s, with a constant s"
FOREIGN = "is no definition of the caller's modules"
# name: (lines of Proof, wanted answer, changes: other text of a module, or `homes`, `fn`, `edit`, `forge`)
CASES = {
    "plain": ("theorem t : f = Home.s := rfl", "ACCEPTED Home.s", {}),
    "applied": ("theorem t : f = Home.pick Home.two := rfl", "ACCEPTED Home.pick Home.two", {}),
    "abbreviation": ("theorem t : f = Home.same := rfl", "ACCEPTED Home.same", {}),
    "written_with_a_definition": ("def P : Prop := f = Home.s\ntheorem t : P := rfl", "REFUSED SHAPE", {}),
    "a_number": ("theorem t : h = Home.two := rfl", "ACCEPTED Home.two", {"fn": "h"}),
    "home_uses_another_home": ("theorem t : f = Home.s := rfl", "ACCEPTED Home.s",
                               {"Home": "import Other\ndef Home.s := Other.s\n", "homes": ["Home", "Other"]}),
    "home_uses_the_base": ("theorem t : f = Home.s := rfl", "ACCEPTED Home.s",
                           {"Home": "import LeanNative.Transform.Replace.Kernel\ndef Home.s (x : Nat) : Nat := (fun _ : LeanNative.Replace.Val => x + 2) (.u64 2)\n"}),
    "proof_in_main": ("", "ACCEPTED Home.s", {"Main": "import Home\n" + MAIN + "theorem t : f = Home.s := rfl\n"}),
    # the right side is no constant
    "lambda": ("theorem t : f = fun x => Home.s x := rfl", NAMED, {}),
    "application": ("theorem t : f = Home.by_two 2 := by funext x; rfl", NAMED, {}),
    "two_arguments": ("theorem t : h = Home.by_two Home.two Home.two := rfl", "is not of the form h = s", {"fn": "h", "Main": "def h : Nat := 4\n"}),
    "applied_to_own": ("def two := Home.two\ntheorem t : f = Home.pick two := rfl", "depends on two, which no module of the caller defines", {}),
    "own_applied": ("def pick (_ : Nat) := Home.s\ntheorem t : f = pick Home.two := rfl", "pick " + FOREIGN, {}),
    "literal": ("theorem t : h = 2 := rfl", "is not of the form h = s", {"fn": "h"}),
    "levels": ("theorem t : h = Home.level.{0} := rfl", "is not of the form h = s", {"fn": "h"}),
    "metadata": ("theorem t : f = Home.s := rfl", NAMED, {"forge": "metadata"}),
    # the right side is a constant, but not the caller's
    "of_the_program": ("theorem t : f = g := rfl", "g " + FOREIGN, {}),
    "itself": ("theorem t : f = f := rfl", "f " + FOREIGN, {}),
    "of_the_proof": ("def s := Home.s\ntheorem t : f = s := rfl", "s " + FOREIGN, {}),
    "of_the_toolchain": ("theorem t : h = Nat.zero := rfl", "Nat.zero is no definition", {"fn": "h", "Main": "def h : Nat := 0\n"}),
    "definition_of_the_toolchain": ("theorem t : k = Nat.pred := rfl", "Nat.pred is no definition", {"fn": "k", "Main": "def k : Nat → Nat := Nat.pred\n"}),
    "no_home": ("theorem t : f = Home.s := rfl", "Home.s " + FOREIGN, {"homes": ["-"]}),
    "another_home": ("theorem t : f = Home.s := rfl", "Home.s " + FOREIGN, {"homes": ["Other"]}),
    "name_like_home": ("def Home.s' := Home.s\ntheorem t : f = Home.s' := rfl", "Home.s' " + FOREIGN, {}),
    "constructor": ("theorem t : k = Home.T.a := rfl", "Home.T.a " + FOREIGN, {"fn": "k", "Main": "import Home\ndef k : Home.T := .a\n"}),
    "theorem_of_home": ("theorem t : k = Home.fact := rfl", "Home.fact " + FOREIGN, {"fn": "k", "Main": "import Home\ndef k : Home.s 0 = 2 := rfl\n"}),
    "home_uses_other": ("theorem t : f = Home.s := rfl", "Home.s depends on Other.s, which no module of the caller defines",
                        {"Home": "import Other\ndef Home.s := Other.s\n"}),
    "home_type_uses_other": ("theorem t : h = Home.s := rfl", "Home.s depends on Other.s",
                             {"fn": "h", "Home": "import Other\ndef Home.s : Fin (Other.s 0) := ⟨0, by decide⟩\n",
                              "Main": "import Other\ndef h : Fin (Other.s 0) := ⟨0, by decide⟩\n"}),
    # another statement
    "swapped": ("theorem t : Home.s = f := rfl", NAMED, {}),
    "another_function": ("theorem t : g = Home.s := rfl", NAMED, {}),
    "for_every_x": ("theorem t (x : Nat) : f x = Home.s x := rfl", NAMED, {}),
    "for_no_x": ("theorem t (a : False) : f = Home.s := rfl", NAMED, {}),
    "heq": ("theorem t : HEq f Home.s := HEq.rfl", NAMED, {}),
    "own_equality": ("def Own.Eq (_ _ : Nat → Nat) : Prop := True\ntheorem t : Own.Eq f Home.s := trivial", NAMED, {}),
    "no_theorem": ("def t : f = Home.s := rfl", "t is no theorem", {}),
    "missing": ("", "REFUSED MISSING", {}),
    # the other steps are still there
    "axiom": ("axiom a : f = Home.s\ntheorem t : f = Home.s := a", "REFUSED AXIOM", {}),
    "sorry": ("theorem t : f = Home.s := sorry", "REFUSED AXIOM", {}),
    "home_axiom": ("theorem t : f = Home.s := Home.a", "REFUSED AXIOM",
                   {"Home": "def Home.s (x : Nat) : Nat := x * 3\n", "Main": "import Home\ndef f (x : Nat) : Nat := x + 2\naxiom Home.a : f = Home.s\n"}),
    "native": ("theorem a : (7 : Nat) = 7 := by native_decide\ntheorem t : f = Home.s := by have := a; exact (fun _ => rfl) this", "REFUSED AXIOM", {}),
    "no_kernel": ("theorem t : f = Home.s := rfl", "REFUSED KERNEL", {"forge": "proof"}),
    "other_code": ("theorem t : f = Home.s := rfl", "REFUSED ATTR",
                   {"Main": "def g (x : Nat) : Nat := x + 5\n@[implemented_by g] def f (x : Nat) : Nat := x + 2\n"}),
    "home_changed": ("theorem t : f = Home.s := rfl", "REFUSED DIGEST", {"edit": "Home"}),
    "main_changed": ("theorem t : f = Home.s := rfl", "REFUSED DIGEST", {"edit": "Main"}),
}


def run(name):
    proof, want, change = CASES[name]
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SYSROOT")}
    with tempfile.TemporaryDirectory(prefix="gate-equation-") as tmp:
        tmp = Path(tmp)
        texts = {"Other": OTHER, "Home": change.get("Home", HOME), "Main": change.get("Main", MAIN),
                 "Proof": "import Main\nimport Home\n" + proof + "\n"}
        table = ""
        for m, text in texts.items():
            (tmp / f"{m}.lean").write_text(text)
            p = subprocess.run(["lean", "-o", f"{m}.olean", f"{m}.lean"], cwd=tmp, env={**env, "LEAN_PATH": f"{tmp}:{LIB}"}, capture_output=True, text=True)
            if p.returncode: return f"{m} does not compile: {p.stdout}{p.stderr}"
            if m == "Proof" and "forge" in change:
                p = subprocess.run(["lean", "--run", HERE / "Forge.lean", change["forge"], "Proof.olean", "Forged.olean"], cwd=tmp, env=env,
                                   capture_output=True, text=True)
                if p.returncode: return f"Forge.lean: {p.stdout}{p.stderr}"
                os.replace(tmp / "Forged.olean", tmp / "Proof.olean")
            data = (tmp / f"{m}.olean").read_bytes()
            table += f"{m}\t{tmp / m}.olean\t{hashlib.sha256(data).hexdigest()}\n"
            if change.get("edit") == m: (tmp / f"{m}.olean").write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        (tmp / "table").write_text(table)
        p = subprocess.run([GATE, LIB, tmp / "table", change.get("fn", "f"), "t", *change.get("homes", ["Home"])],
                           env={**env, "LEAN_ABORT_ON_PANIC": "1"}, capture_output=True, text=True)
        good = want.startswith("ACCEPTED")
        said = p.stdout.strip()
        if p.returncode != (0 if good else 1) or (said != want if good else want not in said or not said.startswith("REFUSED")):
            return f"exit {p.returncode}, {said!r} {p.stderr[-300:]!r}, wanted {want!r}"
        print(f"{name}: {said[:150]}", flush=True)


def main():
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        bad = [f"FAIL {n}: {w}" for n, w in zip(CASES, pool.map(run, CASES)) if w]
    print(*bad, f"{len(CASES)} cases, {len(bad)} failures", sep="\n")
    sys.exit(1 if bad else 0)


main()
