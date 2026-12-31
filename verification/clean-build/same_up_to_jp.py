#!/usr/bin/env python3
"""same_up_to_jp.py a.json b.json: are two LNIR0 modules equal up to the order of join-point parameters and the numbers of variables?

Both sides are changed only by steps that keep the meaning: the parameters of a join point and the arguments of every jump to it
are permuted together, and bound variables are renumbered. With --rc a run of neighbouring rcInc/rcDec is sorted as well, which
changes when memory is freed and nothing else. So "equal" is shown by the steps; "differs" can also mean that they do not reach.
"""
import json
import sys

sys.setrecursionlimit(1000000)


def parts(c):
    (k, v), = c.items() if isinstance(c, dict) else ((c, {}),)
    return k, v


def subs(k, v):
    if k == "jp":
        return [v["body"], v["k"]]
    if k == "cases":
        return [next(iter(a.values()))["body"] for a in v["alts"]] + ([v["default?"]] if v.get("default?") else [])
    if k == "guard":
        return [v["fast"], v["refFallback"]]
    return [v["k"]] if "k" in v else []


def uses(k, v):
    if k == "guard":
        return [x for x in ints(v["cond"])]
    if k in ("alloc", "reuse"):
        return ([v["slot"]] if k == "reuse" else []) + v["objs"] + [s[0] for s in v["scalars"]]
    out = [v[f] for f in ("scrut", "src") if f in v] + v.get("args", [])
    return out


def ints(x):
    if isinstance(x, bool):
        return []
    if isinstance(x, int):
        return [x]
    if isinstance(x, dict):
        return [i for y in x.values() for i in ints(y)]
    if isinstance(x, list):
        return [i for y in x for i in ints(y)]
    return []


def first_uses(c, seen):
    """The first use as a pair: real uses come before those in a jump, and these before a reference count, whose order changes most."""
    k, v = parts(c)
    late = {"jmp": 1, "rcInc": 2, "rcDec": 2}.get(k, 0)
    for u in uses(k, v):
        seen[None] = seen.get(None, 0) + 1
        at = (late, seen[None])
        if u not in seen or at < seen[u]:
            seen[u] = at
    for s in subs(k, v):
        first_uses(s, seen)
    return seen


def permute_jumps(c, j, perm):
    k, v = parts(c)
    if k == "jmp" and v["id"] == j:
        v["args"] = [v["args"][i] for i in perm]
    for s in subs(k, v):
        permute_jumps(s, j, perm)


def normal(c):
    """One pass from the outside in. Returns whether something moved."""
    moved = False
    k, v = parts(c)
    if k == "jp":
        ps = v["params"]
        seen = first_uses(v["body"], {})
        perm = sorted(range(len(ps)), key=lambda i: (seen.get(ps[i]["id"], (2, 0)), json.dumps(ps[i]["ty"], sort_keys=True)))
        if perm != list(range(len(ps))):
            moved = True
            v["params"] = [ps[i] for i in perm]
            permute_jumps(v["body"], v["id"], perm)
            permute_jumps(v["k"], v["id"], perm)
    for s in subs(k, v):
        moved |= normal(s)
    return moved


def renumber(x, vs, js, key=None):
    """Binders in the order of the text get the next number; names are left out."""
    if isinstance(x, dict):
        if set(x) >= {"id", "ty", "borrow"}:
            return {"id": vs.setdefault(x["id"], len(vs)), "ty": x["ty"], "borrow": x["borrow"]}
        out = {}
        for k in sorted(x, key=lambda k: (k in ("body", "k", "fast", "refFallback", "alts", "default?"), k)):
            y = x[k]
            if k in ("jp", "jmp"):
                y = dict(y)
                y["id"] = "j%d" % js.setdefault(y["id"], len(js))
                out[k] = renumber(y, vs, js, k)
            elif k in ("dst", "scrut", "src", "slot"):
                out[k] = vs.setdefault(y, len(vs))
            elif k in ("args", "objs", "objBinds"):
                out[k] = [vs.setdefault(i, len(vs)) for i in y]
            elif k in ("scalars", "scalarBinds"):
                out[k] = [[vs.setdefault(i, len(vs)), t] for i, t in y]
            elif k == "cond":
                out[k] = cond(y, vs)
            elif k in ("ty", "lit", "op", "callee", "tag", "n"):
                out[k] = y
            else:
                out[k] = renumber(y, vs, js, k)
        return out
    if isinstance(x, list):
        return [renumber(y, vs, js) for y in x]
    return x


def cond(x, vs):
    if isinstance(x, bool) or not isinstance(x, (int, dict, list)):
        return x
    if isinstance(x, int):
        return vs.setdefault(x, len(vs))
    if isinstance(x, list):
        return [cond(y, vs) for y in x]
    return {k: cond(y, vs) for k, y in x.items()}


def sort_rc(c):
    """Sorts runs of rcInc/rcDec by the text of the step; done after the numbers are given."""
    k, v = parts(c)
    if k in ("rcInc", "rcDec"):
        run, at = [], c
        while parts(at)[0] in ("rcInc", "rcDec"):
            k2, v2 = parts(at)
            run.append((k2, v2["src"], v2["n"]))
            at = v2["k"]
        if len({r[0] for r in run}) == 1:
            run.sort()
        at = sort_rc(at)
        for k2, s, n in reversed(run):
            at = {k2: {"src": s, "n": n, "k": at}}
        return at
    if not isinstance(c, dict):
        return c
    v = dict(v)
    for f in ("body", "k", "fast", "refFallback", "default?"):
        if v.get(f):
            v[f] = sort_rc(v[f])
    if "alts" in v:
        v["alts"] = [{t: dict(a, body=sort_rc(a["body"]))} for alt in v["alts"] for t, a in alt.items()]
    return {k: v}


def decl(d, rc):
    d = json.loads(json.dumps(d))
    before = None
    for _ in range(50):
        normal(d["body"])
        if rc:
            d["body"] = sort_rc(d["body"])
        vs = {}
        ps = [renumber(p, vs, {}) for p in d["params"]]
        d = {"name": d["name"], "params": ps, "retTy": d["retTy"], "recursive": d["recursive"], "body": renumber(d["body"], vs, {})}
        if d == before:
            break
        before = json.loads(json.dumps(d))
    return d


def main():
    rc = "--rc" in sys.argv
    a, b = (json.load(open(f)) for f in [x for x in sys.argv[1:] if x != "--rc"][:2])
    A, B = ({d["name"]: d for d in m["decls"]} for m in (a, b))
    raw = [n for n in A if n in B and A[n] != B[n]]
    left = [n for n in raw if decl(A[n], rc) != decl(B[n], rc)]
    sigs = sorted(map(json.dumps, a["externSigs"])) == sorted(map(json.dumps, b["externSigs"]))
    consts = sorted(map(json.dumps, a["constReads"])) == sorted(map(json.dumps, b["constReads"]))
    ok = not left and set(A) == set(B) and sigs and consts
    print("%s: %d functions, %d differ byte for byte, %d after normalizing; same names %s, same extern signatures %s, same constants %s %s"
          % ("EQUAL" if ok else "DIFFERS", len(A), len(raw), len(left), set(A) == set(B), sigs, consts, left[:4]))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
