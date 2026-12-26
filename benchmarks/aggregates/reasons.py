#!/usr/bin/env python3
"""reasons.py COUNTS_DIR [--sites N] : gives every allocation site one reason and writes the table.

A value is followed to its end: through copies, join parameters, the object that holds it, the callers of the function
that returns it and the callee that receives it, in native code (LNIR, from the census) and in the functions that stay
stock C. First question: is it only taken apart in the end ("dies"), or does something keep it ("lives")?
Second question: what is the first thing in its own function that stops today's passes?"""
import collections, json, re, sys
from pathlib import Path

BENIGN = {"read", "case", "dec", "inc", "isShared", "init", "join", "reused", "op", "loop"}
STORES = {"array", "captured", "closureCall"}


class CProgram:
    """The functions of the stock C file, one use list per variable. EmitC gives every variable one name per function."""

    def __init__(self, text):
        self.fns, self.lines = {}, text.splitlines()
        self.line_fn = {}
        name = None
        for no, line in enumerate(self.lines, 1):
            m = re.match(r"(?:LEAN_EXPORT |static |_+attribute\S* )*[\w ]+\*? ?\b(\w+)\((.*)\)\s*\{$", line)
            if m and "=" not in line:
                name = m.group(1)
                params = [p.split()[-1].lstrip("*") for p in m.group(2).split(",") if p.strip() and p.strip() != "void"]
                self.fns[name] = (params, [], [p.strip().startswith("lean_object*") for p in m.group(2).split(",")])
            elif name:
                self.fns[name][1].append((no, line.strip()))
                self.line_fn[no] = name

    def uses(self, fn, x, seen=None):
        seen = seen if seen is not None else set()
        if x in seen:
            return []
        seen.add(x)
        params, body, _ = self.fns[fn]
        out, rx = [], re.compile(rf"\b{re.escape(x)}\b")
        for _, l in body:
            if not rx.search(l) or re.match(r"[\w ]+\*? ?[\w, ;*]+;$", l) and "=" not in l and "return" not in l and "(" not in l:
                continue
            if m := re.match(r"return (\w+);", l):
                out.append("ret")
            elif m := re.match(r"(\w+) = (\w+);$", l):
                if m.group(2) == x:
                    out.append("loop" if m.group(1) in params else "join")
                    out += self.uses(fn, m.group(1), seen)
            else:
                m = re.match(r"(?:(\w+) = )?(\w+)\((.*)\);?$", l)
                if not m:
                    out.append("op" if "=" in l or l.startswith("if") or l.startswith("switch") else "op")
                    continue
                dst, f, args = m.groups()
                args = [a.strip() for a in args.split(",")]
                if x not in args:
                    continue  # defined here
                i = args.index(x)
                if f.startswith("lean_ctor_set"):
                    out.append("init" if i == 0 else f"object:{args[0]}")
                elif f.startswith(("lean_ctor_get", "lean_unbox")):
                    out.append("read")
                elif f in ("lean_obj_tag",):
                    out.append("case")
                elif f.startswith(("lean_dec", "lean_del", "lean_free", "lean_ctor_release")):
                    out.append("dec")
                elif f.startswith("lean_inc"):
                    out.append("inc")
                elif f.startswith("lean_is_"):
                    out.append("isShared")
                elif f in ("lean_array_push", "lean_array_set", "lean_array_fset", "lean_array_uset", "lean_mk_array") and i > 0:
                    out.append("array")
                elif f == "lean_closure_set":
                    out.append("captured")
                elif f.startswith("lean_apply"):
                    out.append("closureCall")
                elif f.startswith("lean_"):
                    out.append(f"rt:{f[5:]}")
                else:
                    out.append(f"call:{f}#{i}")
        return out

    def results(self):
        for fn, (_, body, _) in self.fns.items():
            for _, l in body:
                m = re.match(r"(\w+) = (\w+)\(", l)
                if m and not m.group(2).startswith("lean_"):
                    yield m.group(2), fn, self.uses(fn, m.group(1))


class Program:
    def __init__(self, d, name):
        self.r = json.loads((d / f"{name}.counts.json").read_text())
        w = d / name
        self.c = CProgram((w / "stock_counted.c").read_text())
        self.native = {}
        self.params, self.res = {}, collections.defaultdict(list)
        cells = {}
        for row in (w / "a.out.flow.tsv").read_text().splitlines():
            k, a, b, u = row.split("\t")
            if k == "P":
                self.params[(a, int(b))] = u.split()
                self.native.setdefault(a, 1)
            elif k == "V":
                cells.setdefault((a, f"v{b}"), []).extend(u.split())
            else:
                self.res[b].append((a, u.split()))
        for s in self.r["sites"]:
            self.native[s["decl"]] = 1
        for f, caller, u in self.c.results():
            if caller not in self.native:
                self.res[f].append((caller, u))
        self.site = cells | {(s["decl"], f"v{s['var']}"): s["uses"] for s in self.r["sites"]}

    def local(self, f):
        return f in self.native or f in self.c.fns

    def param(self, f, i):
        if f in self.native:
            return self.params.get((f, i), [])
        params, _, _ = self.c.fns[f]
        return self.c.uses(f, params[i]) if i < len(params) else []

    def held(self, fn, x):
        return self.site.get((fn, x), ["unknown object"]) if fn in self.native else self.c.uses(fn, x)

    def lives(self, fn, uses, seen, inside=0):
        """What keeps the value, or None when every path only takes it apart."""
        for u in uses:
            if u in BENIGN:
                continue
            if u in STORES:
                return u
            if u.startswith("object:"):
                key = ("o", fn, u[7:])
                if key in seen:
                    continue
                if (fn, u[7:]) not in self.site and fn in self.native:
                    return "a cell that was updated in place"
                why = self.lives(fn, self.held(fn, u[7:]), {**seen, key: inside}, inside + 1)
            elif u == "ret":
                key = ("r", fn)
                if key in seen:
                    if inside > seen[key]:
                        return "recursive data"
                    continue
                callers = self.res.get(fn, [])
                # no caller: the entry, or a `___boxed` wrapper that nothing uses
                why = None
                for g, cu in callers:
                    why = why or self.lives(g, cu, {**seen, key: inside}, inside)
            elif m := re.match(r"(?:call|library):(.*)#(\d+)$", u):
                f, i = m.group(1), int(m.group(2))
                key = ("p", f, i)
                if key in seen:
                    if inside > seen[key]:
                        return "recursive data"
                    continue
                if not self.local(f):
                    return "library function"
                why = self.lives(f, self.param(f, i), {**seen, key: inside}, inside)
            elif u.startswith("rt:"):
                if re.search(r"nat_|int_|_size|_get|dec_eq|dec_lt|dec_le|_len|ptr_eq|_uget|_fget|float|string_(eq|lt)", u):
                    continue
                return u
            else:
                return u
            if why:
                return why
        return None


ORDER = ["stored in an array, a reference or a closure", "field of an object that lives",
         "returned, and a caller keeps it", "argument, and the callee keeps it", "argument of a library function",
         "returned, and every caller only takes it apart", "argument that the callee only takes apart",
         "goes to the next round of a loop", "crosses a join, then only taken apart", "field of an object that is only taken apart",
         "taken apart in the same straight code"]


def reason(p, fn, uses, seen=frozenset()):
    why = p.lives(fn, uses, {})
    kinds = [u for u in uses if u not in BENIGN]
    if any(u in STORES or u.startswith("rt:st_") for u in kinds):
        return ORDER[0], why or "lives"
    has = lambda s: any(u.startswith(s) for u in kinds)
    libs = [u for u in kinds if (m := re.match(r"(?:call|library):(.*)#\d+$", u)) and not p.local(m.group(1))]
    if why:
        if "ret" in kinds:
            return ORDER[2], why
        if libs:
            return ORDER[4], why
        if has("call:") or has("library:"):
            return ORDER[3], why
        if has("object:"):
            return ORDER[1], why
        return ORDER[0], why
    if "ret" in kinds:
        return ORDER[5], None
    if has("call:") or has("library:"):
        own = all((m := re.match(r"(?:call|library):(.*)#\d+$", u)) is None or m.group(1) == fn for u in kinds)
        return ORDER[7] if own else ORDER[6], None
    if has("object:"):
        for u in kinds:
            if u.startswith("object:") and (fn, u) not in seen:
                r = reason(p, fn, p.held(fn, u[7:]), seen | {(fn, u)})
                if r[0] != ORDER[9]:
                    return r
        return ORDER[9], None
    if "loop" in uses:
        return ORDER[7], None
    if "join" in uses:
        return ORDER[8], None
    return ORDER[10], None


def rows(d):
    for f in sorted(d.glob("*.counts.json")):
        name = f.name.split(".")[0]
        p = Program(d, name)
        for s in p.r["sites"]:
            if s["kind"].startswith("alloc_closure"):
                r = ("closure", None)
            else:
                r = reason(p, s["decl"], s["uses"])
            yield dict(program=name, fn=s["decl"], var=f"v{s['var']}", n=s["n"] - s["reused"], where="native", reason=r[0], keeper=r[1],
                       fields=s["objs"] + len(s["scalars"]), objs=s["objs"], scalars=" ".join(s["scalars"]), tag=s["tag"], cased="case" in s["uses"], uses=" ".join(s["uses"]))
        seen_lines = {s["line"]: s["n"] for s in p.r["stock"]}
        for no, line in enumerate(p.c.lines, 1):
            m = re.match(r"(\w+) = (lean_alloc_ctor|lean_box_uint64|lean_box_usize|lean_box_float|lean_alloc_closure)\((.*)\);", line.strip())
            if not m or no not in p.c.line_fn:
                continue
            fn = p.c.line_fn[no]
            uses = p.c.uses(fn, m.group(1))
            a = [x.strip() for x in m.group(3).split(",")]
            objs, sz, tag = (int(a[1]), a[2], int(a[0])) if m.group(2) == "lean_alloc_ctor" else (0, "8", 0)
            r = ("closure", None) if m.group(2) == "lean_alloc_closure" else reason(p, fn, uses)
            yield dict(program=name, fn=fn, var=m.group(1), n=seen_lines.get(no, 0), where="stock C", reason=r[0], keeper=r[1],
                       fields=objs + (sz != "0"), objs=objs, scalars="" if sz == "0" else sz, tag=tag, cased="case" in uses, uses=" ".join(dict.fromkeys(uses)))


if __name__ == "__main__":
    d = Path(sys.argv[1])
    rs = list(rows(d))
    (d / "sites.json").write_text(json.dumps(rs, indent=0))
    runs = {f.name.split(".")[0]: json.loads(f.read_text()) for f in d.glob("*.counts.json")}
    hot = {}
    for r in rs:
        hot[r["program"]] = hot.get(r["program"], 0) + r["n"]
    agg = collections.defaultdict(lambda: [0, 0, 0, 0, set()])
    for r in rs:
        a = agg[r["reason"]]
        a[0] += 1
        if r["n"] >= 0.01 * hot[r["program"]] and r["n"] >= 1000:
            a[1] += 1
            a[4].add(r["program"])
        a[2 if r["where"] == "native" else 3] += r["n"]
    print("| reason | sites | hot sites | allocations, native code | allocations, stock C part | programs (hot) |\n|---|---:|---:|---:|---:|---|")
    for k, a in sorted(agg.items(), key=lambda kv: -kv[1][2] - kv[1][3]):
        print(f"| {k} | {a[0]} | {a[1]} | {a[2]:,} | {a[3]:,} | {len(a[4])}: {', '.join(sorted(a[4]))} |")
    if "--sites" in sys.argv:
        k = int(sys.argv[sys.argv.index("--sites") + 1])
        for prog in sorted(hot):
            for r in sorted((r for r in rs if r["program"] == prog), key=lambda r: -r["n"])[:k]:
                if r["n"] >= 1000 and r["n"] >= 0.02 * hot[prog]:
                    print(f"{prog} {r['n']} {r['where']} {r['fn'][-60:]} {r['var']} tag{r['tag']} o{r['objs']} [{r['scalars']}] | {r['reason']} | {r['keeper']} | {r['uses'][:160]}")
