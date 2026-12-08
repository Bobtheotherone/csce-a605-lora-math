"""p9.satmod: nontrivial models from a STRONGER THEORY THAT COMPLETES (convergent term rewriting systems).

A finite set R of rewrite rules  l -> r  over a signature that contains the product  *  is CONVERGENT when
  (T) every rule decreases in a reduction order (here: the Knuth-Bendix order, every symbol and variable of weight 1,
      precedence  * > h1 > h2 > ...), so rewriting terminates, and
  (C) every critical pair of two rules is joinable, so (Newman, Knuth-Bendix) normal forms are unique.
Then the normal forms of the ground terms over generators c1, c2, ... with  s * t := nf(s * t)  are a magma, and
  (N) it has more than one element, because no rule rewrites a generator;
  (L) it satisfies the law  x = t  as soon as  x  and  t  have the same normal form as terms with variables.
A law with a finite-collapse proof has only trivial finite models, so such a magma is then an INFINITE model.
(T), (C), (L) are finite checks: `verify` here, and an independent implementation in p9.satcheck.

Completion of the law alone diverges on every hard law (that is what "hard tier" means).  Here the search is over
THEORIES E THAT IMPLY THE LAW and may complete although the law does not:
  bare        E = {law}; an equation that cannot be oriented because each side has a variable the other lacks
              (s = t says the common value depends on the shared variables V only) is split with a NEW SYMBOL:
              s -> h(V), t -> h(V).  New symbols cost nothing: any convergent system over a larger signature still
              gives a magma for  *.
  anti        E = {G}, G an anti-instance of the law: some subterm occurrences replaced by variables (a more general
              law, so G implies the law by substitution)
ALPS's judge accepts exactly such sets E (E proves the law, E saturates with two distinct elements); the lab's earlier
attempt (p8/gen8.py) tried the one-step anti-instances with a one-second prover on non-target laws only.

  python -m p9.satmod selftest
  python -m p9.satmod one "<law>"
  python -m p9.satmod dev  --out runs9/satmod/dev.jsonl
  python -m p9.satmod run  --laws <file.json> --out <file.jsonl>
  python -m p9.satmod table --out <file.jsonl>
Symbolic; no model weights, no learning.  Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import heapq
import itertools
import json
import os
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
VERSION = "satmod-1"
sys.setrecursionlimit(20000)


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rj(p):
    p = Path(p)
    out = []
    if p.exists():
        for l in p.read_text(encoding="utf-8").splitlines():
            if l.strip():
                try:
                    out.append(json.loads(l))
                except json.JSONDecodeError:
                    pass
    return out


# ----------------------------------------------------------------------------------------------------- terms
# a variable is an int >= 0; a compound term is a tuple (symbol, argument, ...); the product is ('*', a, b)
def from_magma(t):
    return t if isinstance(t, int) else ("*", from_magma(t[0]), from_magma(t[1]))


def mirror(t):
    if isinstance(t, int):
        return t
    if t[0] == "*":
        return ("*", mirror(t[2]), mirror(t[1]))
    return (t[0],) + tuple(mirror(a) for a in t[1:])


def size(t):
    if isinstance(t, int):
        return 1
    n = 1
    for a in t[1:]:
        n += size(a)
    return n


def tvars(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    else:
        for a in t[1:]:
            tvars(a, acc)
    return acc


def vcount(t, acc=None):
    acc = {} if acc is None else acc
    if isinstance(t, int):
        acc[t] = acc.get(t, 0) + 1
    else:
        for a in t[1:]:
            vcount(a, acc)
    return acc


def subst(t, s):
    if isinstance(t, int):
        return s.get(t, t)
    return (t[0],) + tuple(subst(a, s) for a in t[1:])


def match(p, t, s):
    if isinstance(p, int):
        u = s.get(p)
        if u is None:
            s[p] = t
            return True
        return u == t
    if isinstance(t, int) or p[0] != t[0] or len(p) != len(t):
        return False
    for a, b in zip(p[1:], t[1:]):
        if not match(a, b, s):
            return False
    return True


def walk(t, s):
    while isinstance(t, int) and t in s:
        t = s[t]
    return t


def occurs(v, t, s):
    t = walk(t, s)
    if isinstance(t, int):
        return t == v
    return any(occurs(v, a, s) for a in t[1:])


def unify(a, b, s):
    a, b = walk(a, s), walk(b, s)
    if isinstance(a, int):
        if a == b:
            return True
        if occurs(a, b, s):
            return False
        s[a] = b
        return True
    if isinstance(b, int):
        if occurs(b, a, s):
            return False
        s[b] = a
        return True
    if a[0] != b[0] or len(a) != len(b):
        return False
    for x, y in zip(a[1:], b[1:]):
        if not unify(x, y, s):
            return False
    return True


def resolve(t, s):
    t = walk(t, s)
    if isinstance(t, int):
        return t
    return (t[0],) + tuple(resolve(a, s) for a in t[1:])


def positions(t, p=()):
    """Every position with its subterm, root first."""
    yield p, t
    if not isinstance(t, int):
        for i in range(1, len(t)):
            yield from positions(t[i], p + (i,))


def put(t, p, u):
    if not p:
        return u
    i = p[0]
    return t[:i] + (put(t[i], p[1:], u),) + t[i + 1:]


def canon(l, r):
    """The pair with its variables renamed 0, 1, 2, ... in order of first occurrence."""
    ren = {}

    def go(t):
        if isinstance(t, int):
            if t not in ren:
                ren[t] = len(ren)
            return ren[t]
        return (t[0],) + tuple(go(a) for a in t[1:])
    l2 = go(l)
    return l2, go(r)


def show(t):
    names = "xyzwuvabcdefghijklmnopqrst"
    if isinstance(t, int):
        return names[t] if 0 <= t < len(names) else f"v{t}"
    if isinstance(t, str):
        return t
    if t[0] == "*":
        a, b = (show(u) if isinstance(u, (int, str)) or u[0] != "*" else "(" + show(u) + ")" for u in t[1:])
        return f"{a}*{b}"
    return t[0] + ("(" + ",".join(show(a) for a in t[1:]) + ")" if len(t) > 1 else "")


def prec(f):
    return 10 ** 6 if f == "*" else -int(f[1:])


def kbo_gt(s, t):
    """Knuth-Bendix order, all weights 1, precedence * > h1 > h2 > ..."""
    if isinstance(s, int):
        return False
    if isinstance(t, int):
        return t in tvars(s)
    cs, ct = vcount(s), vcount(t)
    for v, n in ct.items():
        if cs.get(v, 0) < n:
            return False
    ss, st = size(s), size(t)
    if ss != st:
        return ss > st
    if s[0] != t[0]:
        return prec(s[0]) > prec(t[0])
    for a, b in zip(s[1:], t[1:]):
        if a != b:
            return kbo_gt(a, b)
    return False


# ------------------------------------------------------------------------------------------------- completion
class Limit(Exception):
    pass


class KB:
    """Knuth-Bendix completion of a set of equations.  status: SATURATED | COLLAPSE | UNORIENTABLE | LIMIT"""

    def __init__(self, eqs, secs=1.0, max_size=70, max_rules=60, newsym=True):
        self.t_end = time.process_time() + secs
        self.max_size, self.max_rules, self.newsym = max_size, max_rules, newsym
        self.rules = []                                    # [lhs, rhs]
        self.by_head = collections.defaultdict(list)
        self.memo = {}
        self.queue = []
        self.n = 0
        self.nsym = 0
        self.discarded = 0
        self.steps = 0
        self.status = None
        self.seen = set()
        for l, r in eqs:
            self.push(l, r)

    def push(self, l, r):
        self.n += 1
        heapq.heappush(self.queue, (size(l) + size(r), self.n, l, r))

    def reindex(self):
        self.by_head = collections.defaultdict(list)
        for rl in self.rules:
            self.by_head[rl[0][0]].append(rl)
        self.memo = {}

    def nf(self, t):
        if isinstance(t, int):
            return t
        m = self.memo.get(t)
        if m is not None:
            return m
        cur = (t[0],) + tuple(self.nf(a) for a in t[1:])
        for l, r in self.by_head.get(cur[0], ()):
            s = {}
            if match(l, cur, s):
                self.steps += 1
                if self.steps % 512 == 0 and time.process_time() > self.t_end:
                    raise Limit()
                cur = self.nf(subst(r, s))
                break
        if len(self.memo) < 100000:
            self.memo[t] = cur
        return cur

    def reducible(self, t, l):
        return any(not isinstance(u, int) and match(l, u, {}) for _, u in positions(t))

    def cps(self, r1, r2):
        """Critical pairs: the left side of r2 unified with a non-variable subterm of the left side of r1."""
        l1, rr1 = r1
        off = max(tvars(l1), default=-1) + 1                 # a left side may be ground (constants h_k)
        ren = {v: v + off for v in tvars(r2[0])}
        l2, rr2 = subst(r2[0], ren), subst(r2[1], ren)
        for p, u in positions(l1):
            if isinstance(u, int) or (not p and r1 is r2):
                continue
            s = {}
            if unify(u, l2, s):
                yield resolve(rr1, s), put(resolve(l1, s), p, resolve(rr2, s))

    def add_rule(self, l, r):
        new = [l, r]
        keep = []
        for rl in self.rules:
            if self.reducible(rl[0], l):
                self.push(rl[0], rl[1])
            else:
                keep.append(rl)
        self.rules = keep + [new]
        self.reindex()
        for rl in keep:
            r2 = self.nf(rl[1])
            if r2 != rl[1]:
                rl[1] = r2
        self.memo = {}
        for rl in list(self.rules):
            for a, b in self.cps(new, rl):
                self.push(a, b)
            if rl is not new:
                for a, b in self.cps(rl, new):
                    self.push(a, b)

    def run(self):
        try:
            while self.queue:
                if time.process_time() > self.t_end or len(self.rules) > self.max_rules:
                    raise Limit()
                _, _, s, t = heapq.heappop(self.queue)
                s, t = self.nf(s), self.nf(t)
                if s == t:
                    continue
                key = canon(s, t)
                if key in self.seen:
                    continue
                self.seen.add(key)
                if isinstance(s, int) or isinstance(t, int):
                    if isinstance(s, int):
                        s, t = t, s
                    if isinstance(s, int) or t not in tvars(s):
                        self.status = "COLLAPSE"
                        return self.status
                    self.add_rule(s, t)
                    continue
                if size(s) + size(t) > self.max_size:
                    self.discarded += 1
                    continue
                if kbo_gt(s, t):
                    self.add_rule(s, t)
                elif kbo_gt(t, s):
                    self.add_rule(t, s)
                else:
                    vs, vt = tvars(s), tvars(t)
                    if not self.newsym or vs == vt:
                        self.status = "UNORIENTABLE"
                        return self.status
                    self.nsym += 1
                    h = (f"h{self.nsym}",) + tuple(sorted(vs & vt))
                    self.push(s, h)
                    self.push(t, h)
            self.status = "LIMIT" if self.discarded else "SATURATED"
        except (Limit, RecursionError):
            self.status = "LIMIT"
        return self.status


# ------------------------------------------------------------------------------------------- certificate, check
def tj(t):
    return t if isinstance(t, int) else [t[0]] + [tj(a) for a in t[1:]]


def fj(t):
    return t if isinstance(t, int) else (t[0],) + tuple(fj(a) for a in t[1:])


def verify(cert, law=None):
    """Checker of this file.  (ok, reason).  (T), (C), (L) of the docstring, recomputed from the law text."""
    from protected.phase5.terms5 import parse_law
    x, t = law or parse_law(cert["law"])
    t = from_magma(t)
    if cert["orientation"] == "dual":
        t = mirror(t)
    rules = [[fj(l), fj(r)] for l, r in cert["rules"]]
    for l, r in rules:
        if isinstance(l, int):
            return False, "a rule rewrites a variable"
        if not kbo_gt(l, r):
            return False, f"rule not decreasing: {show(l)} -> {show(r)}"
    kb = KB([], secs=120.0)
    kb.rules = rules
    kb.reindex()
    try:
        if kb.nf(t) != kb.nf(x):
            return False, "the two sides of the law have different normal forms"
        n = 0
        for r1 in rules:
            for r2 in rules:
                for a, b in kb.cps(r1, r2):
                    n += 1
                    if kb.nf(a) != kb.nf(b):
                        return False, f"critical pair not joinable: {show(a)} / {show(b)}"
    except (Limit, RecursionError):
        return False, "limit"
    return True, f"{len(rules)} rules, {n} critical pairs joinable"


def make_cert(law_text, orientation, arm, theory, kb):
    rules = sorted(kb.rules, key=lambda rl: (size(rl[0]), repr(rl)))
    return {"version": VERSION, "law": law_text, "orientation": orientation, "arm": arm,
            "theory": [[tj(l), tj(r)] for l, r in theory], "rules": [[tj(l), tj(r)] for l, r in rules],
            "new_symbols": kb.nsym, "size_decreasing": all(size(l) > size(r) for l, r in rules),
            "order": "Knuth-Bendix, all weights 1, precedence * > h1 > h2 > ..."}


# ------------------------------------------------------------------------------------------ candidate theories
def anti_instances(x, t, max_cut=3, cap=4000):
    """Anti-instances of  x = t : subterm occurrences at pairwise disjoint positions replaced by variables.  Equal
    subterms get one variable (variant 'shared') or one each (variant 'split').  Fewest cuts first."""
    nodes = [(p, u) for p, u in positions(t) if p]
    base = max(tvars(t) | {x}) + 1
    seen = {canon(x, t)}
    out = []
    for k in range(1, max_cut + 1):
        for combo in itertools.combinations(nodes, k):
            ps = [p for p, _ in combo]
            if any(a != b and b[:len(a)] == a for a in ps for b in ps):
                continue
            for shared in (True, False):
                g, names = t, {}
                for i, (p, u) in enumerate(combo):
                    if shared:
                        v = names.setdefault(u, base + len(names))
                    else:
                        v = base + i
                    g = put(g, p, v)
                if isinstance(g, int) or x not in tvars(g):
                    continue
                key = canon(x, g)
                if key in seen:
                    continue
                seen.add(key)
                out.append((k, g))
                if len(out) >= cap:
                    return out
    return out


def solve(law, law_text="", arms=("bare", "anti"), secs=0.5, total=60.0, max_cut=3, max_size=70):
    """Search both orientations.  {'status': MODEL | NONE, 'cert', 'tried', 'outcomes'}"""
    x, t0 = law[0], from_magma(law[1])
    t_end = time.process_time() + total
    res = {"status": "NONE", "cert": None, "tried": 0, "outcomes": collections.Counter(), "rejected": 0}
    plans = []
    for orientation in ("law", "dual"):
        t = t0 if orientation == "law" else mirror(t0)
        if "bare" in arms:
            plans.append((0, orientation, "bare", t, t))
        if "anti" in arms:
            for k, g in anti_instances(x, t, max_cut):
                plans.append((k, orientation, "anti", t, g))
    plans.sort(key=lambda z: (z[0], z[1] != "law"))
    for k, orientation, arm, t, g in plans:
        if time.process_time() > t_end:
            res["outcomes"]["not tried (time)"] += 1
            continue
        kb = KB([(g, x)], secs=secs, max_size=max_size)
        st = kb.run()
        res["tried"] += 1
        res["outcomes"][st] += 1
        if st != "SATURATED":
            continue
        cert = make_cert(law_text, orientation, arm, [(x, g)], kb)
        ok, why = verify(cert, law)
        if ok:
            cert["check"] = why
            res.update(status="MODEL", cert=cert)
            break
        res["rejected"] += 1
    res["outcomes"] = dict(res["outcomes"])
    return res


# ---------------------------------------------------------------------------------------------------- commands
_G = {}


def _task(it):
    from protected.phase5.terms5 import parse_law
    c0 = time.process_time()
    try:
        r = solve(parse_law(it["law"]), it["law"], arms=_G["arms"], secs=_G["secs"], total=_G["total"], max_cut=_G["max_cut"])
    except MemoryError:
        r = {"status": "MEMORY", "cert": None, "tried": 0, "outcomes": {}}
    return {"id": it["id"], "law": it["law"], "set": it.get("set"), "expect": it.get("expect"), **r,
            "cpu": round(time.process_time() - c0, 2)}


def _run(a, items, head):
    from p9 import pool9
    _G.update(arms=tuple(a.arms.split(",")), secs=a.secs, total=a.total, max_cut=a.max_cut)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), **head, "n": len(items), "arms": a.arms, "secs": a.secs,
                                 "total": a.total, "max_cut": a.max_cut, "version": VERSION, "host": os.uname().nodename,
                                 "python": sys.version.split()[0], "sha256": {"p9/satmod.py": sha(LAB / "p9/satmod.py")}}) + "\n")
    todo = [it for it in items if it["id"] not in done]
    print(f"{now()} {len(items)} laws, {len(done)} done, {len(todo)} to do", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "set": item.get("set"), "expect": item.get("expect"),
                   "status": "KILLED", "cert": None, "tried": 0, "outcomes": {}, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.total * 2 + 60, on_result=on_result, mem_gb=a.mem_gb)
    fh.close()
    print(f"{now()} this call: {dn} laws, {k} killed, {'stopped (wall limit or the machine is needed)' if st else 'complete'}, "
          f"{time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_dev(a):
    import random
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    items = []
    for name, expect in (("TRIVIAL", "none"), ("NO_FINITE_MODEL", None), ("KNOWN_AUSTIN_10", None),
                         ("SATISFIABLE_ONLY", None), ("HAS_FINITE_MODEL", None)):
        rows = [{"id": f"{name}:{k}", "law": d["law"], "set": name, "expect": expect} for k, d in enumerate(ds["sets"][name])]
        random.Random(0).shuffle(rows)
        items += rows[:a.n]
    _run(a, items, {"dev": True})


def cmd_run(a):
    laws = json.loads((LAB / a.laws).read_text())
    laws = laws["laws"] if isinstance(laws, dict) else laws
    _run(a, laws, {"laws_file": a.laws, "laws_sha256": sha(LAB / a.laws)})


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "id" in r]
    head = next((r for r in rj(LAB / a.out) if r.get("header")), {})
    print(f"file {a.out}: laws {len(rows)} of {head.get('n')}; killed or crashed {sum(1 for r in rows if r.get('killed') or r.get('crashed'))}")
    by = collections.defaultdict(list)
    for r in rows:
        by[r.get("set") or "?"].append(r)
    for name, rs in sorted(by.items()):
        ms = [r for r in rs if r["status"] == "MODEL"]
        arms = collections.Counter(r["cert"]["arm"] + ("+symbols" if r["cert"]["new_symbols"] else "") for r in ms)
        oc = collections.Counter()
        for r in rs:
            oc.update(r.get("outcomes") or {})
        print(f"  {name:22} laws {len(rs):5d} | MODEL {len(ms):4d} {dict(arms)} | rules per model "
              f"{sorted(collections.Counter(len(r['cert']['rules']) for r in ms).items())} | rejected by the checker "
              f"{sum(r.get('rejected', 0) for r in rs)} | completions {dict(oc)}")
    al = [r for r in rows if r.get("expect") == "none"]
    if al:
        print(f"ALARM SET (a model of a law whose models are all trivial): {sum(1 for r in al if r['status'] == 'MODEL')} of {len(al)}  "
              f"{[r['id'] for r in al if r['status'] == 'MODEL'][:10]}")


def cmd_one(a):
    from protected.phase5.terms5 import parse_law
    law = parse_law(a.law_text[0])
    r = solve(law, a.law_text[0], arms=tuple(a.arms.split(",")), secs=a.secs, total=a.total, max_cut=a.max_cut)
    print({k: v for k, v in r.items() if k != "cert"})
    if r["cert"]:
        c = r["cert"]
        print("orientation", c["orientation"], "| arm", c["arm"], "| theory:", "; ".join(f"{show(fj(l))} = {show(fj(rr))}" for l, rr in c["theory"]))
        for l, rr in c["rules"]:
            print("   ", show(fj(l)), "->", show(fj(rr)))
        print(c["check"])


def cmd_selftest(a):
    from protected.phase5.terms5 import parse_law
    ok = True
    # the named law E17260: two rules (known)
    txt = "x = (y*x)*(z*(x*(z*z)))"
    r = solve(parse_law(txt), txt, arms=("bare",))
    ok &= r["status"] == "MODEL" and len(r["cert"]["rules"]) == 2
    bad = json.loads(json.dumps(r["cert"]))
    bad["rules"] = bad["rules"][:1]
    ok &= not verify(bad)[0]                                # a rule removed: a critical pair no longer joins
    bad = json.loads(json.dumps(r["cert"]))
    bad["rules"][0][0], bad["rules"][0][1] = bad["rules"][0][1], bad["rules"][0][0]
    ok &= not verify(bad)[0]                                # a rule turned round: not decreasing
    # x = x*x (idempotent) and x = (x*y)*y complete at once; x = y*x collapses? no: it is the right projection law
    for txt, want in (("x = x*x", "MODEL"), ("x = (x*y)*y", "MODEL"), ("x = y*x", "MODEL")):
        r = solve(parse_law(txt), txt, arms=("bare",))
        ok &= r["status"] == want
    # a trivial law: x = y*(x*z) with z free on one side only ... x = (y*z)  is x = y: no model may be found
    for txt in ("x = y*z", "x = (y*x)*z"):
        r = solve(parse_law(txt), txt)
        ok &= r["status"] == "NONE"
    # the new-symbol split: x*y = x*z  (left-zero-like band)  from  x*(y*z) = x*(w*w) ... law  x = x*(y*y) keeps y
    kb = KB([(("*", 0, 1), ("*", 0, 2))])
    ok &= kb.run() == "SATURATED" and kb.nsym == 1
    # kbo
    ok &= kbo_gt(("*", ("*", 0, 1), 0), 0) and not kbo_gt(("*", 0, 1), ("*", 1, 0)) and kbo_gt(("*", ("*", 0, 1), 2), ("*", 0, ("*", 1, 2)))
    print("selftest", "PASSED" if ok else "FAILED")
    return ok


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.satmod")
    ap.add_argument("cmd", choices=["dev", "run", "table", "one", "selftest"])
    ap.add_argument("law_text", nargs="*")
    ap.add_argument("--laws", default="")
    ap.add_argument("--out", default="runs9/satmod/dev.jsonl")
    ap.add_argument("--arms", default="bare,anti")
    ap.add_argument("--secs", type=float, default=0.5)
    ap.add_argument("--total", type=float, default=60.0)
    ap.add_argument("--max-cut", dest="max_cut", type=int, default=3)
    ap.add_argument("--n", type=int, default=110)
    ap.add_argument("--workers", type=int, default=14)
    ap.add_argument("--wall", type=float, default=275.0)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=2.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
