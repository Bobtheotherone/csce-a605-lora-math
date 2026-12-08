"""p9.nclin: the UNIVERSAL LINEAR MODEL of a magma law, decided by noncommutative Groebner bases.

    x * y  =  a x + b y        on a left module M over the free algebra F<a, b>      (F = F_p, or the rationals)

a and b are ANY two linear maps of M: they need not commute and M need not be finite-dimensional.  A leaf of the term
t at the path (left, right, left, ...) from the root contributes the word  a b a ...  applied to its variable, so the
law  x = t  holds on M iff the polynomials

        W_x - 1     and     W_v   (v another variable),          W_v = sum of the path words of v in t,

act as zero on M.  Let I be the two-sided ideal they generate.  R = F<a,b> / I, as a module over itself, is the universal
model of this kind: some nonzero module satisfies the law iff 1 is not in I.  More generally ANY proper two-sided ideal
J that contains the generators gives the model F<a,b> / J.

What is new against p9.linmod / p8.finmodel (matrices over F_p, finite): here a may be injective and not surjective
(a shift), which no finite model allows.  That is the situation a finite-collapse proof by the finite inverse rule
leaves open, so this family can hold infinite models of laws whose finite models are all trivial.

THE CERTIFICATE is a finite rewriting system on words (lead word -> smaller polynomial) with
  (1) every lead word nonempty and every tail word smaller in a fixed admissible order (weight, then lexicographic);
  (2) every generator of the law rewrites to 0;
  (3) every overlap of two lead words resolves (both ways of rewriting it have the same normal form).
By Bergman's diamond lemma (1)+(3) make the words that contain no lead word a BASIS of the quotient; the empty word
is one of them, so the quotient is not zero; by (2) it satisfies the law.  The checker of this file (verify) and the
independent one (p9.nccheck) test exactly (1)-(3); nothing of the search has to be trusted.

Outcome of one completion (Buchberger / Mora, bounded):
  ONE         1 is in I: no linear model over this field at all (also no infinite-dimensional one)
  PROPER      a finite complete rewriting system without a constant: a certified model; its dimension over F is the
              number of words without a lead word (finite: a finite model of size p^d; infinite: an infinite model)
  TRUNCATED / LIMIT   undecided within the bounds

  python -m p9.nclin selftest
  python -m p9.nclin one "<law>"
  python -m p9.nclin dev  --out runs9/nclin/dev.jsonl
  python -m p9.nclin run  --laws <file.json> --out <file.jsonl>
  python -m p9.nclin table --out <file.jsonl>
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
from fractions import Fraction
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
VERSION = "nclin-1"
FIELDS = (2, 3, 5, 7, 0)                                   # 0: the rationals
ORDERS = ("a<b:1,1", "b<a:1,1", "a<b:1,2", "a<b:2,1", "b<a:1,2", "b<a:2,1")
SWAP = str.maketrans("ab", "ba")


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


# ------------------------------------------------------------------------------------------- the law's generators
def path_words(law):
    """(x, {variable: {word: multiplicity}}): the path words of every variable of the right-hand side, root first."""
    x, t = law
    out = collections.defaultdict(collections.Counter)
    stack = [(t, "")]
    while stack:
        u, w = stack.pop()
        if isinstance(u, int):
            out[u][w] += 1
        else:
            stack.append((u[0], w + "a"))
            stack.append((u[1], w + "b"))
    return x, out


def generators(law):
    """Integer polynomials (dict word -> coefficient) that must act as zero: W_x - 1, then W_v for the other variables."""
    x, ws = path_words(law)
    g = dict(ws.get(x, {}))
    g[""] = g.get("", 0) - 1
    gens = [{w: c for w, c in g.items() if c}]
    for v in sorted(ws):
        if v != x:
            gens.append(dict(ws[v]))
    return gens


# ------------------------------------------------------------------------------------------------- the completion
class Limit(Exception):
    pass


class Engine:
    """Two-sided ideal of F<a,b>; internal order: weight (wa, wb), then plain string order ('a' < 'b')."""

    def __init__(self, p, wa=1, wb=1, max_deg=14, max_rules=300, max_terms=3000, secs=1.0):
        self.p, self.wa, self.wb = p, wa, wb
        self.max_deg, self.max_rules, self.max_terms = max_deg, max_rules, max_terms
        self.deadline = time.time() + secs
        self.rules = {}                                    # lead word -> tail: lead = tail in the quotient
        self.lens = []
        self.items = []
        self.n = 0
        self.truncated = False
        self.one = False
        self.status = None
        self.stats = collections.Counter()

    def c(self, v):
        return v % self.p if self.p else v

    def inv(self, v):
        return pow(v, -1, self.p) if self.p else 1 / Fraction(v)

    def key(self, w):
        return (self.wa * w.count("a") + self.wb * w.count("b"), w)

    def hkey(self, w):                                     # heap key: the LARGEST word first
        return (-(self.wa * w.count("a") + self.wb * w.count("b")), w.translate(SWAP))

    def redex(self, w):
        n, rules = len(w), self.rules
        for L in self.lens:
            if L > n:
                break
            for i in range(n - L + 1):
                if w[i:i + L] in rules:
                    return i, L
        return None

    def nf(self, poly):
        """Normal form; words are rewritten largest first, so equal words are merged before they are rewritten."""
        coef = {}
        for w, v in poly.items():
            v = self.c(v)
            if v:
                coef[w] = v
        heap = [self.hkey(w) for w in coef]
        heapq.heapify(heap)
        out, rules, steps = {}, self.rules, 0
        while heap:
            _, iw = heapq.heappop(heap)
            w = iw.translate(SWAP)
            v = coef.pop(w, 0)
            if not v:
                continue
            r = self.redex(w)
            if r is None:
                out[w] = v
                continue
            i, L = r
            pre, suf = w[:i], w[i + L:]
            for tw, tc in rules[w[i:i + L]].items():
                nw = pre + tw + suf
                if nw in coef:
                    coef[nw] = self.c(coef[nw] + v * tc)
                else:
                    coef[nw] = self.c(v * tc)
                    heapq.heappush(heap, self.hkey(nw))
            steps += 1
            if steps % 128 == 0 and (len(coef) > self.max_terms or time.time() > self.deadline):
                raise Limit()
        self.stats["rewrites"] += steps
        return out

    def push_poly(self, g):
        g = {w: self.c(v) for w, v in g.items()}
        g = {w: v for w, v in g.items() if v}
        if g:
            self.n += 1
            heapq.heappush(self.items, (max(len(w) for w in g), 0, self.n, g))

    def overlaps(self, l1, l2):
        for k in range(1, min(len(l1), len(l2))):
            if l1[-k:] == l2[:k]:
                W = len(l1) + len(l2) - k
                if W > self.max_deg:
                    self.truncated = True
                    self.stats["pairs_skipped"] += 1
                    continue
                self.n += 1
                heapq.heappush(self.items, (W, 1, self.n, (l1, l2, k)))

    def add(self, h):
        lead = max(h, key=self.key)
        if lead == "":
            self.one = True
            return
        iv = self.inv(h[lead])
        tail = {w: self.c(-v * iv) for w, v in h.items() if w != lead}
        for old in [l for l in self.rules if lead in l]:   # leads that the new rule rewrites: back to the queue
            t = self.rules.pop(old)
            g = {w: self.c(-v) for w, v in t.items()}
            g[old] = 1
            self.push_poly(g)
            self.stats["interreduced"] += 1
        self.rules[lead] = tail
        self.lens = sorted({len(l) for l in self.rules})
        for other in list(self.rules):
            self.overlaps(lead, other)
            if other != lead:
                self.overlaps(other, lead)

    def spoly(self, l1, l2, k):
        u, v = l1[:len(l1) - k], l2[k:]
        S = collections.defaultdict(int)
        for tw, tc in self.rules[l1].items():
            S[tw + v] += tc
        for tw, tc in self.rules[l2].items():
            S[u + tw] -= tc
        return S

    def run(self, gens):
        try:
            for g in gens:
                self.push_poly(g)
            while self.items:
                if time.time() > self.deadline or len(self.rules) > self.max_rules:
                    raise Limit()
                _, kind, _, payload = heapq.heappop(self.items)
                if kind == 0:
                    h = self.nf(payload)
                else:
                    l1, l2, k = payload
                    if l1 not in self.rules or l2 not in self.rules:
                        continue
                    self.stats["pairs"] += 1
                    h = self.nf(self.spoly(l1, l2, k))
                if h:
                    self.add(h)
                    if self.one:
                        self.status = "ONE"
                        return self.status
            if self.truncated:
                self.status = "TRUNCATED"
            else:
                for lead in sorted(self.rules, key=self.key):          # reduced form: tails in normal form
                    self.rules[lead] = self.nf(self.rules[lead])
                self.status = "PROPER"
        except Limit:
            self.status = "LIMIT"
        return self.status


# ------------------------------------------------------------------------------------------------------ orders
def order_spec(spec):
    """'b<a:1,2' -> (small letter, weight of a, weight of b) in the letters of the law."""
    small, ws = spec.split(":")
    wa, wb = (int(z) for z in ws.split(","))
    return small[0], wa, wb


def word_key(spec):
    small, wa, wb = order_spec(spec)
    if small == "a":
        return lambda w: (wa * w.count("a") + wb * w.count("b"), w)
    return lambda w: (wa * w.count("a") + wb * w.count("b"), w.translate(SWAP))


def attempt(gens, p, spec, **lim):
    """One completion in the order `spec`.  (status, rules in the law's letters, stats)"""
    small, wa, wb = order_spec(spec)
    if small == "a":
        e = Engine(p, wa, wb, **lim)
        e.run(gens)
        rules = e.rules
    else:                                                  # the engine's small letter is always 'a': rename
        e = Engine(p, wb, wa, **lim)
        e.run([{w.translate(SWAP): c for w, c in g.items()} for g in gens])
        rules = {l.translate(SWAP): {w.translate(SWAP): c for w, c in t.items()} for l, t in e.rules.items()}
    return e.status, rules, dict(e.stats)


# ---------------------------------------------------------------------------------------- dimension of a quotient
def dimension(leads, max_lead=18):
    """('infinite', None) | ('finite', d) | ('unknown', None): the number of words that contain no lead word."""
    leads = set(leads)
    if "" in leads:
        return "finite", 0
    m = max(len(l) for l in leads)
    if m > max_lead:
        return "unknown", None
    lens = sorted({len(l) for l in leads})

    def nxt(s):
        res = []
        for ch in "ab":
            w = s + ch
            if any(len(w) >= L and w[len(w) - L:] in leads for L in lens):
                continue
            res.append(w[len(w) - (m - 1):] if m > 1 and len(w) > m - 1 else (w if m > 1 else ""))
        return res
    color, count = {}, {}
    stack = [("", iter(nxt("")))]
    color[""] = 1
    while stack:
        s, it = stack[-1]
        adv = False
        for t in it:
            if color.get(t) == 1:
                return "infinite", None
            if t not in color:
                color[t] = 1
                stack.append((t, iter(nxt(t))))
                adv = True
                break
        if not adv:
            color[s] = 2
            count[s] = 1 + sum(count[t] for t in nxt(s))
            stack.pop()
    return "finite", count[""]


def growth(leads, upto=10, cap=200000):
    """Number of words without a lead word, by length 0..upto (stops at the cap)."""
    leads = set(leads)
    lens = sorted({len(l) for l in leads})
    cur, out = [""], [1]
    for _ in range(upto):
        nx = []
        for w in cur:
            for ch in "ab":
                u = w + ch
                if not any(len(u) >= L and u[len(u) - L:] in leads for L in lens):
                    nx.append(u)
        out.append(len(nx))
        cur = nx
        if not cur or len(cur) > cap:
            break
    return out


# -------------------------------------------------------------------------------------------- certificate and check
def enc(v):
    return int(v) if isinstance(v, int) else (int(v) if v.denominator == 1 else f"{v.numerator}/{v.denominator}")


def dec(v):
    return v if isinstance(v, int) else Fraction(v)


def make_cert(law_text, p, spec, rules, extra=()):
    key = word_key(spec)
    leads = sorted(rules, key=key)
    kind, d = dimension(leads)
    return {"version": VERSION, "law": law_text, "char": p, "order": spec,
            "extra_relations": [{w: enc(c) for w, c in g.items()} for g in extra],
            "rules": [[l, {w: enc(c) for w, c in sorted(rules[l].items())}] for l in leads],
            "dimension": d if kind == "finite" else kind, "normal_words_by_length": growth(leads)}


def verify(cert, law=None):
    """Checker of this file.  (ok, reason).  Conditions (1)-(3) of the docstring, recomputed from the law text."""
    from protected.phase5.terms5 import parse_law
    law = law or parse_law(cert["law"])
    p, spec = cert["char"], cert["order"]
    key = word_key(spec)
    small, wa, wb = order_spec(spec)
    tr = (lambda w: w) if small == "a" else (lambda w: w.translate(SWAP))
    e = Engine(p, wa if small == "a" else wb, wb if small == "a" else wa, secs=120.0, max_terms=10 ** 6)
    for lead, tail in cert["rules"]:
        if lead == "":
            return False, "a rule rewrites the empty word"
        for w, c in tail.items():
            if not key(w) < key(lead):
                return False, f"tail word {w} is not smaller than the lead {lead}"
            if p and not (isinstance(c, int) and 0 < c < p):
                return False, "coefficient out of range"
        if tr(lead) in e.rules:
            return False, "two rules with one lead"
        e.rules[tr(lead)] = {tr(w): dec(c) for w, c in tail.items()}
    e.lens = sorted({len(l) for l in e.rules})
    for g in generators(law):
        if e.nf({tr(w): c for w, c in g.items()}):
            return False, "a generator of the law does not rewrite to 0"
    leads = list(e.rules)
    n = 0
    for l1 in leads:
        for l2 in leads:
            for k in range(1, min(len(l1), len(l2))):      # overlaps
                if l1[-k:] == l2[:k]:
                    n += 1
                    if e.nf(e.spoly(l1, l2, k)):
                        return False, f"overlap of {tr(l1)} and {tr(l2)} does not resolve"
            if l1 != l2 and l2 in l1:                       # inclusions
                for i in range(len(l1) - len(l2) + 1):
                    if l1[i:i + len(l2)] == l2:
                        n += 1
                        S = collections.defaultdict(int)
                        for tw, tc in e.rules[l1].items():
                            S[tw] += tc
                        for tw, tc in e.rules[l2].items():
                            S[l1[:i] + tw + l1[i + len(l2):]] -= tc
                        if e.nf(S):
                            return False, "an inclusion does not resolve"
    return True, f"{len(leads)} rules, {n} ambiguities resolved"


def solve(law, law_text="", fields=FIELDS, orders=ORDERS, secs=1.0, max_deg=None, **lim):
    """Try every field and order.  {'status': MODEL | NONE | OPEN, 'fields': {p: ONE | OPEN | PROPER}, 'cert': ...}
    NONE: 1 is in the ideal over every field tried (no linear model in those characteristics)."""
    gens = generators(law)
    longest = max((len(w) for g in gens for w in g), default=1)
    max_deg = max_deg or max(12, 2 * longest)
    res = {"status": None, "fields": {}, "cert": None, "tried": 0}
    for p in fields:
        st = "OPEN"
        for spec in orders:
            status, rules, stats = attempt(gens, p, spec, secs=secs, max_deg=max_deg, **lim)
            res["tried"] += 1
            if status == "ONE":
                st = "ONE"
                break
            if status == "PROPER":
                cert = make_cert(law_text, p, spec, rules)
                ok, why = verify(cert, law)
                if ok:
                    res.update(status="MODEL", cert=cert)
                    res["fields"][str(p)] = "PROPER"
                    return res
                res.setdefault("rejected", []).append([p, spec, why])
        res["fields"][str(p)] = st
    res["status"] = "NONE" if all(v == "ONE" for v in res["fields"].values()) else "OPEN"
    return res


# ---------------------------------------------------------------------------------------------------- commands
_G = {}


def _task(it):
    from protected.phase5.terms5 import parse_law
    c0 = time.process_time()
    try:
        r = solve(parse_law(it["law"]), it["law"], fields=_G["fields"], orders=_G["orders"], secs=_G["secs"])
    except MemoryError:
        r = {"status": "MEMORY", "fields": {}, "cert": None}
    return {"id": it["id"], "law": it["law"], "set": it.get("set"), "expect": it.get("expect"), **r,
            "cpu": round(time.process_time() - c0, 2)}


def _run(a, items, head):
    from p9 import pool9
    _G.update(fields=tuple(int(z) for z in a.fields.split(",")), orders=tuple(a.orders.split(";")), secs=a.secs)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), **head, "n": len(items), "fields": a.fields, "orders": a.orders,
                                 "secs": a.secs, "version": VERSION, "host": os.uname().nodename,
                                 "python": sys.version.split()[0], "sha256": {"p9/nclin.py": sha(LAB / "p9/nclin.py")}}) + "\n")
    todo = [it for it in items if it["id"] not in done]
    print(f"{now()} {len(items)} laws, {len(done)} done, {len(todo)} to do", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "set": item.get("set"), "expect": item.get("expect"),
                   "status": "KILLED", "fields": {}, "cert": None, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    per = a.secs * len(_G["fields"]) * len(_G["orders"]) + 60
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=per, on_result=on_result, mem_gb=a.mem_gb)
    fh.close()
    print(f"{now()} this call: {dn} laws, {k} killed, {'stopped (wall limit or the machine is needed)' if st else 'complete'}, "
          f"{time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_dev(a):
    import random
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    items = []
    for name, expect in (("TRIVIAL", "none"), ("NO_FINITE_MODEL", "infinite"), ("KNOWN_AUSTIN_10", "infinite"),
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
    alarm = []
    for name, rs in sorted(by.items()):
        st = collections.Counter(r["status"] for r in rs)
        ms = [r for r in rs if r["status"] == "MODEL"]
        inf = [r for r in ms if r["cert"]["dimension"] == "infinite"]
        fin = [r for r in ms if isinstance(r["cert"]["dimension"], int)]
        print(f"  {name:22} laws {len(rs):5d} | MODEL {len(ms):4d} (infinite-dimensional {len(inf):4d}, finite {len(fin):4d}) | "
              f"NONE (1 in the ideal, every field) {st['NONE']:5d} | OPEN {st['OPEN']:5d} | other {len(rs) - len(ms) - st['NONE'] - st['OPEN']}"
              f" | char of the models {dict(sorted(collections.Counter(r['cert']['char'] for r in ms).items()))}")
        for r in rs:
            if r.get("expect") == "none" and r["status"] == "MODEL":
                alarm.append(r["id"])
            if r.get("expect") == "infinite" and r["status"] == "MODEL" and isinstance(r["cert"]["dimension"], int):
                alarm.append(r["id"])
    n_al = sum(1 for r in rows if r.get("expect"))
    if n_al:
        print(f"ALARM SET (a model where every model is trivial, or a finite-dimensional model where no finite model exists): "
              f"{len(alarm)} of {n_al}  {alarm[:10]}")


def cmd_one(a):
    from protected.phase5.terms5 import parse_law
    law = parse_law(a.law_text[0])
    print("generators:", generators(law))
    r = solve(law, a.law_text[0], fields=tuple(int(z) for z in a.fields.split(",")), orders=tuple(a.orders.split(";")), secs=a.secs)
    print(json.dumps(r, indent=1)[:6000])


def cmd_selftest(a):
    def comp(gens, p, spec="a<b:1,1", **lim):
        st, rules, _ = attempt(gens, p, spec, **lim)
        return st, rules
    ok = True
    # ab = 1: the Toeplitz (Jacobson) algebra, basis b^i a^j
    st, rules = comp([{"ab": 1, "": -1}], 2)
    ok &= st == "PROPER" and dimension(rules)[0] == "infinite" and growth(rules, 6) == [1, 2, 3, 4, 5, 6, 7]
    # ab = 1 and ba = 1: Laurent polynomials
    st, rules = comp([{"ab": 1, "": -1}, {"ba": 1, "": -1}], 3)
    ok &= st == "PROPER" and dimension(rules)[0] == "infinite" and growth(rules, 6) == [1, 2, 2, 2, 2, 2, 2]
    # Weyl algebra ba - ab = 1
    st, rules = comp([{"ba": 1, "ab": -1, "": -1}], 0)
    ok &= st == "PROPER" and dimension(rules)[0] == "infinite" and growth(rules, 5) == [1, 2, 3, 4, 5, 6]
    # the named law E17260  x = (y*x)*(z*(x*(z*z))): 1 is in the ideal (hand derivation in the notebook)
    for p in (2, 3, 0):
        st, rules = comp([{"aa": 1}, {"ab": 1, "bba": 1, "": -1}, {"ba": 1, "bbba": 1, "bbbb": 1}], p, secs=5.0)
        ok &= st == "ONE"
    # x = x*y  (left projection): a = 1, b = 0, dimension 1
    st, rules = comp([{"a": 1, "": -1}, {"b": 1}], 5)
    ok &= st == "PROPER" and dimension(rules) == ("finite", 1)
    # a^2 = a, b = 0 : dimension 2;  a^3 = 0, b = a : dimension 3
    st, rules = comp([{"aa": 1, "a": -1}, {"b": 1}], 2)
    ok &= st == "PROPER" and dimension(rules) == ("finite", 2)
    st, rules = comp([{"aaa": 1}, {"b": 1, "a": -1}], 7)
    ok &= st == "PROPER" and dimension(rules) == ("finite", 3)
    # the same algebras in the other letter order
    st, rules = comp([{"ab": 1, "": -1}], 2, "b<a:1,2")
    ok &= st == "PROPER" and dimension(rules)[0] == "infinite"
    # the checker rejects a tampered certificate
    from protected.phase5.terms5 import parse_law
    law_text = "x = x * y"
    r = solve(parse_law(law_text), law_text)
    ok &= r["status"] == "MODEL" and verify(r["cert"])[0]
    bad = json.loads(json.dumps(r["cert"]))
    bad["rules"] = [rl for rl in bad["rules"] if rl[0] != "b"]
    ok &= not verify(bad)[0]
    print("selftest", "PASSED" if ok else "FAILED")
    return ok


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.nclin")
    ap.add_argument("cmd", choices=["dev", "run", "table", "one", "selftest"])
    ap.add_argument("law_text", nargs="*")
    ap.add_argument("--laws", default="")
    ap.add_argument("--out", default="runs9/nclin/dev.jsonl")
    ap.add_argument("--fields", default=",".join(str(z) for z in FIELDS))
    ap.add_argument("--orders", default=";".join(ORDERS))
    ap.add_argument("--secs", type=float, default=1.0)
    ap.add_argument("--n", type=int, default=150)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--wall", type=float, default=275.0)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=2.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
