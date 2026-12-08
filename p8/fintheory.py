"""p8/fintheory.py -- finite collapse for magma laws x = t (swarm 2026-11-20, role A4: theory of finite collapse).

General machinery (INVARIANTS A1): built and tuned on NON-TARGET laws only; run on targets with frozen settings.
Credit: human-written (agent-written) machinery; the principles and their proofs are in
research/swarm_20261120/A4.md (theorems T1-T9).

A FINITE-SOUND FACT for a law L is a statement true in EVERY finite model of L.  The principles used here:
  T1  finite inverse rule (FIR).  If  b = f(g(b))  is an equation derivable for L (f a term in a fresh variable c and
      parameters P, g a term in b and parameters Q, b not in f), then every finite model satisfies g(f(c)) = c.
      (For fixed P, Q: F o G = id, so F is surjective, hence injective on a finite set, hence G o F = id.)
      Both "a surjective polynomial is injective" and "an injective polynomial is surjective" are this one rule.
  T2  independence: under T1, g(b, Q) does not depend on the variables of Q outside P (an equational consequence).
  T3  cancellation (CAN): a left (right) inverse witness  lam(s*c) = c  lets  A*U = A*V  give  U = V.
  T4  pairing principle (PP): if  a = p(tau(a,b,W))  and  b = q(tau(a,b,W))  with a, b not in p, q, then
      (a,b) -> tau(a,b,W) is injective M x M -> M, so a finite model has at most one element.
  T5  root path / translation chain: every position on the path from the root of t to the lowest common ancestor of
      the occurrences of x gives a surjective, hence (finite) bijective, unary polynomial (the facts listed by facts()).
  T6  divisions: if the first translation of the root path is by a term whose values cover M (a variable or a linear
      term), every left (right) translation is a bijection; the inverse term is a left (right) division.
  T7-T9 (orbit closure, idempotent powers, the limitation theorem) are stated and proved in A4.md; T7/T8 are not used
      by the prover; T9 says when this prover cannot succeed.

Components
  facts(law)                    every fact of T1/T2/T5/T6 at the root level, with a proof sketch per fact
  Prover(law, ...).run()        given-clause unfailing completion (KBO) + FIR + CAN + PP, every derived equation
                                carries a replayable justification; success = an equation  v = w  with v not in w
                                (then all elements are equal) or a PP certificate
  check(derivation, law_text)   INDEPENDENT checker (own parser, own term code; nothing shared with the prover)
  lean_file(derivation, ...)    core Lean 4 theorem with the finiteness consequences as hypotheses (hfin: surjective
                                self-maps are injective; hinj: injective self-maps are surjective) and an optional
                                Mathlib wrapper that discharges them from [Finite M]
  shape(law)                    shape statistics of a law (general machinery; no target is solved by hand)
CLI (from lab/, PYTHONPATH=compat;lab):
  python -m p8.fintheory selftest
  python -m p8.fintheory facts --law "x = ..."
  python -m p8.fintheory prove --law "x = ..." [--secs 10] [--out file.json] [--lean dir]
  python -m p8.fintheory shapes --out runs8/swarm/A4/shapes.json
  python -m p8.fintheory devsets --out runs8/swarm/A4/devsets.json
  python -m p8.fintheory bench --set NAME --secs S --out runs8/swarm/A4/bench_NAME.jsonl [--lo --hi]
  python -m p8.fintheory targets --secs S --out runs8/swarm/A4/targets.jsonl
  python -m p8.fintheory table --inp FILE.jsonl
"""
from __future__ import annotations

import argparse
import hashlib
import heapq
import json
import os
import re
import subprocess
import sys
import time
from functools import lru_cache
from pathlib import Path

sys.setrecursionlimit(20000)

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "A4"
VERSION = "fintheory-6"   # 6: normal process priority; T4 up to instances (pp_unify, config v7*); lemma hints
#                           2: FIR on variable-identification instances, size limits scaled with the law
#                           3: FIR-I skips instances of decompositions already present, no priority bonus
#                           4: FIR-I is lazy: one queued equation every 40 selections or when the queue is empty
#                           5: budgets in CPU seconds of the process (time.process_time), wall time only a cap;
#                              prover configurations by name (CONFIGS) for ablations

# ============================================================================================ terms (prover side)
# variable = int >= 0, product = 2-tuple (left, right)


def is_var(t) -> bool:
    return isinstance(t, int)


@lru_cache(maxsize=1 << 20)
def tvars(t) -> frozenset:
    if isinstance(t, int):
        return frozenset((t,))
    return tvars(t[0]) | tvars(t[1])


@lru_cache(maxsize=1 << 20)
def tsize(t) -> int:
    return 1 if isinstance(t, int) else 1 + tsize(t[0]) + tsize(t[1])


@lru_cache(maxsize=1 << 20)
def vcount(t) -> tuple:
    if isinstance(t, int):
        return ((t, 1),)
    d: dict = {}
    for v, n in vcount(t[0]) + vcount(t[1]):
        d[v] = d.get(v, 0) + n
    return tuple(sorted(d.items()))


def max_var(t) -> int:
    return t if isinstance(t, int) else max(max_var(t[0]), max_var(t[1]))


def subst(t, s):
    if isinstance(t, int):
        return s.get(t, t)
    return (subst(t[0], s), subst(t[1], s))


def shift(t, k):
    return t + k if isinstance(t, int) else (shift(t[0], k), shift(t[1], k))


def at(t, p):
    for i in p:
        t = t[i]
    return t


def replace(t, p, u):
    if not p:
        return u
    return (replace(t[0], p[1:], u), t[1]) if p[0] == 0 else (t[0], replace(t[1], p[1:], u))


def positions(t, path=()):
    """positions of the non-variable subterms of t, pre-order"""
    if isinstance(t, int):
        return
    yield path
    yield from positions(t[0], path + (0,))
    yield from positions(t[1], path + (1,))


def replace_all(t, g, c):
    """t with every occurrence of the subterm g replaced by c (occurrences are disjoint)"""
    if t == g:
        return c
    if isinstance(t, int):
        return t
    return (replace_all(t[0], g, c), replace_all(t[1], g, c))


def occ_positions(t, g, path=()):
    if t == g:
        return [path]
    if isinstance(t, int):
        return []
    return occ_positions(t[0], g, path + (0,)) + occ_positions(t[1], g, path + (1,))


def var_list(t, acc=None) -> list:
    acc = [] if acc is None else acc
    if isinstance(t, int):
        if t not in acc:
            acc.append(t)
    else:
        var_list(t[0], acc)
        var_list(t[1], acc)
    return acc


def match(p, t, s):
    if isinstance(p, int):
        b = s.get(p)
        if b is None:
            s[p] = t
            return s
        return s if b == t else None
    if isinstance(t, int):
        return None
    if match(p[0], t[0], s) is None:
        return None
    return match(p[1], t[1], s)


def _walk(t, s):
    while isinstance(t, int) and t in s:
        t = s[t]
    return t


def _occurs(v, t, s) -> bool:
    t = _walk(t, s)
    if isinstance(t, int):
        return t == v
    return _occurs(v, t[0], s) or _occurs(v, t[1], s)


def unify(a, b):
    s: dict = {}
    stack = [(a, b)]
    while stack:
        x, y = stack.pop()
        x, y = _walk(x, s), _walk(y, s)
        if x == y:
            continue
        if isinstance(x, int):
            if _occurs(x, y, s):
                return None
            s[x] = y
        elif isinstance(y, int):
            if _occurs(y, x, s):
                return None
            s[y] = x
        else:
            stack.append((x[0], y[0]))
            stack.append((x[1], y[1]))

    def res(t):
        t = _walk(t, s)
        if isinstance(t, int):
            return t
        return (res(t[0]), res(t[1]))

    return {v: res(v) for v in s}


@lru_cache(maxsize=1 << 21)
def kbo_gt(s, t) -> bool:
    """Knuth-Bendix order, every weight 1, left-to-right tie break (a reduction order)."""
    if s == t or isinstance(s, int):
        return False
    cs = dict(vcount(s))
    for v, n in vcount(t):
        if cs.get(v, 0) < n:
            return False
    ws, wt = tsize(s), tsize(t)
    if ws != wt:
        return ws > wt
    if isinstance(t, int):
        return False
    if s[0] != t[0]:
        return kbo_gt(s[0], t[0])
    return kbo_gt(s[1], t[1])


def canon_map(l, r) -> dict:
    m: dict = {}
    for v in var_list(r, var_list(l)):
        m[v] = len(m)
    return m


def collapses(l, r) -> bool:
    return (is_var(l) and l not in tvars(r)) or (is_var(r) and r not in tvars(l))


def show(t, top=True) -> str:
    names = "xyzwuvabcdefghijklmnopqrst"
    if isinstance(t, int):
        return names[t] if t < len(names) else f"v{t}"
    s = f"{show(t[0], False)}*{show(t[1], False)}"
    return s if top else f"({s})"


def show_eq(l, r) -> str:
    return f"{show(l)} = {show(r)}"


def parse(text: str):
    from protected.phase5.terms5 import parse_law
    return parse_law(text)


def dual_law(law):
    from protected.phase5.terms5 import dual
    return dual(law)


def class_key_of(law) -> str:
    from protected.phase5.terms5 import class_key
    return str(class_key(law))


def held_out(law) -> bool:
    return hashlib.sha256(class_key_of(law).encode()).hexdigest()[0] in "0123"


def to_json(t):
    return t if isinstance(t, int) else [to_json(t[0]), to_json(t[1])]


def from_json(j):
    return j if isinstance(j, int) else (from_json(j[0]), from_json(j[1]))


# ============================================================================================ the principles


def fir_decomps(w, b):
    """T1 decompositions of an equation  b = w:  every (g, f, c) with w == f[c := g], g a proper subterm of w
    containing b, g != b, b not in vars(f).  c is a fresh variable."""
    c = max(max_var(w), b) + 1
    out, seen = [], set()
    for p in positions(w):
        g = at(w, p)
        if g == w or g in seen or b not in tvars(g):
            continue
        seen.add(g)
        f = replace_all(w, g, c)
        if b in tvars(f):
            continue
        out.append((g, f, c))
    return out


def pp_entries(w, a):
    """T4 candidates of an equation  a = w:  subterms tau of w (tau == w allowed) with a in tau, at least two
    variables, w == p[c := tau], a not in p.  Returns (canon_tau, idx_a, bad, tau, p, c, m) with m the canonical
    renaming of tau's variables and bad = canonical indices of tau-variables occurring in p."""
    c = max(max_var(w), a) + 1
    out, seen = [], set()
    for pos in positions(w):
        tau = at(w, pos)
        if tau in seen or a not in tvars(tau) or len(tvars(tau)) < 2:
            continue
        seen.add(tau)
        p = replace_all(w, tau, c)
        if a in tvars(p):
            continue
        m = {v: i for i, v in enumerate(var_list(tau))}
        ct = subst(tau, m)
        bad = frozenset(m[v] for v in tvars(p) if v in m)
        out.append((ct, m[a], bad, tau, p, c, m))
    return out


def root_path(t, x=0):
    """Positions from the root of t down to the lowest common ancestor of the occurrences of x (root included).
    Every such position pi has an x-free context: t = C_pi[t|pi]."""
    occ = [p for p in all_positions(t) if at(t, p) == x]
    if not occ:
        return []
    lca = occ[0]
    for p in occ[1:]:
        k = 0
        while k < len(lca) and k < len(p) and lca[k] == p[k]:
            k += 1
        lca = lca[:k]
    return [lca[:k] for k in range(len(lca) + 1)]


def all_positions(t, path=()):
    yield path
    if not isinstance(t, int):
        yield from all_positions(t[0], path + (0,))
        yield from all_positions(t[1], path + (1,))


def is_linear(t) -> bool:
    return all(n == 1 for _, n in vcount(t))


def facts(law, saturate_secs: float = 0.0) -> list:
    """Every root-level finite-sound fact of T1, T2, T5, T6 for the law  x = t  (x = variable 0 after parsing),
    with a proof sketch; with saturate_secs > 0 also the FIR facts the prover derives within that time."""
    l, t = law
    out = []
    if not is_var(l):
        return [{"kind": "shape", "fact": "left side is not a variable; only laws x = t are handled"}]
    x = l
    if x not in tvars(t):
        return [{"kind": "TRIVIAL", "fact": f"{show(x)} does not occur in the right side: every model is trivial",
                 "sketch": "x = t(Y) with x not in t: any two elements equal t(Y) for a fixed Y"}]
    path = root_path(t, x)
    for pi in path[1:]:
        sub = at(t, pi)
        c = max(max_var(t), x) + 1
        f = replace(t, pi, c)
        P = sorted(tvars(f) - {c})
        Z = sorted(tvars(sub) - {x} - set(P))
        concl = (subst(sub, {x: f}), c)
        steps = []
        cur = t
        for k in pi:
            other = cur[1 - k]
            steps.append(("L" if k == 1 else "R") + "[" + show(other) + "]")
            cur = cur[k]
        out.append({
            "kind": "T5/T1 bijection",
            "fact": f"the polynomial {show(c)} |-> {show(f)} (parameters {', '.join(show(v) for v in P) or 'none'}) "
                    f"is a bijection in every finite model; its inverse is {show(x)} |-> {show(sub)}",
            "equation": show_eq(*concl),
            "translations": " o ".join(steps),
            "sketch": f"L gives f(g(x)) = x with g = {show(sub)}, so f is surjective; a surjective self-map of a finite "
                      f"set is injective (T1), hence g(f(c)) = c.",
        })
        if Z:
            out.append({
                "kind": "T2 independence",
                "fact": f"{show(sub)} does not depend on {', '.join(show(v) for v in Z)} in a finite model",
                "sketch": "g = f^{-1} is determined by the parameters of f alone (T2)",
            })
    # T6 divisions: the first translation of the root path
    if len(path) >= 2:
        k = path[1][0]
        s = t[1 - k]
        side = "left" if k == 1 else "right"
        cover = is_var(s) or is_linear(s)
        if cover:
            out.append({
                "kind": "T6 division",
                "fact": f"every {side} translation is a bijection in a finite model ({side} quasigroup: "
                        f"a {side} division exists)",
                "sketch": f"the {side} factor {show(s)} takes every value (a variable, or a linear term over a "
                          f"surjective operation: every element is a product because x = t), and each "
                          f"translation by a value of it is bijective (T5)",
            })
        else:
            out.append({
                "kind": "T6 partial division",
                "fact": f"{side} translations by values of {show(s)} are bijections in a finite model",
                "sketch": "T5 at the first position of the root path",
            })
    # repeated-subterm FIR facts (decompositions that are not on the root path)
    rp = {at(t, p) for p in path}
    for g, f, c in fir_decomps(t, x):
        if g in rp:
            continue
        out.append({
            "kind": "T1 repeated subterm",
            "fact": f"the polynomial {show(c)} |-> {show(f)} is a bijection in every finite model",
            "equation": show_eq(subst(g, {x: f}), c),
            "sketch": f"every occurrence of x lies in a copy of g = {show(g)}; L reads x = f(g(x)) (T1)",
        })
    if len(path) == 1:
        out.append({"kind": "shape", "fact": "x occurs in both children of the root: no translation of the root "
                    "path is surjective by the law alone (T5 gives nothing; see T9)"})
    if saturate_secs > 0:
        pr = Prover(law, secs=saturate_secs)
        res = pr.run()
        for e in pr.fir_ids:
            l2, r2 = pr.eqs[e]["l"], pr.eqs[e]["r"]
            out.append({"kind": "T1 derived", "equation": show_eq(l2, r2),
                        "sketch": f"FIR applied to derived equation #{pr.eqs[e]['just']['parent']}"})
        out.append({"kind": "prover", "fact": res["status"], "secs": res["secs"]})
    return out


def shape(law) -> dict:
    """Shape statistics of x = t: occurrences of x, where they sit below the root, the root path, the parameters."""
    l, t = law
    x = l
    occ = [p for p in all_positions(t) if at(t, p) == x]
    path = root_path(t, x)
    d = {"nx": len(occ), "ops": tsize(t) // 2, "nvars": len(tvars(t) | {x}), "depth_lca": len(path) - 1}
    if is_var(t):
        d["root"] = "VAR"
        return d
    inl = any(p[:1] == (0,) for p in occ)
    inr = any(p[:1] == (1,) for p in occ)
    d["root"] = "B" if inl and inr else ("L" if inr else ("R" if inl else "NONE"))
    # L: x only in the right child (x = s*T), R: x only in the left child (x = T*s), B: both children
    if d["root"] in ("L", "R"):
        s = t[0] if d["root"] == "L" else t[1]
        d["first_param"] = "var" if is_var(s) else ("linear" if is_linear(s) else "nonlinear")
    d["root_children"] = ("v" if is_var(t[0]) else "p") + ("v" if is_var(t[1]) else "p")
    d["x_child"] = [c == x for c in t]
    d["fir_repeat"] = sum(1 for g, f, c in fir_decomps(t, x) if g not in {at(t, p) for p in path})
    d["fir_any"] = len(fir_decomps(t, x))
    d["pp_self"] = len(pp_entries(t, x))
    return d


# ============================================================================================ the prover


class Prover:
    """Given-clause unfailing completion (KBO, every weight 1) with the finite rules FIR (T1), CAN (T3), PP (T4).

    Every equation that becomes active gets an id and a justification:
      {"rule": "law"}                                  id 0: the law as parsed (x = t)
      {"rule": "chain", "start": l, "steps": [...]}    l rewrites to r by the steps
            a step is [id, dir, pos, sub]: replace, at position pos, the dir-side ('f': left, 'b': right) of
            equation id instantiated by sub (a value for EVERY variable of id) by its other side
      {"rule": "fir", "parent": id, "var": b, "g": g, "f": f, "c": c}   T1: equation (g[b := f], c)
    Soundness rests on the replay of these justifications by check() (independent code), not on this class.
    """

    def __init__(self, law, secs=10.0, max_size=None, max_weight=None, max_active=3000, age_every=5,
                 fir=True, can=True, pp=True, max_passive=400_000, nf_cap=4000, max_picks=None, firi=True,
                 firi_maxvars=6, inst_hints=(), firi_lazy=True, firi_every=40, wall_cap=None,
                 lemma_hints=(), lemma_every=25, firi_bonus=0, pp_unify=False, pp_unify_tries=400,
                 pp_store=3000):
        self.law = law
        self.firi_bonus = firi_bonus
        self.pp_unify, self.pp_unify_tries, self.pp_store = pp_unify, pp_unify_tries, pp_store
        self.pp_all: list = []
        self.lemma_todo = [tuple(h) for h in lemma_hints]
        self.lemma_accepted: list = []
        self.lemma_every = lemma_every
        self.wall_cap = wall_cap if wall_cap is not None else 20 * secs + 60
        self.inst_hints = list(inst_hints)
        self.firi_lazy, self.firi_every = firi_lazy, firi_every
        self.firi_todo: list = []
        self.secs = secs
        self.max_picks = max_picks
        n = tsize(law[0]) + tsize(law[1])
        if max_size is None:
            max_size = max(41, 2 * n + 3)
        if max_weight is None:
            max_weight = max(64, 4 * n)
        self.max_size, self.max_weight = max_size, max_weight
        self.use_firi, self.firi_maxvars = firi, firi_maxvars
        self.firi_seen: set = set()
        self.firi_count = 0
        self.max_active, self.age_every = max_active, age_every
        self.use_fir, self.use_can, self.use_pp = fir, can, pp
        self.max_passive, self.nf_cap = max_passive, nf_cap
        self.eqs: dict = {}          # id -> {"l", "r", "just", "kind"}
        self.active: list = []       # ids, in activation order
        self.dead: set = set()       # ids removed from active by back-simplification
        self.fir_ids: list = []
        self.can_count = 0
        self.pp_index: dict = {}     # canonical tau -> list of entries
        self.lw: list = []           # left-cancellation witnesses (S, f, d, id, c, positions of d in f)
        self.rw: list = []           # right-cancellation witnesses
        self.passive: dict = {}
        self.heap_w: list = []
        self.heap_a: list = []
        self.pcount = 0
        self.seen: set = set()
        self.nid = 0
        self.picks = 0
        self.final = None
        self.cache: dict = {}
        self.steps_nf = 0

    # ---------------------------------------------------------------- bookkeeping
    def new_eq(self, l, r, just, kind="eq"):
        i = self.nid
        self.nid += 1
        self.eqs[i] = {"l": l, "r": r, "just": just, "kind": kind}
        return i

    def push(self, l, r, start, steps, bonus=0):
        if l == r:
            return
        if tsize(l) > self.max_size or tsize(r) > self.max_size:
            return
        w = tsize(l) + tsize(r)
        if w > self.max_weight:
            return
        if is_var(l) or is_var(r):
            w -= 3
        w -= bonus
        if len(self.passive) >= self.max_passive:
            return
        k = self.pcount
        self.pcount += 1
        self.passive[k] = (l, r, start, steps)
        heapq.heappush(self.heap_w, (w, k))
        heapq.heappush(self.heap_a, k)

    def pop(self):
        self.picks += 1
        heap = self.heap_a if self.picks % self.age_every == 0 else self.heap_w
        while heap:
            item = heapq.heappop(heap)
            k = item if isinstance(item, int) else item[1]
            if k in self.passive:
                return self.passive.pop(k)
        other = self.heap_w if heap is self.heap_a else self.heap_a
        while other:
            item = heapq.heappop(other)
            k = item if isinstance(item, int) else item[1]
            if k in self.passive:
                return self.passive.pop(k)
        return None

    # ---------------------------------------------------------------- rewriting with proof steps
    def root_step(self, u):
        for i in self.active:
            e = self.eqs[i]
            if e["kind"] == "rule":
                s = match(e["l"], u, {})
                if s is not None:
                    return subst(e["r"], s), [i, "f", (), s]
            else:
                for d, a, b in (("f", e["l"], e["r"]), ("b", e["r"], e["l"])):
                    if not tvars(b) <= tvars(a):
                        continue
                    s = match(a, u, {})
                    if s is not None:
                        v = subst(b, s)
                        if kbo_gt(u, v):
                            return v, [i, d, (), s]
        return None

    def nf(self, t):
        if is_var(t):
            return t, []
        c = self.cache.get(t)
        if c is not None:
            return c
        self.steps_nf += 1
        if self.steps_nf > self.nf_cap:
            raise _Limit()
        a, sa = self.nf(t[0])
        b, sb = self.nf(t[1])
        steps = [[e, d, (0,) + p, s] for e, d, p, s in sa] + [[e, d, (1,) + p, s] for e, d, p, s in sb]
        u = (a, b)
        st = self.root_step(u)
        if st is None:
            res = (u, steps)
        else:
            v, step = st
            steps.append(step)
            n2, s2 = self.nf(v)
            res = (n2, steps + s2)
        self.cache[t] = res
        return res

    # ---------------------------------------------------------------- main loop
    def run(self) -> dict:
        # the budget is CPU time of this process (time.process_time): wall time on the shared, loaded machine made
        # results depend on the load (2026-11-20 13:08: 85-100 % CPU, ~60 python processes); the wall cap is a
        # safety net only
        t0 = time.process_time()
        wall0 = time.time()
        l0, r0 = self.law
        lid = self.new_eq(l0, r0, {"rule": "law"}, kind="base")
        self.push(l0, r0, l0, [[lid, "f", (), {v: v for v in tvars(l0) | tvars(r0)}]], bonus=50)
        # proposer interface: substitution instances of the law to which T1 is applied (a proposal is only a
        # hint; every resulting fact carries a checkable justification)
        for sg in self.inst_hints:
            self.fir_on_instance(lid, sg)
        status = "LIMIT"
        while True:
            if time.process_time() - t0 > self.secs:
                status = "TIMEOUT"
                break
            if time.time() - wall0 > self.wall_cap:
                status = "WALLCAP"
                break
            if self.max_picks is not None and self.picks >= self.max_picks:
                status = "BUDGET"
                break
            if len(self.active) >= self.max_active:
                status = "LIMIT"
                break
            if self.firi_lazy and self.firi_todo and (not self.passive or self.picks % self.firi_every == 0):
                nid0, b0, w0 = self.firi_todo.pop(0)
                if nid0 not in self.dead:
                    self.fir_instances(nid0, b0, w0)
            if self.lemma_todo and self.picks % self.lemma_every == 0:
                self.try_lemmas()
            item = self.pop()
            if item is None:
                if self.firi_lazy and self.firi_todo:
                    continue
                status = "EXHAUSTED"
                break
            try:
                done = self.process(*item)
            except (_Limit, RecursionError):
                self.cache = {}
                continue
            if done:
                status = "PROVED"
                break
        res = {"status": status, "secs": round(time.process_time() - t0, 3), "wall": round(time.time() - wall0, 2),
               "active": len(self.active),
               "eqs": self.nid, "fir": len(self.fir_ids), "firi": self.firi_count, "can": self.can_count,
               "passive": len(self.passive), "picks": self.picks,
               "lemmas_accepted": [show_eq(s, t) for s, t in self.lemma_accepted]}
        if status == "PROVED":
            res["derivation"] = self.derivation()
        return res

    def process(self, l, r, start, steps) -> bool:
        self.steps_nf = 0
        l2, s1 = self.nf(l)
        r2, s2 = self.nf(r)
        if l2 == r2:
            return False
        chain = _rev(s1) + list(steps) + s2
        if collapses(l2, r2):
            fid = self.activate(l2, r2, l2, chain, final=True)
            self.final = {"kind": "collapse", "id": fid}
            return True
        key = _ckey(l2, r2)
        if key in self.seen:
            return False
        self.seen.add(key)
        if kbo_gt(l2, r2):
            kind = "rule"
            L, R, ch = l2, r2, chain
        elif kbo_gt(r2, l2):
            kind = "rule"
            L, R, ch = r2, l2, _rev(chain)
        else:
            kind = "eq"
            L, R, ch = l2, r2, chain
        start2 = L
        nid = self.activate(L, R, start2, ch, kind=kind)
        return self.after_activation(nid)

    def activate(self, L, R, start, chain, kind="eq", final=False):
        m = canon_map(L, R)
        extra = set()
        for st in chain:
            for val in st[3].values():
                extra |= tvars(val)
        extra |= tvars(start)
        extra -= set(m)
        th = dict(m)
        for v in extra:
            th[v] = 0
        L2, R2 = subst(L, m), subst(R, m)
        ch2 = [[e, d, p, {k: subst(v, th) for k, v in s.items()}] for e, d, p, s in chain]
        just = {"rule": "chain", "start": subst(start, th), "steps": ch2}
        nid = self.new_eq(L2, R2, just, kind=kind)
        return nid

    def after_activation(self, nid) -> bool:
        e = self.eqs[nid]
        L, R = e["l"], e["r"]
        # back-simplification of the active set by a new rule
        if e["kind"] == "rule":
            keep = []
            for i in self.active:
                a = self.eqs[i]
                if _reducible(a["l"], L) or _reducible(a["r"], L):
                    self.dead.add(i)
                    allv = tvars(a["l"]) | tvars(a["r"])
                    self.push(a["l"], a["r"], a["l"], [[i, "f", (), {v: v for v in allv}]], bonus=2)
                else:
                    keep.append(i)
            self.active = keep
        self.active.append(nid)
        self.cache = {}
        # critical pairs
        self.critical_pairs(nid)
        # finite rules
        if self.use_fir and (is_var(R) or is_var(L)):
            if self.fir(nid):
                return True
        if self.use_can:
            self.can(nid)
        return False

    def orientations(self, i):
        e = self.eqs[i]
        if e["kind"] == "rule":
            return [("f", e["l"], e["r"], False)]
        return [("f", e["l"], e["r"], True), ("b", e["r"], e["l"], True)]

    def critical_pairs(self, nid):
        for j in list(self.active):
            for (da, FA, TA, eqa) in self.orientations(nid):
                for (db, FB, TB, eqb) in self.orientations(j):
                    self._cp(nid, da, FA, TA, eqa, j, db, FB, TB, eqb, same=(j == nid and da == db))
                    if j != nid:
                        self._cp(j, db, FB, TB, eqb, nid, da, FA, TA, eqa, same=False)

    def _cp(self, ia, da, FA, TA, eqa, ib, db, FB, TB, eqb, same):
        """overlaps of FB (renamed apart) into the non-variable positions of FA"""
        k = max(max_var(FA), max_var(TA)) + 1
        FBs, TBs = shift(FB, k), shift(TB, k)
        va = tvars(FA) | tvars(TA)
        vb = tvars(FB) | tvars(TB)
        for p in positions(FA):
            if same and not p:
                continue
            s = unify(at(FA, p), FBs)
            if s is None:
                continue
            peak = subst(FA, s)
            left = subst(TA, s)
            if eqa and kbo_gt(left, peak):
                continue
            rb = subst(TBs, s)
            if eqb and kbo_gt(rb, subst(FBs, s)):
                continue
            right = replace(peak, p, rb)
            if left == right:
                continue
            sa = {v: s.get(v, v) for v in va}
            sb = {v: s.get(v + k, v + k) for v in vb}
            steps = [[ia, _flip(da), (), sa], [ib, db, p, sb]]
            self.push(left, right, left, steps)

    def fir(self, nid) -> bool:
        e = self.eqs[nid]
        L, R = e["l"], e["r"]
        b, w = (R, L) if is_var(R) else (L, R)
        if b not in tvars(w):
            return False
        for g, f, c in fir_decomps(w, b):
            concl = (subst(g, {b: f}), c)
            if tsize(concl[0]) > self.max_size:
                continue
            key = _ckey(*concl)
            if key in self.seen:
                continue
            fid = self.new_eq(concl[0], concl[1], {"rule": "fir", "parent": nid, "var": b, "g": g, "f": f, "c": c},
                              kind="base")
            self.fir_ids.append(fid)
            allv = tvars(concl[0]) | tvars(concl[1])
            self.push(concl[0], concl[1], concl[0], [[fid, "f", (), {v: v for v in allv}]], bonus=6)
            # cancellation witnesses: g = S*b or b*S with b not in S
            if not is_var(g):
                pass
        # FIR on instances that identify variables (an instance of a derived equation is derived; identifying
        # variables can put every occurrence of b inside copies of one subterm)
        if self.use_firi:
            if self.firi_lazy:
                self.firi_todo.append((nid, b, w))
            else:
                self.fir_instances(nid, b, w)
        # witnesses for CAN come from the equation itself (lam(s*c) = c)
        for g, f, c in fir_decomps(w, b):
            if is_var(g):
                continue
            if g[1] == b and b not in tvars(g[0]):
                self.lw.append((g[0], f, c, nid, b, occ_positions(f, c)))
            if g[0] == b and b not in tvars(g[1]):
                self.rw.append((g[1], f, c, nid, b, occ_positions(f, c)))
        if self.use_pp:
            return self.pp(nid, b, w)
        return False

    def try_lemmas(self):
        """Proposer interface for lemmas: a proposed equation (s, t) is ACCEPTED only when the current rewrite
        system joins it (nf(s) == nf(t)); it then enters the search with the joining chain as its justification.
        A proposal that is never joined has no effect.  Soundness never depends on the proposer."""
        keep = []
        for (s, t) in self.lemma_todo:
            try:
                self.steps_nf = 0
                ns, ss = self.nf(s)
                nt, st = self.nf(t)
            except (_Limit, RecursionError):
                self.cache = {}
                keep.append((s, t))
                continue
            if ns == nt:
                chain = list(ss) + _rev(st)
                self.lemma_accepted.append((s, t))
                # push with priority: the lemma is a derived equation (its chain proves s = t)
                k = self.pcount
                self.pcount += 1
                self.passive[k] = (s, t, s, chain)
                heapq.heappush(self.heap_w, (-100, k))
                heapq.heappush(self.heap_a, k)
            else:
                keep.append((s, t))
        self.lemma_todo = keep

    def fir_on_instance(self, eid, sg) -> int:
        """T1 on the instance of equation eid (a variable side b) under the substitution sg {var: term}."""
        e = self.eqs[eid]
        L, R = e["l"], e["r"]
        if not (is_var(R) or is_var(L)):
            return 0
        vs = sorted(tvars(L) | tvars(R))
        full = {v: sg.get(v, v) for v in vs}
        li, ri = subst(L, full), subst(R, full)
        if is_var(ri):
            bi, wi = ri, li
        elif is_var(li):
            bi, wi = li, ri
        else:
            return 0
        if bi not in tvars(wi):
            return 0
        iid = self.new_eq(li, ri, {"rule": "chain", "start": li, "steps": [[eid, "f", (), full]]}, kind="base")
        n = 0
        for g, f, c in fir_decomps(wi, bi):
            concl = (subst(g, {bi: f}), c)
            key = _ckey(*concl)
            if key in self.seen or key in self.firi_seen:
                continue
            self.firi_seen.add(key)
            fid = self.new_eq(concl[0], concl[1], {"rule": "fir", "parent": iid, "var": bi, "g": g, "f": f, "c": c},
                              kind="base")
            self.fir_ids.append(fid)
            allv = tvars(concl[0]) | tvars(concl[1])
            self.push(concl[0], concl[1], concl[0], [[fid, "f", (), {v: v for v in allv}]], bonus=8)
            n += 1
        return n

    def fir_instances(self, nid, b, w):
        e = self.eqs[nid]
        vs = sorted(tvars(e["l"]) | tvars(e["r"]))
        if len(vs) > self.firi_maxvars:
            return
        orig_gs = [g for g, f, c in fir_decomps(w, b)]
        for part in _partitions(vs, full=len(vs) <= 5):
            sg = {}
            for block in part:
                m0 = min(block)
                for v in block:
                    sg[v] = m0
            if all(sg[v] == v for v in vs):
                continue
            bi, wi = sg[b], subst(w, sg)
            decs = fir_decomps(wi, bi)
            if not decs:
                continue
            old = {subst(g0, sg) for g0 in orig_gs}     # instances of decompositions of w: their T1 facts are
            iid = None                                  # instances of facts already derived, skip them
            for g, f, c in decs:
                if g in old:
                    continue
                concl = (subst(g, {bi: f}), c)
                if tsize(concl[0]) > self.max_size:
                    continue
                key = _ckey(*concl)
                if key in self.seen or key in self.firi_seen:
                    continue
                self.firi_seen.add(key)
                if iid is None:
                    li, ri = subst(e["l"], sg), subst(e["r"], sg)
                    iid = self.new_eq(li, ri, {"rule": "chain", "start": li,
                                               "steps": [[nid, "f", (), {v: sg[v] for v in vs}]]}, kind="base")
                fid = self.new_eq(concl[0], concl[1],
                                  {"rule": "fir", "parent": iid, "var": bi, "g": g, "f": f, "c": c}, kind="base")
                self.fir_ids.append(fid)
                self.firi_count += 1
                allv = tvars(concl[0]) | tvars(concl[1])
                self.push(concl[0], concl[1], concl[0], [[fid, "f", (), {v: v for v in allv}]],
                          bonus=self.firi_bonus)

    def can(self, nid):
        e = self.eqs[nid]
        l, r = e["l"], e["r"]
        if is_var(l) or is_var(r):
            return
        allv = tvars(l) | tvars(r)
        k0 = max(max_var(l), max_var(r)) + 1
        if l[0] == r[0] and l[1] != r[1]:
            A, U, V = l[0], l[1], r[1]
            for (S, f, d, wid, c, dpos) in self.lw:
                th = match(S, A, {})
                if th is None:
                    continue
                self._can_chain(nid, wid, th, c, U, V, dpos, f, k0, allv)
        if l[1] == r[1] and l[0] != r[0]:
            A, U, V = l[1], l[0], r[0]
            for (S, f, d, wid, c, dpos) in self.rw:
                th = match(S, A, {})
                if th is None:
                    continue
                self._can_chain(nid, wid, th, c, U, V, dpos, f, k0, allv)

    def _can_chain(self, nid, wid, th, c, U, V, dpos, f, k0, allv):
        w = self.eqs[wid]
        wv = tvars(w["l"]) | tvars(w["r"])
        free = sorted(wv - set(th) - {c})
        sU = dict(th)
        for i, v in enumerate(free):
            sU[v] = k0 + i
        sU[c] = U
        sV = dict(sU)
        sV[c] = V
        # w is (lam, c) or (c, lam)
        if w["r"] == c:
            d_in, d_out = "b", "f"
        else:
            d_in, d_out = "f", "b"
        steps = [[wid, d_in, (), sU]]
        ide = {v: v for v in allv}
        for q in dpos:
            steps.append([nid, "f", q, ide])
        steps.append([wid, d_out, (), sV])
        self.can_count += 1
        self.push(U, V, U, steps, bonus=6)

    def pp(self, nid, a, w) -> bool:
        for ct, ia, bad, tau, p, c, m in pp_entries(w, a):
            lst = self.pp_index.setdefault(ct, [])
            for (ib, badb, jid, taub, pb, cb, mb, ab) in lst:
                if ib == ia or ib in bad or ia in badb:
                    continue
                inv_m = {i: v for v, i in m.items()}
                inv_mb = {i: v for v, i in mb.items()}
                rho = {inv_mb[i]: inv_m[i] for i in inv_m}     # tau_b variables -> tau variables
                self.final = {"kind": "pp", "e1": nid, "a1": a, "tau1": tau, "p1": p, "c1": c,
                              "e2": jid, "b2": ab, "tau2": taub, "p2": pb, "c2": cb,
                              "rho": rho}
                return True
            lst.append((ia, bad, nid, tau, p, c, m, a))
            if self.pp_unify and self._pp_unify(nid, a, tau, p, c):
                return True
        return False

    def _pp_unify(self, nid, a, tau, p, c) -> bool:
        """T4 up to instances: unify tau with a stored tau2 (renamed apart) so that the two projection variables
        stay distinct variables and occur in neither p nor q; the two instances are added as chain-justified
        equations and the ordinary PP certificate is built on them."""
        e1 = self.eqs[nid]
        v1 = tvars(e1["l"]) | tvars(e1["r"])
        tries = 0
        for (jid, b2, tau2, p2, c2) in self.pp_all:
            tries += 1
            if tries > self.pp_unify_tries:
                break
            e2 = self.eqs[jid]
            v2 = tvars(e2["l"]) | tvars(e2["r"])
            k = max(max(v1), c) + 1
            tau2s, p2s, b2s, c2s = shift(tau2, k), shift(p2, k), b2 + k, c2 + k
            s = unify(tau, tau2s)
            if s is None:
                continue
            A = _walk_full(a, s)
            B = _walk_full(b2s, s)
            if not (is_var(A) and is_var(B)) or A == B:
                continue
            ps, qs = subst(p, s), subst(p2s, s)
            if A in tvars(ps) or B in tvars(ps) or A in tvars(qs) or B in tvars(qs):
                continue
            if c in s or c2s in s:
                continue
            ts = subst(tau, s)
            s1 = {v: s.get(v, v) for v in v1}
            s2 = {v: s.get(v + k, v + k) for v in v2}
            l1, r1 = subst(e1["l"], s1), subst(e1["r"], s1)
            l2, r2 = subst(e2["l"], s2), subst(e2["r"], s2)
            # the instance equations must keep A and B as variable sides
            if not ((r1 == A or l1 == A) and (r2 == B or l2 == B)):
                continue
            i1 = self.new_eq(l1, r1, {"rule": "chain", "start": l1, "steps": [[nid, "f", (), s1]]}, kind="base")
            i2 = self.new_eq(l2, r2, {"rule": "chain", "start": l2, "steps": [[jid, "f", (), s2]]}, kind="base")
            self.final = {"kind": "pp", "e1": i1, "a1": A, "tau1": ts, "p1": ps, "c1": c,
                          "e2": i2, "b2": B, "tau2": ts, "p2": qs, "c2": c2s,
                          "rho": {v: v for v in tvars(ts)}}
            return True
        if len(self.pp_all) < self.pp_store:
            self.pp_all.append((nid, a, tau, p, c))
        return False

    # ---------------------------------------------------------------- derivation extraction
    def derivation(self) -> dict:
        need = set()
        todo = []
        if self.final["kind"] == "collapse":
            todo.append(self.final["id"])
        else:
            todo += [self.final["e1"], self.final["e2"]]
        while todo:
            i = todo.pop()
            if i in need:
                continue
            need.add(i)
            j = self.eqs[i]["just"]
            if j["rule"] == "chain":
                todo += [st[0] for st in j["steps"]]
            elif j["rule"] == "fir":
                todo.append(j["parent"])
        out = []
        for i in sorted(need):
            e = self.eqs[i]
            j = e["just"]
            if j["rule"] == "chain":
                jj = {"rule": "chain", "start": to_json(j["start"]),
                      "steps": [[st[0], st[1], list(st[2]), [[k, to_json(v)] for k, v in sorted(st[3].items())]]
                                for st in j["steps"]]}
            elif j["rule"] == "fir":
                jj = {"rule": "fir", "parent": j["parent"], "var": j["var"], "g": to_json(j["g"]),
                      "f": to_json(j["f"]), "c": j["c"]}
            else:
                jj = {"rule": "law"}
            out.append({"id": i, "l": to_json(e["l"]), "r": to_json(e["r"]), "just": jj})
        fin = dict(self.final)
        if fin["kind"] == "pp":
            for k in ("tau1", "p1", "tau2", "p2"):
                fin[k] = to_json(fin[k])
            fin["rho"] = [[k, v] for k, v in sorted(fin["rho"].items())]
        return {"version": VERSION, "eqs": out, "final": fin}


class _Limit(Exception):
    pass


def _walk_full(t, s):
    """apply an (idempotent) unifier to a term"""
    return subst(t, s)


def _partitions(vs, full=True):
    """set partitions of the list vs (all of them if full, else only those merging exactly one pair)"""
    if not full:
        out = []
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                part = [[v] for k, v in enumerate(vs) if k not in (i, j)] + [[vs[i], vs[j]]]
                out.append(part)
        return out
    if not vs:
        return [[]]
    first, rest = vs[0], vs[1:]
    out = []
    for p in _partitions(rest, True):
        out.append([[first]] + p)
        for k in range(len(p)):
            out.append(p[:k] + [[first] + p[k]] + p[k + 1:])
    return out


def _flip(d):
    return "b" if d == "f" else "f"


def _rev(steps):
    return [[e, _flip(d), p, s] for e, d, p, s in reversed(steps)]


def _ckey(l, r):
    a = (subst(l, canon_map(l, r)), subst(r, canon_map(l, r)))
    b = (subst(r, canon_map(r, l)), subst(l, canon_map(r, l)))
    return min(repr(a), repr(b))


def _reducible(t, pat) -> bool:
    if match(pat, t, {}) is not None:
        return True
    if isinstance(t, int):
        return False
    return _reducible(t[0], pat) or _reducible(t[1], pat)


def prove(law, secs=10.0, both=True, **kw) -> dict:
    """Run the prover on the law (and, if both, on its dual with the remaining time); a derivation for the dual is
    reported with "orientation": "dual" (mirror it to read it for the law: finite collapse is invariant)."""
    res = Prover(law, secs=secs / 2 if both else secs, **kw).run()
    res["orientation"] = "law"
    if res["status"] == "PROVED" or not both:
        return res
    res2 = Prover(dual_law(law), secs=secs / 2, **kw).run()
    res2["orientation"] = "dual"
    if res2["status"] == "PROVED":
        res2["law_side"] = {k: res[k] for k in ("status", "secs", "active", "fir", "can", "picks")}
        return res2
    res["dual_side"] = {k: res2[k] for k in ("status", "secs", "active", "fir", "can", "picks")}
    return res


# ============================================================================================ independent checker
# Shares no code with the prover: own law parser, own term representation (('v', i) / ('*', a, b)), own
# substitution, position and comparison code.  It replays every justification of a derivation.

_CK_TOK = re.compile(r"\s*([A-Za-z][0-9]*|\*|\u25c7|\u22c4|\(|\)|=)")


def _ck_parse_law(text):
    toks, pos, s = [], 0, text.strip()
    while pos < len(s):
        mm = _CK_TOK.match(s, pos)
        if not mm:
            raise ValueError("bad law text")
        toks.append(mm.group(1))
        pos = mm.end()
    names: dict = {}

    def expr(i):
        a, i = atom(i)
        while i < len(toks) and toks[i] in ("*", "\u25c7", "\u22c4"):
            b, i = atom(i + 1)
            a = ("*", a, b)
        return a, i

    def atom(i):
        tk = toks[i]
        if tk == "(":
            a, i = expr(i + 1)
            if toks[i] != ")":
                raise ValueError("missing )")
            return a, i + 1
        if tk[0].isalpha():
            if tk not in names:
                names[tk] = len(names)
            return ("v", names[tk]), i + 1
        raise ValueError("bad token")

    k = toks.index("=")
    lhs, i = expr(0)
    if i != k:
        raise ValueError("trailing left")
    toks2 = toks
    rhs, j = expr(k + 1)
    if j != len(toks2):
        raise ValueError("trailing right")
    return lhs, rhs


def _ck_term(j):
    if isinstance(j, int):
        if j < 0:
            raise ValueError("negative variable")
        return ("v", j)
    if not (isinstance(j, list) and len(j) == 2):
        raise ValueError("bad term")
    return ("*", _ck_term(j[0]), _ck_term(j[1]))


def _ck_vars(t, acc=None):
    acc = set() if acc is None else acc
    if t[0] == "v":
        acc.add(t[1])
    else:
        _ck_vars(t[1], acc)
        _ck_vars(t[2], acc)
    return acc


def _ck_sub(t, m):
    if t[0] == "v":
        return m[t[1]] if t[1] in m else t
    return ("*", _ck_sub(t[1], m), _ck_sub(t[2], m))


def _ck_get(t, pos):
    for i in pos:
        if t[0] != "*" or i not in (0, 1):
            raise ValueError("position outside the term")
        t = t[1 + i]
    return t


def _ck_put(t, pos, u):
    if not pos:
        return u
    if t[0] != "*" or pos[0] not in (0, 1):
        raise ValueError("position outside the term")
    if pos[0] == 0:
        return ("*", _ck_put(t[1], pos[1:], u), t[2])
    return ("*", t[1], _ck_put(t[2], pos[1:], u))


def _ck_firstorder(t, acc):
    if t[0] == "v":
        if t[1] not in acc:
            acc.append(t[1])
    else:
        _ck_firstorder(t[1], acc)
        _ck_firstorder(t[2], acc)
    return acc


def _ck_same_upto_renaming(a, b):
    """a, b pairs of terms; equal after renaming variables by first occurrence"""
    def ren(pair):
        order_ = _ck_firstorder(pair[1], _ck_firstorder(pair[0], []))
        m = {v: ("v", i) for i, v in enumerate(order_)}
        return (_ck_sub(pair[0], m), _ck_sub(pair[1], m))
    return ren(a) == ren(b)


def _ck_mirror(t):
    return t if t[0] == "v" else ("*", _ck_mirror(t[2]), _ck_mirror(t[1]))


def check(der: dict, law_text: str, orientation: str = "law") -> tuple:
    """Replay a derivation.  Returns (True, summary) or (False, reason).  The law is parsed from its text here;
    with orientation 'dual' the derivation must start from the mirror image of the law."""
    try:
        return _check(der, law_text, orientation)
    except (ValueError, KeyError, IndexError, TypeError, RecursionError) as ex:
        return False, f"malformed derivation: {ex!r}"


def _check(der, law_text, orientation):
    lhs, rhs = _ck_parse_law(law_text)
    if orientation == "dual":
        lhs, rhs = _ck_mirror(lhs), _ck_mirror(rhs)
    table: dict = {}
    nfir = nchain = nsteps = 0
    for row in der["eqs"]:
        i = row["id"]
        if i in table:
            return False, f"duplicate id {i}"
        L, R = _ck_term(row["l"]), _ck_term(row["r"])
        j = row["just"]
        if j["rule"] == "law":
            if not _ck_same_upto_renaming((L, R), (lhs, rhs)):
                return False, f"equation {i} is not the law"
        elif j["rule"] == "chain":
            nchain += 1
            cur = _ck_term(j["start"])
            if cur != L:
                return False, f"chain {i} does not start at its left side"
            for st in j["steps"]:
                ref, d, pos, sub = st
                if ref not in table or ref >= i:
                    return False, f"chain {i} cites {ref} (missing or not earlier)"
                A, B = table[ref]
                if d == "b":
                    A, B = B, A
                elif d != "f":
                    return False, "bad direction"
                m = {int(k): _ck_term(v) for k, v in sub}
                need = _ck_vars(A) | _ck_vars(B)
                if not need <= set(m):
                    return False, f"chain {i} step on {ref}: substitution misses a variable"
                if _ck_get(cur, pos) != _ck_sub(A, m):
                    return False, f"chain {i} step on {ref}: the subterm at {pos} is not the instance"
                cur = _ck_put(cur, pos, _ck_sub(B, m))
                nsteps += 1
            if cur != R:
                return False, f"chain {i} does not end at its right side"
        elif j["rule"] == "fir":
            nfir += 1
            par = j["parent"]
            if par not in table or par >= i:
                return False, f"fir {i}: parent missing or not earlier"
            P1, P2 = table[par]
            b = j["var"]
            if P2 == ("v", b):
                w = P1
            elif P1 == ("v", b):
                w = P2
            else:
                return False, f"fir {i}: parent has no variable side {b}"
            g, f, c = _ck_term(j["g"]), _ck_term(j["f"]), j["c"]
            if c in _ck_vars(w) or c in _ck_vars(g):
                return False, f"fir {i}: c not fresh"
            if b not in _ck_vars(g) or b in _ck_vars(f):
                return False, f"fir {i}: b must occur in g and not in f"
            if _ck_sub(f, {c: g}) != w:
                return False, f"fir {i}: f[c := g] is not the parent's side"
            if (L, R) != (_ck_sub(g, {b: f}), ("v", c)):
                return False, f"fir {i}: conclusion is not g[b := f] = c"
        else:
            return False, f"unknown rule {j['rule']}"
        table[i] = (L, R)
    fin = der["final"]
    if fin["kind"] == "collapse":
        L, R = table[fin["id"]]
        ok = (L[0] == "v" and L[1] not in _ck_vars(R)) or (R[0] == "v" and R[1] not in _ck_vars(L))
        if not ok:
            return False, "final equation does not collapse"
        return True, f"collapse via equation {fin['id']}; {nchain} chains / {nsteps} steps, {nfir} FIR"
    if fin["kind"] == "pp":
        return _ck_pp(fin, table, nchain, nsteps, nfir)
    return False, "unknown final"


def _ck_pp(fin, table, nchain, nsteps, nfir):
    def side(eid, var):
        A, B = table[eid]
        if B == ("v", var):
            return A
        if A == ("v", var):
            return B
        raise ValueError("no variable side")
    a1, b2 = fin["a1"], fin["b2"]
    w1, w2 = side(fin["e1"], a1), side(fin["e2"], b2)
    tau1, p1, c1 = _ck_term(fin["tau1"]), _ck_term(fin["p1"]), fin["c1"]
    tau2, p2, c2 = _ck_term(fin["tau2"]), _ck_term(fin["p2"]), fin["c2"]
    rho = {int(k): int(v) for k, v in fin["rho"]}
    if c1 in _ck_vars(w1) or c2 in _ck_vars(w2):
        return False, "pp: c not fresh"
    if _ck_sub(p1, {c1: tau1}) != w1 or _ck_sub(p2, {c2: tau2}) != w2:
        return False, "pp: p[c := tau] is not the equation side"
    if set(rho) != _ck_vars(tau2) or len(set(rho.values())) != len(rho):
        return False, "pp: rho is not a bijection on the variables of tau2"
    if _ck_sub(tau2, {k: ("v", v) for k, v in rho.items()}) != tau1:
        return False, "pp: tau2 renamed is not tau1"
    b1 = rho[b2]
    inv = {v: k for k, v in rho.items()}
    if a1 not in inv:
        return False, "pp: a1 not a variable of tau"
    a2 = inv[a1]
    if a1 == b1:
        return False, "pp: a and b coincide"
    if {a1, b1} & _ck_vars(p1) or {a2, b2} & _ck_vars(p2):
        return False, "pp: a or b occurs outside tau"
    return True, f"pairing collapse; {nchain} chains / {nsteps} steps, {nfir} FIR"


# ============================================================================================ Lean export


def _lt(t, names) -> str:
    if isinstance(t, int):
        return names(t)
    return f"(op {_lt(t[0], names)} {_lt(t[1], names)})"


def _vn(v) -> str:
    return f"x{v}"


def lean_file(der: dict, law, theorem="fincollapse", mathlib=False, orig=None) -> str:
    """Lean 4 source.  Core theorem: for every type M with op, the hypotheses hfin (every surjective self-map is
    injective) and, for PP, hinj (every injective self-map is surjective) and the law, all elements are equal.
    Both hypotheses hold for every finite type; with mathlib=True a wrapper discharges them from [Finite M]."""
    eqs = {}
    for row in der["eqs"]:
        eqs[row["id"]] = (from_json(row["l"]), from_json(row["r"]), row["just"])
    fin = der["final"]
    uses_hinj = fin["kind"] == "pp"
    lines = []
    if mathlib:
        lines.append("import Mathlib")
    lines.append("set_option maxRecDepth 100000")
    lines.append("set_option maxHeartbeats 0")
    l0, r0 = eqs[0][0], eqs[0][1]
    v0 = sorted(tvars(l0) | tvars(r0))
    binders0 = " ".join(_vn(v) for v in v0)
    law_stmt = f"∀ ({binders0} : M), {_lt(l0, _vn)} = {_lt(r0, _vn)}"
    hyps = ["(hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)"]
    if uses_hinj:
        hyps.append("(hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)")
    lines.append(f"theorem {theorem} (M : Type) (op : M → M → M)")
    for h in hyps:
        lines.append(f"    {h}")
    lines.append(f"    (e0 : {law_stmt}) :")
    lines.append("    ∀ ua ub : M, ua = ub := by")
    order_vars = {}
    for i in sorted(eqs):
        l, r, j = eqs[i]
        vs = sorted(tvars(l) | tvars(r))
        order_vars[i] = vs
        if j["rule"] == "law":
            continue
        stmt = f"∀ ({' '.join(_vn(v) for v in vs)} : M), {_lt(l, _vn)} = {_lt(r, _vn)}"
        if j["rule"] == "chain":
            pf = _lean_chain(j, eqs, order_vars)
            lines.append(f"  have e{i} : {stmt} := fun {' '.join(_vn(v) for v in vs)} => {pf}")
        elif j["rule"] == "fir":
            lines.append(f"  have e{i} : {stmt} := by")
            lines.append(f"    intro {' '.join(_vn(v) for v in vs)}")
            lines.append("    " + _lean_fir(i, j, eqs, order_vars))
    lines.append("  intro ua ub")
    if fin["kind"] == "collapse":
        k = fin["id"]
        l, r, _ = eqs[k]
        vs = order_vars[k]
        if is_var(r) and r not in tvars(l):
            va = " ".join("ua" for v in vs)
            vb = " ".join("ub" if v == r else "ua" for v in vs)
            lines.append(f"  exact (e{k} {va}).symm.trans (e{k} {vb})")
        else:
            va = " ".join("ua" for v in vs)
            vb = " ".join("ub" if v == l else "ua" for v in vs)
            lines.append(f"  exact (e{k} {va}).trans (e{k} {vb}).symm")
    else:
        lines += _lean_pp(fin, eqs, order_vars)
    lines.append(f"#print axioms {theorem}")
    main_thm = theorem
    if orig is not None:
        # the derivation is for the dual law D = canon(mirror(orig)); transfer through op' a b := op b a
        ol, orr = orig
        mirror = lambda t: t if is_var(t) else (mirror(t[1]), mirror(t[0]))
        ml, mr = mirror(ol), mirror(orr)
        m = {v: i for i, v in enumerate(var_list(mr, var_list(ml)))}
        D = (subst(ml, m), subst(mr, m))
        assert D == (l0, r0), "derivation is not for the dual of the given law"
        ov = sorted(tvars(ol) | tvars(orr))
        ostmt = f"∀ ({' '.join(_vn(v) for v in ov)} : M), {_lt(ol, _vn)} = {_lt(orr, _vn)}"
        lines.append("")
        lines.append(f"theorem {theorem}_law (M : Type) (op : M → M → M)")
        for h in hyps:
            lines.append(f"    {h}")
        lines.append(f"    (hL : {ostmt}) :")
        lines.append("    ∀ ua ub : M, ua = ub :=")
        hargs = "hfin" + (" hinj" if uses_hinj else "")
        lam = f"(fun ({' '.join(_vn(v) for v in v0)} : M) => hL {' '.join(_vn(m[v]) for v in ov)})"
        lines.append(f"  {theorem} M (fun a b => op b a) {hargs} {lam}")
        lines.append(f"#print axioms {theorem}_law")
        main_thm = f"{theorem}_law"
        law_stmt = ostmt
    if mathlib:
        lines.append("")
        lines.append(f"theorem {theorem}_finite (M : Type) [Finite M] (op : M → M → M) (e0 : {law_stmt}) :")
        lines.append("    ∀ ua ub : M, ua = ub :=")
        args = "(fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h)"
        if uses_hinj:
            args += " (fun f hi => Finite.injective_iff_surjective.mp (fun a1 a2 h => hi a1 a2 h))"
        lines.append(f"  {main_thm} M op {args} e0")
        lines.append(f"#print axioms {theorem}_finite")
    return "\n".join(lines) + "\n"


def _inst(i, sub, order_vars, names=_vn) -> str:
    args = " ".join(_lt(sub[v], names) for v in order_vars[i])
    return f"(e{i} {args})"


def _lean_chain(j, eqs, order_vars) -> str:
    cur = from_json(j["start"])
    parts = []
    for ref, d, pos, sub in j["steps"]:
        sub = {int(k): from_json(v) for k, v in sub}
        A, B = eqs[ref][0], eqs[ref][1]
        if d == "b":
            A, B = B, A
        a, b = subst(A, sub), subst(B, sub)
        nxt = replace(cur, tuple(pos), b)
        core = _inst(ref, sub, order_vars)
        if d == "b":
            core = f"{core}.symm"
        if pos:
            ctx = _lt(replace(cur, tuple(pos), -1), lambda v: "h" if v == -1 else _vn(v))
            pf = f"(congrArg (fun (h : M) => {ctx}) {core})"
        else:
            pf = core
        parts.append(f"({pf} : {_lt(cur, _vn)} = {_lt(nxt, _vn)})")
        cur = nxt
    out = parts[0]
    for p in parts[1:]:
        out = f"({out}.trans {p})"
    return out


def _lean_fir(i, j, eqs, order_vars) -> str:
    par = j["parent"]
    P1, P2, _ = eqs[par]
    b, g, f, c = j["var"], from_json(j["g"]), from_json(j["f"]), j["c"]
    var_side_right = P2 == b
    F = _lt(f, lambda v: "h" if v == c else _vn(v))
    G = _lt(g, lambda v: "h" if v == b else _vn(v))
    # parent instance at b := h (inside the surjectivity witness) and at b := f (the equation F(G(F c)) = F c)
    sub_h = {v: v for v in order_vars[par]}
    sub_h[b] = "H"
    inst_h = "(e%d %s)" % (par, " ".join("h" if v == b else _vn(v) for v in order_vars[par]))
    sub_f = " ".join(_lt(f, _vn) if v == b else _vn(v) for v in order_vars[par])
    inst_f = f"(e{par} {sub_f})"
    surj = inst_h if var_side_right else f"{inst_h}.symm"
    eqf = inst_f if var_side_right else f"{inst_f}.symm"
    gf = _lt(subst(g, {b: f}), _vn)
    return (f"exact hfin (fun (h : M) => {F}) (fun (h : M) => ⟨{G}, {surj}⟩) {gf} {_vn(c)} {eqf}")


def _lean_pp(fin, eqs, order_vars) -> list:
    e1, a1, tau1, p1, c1 = fin["e1"], fin["a1"], from_json(fin["tau1"]), from_json(fin["p1"]), fin["c1"]
    e2, b2, tau2, p2, c2 = fin["e2"], fin["b2"], from_json(fin["tau2"]), from_json(fin["p2"]), fin["c2"]
    rho = {int(k): int(v) for k, v in fin["rho"]}
    inv = {v: k for k, v in rho.items()}
    a2 = inv[a1]
    L1, R1, _ = eqs[e1]
    L2, R2, _ = eqs[e2]
    o1 = R1 == a1          # stored as (w, a): instances need .symm to read a = w
    o2 = R2 == b2

    def nm(m):
        return lambda v: m.get(v, "ua")

    def inst(e, mp, flip):
        args = " ".join(mp.get(v, "ua") for v in order_vars[e])
        s = f"(e{e} {args})"
        return f"{s}.symm" if flip else s
    T1 = _lt(tau1, nm({a1: "k"}))
    P1 = _lt(p1, nm({c1: "k"}))
    Q2 = _lt(p2, nm({c2: "k"}))
    TUV = _lt(tau2, nm({a2: "ua", b2: "ub"}))
    out = []
    out.append(f"  have hF : ∀ (m1 m2 : M), (fun (k : M) => {T1}) m1 = (fun (k : M) => {T1}) m2 → m1 = m2 := "
               f"fun m1 m2 h => (({inst(e1, {a1: 'm1'}, o1)}).trans "
               f"(congrArg (fun (k : M) => {P1}) h)).trans ({inst(e1, {a1: 'm2'}, o1)}).symm")
    out.append(f"  obtain ⟨m1, hm⟩ := hinj (fun (k : M) => {T1}) hF {TUV}")
    out.append(f"  exact (({inst(e2, {a2: 'm1', b2: 'ua'}, o2)}).trans "
               f"(congrArg (fun (k : M) => {Q2}) hm)).trans ({inst(e2, {a2: 'ua', b2: 'ub'}, o2)}).symm")
    return out


LEAN_CORE = [r"C:\Users\dimen\.elan\bin\lean.exe", "+leanprover/lean4:v4.35.0"]
MATHLIB_DIR = r"C:\Users\dimen\mdtools\lean\MDProofs"


def lean_compile(path: Path, mathlib=False, timeout=900) -> dict:
    t0 = time.time()
    if mathlib:
        cmd = ["lake", "env", "lean", str(Path(path).resolve())]
        cwd = MATHLIB_DIR
    else:
        cmd = LEAN_CORE + [str(Path(path).resolve())]
        cwd = None
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, cwd=cwd, encoding="utf-8",
                           errors="replace")
        out = (p.stdout or "") + (p.stderr or "")
        rc = p.returncode
    except subprocess.TimeoutExpired:
        out, rc = "timeout", -1
    src = Path(path).read_text(encoding="utf-8")
    bad_tokens = [w for w in ("sorry", "admit", "native_decide") if re.search(r"\b" + w + r"\b", src)]
    axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
    no_axioms = "does not depend on any axioms" in out
    ax_ok = (no_axioms or all(set(a.replace(" ", "").split(",")) <= {"propext", "Classical.choice", "Quot.sound"}
                              for a in axioms))
    ok = rc == 0 and "error" not in out.lower() and not bad_tokens and ax_ok
    return {"ok": ok, "rc": rc, "secs": round(time.time() - t0, 1), "axioms": axioms or (["none"] if no_axioms else []),
            "bad_tokens": bad_tokens, "sha256": hashlib.sha256(Path(path).read_bytes()).hexdigest(),
            "output": out.strip()[-600:]}


# ============================================================================================ data sets


def _alps_rows():
    return json.loads((LAB / "runs8" / "alps_status.json").read_text(encoding="utf-8"))["rows"]


def build_devsets() -> dict:
    """Non-target development sets (A1): ALPS laws whose duality class is not on the frozen open list, not an ALPS
    OPEN or AUSTIN_PROVEN class, not a firewall class; one law per class; plus KNOWN_AUSTIN_10."""
    from p8.common import firewall_keys, sha_file
    from protected.phase5 import record5
    rows = _alps_rows()
    bad = set(firewall_keys())
    for r in rows:
        if r["status"] in ("OPEN", "AUSTIN_PROVEN"):
            bad.add(class_key_of(parse(r["law"])))
    for f in ("open_all.json", "hard_all.json"):
        for t in json.loads((LAB / "runs8" / "sets" / f).read_text(encoding="utf-8"))["laws"].values():
            bad.add(class_key_of(parse(t)))
    sets: dict = {}
    seen = set()
    for r in rows:
        st = r["status"]
        if st not in ("TRIVIAL", "HAS_FINITE_MODEL", "NO_FINITE_MODEL", "SATISFIABLE_ONLY"):
            continue
        law = parse(r["law"])
        k = class_key_of(law)
        if k in bad or k in seen:
            continue
        seen.add(k)
        sets.setdefault(st, []).append({"law": r["law"].replace("\u25c7", "*"), "key": k,
                                        "held_out": held_out(law)})
    for st in sets:
        sets[st].sort(key=lambda d: hashlib.sha1(d["key"].encode()).hexdigest())
    ka = []
    for num, txt in record5.KNOWN_AUSTIN_10.items():
        law = parse(txt)
        ka.append({"law": txt, "key": class_key_of(law), "held_out": held_out(law), "etp": num})
    sets["KNOWN_AUSTIN_10"] = ka
    return {"written": time.strftime("%Y-%m-%d %H:%M:%S"),
            "inputs": {"alps_status.json": sha_file(LAB / "runs8" / "alps_status.json")},
            "counts": {k: len(v) for k, v in sets.items()},
            "held_out_counts": {k: sum(d["held_out"] for d in v) for k, v in sets.items()},
            "sets": sets}


def target_laws() -> list:
    """The 11 ALPS-OPEN laws with checker-accepted clause models: accepted rows of runs8/clause/open_probe.jsonl
    plus O1593 from runs8/clause/r10_s0_vet.jsonl.  Read only when the settings are frozen (A1)."""
    out = []
    for line in (LAB / "runs8" / "clause" / "open_probe.jsonl").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        if r.get("accepted"):
            out.append({"id": r["id"], "law": r["law"]})
    for line in (LAB / "runs8" / "clause" / "r10_s0_vet.jsonl").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        if r["id"].endswith("O1593"):
            out.append({"id": r["id"], "law": r["law"]})
    return out


# ============================================================================================ runners


def run_one(text: str, secs: float, both=True, lean_dir=None, tag=None, **kw) -> dict:
    law = parse(text)
    t0 = time.time()
    res = prove(law, secs=secs, both=both, **kw)
    row = {"law": text, "status": res["status"], "orientation": res["orientation"], "secs": res["secs"],
           "active": res["active"], "fir": res["fir"], "can": res["can"], "picks": res.get("picks"),
           "other_side": res.get("dual_side") or res.get("law_side")}
    if res["status"] == "PROVED":
        der = res["derivation"]
        ok, why = check(der, text, res["orientation"])
        row["checked"] = ok
        row["check"] = why
        row["n_eqs"] = len(der["eqs"])
        row["final_kind"] = der["final"]["kind"]
        row["derivation"] = der
        if lean_dir is not None and ok:
            lean_dir = Path(lean_dir)
            lean_dir.mkdir(parents=True, exist_ok=True)
            name = tag or hashlib.sha1(text.encode()).hexdigest()[:12]
            lf = lean_dir / f"{name}.lean"
            if res["orientation"] == "dual":
                src = lean_file(der, dual_law(law), orig=law)
            else:
                src = lean_file(der, law)
            lf.write_text(src, encoding="utf-8")
            row["lean"] = {"file": str(lf.relative_to(LAB)), **lean_compile(lf)}
    row["wall"] = round(time.time() - t0, 2)
    return row


CONFIGS = {
    "v1": dict(firi=False, max_size=41, max_weight=64),   # the first version: no FIR on instances, fixed limits
    "v4": dict(),                                        # defaults: lazy FIR on instances, limits scaled
    "v4_nofiri": dict(firi=False),                       # ablation: scaled limits only
    "v6a": dict(firi_every=10 ** 9),                     # FIR on instances only when the passive set is empty
    "v6b": dict(firi_bonus=-10),                         # FIR on instances every 40 selections, low priority
    "v7a": dict(firi_every=10 ** 9, pp_unify=True),      # v6a + T4 up to instances (unification)
    "v7_1": dict(firi=False, max_size=41, max_weight=64, pp_unify=True),   # v1 + T4 up to instances
}


NICE = False   # 2026-11-20 13:32: at BELOW_NORMAL priority a benchmark got 1.2 CPU-s in 160 wall-s (machine at
#                100 % with ~60 normal-priority python processes of the swarm); runs use normal priority now


def bench(name: str, secs: float, out: Path, lo=0, hi=None, lean=False, both=True, picks=None, config="v4"):
    from p8.common import on_ac, low_priority
    if NICE:
        low_priority()
    ds = json.loads((OUT / "devsets.json").read_text(encoding="utf-8"))
    if name.endswith(".json"):          # a stored list of development laws (selected by a script from stored rows)
        sel = json.loads((LAB / name).read_text(encoding="utf-8"))
        allowed = {d["law"]: d for k in ("TRIVIAL", "HAS_FINITE_MODEL", "NO_FINITE_MODEL", "KNOWN_AUSTIN_10")
                   for d in ds["sets"][k]}
        items = [allowed[t] for t in sel["laws"] if t in allowed][lo:hi]   # only development laws pass
        name = Path(name).stem
    else:
        items = ds["sets"][name][lo:hi]
    done = set()
    if out.exists():
        for line in out.read_text(encoding="utf-8").splitlines():
            if line.strip():
                done.add(json.loads(line)["law"])
    with open(out, "a", encoding="utf-8") as fh:
        for k, d in enumerate(items):
            if d["law"] in done:
                continue
            if not on_ac():
                print("on battery: stopping", flush=True)
                return
            row = run_one(d["law"], secs, both=both,
                          lean_dir=(OUT / "lean" / Path(out).stem) if lean else None, tag=f"{name}_{lo + k}",
                          max_picks=picks, **CONFIGS[config])
            row.update({"set": name, "idx": lo + k, "held_out": d["held_out"], "version": VERSION,
                        "settings": {"cpu_secs": secs, "both": both, "picks_per_side": picks, "config": config}})
            fh.write(json.dumps(row) + "\n")
            fh.flush()
            print(f"{lo + k} {row['status']} {row.get('checked', '')} {row['secs']} {d['law']}", flush=True)


FROZEN = None   # set by freeze(); the target run refuses to start without it


def run_targets(out: Path, settings_file: Path):
    """The frozen run (A1): settings read from settings_file (written before the run, sha256 recorded), the 11
    ALPS-OPEN clause-model laws read only here.  Per law: the root-level facts, the prover on the law and on its dual
    with the frozen budget, the independent check, core Lean and (if proved) the Mathlib wrapper.  Resumable."""
    from p8.common import on_ac, low_priority, sha_file
    if NICE:
        low_priority()
    settings_file = Path(settings_file).resolve()
    out = Path(out).resolve()
    st = json.loads(settings_file.read_text(encoding="utf-8"))
    prov = {"settings_file": str(settings_file), "settings_sha256": sha_file(settings_file),
            "fintheory_sha256": sha_file(Path(__file__)), "version": VERSION,
            "open_probe_sha256": sha_file(LAB / "runs8" / "clause" / "open_probe.jsonl"),
            "r10_vet_sha256": sha_file(LAB / "runs8" / "clause" / "r10_s0_vet.jsonl")}
    if st.get("fintheory_sha256") and st["fintheory_sha256"] != prov["fintheory_sha256"]:
        raise SystemExit("fintheory.py changed after the settings were frozen")
    done = set()
    if out.exists():
        for line in out.read_text(encoding="utf-8").splitlines():
            if line.strip():
                done.add(json.loads(line)["id"])
    tl = target_laws()
    with open(out, "a", encoding="utf-8") as fh:
        for t in tl:
            if t["id"] in done:
                continue
            if not on_ac():
                print("on battery: stopping", flush=True)
                return
            law = parse(t["law"])
            started = time.strftime("%Y-%m-%d %H:%M:%S")
            fl = facts(law)
            kw = dict(st["prover"])
            res = prove(law, secs=st["secs_total"], both=True, **kw)
            row = {"id": t["id"], "law": t["law"], "started": started, "provenance": prov, "facts": fl,
                   "status": res["status"], "orientation": res["orientation"], "secs": res["secs"],
                   "picks": res.get("picks"), "active": res["active"], "fir": res["fir"], "can": res["can"],
                   "other_side": res.get("dual_side") or res.get("law_side"), "shape": shape(law)}
            if res["status"] == "PROVED":
                der = res["derivation"]
                ok, why = check(der, t["law"], res["orientation"])
                row.update({"checked": ok, "check": why, "derivation": der, "final_kind": der["final"]["kind"]})
                ld = OUT / "lean" / "targets"
                ld.mkdir(parents=True, exist_ok=True)
                name = t["id"].replace(":", "_")
                if res["orientation"] == "dual":
                    core = lean_file(der, dual_law(law), orig=law)
                    ml = lean_file(der, dual_law(law), orig=law, mathlib=True, theorem="fc_" + name)
                else:
                    core = lean_file(der, law)
                    ml = lean_file(der, law, mathlib=True, theorem="fc_" + name)
                (ld / f"{name}.lean").write_text(core, encoding="utf-8")
                (ld / f"{name}_mathlib.lean").write_text(ml, encoding="utf-8")
                row["lean_core"] = lean_compile(ld / f"{name}.lean")
                row["lean_mathlib"] = lean_compile(ld / f"{name}_mathlib.lean", mathlib=True, timeout=1800)
            row["finished"] = time.strftime("%Y-%m-%d %H:%M:%S")
            fh.write(json.dumps(row) + "\n")
            fh.flush()
            print(row["id"], row["status"], row.get("checked"), row["secs"], flush=True)


def shape_stats() -> dict:
    """Shape statistics (general machinery, A1): the hard tier (runs8/sets/hard_all.json), the ALPS-OPEN classes
    (runs8/sets/open_all.json) and the development sets.  Counts only; no target is examined individually."""
    from collections import Counter
    from p8.common import sha_file
    sets = {}
    for name, f in (("hard_all", "hard_all.json"), ("open_all", "open_all.json")):
        p = LAB / "runs8" / "sets" / f
        sets[name] = (list(json.loads(p.read_text(encoding="utf-8"))["laws"].values()), sha_file(p))
    ds = json.loads((OUT / "devsets.json").read_text(encoding="utf-8"))
    for k in ("TRIVIAL", "HAS_FINITE_MODEL", "NO_FINITE_MODEL", "KNOWN_AUSTIN_10"):
        sets["dev_" + k] = ([d["law"] for d in ds["sets"][k]], sha_file(OUT / "devsets.json"))
    out = {"written": time.strftime("%Y-%m-%d %H:%M:%S"), "sets": {}}
    for name, (laws, sha) in sets.items():
        cnt = {f: Counter() for f in ("root", "root_sided", "nx", "depth_lca", "first_param", "fir_any>0",
                                       "fir_repeat>0", "ops", "nvars", "root_children", "B_with_fir")}
        for text in laws:
            d = shape(parse(text))
            cnt["root"][d["root"]] += 1
            cnt["root_sided"]["one child" if d["root"] in ("L", "R") else d["root"]] += 1
            cnt["nx"][d["nx"]] += 1
            cnt["depth_lca"][d["depth_lca"]] += 1
            cnt["first_param"][d.get("first_param", "-")] += 1
            cnt["fir_any>0"][d.get("fir_any", 0) > 0] += 1
            cnt["fir_repeat>0"][d.get("fir_repeat", 0) > 0] += 1
            cnt["ops"][d["ops"]] += 1
            cnt["nvars"][d["nvars"]] += 1
            cnt["root_children"][d.get("root_children", "-")] += 1
            if d["root"] == "B":
                cnt["B_with_fir"][d.get("fir_any", 0) > 0] += 1
        out["sets"][name] = {"n": len(laws), "input_sha256": sha,
                             "counts": {f: {str(k): v for k, v in sorted(c.items(), key=lambda kv: str(kv[0]))}
                                        for f, c in cnt.items()}}
    return out


def train_rows(paths) -> list:
    """Certified training rows for a proposer (A3): from stored benchmark rows whose derivation the independent
    checker accepted, on NON-held-out development laws only, the T1 facts and the variable-side lemmas that the
    final derivation uses, in derivation order.  A proposer trained on them proposes lemma_hints / inst_hints;
    fintheory accepts a proposal only through its own derivation."""
    out = []
    for p in paths:
        for line in Path(p).read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("status") != "PROVED" or not r.get("checked") or r.get("held_out"):
                continue
            law = parse(r["law"])
            if held_out(law):
                continue
            der = r["derivation"]
            lemmas, firs = [], []
            for e in der["eqs"]:
                l, rr = from_json(e["l"]), from_json(e["r"])
                if e["just"]["rule"] == "fir":
                    firs.append(show_eq(l, rr))
                elif e["just"]["rule"] == "chain" and (is_var(l) or is_var(rr)):
                    lemmas.append(show_eq(l, rr))
            out.append({"law": r["law"], "orientation": r["orientation"], "final": der["final"]["kind"],
                        "fir_facts": firs, "var_side_lemmas": lemmas, "source": Path(p).name,
                        "version": r.get("version")})
    return out


def md_targets(path) -> str:
    """Markdown summary of the stored frozen target run: shape, root-level facts, prover outcome per law."""
    rows = [json.loads(l) for l in Path(path).read_text(encoding="utf-8").splitlines() if l.strip()]
    out = ["| id | law | root | depth | x occurs | T5/T1 bijections | T2 independence | T6 | repeated-subterm T1 | "
           "outcome | CPU-s (law/dual) | selections (law/dual) | FIR facts | checker | Lean core | Lean Mathlib |",
           "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        kinds: dict = {}
        for f in r["facts"]:
            kinds[f["kind"]] = kinds.get(f["kind"], 0) + 1
        t6 = [f["fact"] for f in r["facts"] if f["kind"].startswith("T6")]
        sh = r["shape"]
        other = r.get("other_side") or {}
        if r["orientation"] == "law":
            cpu = f"{r['secs']} / {other.get('secs', '-')}"
            sel = f"{r.get('picks')} / {other.get('picks', '-')}"
        else:
            cpu = f"{other.get('secs', '-')} / {r['secs']}"
            sel = f"{other.get('picks', '-')} / {r.get('picks')}"
        out.append(
            f"| {r['id'].split(':')[-1]} | `{r['law']}` | {sh['root']} | {sh['depth_lca']} | {sh['nx']} | "
            f"{kinds.get('T5/T1 bijection', 0)} | {kinds.get('T2 independence', 0)} | "
            f"{'yes' if any('every' in s for s in t6) else ('partial' if t6 else 'no')} | "
            f"{kinds.get('T1 repeated subterm', 0)} | {r['status']} ({r['orientation'] if r['status'] == 'PROVED' else 'both sides'}) | "
            f"{cpu} | {sel} | {r['fir']} | {r.get('checked', '-')} | "
            f"{r.get('lean_core', {}).get('ok', '-')} | {r.get('lean_mathlib', {}).get('ok', '-')} |")
    return "\n".join(out)


def md_table(paths) -> str:
    """Markdown table of stored benchmark rows (A7: every reported number comes from a stored file)."""
    rows = []
    for p in paths:
        for line in Path(p).read_text(encoding="utf-8").splitlines():
            if line.strip():
                r = json.loads(line)
                r["_file"] = Path(p).name
                rows.append(r)
    groups: dict = {}
    for r in rows:
        k = (r["_file"], r.get("set", "?"), "held out" if r.get("held_out") else "dev")
        groups.setdefault(k, []).append(r)
    out = ["| file | set | split | laws | proved | checker OK | PP finals | dual side | Lean core OK | "
           "median CPU-s (proved) | statuses of the rest |", "|---|---|---|---|---|---|---|---|---|---|---|"]
    for (f, s, sp), rs in sorted(groups.items()):
        pr = [r for r in rs if r["status"] == "PROVED"]
        ok = sum(bool(r.get("checked")) for r in pr)
        pp = sum(r.get("final_kind") == "pp" for r in pr)
        du = sum(r.get("orientation") == "dual" for r in pr)
        lean = sum(bool(r.get("lean", {}).get("ok")) for r in pr)
        has_lean = any("lean" in r for r in pr)
        secs = sorted(r["secs"] for r in pr)
        med = secs[len(secs) // 2] if secs else "-"
        rest: dict = {}
        for r in rs:
            if r["status"] != "PROVED":
                rest[r["status"]] = rest.get(r["status"], 0) + 1
        out.append(f"| {f} | {s} | {sp} | {len(rs)} | {len(pr)} | {ok} | {pp} | {du} | "
                   f"{lean if has_lean else '-'} | {med} | {', '.join(f'{k} {v}' for k, v in sorted(rest.items()))} |")
    return "\n".join(out)


def table(paths) -> dict:
    rows = []
    for p in paths:
        for line in Path(p).read_text(encoding="utf-8").splitlines():
            if line.strip():
                rows.append(json.loads(line))
    out: dict = {}
    for r in rows:
        k = (r.get("set", "?"), "held_out" if r.get("held_out") else "dev")
        d = out.setdefault(k, {"n": 0, "proved": 0, "checked": 0, "check_failed": 0, "lean_ok": 0, "pp": 0})
        d["n"] += 1
        if r["status"] == "PROVED":
            d["proved"] += 1
            d["checked"] += bool(r.get("checked"))
            d["check_failed"] += not r.get("checked")
            d["pp"] += r.get("final_kind") == "pp"
            d["lean_ok"] += bool(r.get("lean", {}).get("ok"))
    return {f"{a}/{b}": v for (a, b), v in sorted(out.items())}


# ============================================================================================ self test


def selftest():
    # 1. a trivial law: x = y*(x*z)?  (pure equational + FIR)
    cases = ["x = y*(x*z)", "x = (y*x)*z", "x = y*(y*(x*z))"]
    for c in cases:
        r = run_one(c, 5.0)
        print(c, r["status"], r.get("checked"), r.get("check"), r["secs"])
    # 2. a law with a nontrivial finite model must not be proved: x = y*(x*y)?  left zero etc.
    for c in ["x = x*x", "x = (x*y)*y", "x = y*(y*x)", "x = (y*y)*x", "x = x*(y*x)"]:
        r = run_one(c, 3.0)
        print("negative", c, r["status"], r.get("checked"))
        assert r["status"] != "PROVED", c
    # 3. the checker rejects a tampered derivation
    r = run_one("x = y*(x*z)", 5.0)
    if r["status"] == "PROVED":
        der = json.loads(json.dumps(r["derivation"]))
        for row in der["eqs"]:
            if row["just"]["rule"] == "chain" and row["just"]["steps"]:
                row["just"]["steps"][0][2] = row["just"]["steps"][0][2] + [0]
                break
        ok, why = check(der, "x = y*(x*z)")
        print("tampered:", ok, why)
        assert not ok
    print("selftest done")


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("--law")
    ap.add_argument("--secs", type=float, default=10.0)
    ap.add_argument("--out")
    ap.add_argument("--inp", nargs="*")
    ap.add_argument("--set")
    ap.add_argument("--lo", type=int, default=0)
    ap.add_argument("--hi", type=int, default=None)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--one-side", action="store_true")
    ap.add_argument("--sat", type=float, default=0.0)
    ap.add_argument("--settings")
    ap.add_argument("--picks", type=int, default=None)
    ap.add_argument("--config", default="v4")
    ap.add_argument("--spec")
    ap.add_argument("--tag", default="x")
    a = ap.parse_args(argv)
    OUT.mkdir(parents=True, exist_ok=True)
    if a.cmd == "selftest":
        selftest()
    elif a.cmd == "facts":
        for f in facts(parse(a.law), saturate_secs=a.sat):
            print(json.dumps(f, ensure_ascii=False))
    elif a.cmd == "prove":
        row = run_one(a.law, a.secs, both=not a.one_side, lean_dir=(OUT / "lean" / "adhoc") if a.lean else None,
                      max_picks=a.picks)
        der = row.pop("derivation", None)
        print(json.dumps(row, indent=1, ensure_ascii=False))
        if a.out and der is not None:
            Path(a.out).write_text(json.dumps({"row": row, "derivation": der}), encoding="utf-8")
    elif a.cmd == "devsets":
        ds = build_devsets()
        Path(a.out).write_text(json.dumps(ds, indent=0), encoding="utf-8")
        print(json.dumps(ds["counts"]), json.dumps(ds["held_out_counts"]))
    elif a.cmd == "bench":
        bench(a.set, a.secs, Path(a.out), a.lo, a.hi, lean=a.lean, both=not a.one_side, picks=a.picks,
              config=a.config)
    elif a.cmd == "table":
        print(json.dumps(table(a.inp), indent=1))
    elif a.cmd == "mdtable":
        print(md_table(a.inp))
    elif a.cmd == "mdtargets":
        print(md_targets(a.inp[0]))
    elif a.cmd == "trainrows":
        rows = train_rows(a.inp)
        Path(a.out).write_text("\n".join(json.dumps(r) for r in rows) + "\n", encoding="utf-8")
        print(len(rows), "rows")
    elif a.cmd == "benchmany":
        # several sets in ONE process, so the module is imported once (edits on disk cannot change a running
        # chain).  --spec "SET:cpu_secs[:lean][:hi=N],SET:..."; outputs runs8/swarm/A4/dev_<tag>_<set>.jsonl
        for part in a.spec.split(","):
            f = part.split(":")
            name, secs = f[0], float(f[1])
            lean = "lean" in f[2:]
            hi = None
            for x in f[2:]:
                if x.startswith("hi="):
                    hi = int(x[3:])
            stem = Path(name).stem if name.endswith(".json") else name.lower()
            bench(name, secs, OUT / f"dev_{a.tag}_{stem}.jsonl", 0, hi, lean=lean, both=not a.one_side,
                  picks=a.picks, config=a.config)
    elif a.cmd == "freeze":
        from p8.common import sha_file
        st = {"written": time.strftime("%Y-%m-%d %H:%M:%S"), "config": a.config, "prover": CONFIGS[a.config],
              "secs_total": a.secs, "both_orientations": True, "version": VERSION,
              "fintheory_sha256": sha_file(Path(__file__)),
              "note": "frozen before the target run (A1); run_targets refuses if p8/fintheory.py changes"}
        Path(a.out).write_text(json.dumps(st, indent=1), encoding="utf-8")
        print(json.dumps(st, indent=1))
    elif a.cmd == "targets":
        run_targets(Path(a.out), Path(a.settings))
    elif a.cmd == "shapes":
        st = shape_stats()
        Path(a.out).write_text(json.dumps(st, indent=1), encoding="utf-8")
        for name, d in st["sets"].items():
            c = d["counts"]
            print(name, d["n"], "root:", c["root"], "depth_lca:", c["depth_lca"], "nx:", c["nx"],
                  "fir_any>0:", c["fir_any>0"], "B_with_fir:", c["B_with_fir"])
    else:
        raise SystemExit(f"unknown command {a.cmd}")


if __name__ == "__main__":
    main()
    # skip interpreter teardown: freeing the large memo caches kept a finished benchmark process alive for
    # minutes (2026-11-20 13:22); every output file is closed by its `with` block before this point
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
