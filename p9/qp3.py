"""p9.qp3: version 3 of p9.qprover.  Same calculus and certificates; the finite inverse rule is applied more widely.

What changed against version 1 (2026-12-01), and why.  Version 1 used FIR only when all occurrences of the variable b
lie below ONE position of the other side w.  The rule itself asks for less: w = f[c := g] with b in g and not in f,
and c may occur SEVERAL times in f.  So g may be a subterm that occurs repeatedly in w.  Version 3 tries every
subterm g of w that contains b, replacing all its occurrences.  And because a repeated subterm is exactly what a
unifier produces, FIR is also applied to the instances of a line under (a) the most general unifiers of two of its
b-containing subterms and (b) the identification of two of its variables.  (A4's prover has (a) as "unifier hints":
they are what proved O0456, O0673, O0915 and O1021 on 2026-11-30, which version 1 does not re-prove.)
The certificate format needs no change: a FIR line already names f and g, and the checkers test f[c := g] = w.

p9.qprover: finite collapse of a magma law, by completion in a signature extended with NAMED INVERSES.

Why (2026-12-01).  For 323 of the 441 ALPS-OPEN classes that have an infinite model and no finite-side result, the
lab's theory (A4, T6) already shows that translations are bijections in every finite model, but the inverse is only
available as a term of about ten symbols, and the prover of p8.fintheory, which works in the pure magma signature,
runs into its term-size limits (203 EXHAUSTED, 213 TIMEOUT).  Here an inverse gets a NAME.

The calculus (every line holds in every FINITE model of the law, in the model expanded by the defined operations):
  law     the law
  def     h(x1, .., xk) = t   for a fresh symbol h and a term t whose variables are exactly x1, .., xk
          (a definition; conservative, so nothing about the magma is assumed)
  chain   a consequence of earlier lines by equational logic (a list of positional rewrite steps)
  fir     the finite inverse rule: from  b = f[c := g]  (b a variable in g, not in f; c fresh) conclude  g[b := f] = c
Success: a line  v = w  with v a variable that does not occur in w.

The search is UNTRUSTED.  Every proof it finds is EXPANDED (each defined symbol replaced by its defining term, each
step on a folded term turned into the corresponding steps on the expanded term) into the certificate format of
p8.fintheory: law / chain / fir in the pure magma signature.  That certificate is then checked by
p8.fintheory.check (A4) and by p9.fincheck.check (independent, congruence closure), and p8.fintheory.lean_file
writes its Lean file.  Only a certificate that both checkers accept counts.

Search: given-clause unfailing completion with a Knuth-Bendix order (all weights 1, defined symbols below '*'),
ordered rewriting, critical pairs, FIR on every line that has a variable side, and a definition whenever FIR shows
that a small polynomial is a bijection whose inverse term is large.

  python -m p9.qprover one "<law>" [--secs 20]
  python -m p9.qprover dev   --out runs9/qprover/dev.jsonl [--secs 6] [--n 150]
  python -m p9.qprover run   --laws <file.json> --out <file.jsonl> [--secs 30] [--sets C,...]
  python -m p9.qprover table --out <file.jsonl>
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.  Symbolic; no model, no learning.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import heapq
import json
import os
import sys
import time
from functools import lru_cache
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.setrecursionlimit(20000)
MUL = "*"
VERSION = "qprover-3"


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


# ======================================================================================================== terms
# variable: int >= 0.   application: tuple (symbol, arg1, .., argn).   magma product: ("*", l, r)
@lru_cache(maxsize=1 << 18)
def size(t) -> int:
    if isinstance(t, int):
        return 1
    s = 1
    for a in t[1:]:
        s += size(a)
    return s


@lru_cache(maxsize=1 << 18)
def vcount(t) -> tuple:
    if isinstance(t, int):
        return ((t, 1),)
    d = {}
    for a in t[1:]:
        for v, n in vcount(a):
            d[v] = d.get(v, 0) + n
    return tuple(sorted(d.items()))


@lru_cache(maxsize=1 << 18)
def tvars(t) -> frozenset:
    return frozenset(v for v, _ in vcount(t))


def subst(t, s):
    if isinstance(t, int):
        return s.get(t, t)
    new = None
    for i in range(1, len(t)):
        a = t[i]
        b = subst(a, s)
        if b is not a:
            if new is None:
                new = list(t)
            new[i] = b
    return t if new is None else tuple(new)


def get(t, pos):
    for p in pos:
        t = t[p + 1]
    return t


def put(t, pos, u):
    if not pos:
        return u
    i = pos[0] + 1
    return t[:i] + (put(t[i], pos[1:], u),) + t[i + 1:]


def positions(t, path=()):
    """Non-variable positions."""
    if isinstance(t, int):
        return
    yield path
    for i in range(1, len(t)):
        yield from positions(t[i], path + (i - 1,))


def var_positions(t, v, path=()):
    if isinstance(t, int):
        if t == v:
            yield path
        return
    for i in range(1, len(t)):
        yield from var_positions(t[i], v, path + (i - 1,))


def match(p, t, s) -> bool:
    if isinstance(p, int):
        b = s.get(p)
        if b is None:
            s[p] = t
            return True
        return b == t
    if isinstance(t, int) or p[0] != t[0] or len(p) != len(t):
        return False
    for i in range(1, len(p)):
        if not match(p[i], t[i], s):
            return False
    return True


def walk(t, s):
    while isinstance(t, int) and t in s:
        t = s[t]
    return t


def occurs(v, t, s) -> bool:
    t = walk(t, s)
    if isinstance(t, int):
        return t == v
    for a in t[1:]:
        if occurs(v, a, s):
            return True
    return False


def unify(a, b, s) -> bool:
    a, b = walk(a, s), walk(b, s)
    if isinstance(a, int):
        if isinstance(b, int) and a == b:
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
    for i in range(1, len(a)):
        if not unify(a[i], b[i], s):
            return False
    return True


def resolve(t, s):
    t = walk(t, s)
    if isinstance(t, int):
        return t
    return (t[0],) + tuple(resolve(a, s) for a in t[1:])


def shift(t, k):
    if isinstance(t, int):
        return t + k
    return (t[0],) + tuple(shift(a, k) for a in t[1:])


def max_var(t) -> int:
    vc = vcount(t)
    return vc[-1][0] if vc else -1


def from_magma(t):
    """fintheory term (int or 2-tuple/list) -> term of this module."""
    if isinstance(t, int):
        return t
    return (MUL, from_magma(t[0]), from_magma(t[1]))


def to_magma(t):
    """Pure magma term of this module -> nested lists (the JSON form of a fintheory term)."""
    if isinstance(t, int):
        return t
    if t[0] != MUL:
        raise ValueError("not a pure magma term")
    return [to_magma(t[1]), to_magma(t[2])]


def _replace_all(t, g, c):
    """t with every occurrence of the subterm g replaced by the variable c."""
    if t == g:
        return c
    if isinstance(t, int):
        return t
    return (t[0],) + tuple(_replace_all(a, g, c) for a in t[1:])


def to_json(t):
    return t if isinstance(t, int) else [t[0]] + [to_json(a) for a in t[1:]]


def _symbols(t, acc=None):
    acc = set() if acc is None else acc
    stack = [t]
    while stack:
        u = stack.pop()
        if not isinstance(u, int):
            acc.add(u[0])
            stack.extend(u[1:])
    return acc


def show(t, names="xyzwuvabcdefghijklmnopqrst", top=True):
    if isinstance(t, int):
        return names[t] if t < len(names) else f"v{t}"
    if t[0] == MUL:
        s = show(t[1], names, False) + "*" + show(t[2], names, False)
        return s if top else "(" + s + ")"
    return t[0] + "(" + ", ".join(show(a, names) for a in t[1:]) + ")"


# ===================================================================================================== ordering
class Order:
    """Knuth-Bendix order, every symbol and variable of weight 1; precedence '*' > d1 > d2 > ..."""

    def __init__(self):
        self.prec = {MUL: 10 ** 6}

    def add(self, sym):
        self.prec[sym] = 10 ** 6 - len(self.prec)

    def gt(self, s, t) -> bool:
        if isinstance(s, int) or s == t:
            return False
        cs = dict(vcount(s))
        for v, n in vcount(t):
            if cs.get(v, 0) < n:
                return False
        ws, wt = size(s), size(t)
        if ws != wt:
            return ws > wt
        if isinstance(t, int):
            return False
        ps, pt = self.prec[s[0]], self.prec[t[0]]
        if ps != pt:
            return ps > pt
        for a, b in zip(s[1:], t[1:]):
            if a != b:
                return self.gt(a, b)
        return False


def canon(l, r, extra=()):
    """Rename the variables of (l, r) to 0, 1, .. in order of first occurrence; returns (l', r', renaming)."""
    ren = {}

    def go(t):
        if isinstance(t, int):
            if t not in ren:
                ren[t] = len(ren)
            return ren[t]
        return (t[0],) + tuple(go(a) for a in t[1:])
    l2, r2 = go(l), go(r)
    for t in extra:
        go(t)
    return l2, r2, ren


# ======================================================================================================= prover
class Eq:
    __slots__ = ("id", "l", "r", "just", "ori", "active")

    def __init__(self, i, l, r, just, ori):
        self.id, self.l, self.r, self.just, self.ori, self.active = i, l, r, just, ori, False


class Found(Exception):
    def __init__(self, eid):
        self.eid = eid


class Prover:
    def __init__(self, law, secs=20.0, max_size=None, max_defs=10, def_gain=3, max_f=7, max_active=4000,
                 fir_size=None, back=True, hints=16, hint_size=None, probe=True):
        """law: fintheory law (x, t) with x an int and t a magma term of 2-tuples."""
        self.x, self.t = law[0], from_magma(law[1])
        self.law_size = size(self.t) + 1
        self.max_size = max_size or max(2 * self.law_size + 6, 40)
        self.fir_size = fir_size or 3 * self.max_size
        self.secs, self.max_defs, self.def_gain, self.max_f, self.max_active, self.back = secs, max_defs, def_gain, max_f, max_active, back
        self.order = Order()
        self.eqs = {}                    # id -> Eq (everything ever created)
        self.active = []                 # ids
        self.passive = []                # heap of (priority, counter, id)
        self.counter = 0
        self.seen = set()
        self.fir_seen = set()
        self.inst_seen = set()
        self.probe_seen = set()
        self.probe = probe
        self.hints = hints
        self.hint_size = hint_size or (self.law_size + 6)
        self.index = collections.defaultdict(list)     # key -> [(lhs, rhs, eq id, dir, needs_check)]
        self.version = 0
        self.nfcache = {}
        self.defs = {}                   # symbol -> (arity, body)   body over variables 0..arity-1
        self.def_eq = {}                 # symbol -> eq id of the defining equation
        self.fpatterns = set()
        self._dcache = {}
        self.stats = collections.Counter()
        self.t0 = None

    # ---------------------------------------------------------------------------------------------- bookkeeping
    def _new_id(self):
        self.counter += 1
        return self.counter

    def _store(self, l, r, just, prio_bonus=0, push=True):
        """Store a line (normalised, oriented and renamed by the caller); returns the Eq or None if seen."""
        key = (l, r)
        if key in self.seen:
            self.stats["duplicate"] += 1
            return None
        self.seen.add(key)
        ori = 1 if self.order.gt(l, r) else 0
        if not ori:
            r2, l2, _ = canon(r, l)
            self.seen.add((r2, l2))
        e = Eq(self._new_id(), l, r, just, ori)
        self.eqs[e.id] = e
        if self._collapses(l, r):
            raise Found(e.id)
        if push:
            heapq.heappush(self.passive, (size(l) + size(r) - prio_bonus, e.id, e.id))
        return e

    @staticmethod
    def _collapses(l, r) -> bool:
        return (isinstance(l, int) and l not in tvars(r)) or (isinstance(r, int) and r not in tvars(l))

    # ------------------------------------------------------------------------------------------------ rewriting
    @staticmethod
    def _key(t):
        a = t[1]
        b = t[2] if len(t) > 2 else None
        return (t[0], None if isinstance(a, int) else a[0], None if (b is None or isinstance(b, int)) else b[0])

    def _add_rules(self, e):
        if e.ori:
            self.index[self._key(e.l)].append((e.l, e.r, e.id, "f", False))
        else:
            if not isinstance(e.l, int) and tvars(e.r) <= tvars(e.l):
                self.index[self._key(e.l)].append((e.l, e.r, e.id, "f", True))
            if not isinstance(e.r, int) and tvars(e.l) <= tvars(e.r):
                self.index[self._key(e.r)].append((e.r, e.l, e.id, "b", True))
        self.version += 1
        self.nfcache.clear()

    def _remove_rules(self, e):
        for key in list(self.index):
            lst = [x for x in self.index[key] if x[2] != e.id]
            if len(lst) != len(self.index[key]):
                self.index[key] = lst
        self.version += 1
        self.nfcache.clear()

    def _root(self, t):
        """One rewrite step at the root: (eq id, dir, substitution, replacement) or None."""
        sym, a = t[0], t[1]
        b = t[2] if len(t) > 2 else None
        ha = None if isinstance(a, int) else a[0]
        hb = None if (b is None or isinstance(b, int)) else b[0]
        keys = [(sym, None, None)]
        if ha is not None:
            keys.append((sym, ha, None))
        if hb is not None:
            keys.append((sym, None, hb))
            if ha is not None:
                keys.append((sym, ha, hb))
        idx = self.index
        for key in keys:
            for lhs, rhs, eid, d, chk in idx.get(key, ()):
                s = {}
                if match(lhs, t, s):
                    rep = subst(rhs, s)
                    if chk and not self.order.gt(t, rep):
                        continue
                    return eid, d, s, rep
        return None

    def nf(self, t):
        """(normal form, steps); steps are (eq id, dir, position, substitution), applied in order to t."""
        if isinstance(t, int):
            return t, ()
        hit = self.nfcache.get(t)
        if hit is not None:
            return hit
        steps = []
        cur = t
        for i in range(1, len(t)):
            na, sa = self.nf(t[i])
            if sa:
                steps.extend((e, d, (i - 1,) + p, s) for (e, d, p, s) in sa)
                cur = cur[:i] + (na,) + cur[i + 1:]
        r = self._root(cur)
        if r is not None:
            eid, d, s, rep = r
            steps.append((eid, d, (), s))
            n2, s2 = self.nf(rep)
            steps.extend(s2)
            cur = n2
        out = (cur, tuple(steps))
        if len(self.nfcache) < 200000:
            self.nfcache[t] = out
        return out

    # ---------------------------------------------------------------------------------------------------- lines
    def make(self, a, b, steps, prio_bonus=0, limit=None, push=True):
        """A new line from a chain  a -> .. -> b  (steps cite stored lines).  Normalises, orients, renames, stores."""
        na, sa = self.nf(a)
        nb, sb = self.nf(b)
        if na == nb:
            self.stats["trivial"] += 1
            return None
        probe = False
        if size(na) + size(nb) > (limit or self.max_size):
            self.stats["too big"] += 1
            # a line too large to keep as a rule may still have a variable side: FIR on it can give a small line
            # (O0456: the line (K*y)*((K*y)*z) = y has 42 symbols, its FIR conclusion K*(w*(w*z)) = w has 24)
            if not (self.probe and (isinstance(na, int) or isinstance(nb, int)) and size(na) + size(nb) <= self.fir_size):
                return None
            probe = True
        chain = [(e, "b" if d == "f" else "f", p, s) for (e, d, p, s) in reversed(sa)] + list(steps) + list(sb)
        l, r = na, nb
        swap = False
        if self.order.gt(r, l):
            swap = True
        elif not self.order.gt(l, r):                    # unorientable: one representative of {l = r, r = l}
            if isinstance(l, int) and not isinstance(r, int):
                swap = True
            elif isinstance(l, int) == isinstance(r, int):
                c1, c2 = canon(l, r)[:2], canon(r, l)[:2]
                swap = (size(c2[0]), repr(c2)) < (size(c1[0]), repr(c1))
        if swap:
            l, r = r, l
            chain = [(e, "b" if d == "f" else "f", p, s) for (e, d, p, s) in reversed(chain)]
        extra = [u for (_, _, _, s) in chain for u in s.values()]
        l2, r2, ren = canon(l, r, extra)
        if any(k != v for k, v in ren.items()):
            chain = [(e, d, p, {k: subst(u, ren) for k, u in s.items()}) for (e, d, p, s) in chain]
        if probe:
            key = (l2, r2)
            if key in self.probe_seen or key in self.seen:
                return None
            self.probe_seen.add(key)
            pe = Eq(self._new_id(), l2, r2, ("chain", l2, tuple(chain)), 1)
            self.eqs[pe.id] = pe
            self.stats["probed"] += 1
            if self._collapses(l2, r2):
                raise Found(pe.id)
            b, w = (r2, l2) if isinstance(r2, int) else (l2, r2)
            if not isinstance(w, int) and b in tvars(w):
                self._fir_on(pe, b, w)
            return None
        return self._store(l2, r2, ("chain", l2, tuple(chain)), prio_bonus, push)

    def cite(self, e, s=None):
        """A one-step chain citing line e under substitution s (identity if None): returns (a, b, steps)."""
        if s is None:
            s = {v: v for v in tvars(e.l) | tvars(e.r)}
        return subst(e.l, s), subst(e.r, s), [(e.id, "f", (), s)]

    # ------------------------------------------------------------------------------------------------------ FIR
    def fir(self, e):
        """FIR conclusions of line e (which must have a variable side), and of its unifier / identification instances."""
        if isinstance(e.r, int):
            b, w = e.r, e.l
        elif isinstance(e.l, int):
            b, w = e.l, e.r
        else:
            return
        if isinstance(w, int) or b not in tvars(w):
            return
        self._fir_on(e, b, w)
        if not self.hints or size(w) > self.hint_size:
            return
        d = "f" if e.r == b and e.l == w else "b"
        allv = tvars(e.l) | tvars(e.r)
        n = 0
        for sg in self._instances(b, w):
            if n >= self.hints:
                break
            l2, r2 = subst(w, sg), sg.get(b, b)
            key = canon(l2, r2)[:2]
            if key in self.inst_seen:
                continue
            self.inst_seen.add(key)
            n += 1
            full = {v: sg.get(v, v) for v in allv}
            ie = Eq(self._new_id(), l2, r2, ("chain", l2, ((e.id, d, (), full),)), 1)
            self.eqs[ie.id] = ie
            self.stats["instances"] += 1
            self._fir_on(ie, r2, l2)

    def _instances(self, b, w):
        """Substitutions that keep b a variable: unifiers of two b-containing subterms of w, then identifications
        of two variables of w; smallest instance first."""
        subs = []
        seen = set()

        def collect(u):
            if isinstance(u, int) or b not in tvars(u) or u in seen:
                return
            seen.add(u)
            subs.append(u)
            for a in u[1:]:
                collect(a)
        collect(w)
        out = []
        for i in range(len(subs)):
            for j in range(i + 1, len(subs)):
                s = {}
                if not unify(subs[i], subs[j], s):
                    continue
                sg = {v: resolve(v, s) for v in tvars(w)}
                if not isinstance(sg.get(b, b), int):
                    continue
                sg = {v: t for v, t in sg.items() if t != v}
                if sg:
                    out.append(sg)
        vs = sorted(tvars(w))
        for v1 in vs:
            for v2 in vs:
                if v1 != v2:
                    out.append({v1: v2})
        out.sort(key=lambda sg: size(subst(w, sg)))
        return out

    def _fir_on(self, e, b, w):
        cands = []
        seen = set()

        def collect(u):
            if isinstance(u, int) or b not in tvars(u) or u in seen:
                return
            seen.add(u)
            cands.append(u)
            for a in u[1:]:
                collect(a)
        collect(w)
        c = max(max_var(w), b) + 1
        for g in cands:
            if g == w:
                continue
            f = _replace_all(w, g, c)
            if b in tvars(f):
                continue
            concl = subst(g, {b: f})
            if size(concl) + 1 > self.fir_size:
                self.stats["fir too big"] += 1
                continue
            key = canon(concl, c)[:2]
            if key in self.fir_seen:
                continue
            self.fir_seen.add(key)
            fe = Eq(self._new_id(), concl, c, ("fir", e.id, b, c, f, g), 1)
            self.eqs[fe.id] = fe
            self.stats["fir"] += 1
            self._define(e, fe, b, c, f, g)
            a_, b_, st = self.cite(fe)
            self.make(a_, b_, st, prio_bonus=4, limit=self.fir_size)

    def _define(self, parent, fe, b, c, f, g):
        """Name the inverse of the bijection  c -> f  when f is small and its inverse term g is large."""
        if len(self.defs) >= self.max_defs or size(f) > self.max_f:
            return
        P = sorted(tvars(f) - {c})
        Q = tvars(g) - {b} - set(P)
        g1 = subst(g, {q: b for q in Q}) if Q else g
        args = [b] + [p for p in P if p in tvars(g1)]
        if size(g1) < len(args) + 1 + self.def_gain:
            return
        fl, _, _ = canon(f, c)
        if fl in self.fpatterns:
            return
        self.fpatterns.add(fl)
        sym = f"d{len(self.defs) + 1}"
        ren = {v: i for i, v in enumerate(args)}
        body = subst(g1, ren)
        head = (sym,) + tuple(range(len(args)))
        self.order.add(sym)
        self.defs[sym] = (len(args), body)
        de = Eq(self._new_id(), head, body, ("def", sym, len(args)), 0)
        self.eqs[de.id] = de
        self.def_eq[sym] = de.id
        self.stats["definitions"] += 1
        hb = (sym,) + tuple(args)                                   # h(b, p..)  over the parent's variables
        sdef = {i: v for i, v in enumerate(args)}
        qs = {q: b for q in Q}
        # (1) fold:  g1 = h(b, p..)        chain: g1 <-(def, backwards)- h
        self.make(g1, hb, [(de.id, "b", (), sdef)], prio_bonus=6, limit=self.fir_size)
        # (2) f[c := h(b, p..)] = b        chain: unfold h inside f, then the parent (instance q := b) backwards / forwards
        start = subst(f, {c: hb})
        steps = [(de.id, "f", pos, sdef) for pos in var_positions(f, c)]
        pv = {v: v for v in tvars(parent.l) | tvars(parent.r)}
        pv.update(qs)
        steps.append((parent.id, "f" if not isinstance(parent.l, int) else "b", (), pv))
        self.make(start, b, steps, prio_bonus=8, limit=self.fir_size)
        # (3) h(f, p..) = c                chain: unfold h at the root, then the FIR conclusion (instance q := f)
        hf = (sym,) + tuple(f if v == b else v for v in args)
        sdef3 = {i: (f if v == b else v) for i, v in enumerate(args)}
        fv = {v: v for v in tvars(fe.l) | {c}}
        fv.update({q: f for q in Q})
        self.make(hf, c, [(de.id, "f", (), sdef3), (fe.id, "f", (), fv)], prio_bonus=8, limit=self.fir_size)

    # ------------------------------------------------------------------------------------------- critical pairs
    def _sides(self, e):
        if e.ori:
            return [(e.l, e.r, "f")]
        out = []
        if not isinstance(e.l, int):
            out.append((e.l, e.r, "f"))
        if not isinstance(e.r, int):
            out.append((e.r, e.l, "b"))
        return out

    def cps(self, e1, e2):
        """Superpose e2 into e1 (a side of e2 unified with a non-variable subterm of a side of e1)."""
        off = max(max_var(e1.l), max_var(e1.r)) + 1
        v1 = tvars(e1.l) | tvars(e1.r)
        v2 = tvars(e2.l) | tvars(e2.r)
        for l1, r1, d1 in self._sides(e1):
            for l2, r2, d2 in self._sides(e2):
                l2s, r2s = shift(l2, off), shift(r2, off)
                for pi in positions(l1):
                    if not pi and e1.id == e2.id and d1 == d2:
                        continue
                    s = {}
                    if not unify(get(l1, pi), l2s, s):
                        continue
                    peak = resolve(l1, s)
                    right = resolve(r1, s)
                    rep = resolve(r2s, s)
                    left = put(peak, pi, rep)
                    if left == right:
                        continue
                    if not e1.ori and self.order.gt(right, peak):
                        continue
                    if not e2.ori and self.order.gt(rep, get(peak, pi)):
                        continue
                    s1 = {v: resolve(v, s) for v in v1}
                    s2 = {v: resolve(v + off, s) for v in v2}
                    self.stats["cp"] += 1
                    self.make(left, right, [(e2.id, "b" if d2 == "f" else "f", pi, s2), (e1.id, d1, (), s1)])

    # ----------------------------------------------------------------------------------------------------- loop
    def run(self):
        self.t0 = time.process_time()
        try:
            law = Eq(self._new_id(), self.x, self.t, ("law",), 0)
            self.eqs[law.id] = law
            self.law_id = law.id
            if self._collapses(self.x, self.t):
                raise Found(law.id)
            a, b, st = self.cite(law)
            self.make(a, b, st, limit=10 ** 6)
            n = 0
            while self.passive:
                if time.process_time() - self.t0 > self.secs:
                    return self._result("TIMEOUT")
                if len(self.active) > self.max_active:
                    return self._result("LIMIT")
                _, _, eid = heapq.heappop(self.passive)
                e = self.eqs[eid]
                na, sa = self.nf(e.l)
                nb, sb = self.nf(e.r)
                if sa or sb:                                     # simplified since it was queued: re-make it
                    a_, b_, st = self.cite(e)
                    e = self.make(a_, b_, st, limit=10 ** 6, push=False)
                    if e is None:
                        continue
                n += 1
                self._activate(e)
            return self._result("EXHAUSTED")
        except Found as ex:
            return self._result("PROVED", ex.eid)
        except RecursionError:
            return self._result("RECURSION")

    def _activate(self, e):
        if self.back and e.ori:                                  # active lines whose big side the new rule rewrites
            for aid in list(self.active):
                a = self.eqs[aid]
                s = {}
                if any(match(e.l, get(a.l, p), {}) for p in positions(a.l)) or \
                        (not a.ori and any(match(e.l, get(a.r, p), {}) for p in positions(a.r))):
                    self.active.remove(aid)
                    a.active = False
                    self._remove_rules(a)
                    heapq.heappush(self.passive, (size(a.l) + size(a.r), a.id, a.id))
                    self.stats["back"] += 1
        e.active = True
        self.active.append(e.id)
        self._add_rules(e)
        self.fir(e)
        for aid in list(self.active):
            a = self.eqs[aid]
            self.cps(e, a)
            if aid != e.id:
                self.cps(a, e)

    def _result(self, status, final=None):
        res = {"status": status, "secs": round(time.process_time() - self.t0, 2), "active": len(self.active),
               "passive": len(self.passive), "lines": self.counter, "definitions": len(self.defs),
               "stats": dict(self.stats), "max_size": self.max_size}
        if final is not None:
            res["final"] = final
        return res

    # ======================================================================================= folded certificate
    def _needed(self, final):
        need, stack = set(), [final]
        while stack:
            i = stack.pop()
            if i in need:
                continue
            need.add(i)
            j = self.eqs[i].just
            if j[0] == "chain":
                for st in j[2]:
                    stack.append(st[0])
                    stack.extend(self.def_eq[sy] for u in st[3].values() for sy in _symbols(u) if sy in self.def_eq)
            elif j[0] == "fir":
                stack.append(j[1])
            e = self.eqs[i]
            for t in (e.l, e.r):                         # every defined symbol a line mentions needs its definition
                stack.extend(self.def_eq[sy] for sy in _symbols(t) if sy in self.def_eq)
        return need

    def folded(self, final):
        """The proof of line `final` in the folded format of p9.qcheck (definitions are lines of the proof)."""
        need = self._needed(final)
        out = []
        for i in sorted(need):
            e = self.eqs[i]
            j = e.just
            if j[0] == "law":
                just = {"rule": "law"}
            elif j[0] == "def":
                just = {"rule": "def", "sym": j[1]}
            elif j[0] == "fir":
                _, par, b, c, f, g = j
                just = {"rule": "fir", "parent": par, "var": b, "c": c, "f": to_json(f), "g": to_json(g)}
            else:
                just = {"rule": "chain", "start": to_json(j[1]),
                        "steps": [[ref, d, list(pos), [[v, to_json(u)] for v, u in sorted(sb.items())]] for ref, d, pos, sb in j[2]]}
            out.append({"id": i, "l": to_json(e.l), "r": to_json(e.r), "just": just})
        return {"eqs": out, "final": {"kind": "collapse", "id": final}, "version": VERSION,
                "definitions": {sy: {"arity": k, "body": show(b)} for sy, (k, b) in self.defs.items()
                                if self.def_eq[sy] in need}}

    def esize(self, t) -> int:
        """Size of expand(t), computed without building it."""
        if isinstance(t, int):
            return 1
        if t[0] == MUL:
            return 1 + self.esize(t[1]) + self.esize(t[2])
        const, occ = self._dinfo(t[0])
        return const + sum(o * self.esize(a) for o, a in zip(occ, t[1:]))

    def _dinfo(self, sym):
        hit = self._dcache.get(sym)
        if hit is None:
            k, body = self.defs[sym]
            probe = [10 ** 9 + i for i in range(k)]      # count the occurrences of each argument in expand(body)
            occ = [0] * k

            def walk_(u):
                if isinstance(u, int):
                    occ[u] += 1
                    return 0
                if u[0] == MUL:
                    return 1 + walk_(u[1]) + walk_(u[2])
                c2, o2 = self._dinfo(u[0])
                tot = c2
                for oo, a in zip(o2, u[1:]):
                    before = list(occ)
                    sz = walk_(a)
                    for q in range(k):                    # an argument used oo times multiplies what it contains
                        occ[q] = before[q] + oo * (occ[q] - before[q])
                    tot += oo * sz
                return tot
            const = walk_(body)
            hit = self._dcache[sym] = (const, tuple(occ))
        return hit

    def expanded_size(self, final) -> int:
        """Largest expanded term among the lines and substitutions of the proof (decides whether to expand)."""
        m = 0
        for i in self._needed(final):
            e = self.eqs[i]
            if e.just[0] == "def":
                continue
            m = max(m, self.esize(e.l), self.esize(e.r))
            if e.just[0] == "chain":
                for st in e.just[2]:
                    for u in st[3].values():
                        m = max(m, self.esize(u))
            if m > 10 ** 7:
                break
        return m

    # ============================================================================== expansion to A4's certificate
    def expand(self, t, memo=None):
        if isinstance(t, int):
            return t
        if t[0] == MUL:
            return (MUL, self.expand(t[1]), self.expand(t[2]))
        k, body = self.defs[t[0]]
        return subst(self.expand(body), {i: self.expand(t[i + 1]) for i in range(k)})

    def _locs(self, t, pos):
        """Positions in expand(t) that correspond to position pos of the folded term t."""
        if not pos:
            return [()]
        i, rest = pos[0], pos[1:]
        if t[0] == MUL:
            return [(i,) + q for q in self._locs(t[i + 1], rest)]
        k, body = self.defs[t[0]]
        eb = self.expand(body)
        inner = self._locs(t[i + 1], rest)
        return [p + q for p in var_positions(eb, i) for q in inner]

    def certificate(self, final):
        """The proof of line `final` as a derivation in the format of p8.fintheory (pure magma signature)."""
        need, stack = set(), [final]
        while stack:
            i = stack.pop()
            if i in need:
                continue
            need.add(i)
            j = self.eqs[i].just
            if j[0] == "chain":
                stack.extend(s[0] for s in j[2])
            elif j[0] == "fir":
                stack.append(j[1])
        out, newid = [], {}
        for i in sorted(need):
            e = self.eqs[i]
            j = e.just
            if j[0] == "def":
                continue
            newid[i] = len(out)
            L, R = self.expand(e.l), self.expand(e.r)
            if j[0] == "law":
                just = {"rule": "law"}
            elif j[0] == "fir":
                _, par, b, c, f, g = j
                just = {"rule": "fir", "parent": newid[par], "var": b, "g": to_magma(self.expand(g)),
                        "f": to_magma(self.expand(f)), "c": c}
            else:
                cur = j[1]
                steps = []
                for ref, d, pos, s in j[2]:
                    re_ = self.eqs[ref]
                    A, B = (re_.l, re_.r) if d == "f" else (re_.r, re_.l)
                    if re_.just[0] != "def":
                        es = [[v, to_magma(self.expand(u))] for v, u in sorted(s.items())]
                        for q in self._locs(cur, pos):
                            steps.append([newid[ref], d, list(q), es])
                    cur = put(cur, pos, subst(B, s))
                just = {"rule": "chain", "start": to_magma(self.expand(j[1])), "steps": steps}
            out.append({"id": newid[i], "l": to_magma(L), "r": to_magma(R), "just": just})
        return {"eqs": out, "final": {"kind": "collapse", "id": newid[final]}, "version": VERSION,
                "definitions": {s: {"arity": k, "body": show(self.expand(b))} for s, (k, b) in self.defs.items()},
                "folded_lines": len(need)}


EXPAND_MAX = 3000          # expand to A4's format only if no expanded term is larger than this


def prove(law, secs=20.0, both=True, **kw):
    """Try the law, then its mirror image.  On success the result carries 'folded' (always) and 'derivation'
    (the expansion to A4's format, when no expanded term exceeds EXPAND_MAX symbols)."""
    from p8 import fintheory as F
    best = None
    for orient, L in (("law", law), ("dual", F.dual_law(law))) if both else (("law", law),):
        p = Prover(L, secs=secs / (2 if both else 1), **kw)
        res = p.run()
        res["orientation"] = orient
        if res["status"] == "PROVED":
            res["folded"] = p.folded(res["final"])
            res["expanded_max_term"] = min(p.expanded_size(res["final"]), 10 ** 30)
            if res["expanded_max_term"] <= EXPAND_MAX:
                res["derivation"] = p.certificate(res["final"])
            return res
        if best is None:
            best = res
    return best


def checked(res, law_text):
    """Checker verdicts.  Folded certificate: p9.qcheck.replay and p9.qcheck.closure.  Expanded certificate (when
    built): p8.fintheory.check (A4) and p9.fincheck.check.  Returns a dict of booleans plus 'ok'."""
    from p9 import qcheck
    o = res["orientation"]
    fd = json.loads(json.dumps(res["folded"]))
    r1 = qcheck.replay(fd, law_text, o)
    r2 = qcheck.closure(fd, law_text, o)
    out = {"replay": bool(r1[0]), "closure": bool(r2[0]), "info": None if (r1[0] and r2[0]) else str((r1[1], r2[1]))[:300]}
    if "derivation" in res:
        from p8 import fintheory as F
        from p9 import fincheck
        der = json.loads(json.dumps(res["derivation"]))
        a4 = F.check(der, law_text, o)
        mine = fincheck.check(der, law_text, o)
        out.update(a4=bool(a4[0]), fincheck=bool(mine[0]))
        if not (a4[0] and mine[0]):
            out["info"] = str((a4[1], mine[1]))[:300]
    out["ok"] = out["replay"] and out["closure"] and out.get("a4", True) and out.get("fincheck", True)
    return out


# ===================================================================================================== commands
_G = {}


def _task(it):
    from p8 import fintheory as F
    c0 = time.process_time()
    law = F.parse(it["law"])
    rec = {"id": it["id"], "law": it["law"], "set": it.get("set"), "expect": it.get("expect")}
    try:
        res = prove(law, secs=_G["secs"], **_G["kw"])
    except MemoryError:
        rec.update(status="MEMORY")
        return rec
    rec.update({k: res[k] for k in ("status", "secs", "orientation", "active", "lines", "definitions", "max_size") if k in res})
    if res["status"] == "PROVED":
        ck = checked(res, it["law"])
        fd = res["folded"]
        rec.update(ok=ck["ok"], checks={k: v for k, v in ck.items() if k not in ("ok", "info")}, lines=len(fd["eqs"]),
                   rules=dict(collections.Counter(e["just"]["rule"] for e in fd["eqs"])),
                   expanded_max_term=res["expanded_max_term"], expanded=("derivation" in res))
        if not ck["ok"]:
            rec["check_info"] = ck["info"]
        if _G.get("keep") and ck["ok"]:
            rec["folded"] = fd
            if "derivation" in res:
                rec["derivation"] = res["derivation"]
    rec["cpu"] = round(time.process_time() - c0, 2)
    return rec


def _run(a, items, head):
    from p9 import pool9
    _G.update(secs=a.secs, keep=a.keep, kw=json.loads(a.kw) if a.kw else {})
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), **head, "n": len(items), "secs": a.secs, "kw": a.kw,
                                 "version": VERSION, "host": os.uname().nodename, "python": sys.version.split()[0],
                                 "sha256": {f: sha(LAB / f) for f in ("p9/qprover.py", "p9/fincheck.py", "p8/fintheory.py")}}) + "\n")
    todo = [it for it in items if it["id"] not in done]
    print(f"{now()} {len(items)} laws, {len(done)} done, {len(todo)} to do; {a.secs} CPU-s per law (both orientations)", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "set": item.get("set"), "expect": item.get("expect"),
                   "status": "KILLED" if res.get("killed") else "CRASHED", **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.secs * 1.6 + 40, on_result=on_result,
                          mem_gb=a.mem_gb)
    fh.close()
    print(f"{now()} this call: {dn} laws, {k} killed, {'wall limit' if st else 'complete'}, {time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_dev(a):
    """A4's development sets.  NO_FINITE_MODEL, KNOWN_AUSTIN_10, TRIVIAL: power.  HAS_FINITE_MODEL: a proof there
    would be a soundness failure of the calculus or of both checkers (the alarm set)."""
    import random
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    items = []
    for name, expect in (("NO_FINITE_MODEL", None), ("KNOWN_AUSTIN_10", None), ("TRIVIAL", None), ("HAS_FINITE_MODEL", "none")):
        rows = [{"id": f"{name}:{k}", "law": d["law"], "set": name, "expect": expect} for k, d in enumerate(ds["sets"][name])]
        random.Random(0).shuffle(rows)
        items += rows[:a.n]
    _run(a, items, {"dev": True, "source": "runs8/swarm/A4/devsets.json"})


def cmd_run(a):
    laws = json.loads((LAB / a.laws).read_text())
    laws = laws["laws"] if isinstance(laws, dict) else laws
    if a.sets:
        want = set(a.sets.split(","))
        laws = [l for l in laws if (l.get("set") or "?")[0] in want]
    _run(a, laws, {"laws_file": a.laws, "laws_sha256": sha(LAB / a.laws), "sets": a.sets})


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "id" in r]
    head = next((r for r in rj(LAB / a.out) if r.get("header")), {})
    print(f"file {a.out}: laws {len(rows)} of {head.get('n')}; {head.get('secs')} CPU-s per law; {head.get('version')}")
    by = collections.defaultdict(list)
    for r in rows:
        by[r.get("set") or "?"].append(r)
    for name, rs in sorted(by.items()):
        ok = [r for r in rs if r.get("status") == "PROVED" and r.get("ok")]
        bad = [r for r in rs if r.get("status") == "PROVED" and not r.get("ok")]
        st = collections.Counter(r.get("status") for r in rs)
        print(f"  {name:38} laws {len(rs):4d} | proved, every checker accepts {len(ok):4d} (also expanded and accepted by A4's "
              f"checker: {sum(1 for r in ok if r.get('expanded'))}) | proved but a checker rejects {len(bad):3d} | "
              + ", ".join(f"{k} {v}" for k, v in sorted(st.items()) if k != "PROVED"))
    al = [r for r in rows if r.get("expect") == "none"]
    if al:
        print(f"ALARM SET: laws with a nontrivial finite model that got a collapse proof (must be 0): "
              f"{sum(1 for r in al if r.get('status') == 'PROVED')} of {len(al)}")
    pv = sorted(r["id"] for r in rows if r.get("status") == "PROVED" and r.get("ok") and not head.get("dev"))
    if pv:
        print("ids proved:", " ".join(pv))


def cmd_one(a):
    from p8 import fintheory as F
    res = prove(F.parse(a.law_text[0]), secs=a.secs, **(json.loads(a.kw) if a.kw else {}))
    print(json.dumps({k: v for k, v in res.items() if k not in ("derivation", "folded")}))
    if res["status"] == "PROVED":
        ck = checked(res, a.law_text[0])
        print("checks:", ck, "| folded lines", len(res["folded"]["eqs"]), "| definitions", res["folded"]["definitions"])


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.qprover")
    ap.add_argument("cmd", choices=["one", "dev", "run", "table"])
    ap.add_argument("law_text", nargs="*")
    ap.add_argument("--laws", default="")
    ap.add_argument("--sets", default="")
    ap.add_argument("--out", default="runs9/qprover/dev.jsonl")
    ap.add_argument("--secs", type=float, default=6.0)
    ap.add_argument("--n", type=int, default=150)
    ap.add_argument("--kw", default="")
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--wall", type=float, default=270.0)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=3.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
