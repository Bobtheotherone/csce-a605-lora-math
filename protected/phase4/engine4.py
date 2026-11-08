"""PROTECTED (phase 4). The frozen derivation engine E(R, t) of PHASE4_PLAN §3 — sound, bounded, deterministic.

Terms: ('v', i) variables, ('*', a, b) products, ('c', i) Skolem constants.  For a target law t (EQ or IMP, canonical
G3), its variables become constants; the ground terms are the subterms of t; an IMP target's antecedent is asserted.
Rules R = laws certified valid in the class (each universally quantified).  In each of <= ROUNDS rounds every rule is
instantiated by syntactic matching against the current ground terms (repeated variables matched modulo congruence):
  EQ rule  s = r : both orientations; a match of s at ground term g adds g = r(sigma), variables of r not bound by the
                   match ranging over the current ground terms (at most FREE_CAP completions);
  IMP rule a1 = a2 -> b1 = b2 : fires when an instance of the antecedent has congruent sides; then b1 = b2 is added
                   under the same substitution, unbound variables ranging over the current ground terms (capped).
Unbound variables range over the ground terms sorted smallest-first, in diagonal order (_diag), at most FREE_CAP
completions per match; at most INST_CAP instances per rule per round.
New equalities are merged and the congruence closure recomputed; at most MAX_TERMS ground terms (instances that would
exceed the cap are skipped).  t is derived iff its goal sides are congruent.  Soundness: every added equation is an
instance of a rule valid in K under t's hypothesis, so E(R, t) implies K |= t; tested exhaustively in test_protected4.
"""
from __future__ import annotations

import itertools

ROUNDS = 3
MAX_TERMS = 300
FREE_CAP = 64


def _skolem(t):
    return ("c", t[1]) if t[0] == "v" else ("*", _skolem(t[1]), _skolem(t[2]))


def _vars(t, out=None):
    out = set() if out is None else out
    if t[0] == "v":
        out.add(t[1])
    elif t[0] == "*":
        _vars(t[1], out)
        _vars(t[2], out)
    return out


def _subst(t, s):
    if t[0] == "v":
        return s[t[1]]
    if t[0] == "*":
        return ("*", _subst(t[1], s), _subst(t[2], s))
    return t


def _size(t):
    return 1 if t[0] != "*" else 1 + _size(t[1]) + _size(t[2])


class EGraph:
    """union-find over ground terms with congruence closure (naive fixpoint; small graphs)."""

    def __init__(self):
        self.parent = {}
        self.order = []

    def add(self, t):
        if t in self.parent:
            return t
        if t[0] == "*":
            self.add(t[1])
            self.add(t[2])
        self.parent[t] = t
        self.order.append(t)
        return t

    def find(self, t):
        p = self.parent[t]
        while p != self.parent[p]:
            self.parent[p] = self.parent[self.parent[p]]
            p = self.parent[p]
        self.parent[t] = p
        return p

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            if repr(ra) < repr(rb):                      # deterministic representative
                ra, rb = rb, ra
            self.parent[ra] = rb
            return True
        return False

    def close(self):
        changed = True
        while changed:
            changed = False
            sig = {}
            for t in self.order:
                if t[0] == "*":
                    key = (self.find(t[1]), self.find(t[2]))
                    if key in sig:
                        if self.union(sig[key], t):
                            changed = True
                    else:
                        sig[key] = t


def _match(p, g, s, eg):
    if p[0] == "v":
        if p[1] in s:
            return s if eg.find(s[p[1]]) == eg.find(g) else None
        s2 = dict(s)
        s2[p[1]] = g
        return s2
    if g[0] != "*":
        return None
    s1 = _match(p[1], g[1], s, eg)
    return None if s1 is None else _match(p[2], g[2], s1, eg)


def _diag(n, k):
    """index tuples in [0, n)^k ordered by max index (all tuples within the first m+1 terms before any using term
    m+1), lexicographic within a level: every free variable gets the small terms first."""
    for m in range(n):
        for tup in itertools.product(range(m + 1), repeat=k):
            if max(tup) == m:
                yield tup


def _completions(s, free, ground):
    """ground is sorted smallest-first (constants first); at most FREE_CAP completions, diagonal order."""
    free = sorted(free)
    if not free:
        yield s
        return
    for n, idx in enumerate(_diag(len(ground), len(free))):
        if n >= FREE_CAP:
            return
        s2 = dict(s)
        s2.update(zip(free, (ground[i] for i in idx)))
        yield s2


INST_CAP = 4000                                            # instances per rule per round (bounds cost; sound)


def _instances(rule, eg, classes):
    """equalities (u, w) between ground terms added by one rule in one round (at most INST_CAP)."""
    ground = sorted(eg.order, key=_size)                   # stable: smallest terms first, then insertion order
    out = []
    if rule[0] == "EQ":
        l, r = rule[1]
        for pat, other in ((l, r), (r, l)):
            for g in ground:
                s = _match(pat, g, {}, eg)
                if s is None:
                    continue
                for s2 in _completions(s, _vars(other) - set(s), ground):
                    out.append((g, _subst(other, s2)))
                    if len(out) >= INST_CAP:
                        return out
        return out
    (a1, a2), (b1, b2) = rule[1], rule[2]
    bv = _vars(b1) | _vars(b2)
    for p, q in ((a1, a2), (a2, a1)):
        if p[0] == "v":
            continue                                       # anchor the match on a non-variable side
        for g in ground:
            s = _match(p, g, {}, eg)
            if s is None:
                continue
            if _vars(q) <= set(s):
                qi = _subst(q, s)
                if qi not in eg.parent or eg.find(qi) != eg.find(g):
                    continue
                cands = [s]
            else:                                          # the other side must be congruent to g
                cands = []
                for h in classes[eg.find(g)]:
                    s2 = _match(q, h, s, eg)
                    if s2 is not None:
                        cands.append(s2)
            for s1 in cands:
                for s2 in _completions(s1, bv - set(s1), ground):
                    out.append((_subst(b1, s2), _subst(b2, s2)))
                    if len(out) >= INST_CAP:
                        return out
    if a1[0] == "v" and a2[0] == "v":                      # antecedent x = y: holds for congruent ground pairs
        for members in classes.values():
            for g in members:
                for h in members:
                    s = {a1[1]: g, a2[1]: h}
                    for s2 in _completions(s, bv - set(s), ground):
                        out.append((_subst(b1, s2), _subst(b2, s2)))
                        if len(out) >= INST_CAP:
                            return out
    return out


def _classes(eg):
    c = {}
    for g in eg.order:
        c.setdefault(eg.find(g), []).append(g)
    return c


def derives(rules, target, rounds: int = ROUNDS, max_terms: int = MAX_TERMS) -> bool:
    """E(rules, target): True iff target follows by bounded instantiation + congruence closure (sound)."""
    eg = EGraph()
    if target[0] == "IMP":
        (h1, h2), (g1, g2) = target[1], target[2]
        h1, h2 = _skolem(h1), _skolem(h2)
        eg.add(h1)
        eg.add(h2)
        eg.union(h1, h2)
    else:
        g1, g2 = target[1]
    g1, g2 = _skolem(g1), _skolem(g2)
    eg.add(g1)
    eg.add(g2)
    eg.close()
    if eg.find(g1) == eg.find(g2):
        return True
    for _ in range(rounds):
        new = []
        classes = _classes(eg)
        for rule in rules:
            new += _instances(rule, eg, classes)
        grew = False
        for u, w in new:
            if (u not in eg.parent or w not in eg.parent) and len(eg.parent) + _size(u) + _size(w) > max_terms:
                continue
            eg.add(u)
            eg.add(w)
            grew |= eg.union(u, w)
        eg.close()
        if eg.find(g1) == eg.find(g2):
            return True
        if not grew:
            break
    return False
