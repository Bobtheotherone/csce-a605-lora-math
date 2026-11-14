"""Phase 8: the clause-program variant space and an unguided (uniform) search in it.

General machinery, written before it touches any target law.  Nothing here is specific to a law.

The space V(L) for a law L (shape x = T):
  orientation   L or its dual;
  base clause   a mask clause of the orientation, with any subset of its premises dropped;
  repairs       up to D clauses, each read off the checker's failing branch (the obstruction): head = the branch's
                root inputs, output = the value the law requires there, premises = any subset of the branch's
                exceptional products that share a variable with the head.
Masks with all premises kept are Trace-Tree's published family; "all premises / no premises" repairs are the lab's
phase-6 greedy patcher.  Everything else in V(L) was never searched by a symbolic arm.

The exact checker (protected.phase6.clause6.check_law) is the only acceptor.
"""
from __future__ import annotations

import random
from itertools import combinations

from protected.phase5.terms5 import dual
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D


def n_inner(law) -> int:
    return len(C.internal_nodes(law[1])) - 1


def all_masks(law):
    n = n_inner(law)
    for size in range(0, n + 1):
        for m in combinations(range(n), size):
            yield m


def base_clause(law, mask, keep=None):
    """mask clause; keep = indices of its premises to keep (None = all)."""
    c = C.mask_clause(law, set(mask))
    if keep is None:
        return c
    return C.Clause([p for i, p in enumerate(c.prem) if i in keep], c.head)


def obstruction(fail: dict):
    """The checker's failing branch as a repair site, or None if no clause at the root can repair it.
    Returns (A, B, out, exceptional_facts)."""
    if not fail or "A" not in fail:
        return None
    A, B, xv, facts = fail["A"], fail["B"], fail["x"], fail["facts"]
    hv = C.tvars(A) | C.tvars(B)
    if not (C.tvars(xv) <= hv):               # the required value is not determined by the root inputs
        return None
    exc = [f for f in facts if (C.tvars(f[0]) | C.tvars(f[1]) | C.tvars(f[2])) & hv and f[2] != (f[0], f[1])]
    return A, B, xv, exc


def repair_clause(ob, keep):
    A, B, xv, exc = ob
    return C.Clause([f for i, f in enumerate(exc) if i in keep], (A, B, xv))


def text(law, prog) -> str:
    return D.show_program(prog, D.nvars(law))


class Search:
    """Counts distinct checker calls; caches verdicts by (orientation, program text)."""

    def __init__(self, law, mb=3000, depth=2):
        self.law0 = law
        self.orient = {"law": law, "dual": dual(law)}
        self.mb, self.depth = mb, depth
        self.cache = {}
        self.calls = 0

    def check(self, o, prog):
        """returns (ok, obstruction or None)."""
        L = self.orient[o]
        key = (o, text(L, prog))
        if key in self.cache:
            return self.cache[key]
        self.calls += 1
        try:
            ok, _ = C.check_law(L, prog, max_branches=self.mb, depth=self.depth)
            ob = None if ok else obstruction(dict(C.FAIL))
        except RecursionError:
            ok, ob = False, None
        self.cache[key] = (bool(ok), ob)
        return self.cache[key]


def greedy(s: Search, budget: int, max_extra=2):
    """The phase-6 symbolic arm, re-expressed in this module's terms: every mask (all premises kept), then for
    every mask greedy repairs with all premises / with none.  Returns (orientation, program) or None."""
    for o, L in s.orient.items():
        if not D.x_ok(L):
            continue
        for m in all_masks(L):
            if s.calls >= budget:
                return None
            ok, _ = s.check(o, [base_clause(L, m)])
            if ok:
                return o, [base_clause(L, m)], "mask"
    for o, L in s.orient.items():
        if not D.x_ok(L):
            continue
        for allp in (True, False):
            for m in all_masks(L):
                prog = [base_clause(L, m)]
                for _ in range(max_extra):
                    if s.calls >= budget:
                        return None
                    ok, ob = s.check(o, prog)
                    if ok:
                        return o, prog, "greedy-repair"
                    if ob is None:
                        break
                    prog = prog + [repair_clause(ob, set(range(len(ob[3]))) if allp else set())]
                else:
                    ok, _ = s.check(o, prog)
                    if ok:
                        return o, prog, "greedy-repair"
    return None


def uniform(s: Search, budget: int, rng: random.Random, max_extra=4):
    """Unguided search in V(L): uniform orientation, mask size, mask, premise subsets and repair premise subsets;
    restarts until the call budget is spent.  Returns (orientation, program, 'uniform') or None."""
    os_ = [o for o, L in s.orient.items() if D.x_ok(L)]
    stall = 0
    while s.calls < budget and stall < 20000:
        before = s.calls
        o = rng.choice(os_)
        L = s.orient[o]
        n = n_inner(L)
        m = tuple(sorted(rng.sample(range(n), rng.randint(0, n))))
        c = C.mask_clause(L, set(m))
        keep = None if rng.random() < 0.5 else {i for i in range(len(c.prem)) if rng.random() < 0.5}
        prog = [base_clause(L, m, keep)]
        for d in range(max_extra + 1):
            ok, ob = s.check(o, prog)
            if ok:
                return o, prog, "uniform"
            if ob is None or d == max_extra or s.calls >= budget:
                break
            k = len(ob[3])
            r = rng.random()
            keep = set(range(k)) if r < 1 / 3 else set() if r < 2 / 3 else {i for i in range(k) if rng.random() < 0.5}
            prog = prog + [repair_clause(ob, keep)]
        stall = stall + 1 if s.calls == before else 0
    return None
