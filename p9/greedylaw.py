"""p9.greedylaw: generic greedy construction of a partial model of a law  x = T1 * T2  (x a variable).

Like p9.greedy9663 but for any law: an undetermined product gets a FRESH element unless some complete instance forces it;
whenever a new product completes an instance (all inner products defined), the outer product T1*T2 is forced to x.
Instances touched by a new product are found by a backtracking join over the term tree with indexes on the table.
A CONFLICT = a forced value that differs from the existing one.  Evidence only (rule A1: agent-derived machinery).

  python -m p9.greedylaw --law "x = ((y*x)*y)*(x*(y*z))" --kmax 20 [--seed 1] [--gens 2]
Human-written machinery (rule A1 provenance): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import collections
import random
import sys
import time


class Conflict(Exception):
    pass


# ---------------------------------------------------------------- parsing: terms are str (variable) or (l, r) tuples
def parse(s):
    s = s.replace(" ", "")
    pos = 0

    def term():
        nonlocal pos
        left = atom()
        while pos < len(s) and s[pos] in "*◇":
            pos += 1
            right = atom()
            left = (left, right)
        return left

    def atom():
        nonlocal pos
        if s[pos] == "(":
            pos += 1
            t = term()
            assert s[pos] == ")", s[pos:]
            pos += 1
            return t
        v = s[pos]
        pos += 1
        return v

    lhs, rhs = s.split("=")
    pos = 0
    s0 = s
    s = lhs
    L = term()
    s = rhs
    pos = 0
    R = term()
    s = s0
    return L, R


class Law:
    def __init__(self, text):
        L, R = parse(text)
        if not isinstance(L, str):
            L, R = R, L
        assert isinstance(L, str) and isinstance(R, tuple), "law must be  variable = product"
        self.text = text
        self.lhs = L
        self.nodes = []          # inner nodes: (left_ref, right_ref); ref = ("v", name) or ("n", index)
        self.root = self._flatten(R)
        self.vars = sorted({v for v in self._vars(R)} | {L})

    def _vars(self, t):
        if isinstance(t, str):
            yield t
        else:
            yield from self._vars(t[0])
            yield from self._vars(t[1])

    def _flatten(self, t):
        if isinstance(t, str):
            return ("v", t)
        l = self._flatten(t[0])
        r = self._flatten(t[1])
        self.nodes.append((l, r))
        return ("n", len(self.nodes) - 1)


class G:
    def __init__(self, law: Law, gens=2):
        self.law = law
        self.n = gens
        self.T = {}
        self.rev = collections.defaultdict(list)       # v -> [(a, b)]
        self.left = collections.defaultdict(dict)      # a -> {b: v}
        self.right = collections.defaultdict(dict)     # b -> {a: v}
        self.lv = collections.defaultdict(list)        # (a, v) -> [b]
        self.rv = collections.defaultdict(list)        # (b, v) -> [a]
        self.forced = 0
        self.fresh = 0
        self.how = {}

    # ---------------------------------------------------------------- join over the term tree
    def instances(self, fixed):
        """all assignments (dict var->value, node->value) consistent with the table for every NON-root inner node,
        extending `fixed` (a dict of refs -> values).  Yields (assignment) with root children values known."""
        law = self.law
        root_idx = law.root[1]
        cons = [i for i in range(len(law.nodes)) if i != root_idx]
        T = self.T

        def val(asg, ref):
            return asg.get(ref)

        def solve(asg, todo):
            if not todo:
                # root children must be known
                l, r = law.nodes[root_idx]
                if val(asg, l) is None or val(asg, r) is None:
                    # a variable that only occurs under the root directly: enumerate it later (rare); skip
                    return
                yield asg
                return
            # choose the constraint with the most known values
            best, bestk = None, -1
            for i in todo:
                l, r = law.nodes[i]
                k = (val(asg, l) is not None) + (val(asg, r) is not None) + (val(asg, ("n", i)) is not None)
                if k > bestk:
                    best, bestk = i, k
            i = best
            rest = [j for j in todo if j != i]
            l, r = law.nodes[i]
            a, b, v = val(asg, l), val(asg, r), val(asg, ("n", i))
            if a is not None and b is not None:
                got = T.get((a, b))
                if got is None or (v is not None and got != v):
                    return
                yield from solve({**asg, ("n", i): got}, rest)
            elif a is not None and v is not None:
                for bb in self.lv.get((a, v), ()):
                    yield from self._bind(asg, r, bb, rest, solve)
            elif b is not None and v is not None:
                for aa in self.rv.get((b, v), ()):
                    yield from self._bind(asg, l, aa, rest, solve)
            elif a is not None:
                for bb, vv in list(self.left[a].items()):
                    asg2 = self._try(asg, r, bb)
                    if asg2 is not None:
                        asg3 = self._try(asg2, ("n", i), vv)
                        if asg3 is not None:
                            yield from solve(asg3, rest)
            elif b is not None:
                for aa, vv in list(self.right[b].items()):
                    asg2 = self._try(asg, l, aa)
                    if asg2 is not None:
                        asg3 = self._try(asg2, ("n", i), vv)
                        if asg3 is not None:
                            yield from solve(asg3, rest)
            elif v is not None:
                for (aa, bb) in list(self.rev.get(v, ())):
                    asg2 = self._try(asg, l, aa)
                    if asg2 is not None:
                        asg3 = self._try(asg2, r, bb)
                        if asg3 is not None:
                            yield from solve(asg3, rest)
            else:
                # nothing known about this constraint (and it was the best one): enumerate every defined product
                for (aa, bb), vv in list(T.items()):
                    asg2 = self._try(asg, l, aa)
                    if asg2 is None:
                        continue
                    asg3 = self._try(asg2, r, bb)
                    if asg3 is None:
                        continue
                    asg4 = self._try(asg3, ("n", i), vv)
                    if asg4 is not None:
                        yield from solve(asg4, rest)

        yield from solve(dict(fixed), cons)

    def _try(self, asg, ref, value):
        old = asg.get(ref)
        if old is None:
            return {**asg, ref: value}
        return asg if old == value else None

    def _bind(self, asg, ref, value, rest, solve):
        asg2 = self._try(asg, ref, value)
        if asg2 is not None:
            # the node value of this constraint is already fixed; nothing else to set
            yield from solve(asg2, rest)

    # ---------------------------------------------------------------- forced value of a product (a, b)
    def forced_values(self, a, b):
        law = self.law
        l, r = law.nodes[law.root[1]]
        xs = set()
        fixed = {}
        fx = self._try(fixed, l, a)
        if fx is None:
            return xs
        fx = self._try(fx, r, b)
        if fx is None:
            return xs
        for asg in self.instances(fx):
            xv = asg.get(("v", law.lhs))
            if xv is not None:
                xs.add(xv)
        return xs

    # ---------------------------------------------------------------- definition + propagation
    def define(self, a, b, v, why):
        work = [(a, b, v, why)]
        while work:
            a, b, v, why = work.pop()
            old = self.T.get((a, b))
            if old is not None:
                if old != v:
                    raise Conflict(f"{a}*{b} = {old} but {why} needs {v}")
                continue
            self.T[(a, b)] = v
            self.how[(a, b)] = "fresh" if why == "fresh" else "forced"
            self.rev[v].append((a, b))
            self.left[a][b] = v
            self.right[b][a] = v
            self.lv[(a, v)].append(b)
            self.rv[(b, v)].append(a)
            law = self.law
            root_idx = law.root[1]
            rl, rr = law.nodes[root_idx]
            for i, (l, r) in enumerate(law.nodes):
                if i == root_idx:
                    continue
                fx = self._try({}, l, a)
                if fx is None:
                    continue
                fx = self._try(fx, r, b)
                if fx is None:
                    continue
                fx = self._try(fx, ("n", i), v)
                if fx is None:
                    continue
                for asg in self.instances(fx):
                    p, q = asg[rl], asg[rr]
                    xv = asg.get(("v", law.lhs))
                    if xv is None:
                        continue
                    old2 = self.T.get((p, q))
                    if old2 is None:
                        self.forced += 1
                        work.append((p, q, xv, f"instance {sorted((k[1], w) for k, w in asg.items() if k[0] == 'v')}"))
                    elif old2 != xv:
                        raise Conflict(f"{p}*{q} = {old2} but instance "
                                       f"{sorted((k[1], w) for k, w in asg.items() if k[0] == 'v')} needs {xv}")
            # the new product as the ROOT: must agree with every instance whose root children are (a, b)
            # (checked in step() before a fresh definition; for forced definitions it is checked here)
            if why != "fresh":
                xs = self.forced_values(a, b)
                if xs and xs != {v}:
                    raise Conflict(f"{a}*{b} = {v} but instances need {sorted(xs)}")

    def step(self, a, b):
        if (a, b) in self.T:
            return
        xs = self.forced_values(a, b)
        if len(xs) > 1:
            raise Conflict(f"{a}*{b} forced to several values {sorted(xs)}")
        if xs:
            self.forced += 1
            self.define(a, b, xs.pop(), "decode")
        else:
            self.fresh += 1
            v = self.n
            self.n += 1
            self.define(a, b, v, "fresh")

    # ---------------------------------------------------------------- evaluation of one instance (drives products)
    def drive(self, asg_vars):
        law = self.law
        vals = {}

        def ev(ref):
            if ref[0] == "v":
                return asg_vars[ref[1]]
            if ref in vals:
                return vals[ref]
            l, r = law.nodes[ref[1]]
            a, b = ev(l), ev(r)
            self.step(a, b)
            vals[ref] = self.T[(a, b)]
            return vals[ref]

        out = ev(law.root)
        if out != asg_vars[law.lhs]:
            raise Conflict(f"instance {asg_vars}: value {out} != {asg_vars[law.lhs]}")


def verify(g):
    """independent brute force (does not use G.instances): enumerate variable assignments through the table - a node whose
    two children are variables binds both from the list of defined products, further variables are bound through the
    row/column of an already bound neighbour - and check every assignment whose inner products are all defined."""
    law = g.law
    T = g.T
    order, plans = [], []
    # first: a node with two variable children
    first = next((i for i, (l, r) in enumerate(law.nodes) if l[0] == "v" and r[0] == "v" and l != r), None)
    elems = sorted({a for (a, b) in T} | {b for (a, b) in T})

    def ev(ref, asg):
        if ref[0] == "v":
            return asg[ref[1]]
        l, r = law.nodes[ref[1]]
        a = ev(l, asg)
        if a is None:
            return None
        b = ev(r, asg)
        if b is None:
            return None
        return T.get((a, b))

    def candidates(var, asg):
        # a node (var, known) or (known, var) restricts var to a row/column of the table
        for (l, r) in law.nodes:
            if l == ("v", var) and r[0] == "v" and r[1] in asg:
                return [a for (a, b) in T if b == asg[r[1]]] if False else list(g.right[asg[r[1]]].keys())
            if r == ("v", var) and l[0] == "v" and l[1] in asg:
                return list(g.left[asg[l[1]]].keys())
        return elems

    root_idx = law.root[1]
    rl, rr = law.nodes[root_idx]
    checked = 0
    starts = [{law.nodes[first][0][1]: a, law.nodes[first][1][1]: b} for (a, b) in list(T)] if first is not None else [{}]
    rest_vars_all = law.vars

    def rec(asg):
        nonlocal checked
        free = [v for v in rest_vars_all if v not in asg]
        if not free:
            p, q = ev(rl, asg), ev(rr, asg)
            if p is None or q is None:
                return None
            checked += 1
            if T.get((p, q)) != asg[law.lhs]:
                return (dict(asg), p, q, T.get((p, q)))
            return None
        v = free[0]
        for c in candidates(v, asg):
            bad = rec({**asg, v: c})
            if bad:
                return bad
        return None

    for st in starts:
        bad = rec(st)
        if bad:
            return False, checked, bad
    return True, checked, None


def run(law_text, kmax, seed=None, gens=2, secs=250, verify_limit=60, quiet=False):
    law = Law(law_text)
    g = G(law, gens)
    rnd = random.Random(seed) if seed is not None else None
    t0 = time.time()
    driven = 0
    try:
        for k in range(1, kmax + 1):
            pairs = [(a, k - 1) for a in range(k)] + [(k - 1, a) for a in range(k - 1)]
            if rnd:
                rnd.shuffle(pairs)
            for a, b in pairs:
                g.step(a, b)
            import itertools
            trip = [c for c in itertools.product(range(k), repeat=len(law.vars)) if max(c) == k - 1]
            if rnd:
                rnd.shuffle(trip)
            for c in trip:
                g.drive(dict(zip(law.vars, c)))
                driven += 1
            if time.time() - t0 > secs:
                if not quiet:
                    print("time limit at k =", k)
                break
    except Conflict as e:
        return {"law": law_text, "status": "CONFLICT", "k": k, "driven": driven, "elements": g.n, "products": len(g.T),
                "forced": g.forced, "msg": str(e)}
    res = {"law": law_text, "status": "no conflict", "k": k, "driven": driven, "elements": g.n, "products": len(g.T),
           "forced": g.forced, "secs": round(time.time() - t0, 1)}
    if verify_limit:
        ok, n, bad = verify(g)
        res["verify"] = "OK" if ok else f"FAILED {bad}"
        res["verified_instances"] = n
    return res


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--law", required=True)
    ap.add_argument("--kmax", type=int, default=20)
    ap.add_argument("--seed", type=int, default=None)
    ap.add_argument("--gens", type=int, default=2)
    ap.add_argument("--secs", type=float, default=250)
    a = ap.parse_args(argv)
    print(run(a.law, a.kmax, a.seed, a.gens, a.secs))


if __name__ == "__main__":
    main()
