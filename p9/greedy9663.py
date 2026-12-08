"""p9.greedy9663: greedy construction of a partial model of E9663  x = y*((z*y)*(x*(x*y)))  (infinite side open).

A partial operation T on 0..n-1 is extended one product at a time; an undetermined product gets a FRESH element; every
law instance whose four inner products are defined forces its outer product y*P4 := x (recursively).  A CONFLICT is a
forced value that differs from an existing one.  If the process runs without conflict while every pair (a, b) is
eventually defined (dovetailed order), that is evidence for a nontrivial infinite model; it proves nothing by itself.
A conflict shows a concrete configuration that the free model must avoid (or that forces collapse).

Law instance (x, y, z):  P1 = z*y, P2 = x*y, P3 = x*P2, P4 = P1*P3, and then y*P4 = x is required.

  python -m p9.greedy9663 --steps 20000 [--order dovetail|bfs] [--gens 2]
Human-written machinery (rule A1 provenance): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import collections
import sys
import time


class Conflict(Exception):
    pass


class G:
    def __init__(self, gens=2):
        self.n = gens
        self.T = {}                                  # (a, b) -> v
        self.rev = collections.defaultdict(list)     # v -> [(a, b)]
        self.left = collections.defaultdict(dict)    # a -> {b: v}   (row a)
        self.right = collections.defaultdict(dict)   # b -> {a: v}   (column b: a*b)
        self.forced = 0
        self.fresh = 0
        self.log = []
        self.how = {}
        self.when = {}
        self.clock = 0

    def get(self, a, b):
        return self.T.get((a, b))

    def new(self):
        v = self.n
        self.n += 1
        return v

    # --- forced value of y*w: all (x, z) with w = (z*y)*(x*(x*y)) -------------------------------------------
    def forced_value(self, y, w):
        xs = set()
        for (p, q) in self.rev.get(w, ()):
            # p = z*y for some z ?  q = x*(x*y) for some x ?
            if not self.right[y] or p not in set(self.right[y].values()):
                continue
            for (x, q2) in self.rev.get(q, ()):
                # q = x * q2 with q2 = x*y
                if self.T.get((x, y)) == q2:
                    xs.add(x)
        return xs

    def define(self, a, b, v, why):
        """insert a*b = v and propagate with an explicit work list (cascades can be deep)."""
        work = [(a, b, v, why)]
        while work:
            a, b, v, why = work.pop()
            old = self.T.get((a, b))
            if old is not None:
                if old != v:
                    raise Conflict(f"{a}*{b} = {old} but {why} forces {v}")
                continue
            self.T[(a, b)] = v
            self.how[(a, b)] = why if why in ("fresh", "decode") else "law"
            self.clock += 1
            self.when[(a, b)] = self.clock
            self.rev[v].append((a, b))
            self.left[a][b] = v
            self.right[b][a] = v
            self._work = work
            self.propagate(a, b, v)

    def require(self, y, p4, x, why):
        """y*p4 must be x."""
        old = self.T.get((y, p4))
        if old is None:
            self.forced += 1
            self._work.append((y, p4, x, why))
        elif old != x:
            raise Conflict(f"{y}*{p4} = {old} but law instance {why} needs {x}")

    def finish(self, x, y, z, p1, p3):
        p4 = self.T.get((p1, p3))
        if p4 is not None:
            self.require(y, p4, x, f"(x={x},y={y},z={z})")

    def propagate(self, a, b, v):
        T = self.T
        # new product as P1 = z*y  (z=a, y=b)
        y, p1 = b, v
        for x, p2 in list(self.right[y].items()):
            p3 = T.get((x, p2))
            if p3 is not None:
                self.finish(x, y, a, p1, p3)
        # as P2 = x*y  (x=a, y=b): P3 = a*v
        x, y = a, b
        p3 = T.get((x, v))
        if p3 is not None:
            for z, p1 in list(self.right[y].items()):
                self.finish(x, y, z, p1, p3)
        # as P3 = x*P2 with P2 = b = x*y (x=a)
        x, p3 = a, v
        for y, p2 in list(self.left[x].items()):
            if p2 == b:
                for z, p1 in list(self.right[y].items()):
                    self.finish(x, y, z, p1, p3)
        # as P4 = P1*P3 with P1 = a = z*y, P3 = b = x*(x*y)
        p4 = v
        for (z, y) in list(self.rev.get(a, ())):
            for (x, p2) in list(self.rev.get(b, ())):
                if T.get((x, y)) == p2:
                    self.require(y, p4, x, f"(x={x},y={y},z={z})")
        # as P5 = y*P4 (y=a, P4=b): value must agree with every instance  -> checked by forced_value before defining

    def step(self, a, b):
        if (a, b) in self.T:
            return
        xs = self.forced_value(a, b)
        if len(xs) > 1:
            raise Conflict(f"{a}*{b} forced to several values {sorted(xs)}")
        if xs:
            self.forced += 1
            self.define(a, b, xs.pop(), "decode")
        else:
            self.fresh += 1
            self.define(a, b, self.new(), "fresh")


def verify(g, limit=None):
    """brute force over all instances whose four inner products are defined: the outer product must be defined and = x.
    Independent of the propagation code (uses only the final table)."""
    T = g.T
    n_checked = 0
    rows = collections.defaultdict(dict)
    for (a, b), v in T.items():
        rows[b][a] = v          # rows[y][z] = z*y
    for y, col in rows.items():
        for x, p2 in col.items():               # p2 = x*y
            p3 = T.get((x, p2))
            if p3 is None:
                continue
            for z, p1 in col.items():           # p1 = z*y
                p4 = T.get((p1, p3))
                if p4 is None:
                    continue
                n_checked += 1
                p5 = T.get((y, p4))
                if p5 != x:
                    return False, n_checked, (x, y, z, p5)
    return True, n_checked, None


def stats(g):
    """classify every complete law instance by how its code P4 = P1*P3 was defined, and test injectivity of f_y."""
    T = g.T
    rows = collections.defaultdict(dict)
    for (a, b), v in T.items():
        rows[b][a] = v
    kinds = collections.Counter()
    type2 = []
    for y, col in rows.items():
        for x, p2 in col.items():
            p3 = T.get((x, p2))
            if p3 is None:
                continue
            for z, p1 in col.items():
                if (p1, p3) in T:
                    k = g.how[(p1, p3)]
                    kinds[k] += 1
                    if k != "fresh" and len(type2) < 5:
                        type2.append((x, y, z, p1, p3, T[(p1, p3)], k))
    inj_bad = 0
    for y, col in rows.items():
        seen = {}
        for x, p2 in col.items():
            p3 = T.get((x, p2))
            if p3 is None:
                continue
            if p3 in seen and seen[p3] != x:
                inj_bad += 1
            seen[p3] = x
    return kinds, type2, inj_bad


def dovetail():
    k = 0
    while True:
        for a in range(k + 1):
            yield (a, k)
            if a != k:
                yield (k, a)
        k += 1


def instance_order(g, kmax):
    """triples (x, y, z) of elements < k for growing k; yields the four inner products of each instance in order."""
    for k in range(1, kmax + 1):
        for x in range(k):
            for y in range(k):
                for z in range(k):
                    if max(x, y, z) != k - 1:
                        continue
                    yield ("inst", x, y, z)


def mixed_order(g, kmax, seed=None):
    """for k = 1..kmax: first every product of two elements < k (the square), then every instance with max = k-1.
    With a seed, both lists are shuffled at every stage (tests order independence of the greedy construction)."""
    import random
    rnd = random.Random(seed) if seed is not None else None
    for k in range(1, kmax + 1):
        pairs = [(a, k - 1) for a in range(k)] + [(k - 1, a) for a in range(k - 1)]
        if rnd:
            rnd.shuffle(pairs)
        for a, b in pairs:
            g.step(a, b)
        trip = [(x, y, z) for x in range(k) for y in range(k) for z in range(k) if max(x, y, z) == k - 1]
        if rnd:
            rnd.shuffle(trip)
        for x, y, z in trip:
            yield ("inst", x, y, z)


def run_instances(g, a):
    t0 = time.time()
    done = 0
    gen = mixed_order(g, a.kmax, getattr(a, "seed", None)) if a.order == "mixed" else instance_order(g, a.kmax)
    for _, x, y, z in gen:
        if time.time() - t0 > a.secs:
            print("time limit"); break
        g.step(z, y); p1 = g.T[(z, y)]
        g.step(x, y); p2 = g.T[(x, y)]
        g.step(x, p2); p3 = g.T[(x, p2)]
        g.step(p1, p3); p4 = g.T[(p1, p3)]
        g.step(y, p4)
        if g.T[(y, p4)] != x:
            raise Conflict(f"instance ({x},{y},{z}): {y}*{p4} = {g.T[(y, p4)]} != {x}")
        done += 1
        if done % a.report == 0:
            print(f"{done} instances, {g.n} elements, {len(g.T)} products, forced {g.forced}, fresh {g.fresh}, "
                  f"{time.time()-t0:.0f}s", flush=True)
    return done


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--steps", type=int, default=20000)
    ap.add_argument("--gens", type=int, default=2)
    ap.add_argument("--secs", type=float, default=240)
    ap.add_argument("--report", type=int, default=2000)
    ap.add_argument("--order", default="dovetail", choices=["dovetail", "instances", "mixed"])
    ap.add_argument("--kmax", type=int, default=30)
    ap.add_argument("--seed", type=int, default=None)
    a = ap.parse_args(argv)
    g = G(a.gens)
    if a.order in ("instances", "mixed"):
        try:
            done = run_instances(g, a)
        except Conflict as e:
            print("CONFLICT:", e)
            return 1
        print(f"END {done} instances driven, {g.n} elements, {len(g.T)} products, forced {g.forced}, fresh {g.fresh}; no conflict")
        ok, n, bad = verify(g)
        print(f"VERIFY: {'OK' if ok else 'FAILED'}; {n} complete law instances checked by brute force; first failure: {bad}")
        kinds, type2, inj_bad = stats(g)
        print("how the code P4 of each complete instance was defined:", dict(kinds))
        print("instances whose code was NOT fresh (x, y, z, P1, P3, P4, how):", type2)
        print("f_y non-injective pairs:", inj_bad)
        return 0 if ok else 2
    t0 = time.time()
    done = 0
    it = dovetail()
    try:
        while done < a.steps and time.time() - t0 < a.secs:
            p, q = next(it)
            if p >= g.n or q >= g.n:
                # the dovetail ran past the current universe: only happens if no fresh elements were made
                if p >= g.n and q >= g.n:
                    print("universe exhausted (finite closed table?)", g.n)
                    break
                continue
            g.step(p, q)
            done += 1
            if done % a.report == 0:
                print(f"{done} steps, {g.n} elements, {len(g.T)} products, forced {g.forced}, fresh {g.fresh}, "
                      f"{time.time()-t0:.0f}s", flush=True)
    except Conflict as e:
        print("CONFLICT after", done, "steps:", e)
        return 1
    print(f"END {done} steps, {g.n} elements, {len(g.T)} products defined, forced {g.forced}, fresh {g.fresh}; no conflict")
    ok, n, bad = verify(g)
    print(f"VERIFY: {'OK' if ok else 'FAILED'}; {n} complete law instances checked by brute force; first failure: {bad}")
    k = max((max(a, b) for (a, b) in g.T if True), default=0)
    full = 0
    while all((i, j) in g.T for i in range(full + 1) for j in range(full + 1)):
        full += 1
    print(f"the table is complete on 0..{full - 1} (every product of two of these elements is defined)")
    return 0 if ok else 2


if __name__ == "__main__":
    sys.exit(main())


class GA(G):
    """E2-ANTICIPATING variant: Rt+(s) = Rt(s) u {y : s = x*(y*x) for some x}  (in every model of E9663, y lies in
    M*(x*(y*x)) - lemma E2 - so these memberships are certain to hold in the limit).  Codes are tested against Rt+, and
    "virtual" law instances (x, s, *) with P1 = y in Rt+(s) force s*(y*f_s(x)) := x."""

    def __init__(self, gens=2):
        super().__init__(gens)
        self.up = collections.defaultdict(set)       # up[u] = {y : u = x*(y*x)}

    def rtplus(self, s):
        return set(self.right[s].values()) | self.up.get(s, set())

    def forced_value(self, y, w):
        xs = set()
        rp = self.rtplus(y)
        for (p, q) in self.rev.get(w, ()):
            if p not in rp:
                continue
            for (x, q2) in self.rev.get(q, ()):
                if self.T.get((x, y)) == q2:
                    xs.add(x)
        return xs

    def _virtual(self, s, ys):
        """for y in ys (new members of Rt+(s)): every t = y*f with f in F(s) forces s*t := f_s^{-1}(f)."""
        T = self.T
        for y in ys:
            for f, t in list(self.left[y].items()):          # t = y*f
                for (x, q2) in self.rev.get(f, ()):         # f = x*q2, need q2 = x*s
                    if T.get((x, s)) == q2:
                        self.require(s, t, x, f"virtual E2 (s={s}, y={y})")

    def propagate(self, a, b, v):
        super().propagate(a, b, v)
        T = self.T
        # (1) new Up memberships.  New product a*b = v.
        #   as x*q = u with q = y*x:  x = a, q = b, u = v: every y with y*a = b
        new = []
        for y, val in list(self.right[a].items()):           # y*a = val
            if val == b:
                new.append((v, y))
        #   as y*x = q with x*q = u already defined: y = a, x = b, q = v
        u = T.get((b, v))
        if u is not None:
            new.append((u, a))
        for (u, y) in new:
            if y not in self.up[u]:
                self.up[u].add(y)
                if y not in set(self.right[u].values()):
                    self._virtual(u, [y])
        # (2) the new product as t = y*f with y in Up(s), f in F(s): require s*t
        y, f, t = a, b, v
        for s, ys in list(self.up.items()):
            pass                                              # handled via index below
        for s in list(self.upinv.get(y, ())) if hasattr(self, "upinv") else []:
            pass
        # simple (slower) version: scan the s with y in up[s]
        for s in [s for s, ys in self.up.items() if y in ys]:
            for (x, q2) in self.rev.get(f, ()):
                if T.get((x, s)) == q2:
                    self.require(s, t, x, f"virtual E2 new code (s={s})")
        # (3) the new product creates a new F-value f = x*(x*s): as x*s = b? (x=a, s with a*s... ) handled generally:
        #   new f-values: (x, s) = (a, b) -> f = a*v ;  (x, x*s) = (a, b) -> f = v for every s with a*s = b
        cand = []
        fa = T.get((a, v))
        if fa is not None:
            cand.append((b, a, fa))
        for s, val in list(self.left[a].items()):
            if val == b:
                cand.append((s, a, v))
        for (s, x, f) in cand:
            for yy in list(self.up.get(s, ())):
                if yy in set(self.right[s].values()):
                    continue                                   # ordinary instance, already handled by the law propagation
                t = T.get((yy, f))
                if t is not None:
                    self.require(s, t, x, f"virtual E2 new f (s={s})")
