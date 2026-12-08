"""g23357.py: independent greedy construction for E23357  x = ((y*x)*y)*(x*(y*z))  with provenance tracking.
Same schedule as p9.greedylaw (level k: all pairs with k-1, then all instances with max = k-1), written separately to
cross-check its "no conflict".  Every product records its kind: 'fresh' (new element) or 'forced' by an instance
(x, y, z) whose root pair it is; for every forced product we record the kinds of the instance's 4 inner products
a = y*x, b = a*y, c = y*z, d = x*c.  Evidence only (rule A1: agent-derived machinery), 2026-12-02."""
import collections, itertools, json, sys, time, random

class Conflict(Exception):
    pass

class G:
    def __init__(self, gens):
        self.n = gens
        self.T = {}
        self.kind = {}
        self.born = {}                       # element -> pair it was born from (fresh)
        self.row = collections.defaultdict(dict)     # a -> {b: v}
        self.col = collections.defaultdict(dict)     # b -> {a: v}
        self.rl = collections.defaultdict(set)       # (a, v) -> {b : a*b = v}
        self.rev = collections.defaultdict(set)      # v -> {(a, b)}
        self.stats = collections.Counter()
        self.forced_log = []
        self.why = {}

    def instances_with(self, p, q, v):
        """complete instances (x, y, z) that use the product p*q = v at an inner position"""
        T = self.T
        out = set()
        # A: y*x = a with (y, x) = (p, q)
        y, x, a = p, q, v
        b = T.get((a, y))
        if b is not None:
            for z, c in self.row[y].items():
                d = T.get((x, c))
                if d is not None:
                    out.add((x, y, z))
        # B: a*y = b with (a, y) = (p, q): x with y*x = a
        a, y = p, q
        for x in self.rl[(y, a)]:
            for z, c in self.row[y].items():
                d = T.get((x, c))
                if d is not None:
                    out.add((x, y, z))
        # C: y*z = c with (y, z) = (p, q)
        y, z, c = p, q, v
        for x, d in self.col[c].items():
            a = T.get((y, x))
            if a is not None and (a, y) in T:
                out.add((x, y, z))
        # D: x*c = d with (x, c) = (p, q): y*z = c
        x, c = p, q
        for (y, z) in self.rev[c]:
            a = T.get((y, x))
            if a is not None and (a, y) in T:
                out.add((x, y, z))
        return out

    def inner(self, x, y, z):
        T = self.T
        a = T[(y, x)]; b = T[(a, y)]; c = T[(y, z)]; d = T[(x, c)]
        return a, b, c, d

    def root_values(self, p, q):
        """x values of complete instances whose root pair is (p, q)"""
        T = self.T
        xs = set()
        # p = b = a*y, q = d = x*c with c = y*z, a = y*x
        for (a, y) in self.rev[p]:
            for x in self.rl[(y, a)]:
                for z, c in self.row[y].items():
                    if T.get((x, c)) == q:
                        xs.add(x)
        return xs

    def put(self, a, b, v, kind, why=None):
        work = [(a, b, v, kind, why)]
        while work:
            a, b, v, kind, why = work.pop()
            old = self.T.get((a, b))
            if old is not None:
                if old != v:
                    raise Conflict(f"{a}*{b} = {old} ({self.kind[(a, b)]}) but {kind} {why} needs {v}")
                continue
            if kind == "forced":
                xs = self.root_values(a, b)          # includes the forcing instance itself once defined
            self.T[(a, b)] = v
            self.kind[(a, b)] = kind
            self.row[a][b] = v
            self.col[b][a] = v
            self.rl[(a, v)].add(b)
            self.rev[v].add((a, b))
            self.stats[kind] += 1
            if kind == "forced":
                self.why[(a, b)] = why
                x, y, z = why
                ia = self.inner(x, y, z)
                ks = tuple(self.kind[pp] for pp in ((y, x), (ia[0], y), (y, z), (x, ia[2])))
                self.stats["pattern " + "".join("F" if k == "forced" else "n" for k in ks)] += 1
            for (x, y, z) in self.instances_with(a, b, v):
                a2, b2, c2, d2 = self.inner(x, y, z)
                old2 = self.T.get((b2, d2))
                if old2 is None:
                    work.append((b2, d2, x, "forced", (x, y, z)))
                elif old2 != x:
                    raise Conflict(f"root {b2}*{d2} = {old2} ({self.kind[(b2, d2)]}) but instance {(x, y, z)} needs {x}")

    def step(self, a, b):
        if (a, b) in self.T:
            return self.T[(a, b)]
        xs = self.root_values(a, b)
        if len(xs) > 1:
            raise Conflict(f"{a}*{b} forced to several values {sorted(xs)}")
        if xs:
            self.put(a, b, xs.pop(), "decode")
        else:
            v = self.n
            self.n += 1
            self.born[v] = (a, b)
            self.put(a, b, v, "fresh")
        return self.T[(a, b)]

    def drive(self, x, y, z):
        a = self.step(y, x); b = self.step(a, y); c = self.step(y, z); d = self.step(x, c)
        r = self.step(b, d)
        if r != x:
            raise Conflict(f"instance {(x, y, z)} evaluates to {r}")

def run(kmax, gens=2, seed=None, secs=250):
    g = G(gens)
    rnd = random.Random(seed) if seed is not None else None
    t0 = time.time()
    k = 0
    try:
        for k in range(1, kmax + 1):
            pairs = [(a, k - 1) for a in range(k)] + [(k - 1, a) for a in range(k - 1)]
            if rnd: rnd.shuffle(pairs)
            for a, b in pairs:
                if a < g.n and b < g.n:
                    g.step(a, b)
            trip = [c for c in itertools.product(range(k), repeat=3) if max(c) == k - 1]
            if rnd: rnd.shuffle(trip)
            for (x, y, z) in trip:
                g.drive(x, y, z)
            if time.time() - t0 > secs:
                break
        status = "no conflict"
    except Conflict as e:
        status = f"CONFLICT at k={k}: {e}"
    return g, {"status": status, "k": k, "elements": g.n, "products": len(g.T), "secs": round(time.time() - t0, 1),
               "stats": dict(g.stats)}

if __name__ == "__main__":
    kmax = int(sys.argv[1]); seed = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] != "-" else None
    g, r = run(kmax, seed=seed, secs=float(sys.argv[3]) if len(sys.argv) > 3 else 250)
    print(json.dumps(r))
