"""runs9/e23357x/cc23357.py (2026-12-03): ground CONGRUENCE CLOSURE for E23357  x = ((y*x)*y)*(x*(y*z))
on a growing finite set of terms over two generators.  Agent-derived (rule A1); evidence only.

The greedy (g23357) gives a product a FRESH value unless a complete instance forces it, and calls a later forced value
a CONFLICT.  Here a forced value that differs from the stored one is MERGED (union-find with congruence: equal
operand classes give equal products).  Every merge is a consequence of the law, so if the two generators ever fall
into one class, E23357 implies x = y (collapse).  If they never do, that is (weak) evidence for a nontrivial model.

Schedule: the greedy's level schedule (level k: all products with element k-1, then every triple with max = k-1 is
driven, i.e. its inner products are created), with a full saturation after each batch.
  python runs9/e23357x/cc23357.py KMAX [SECS] [extra]
"""
import collections
import json
import sys
import time


class CC:
    def __init__(self):
        self.parent = []
        self.T = {}
        self.uses = []
        self.nmerge = 0
        self.merges_log = []

    def new(self):
        i = len(self.parent)
        self.parent.append(i)
        self.uses.append(set())
        return i

    def find(self, a):
        p = self.parent
        r = a
        while p[r] != r:
            r = p[r]
        while p[a] != r:
            p[a], a = r, p[a]
        return r

    def get(self, a, b):
        v = self.T.get((self.find(a), self.find(b)))
        return None if v is None else self.find(v)

    def setp(self, a, b, v):
        a, b = self.find(a), self.find(b)
        old = self.T.get((a, b))
        if old is not None:
            self.union(old, v, ("set", a, b))
            return
        self.T[(a, b)] = v
        self.uses[a].add((a, b))
        self.uses[b].add((a, b))

    def union(self, x, y, why=None):
        pend = [(x, y, why)]
        while pend:
            a, b, w = pend.pop()
            ra, rb = self.find(a), self.find(b)
            if ra == rb:
                continue
            if len(self.uses[ra]) > len(self.uses[rb]):
                ra, rb = rb, ra
            self.parent[ra] = rb
            self.nmerge += 1
            if len(self.merges_log) < 200000:
                self.merges_log.append((ra, rb, w))
            for key in list(self.uses[ra]):
                v = self.T.get(key)
                if v is None:
                    continue
                if self.find(key[0]) == key[0] and self.find(key[1]) == key[1]:
                    continue                                   # still canonical (other operand)
                del self.T[key]
                nk = (self.find(key[0]), self.find(key[1]))
                old = self.T.get(nk)
                if old is not None:
                    pend.append((old, v, ("cong", nk)))
                else:
                    self.T[nk] = v
                    self.uses[nk[0]].add(nk)
                    self.uses[nk[1]].add(nk)
            self.uses[ra] = set()

    def prod(self, a, b):
        """a*b, creating a fresh class if unknown"""
        v = self.get(a, b)
        if v is None:
            v = self.new()
            self.setp(a, b, v)
        return self.find(v)

    def saturate(self, cap_rounds=50):
        """apply every complete law instance until nothing changes (forced products are defined, conflicts merged)"""
        rounds = 0
        while rounds < cap_rounds:
            rounds += 1
            rows = collections.defaultdict(dict)
            f = self.find
            for (a, b), v in self.T.items():
                rows[a][b] = f(v)
            acts = []
            for y, row in rows.items():
                for x, a in row.items():
                    ra = rows.get(a)
                    if ra is None:
                        continue
                    b = ra.get(y)
                    if b is None:
                        continue
                    rb = rows.get(b, {})
                    rx = rows.get(x)
                    if rx is None:
                        continue
                    for z, c in row.items():
                        d = rx.get(c)
                        if d is None:
                            continue
                        r = rb.get(d)
                        if r is None:
                            acts.append(("set", b, d, x, (x, y, z)))
                        elif r != x:
                            acts.append(("merge", r, x, None, (x, y, z)))
            if not acts:
                return rounds
            for kind, p, q, x, inst in acts:
                if kind == "set":
                    self.setp(p, q, x)
                else:
                    self.union(p, q, ("law", inst))
        return rounds

    def classes(self):
        return len({self.find(i) for i in range(len(self.parent))})


def run(kmax, secs, extra=False):
    cc = CC()
    g0, g1 = cc.new(), cc.new()
    elems = [g0, g1]
    t0 = time.time()
    k = 0
    status = "running"
    for k in range(1, kmax + 1):
        while len(elems) < k:
            break
        if k > len(elems):
            # the level schedule uses the k-th created class; take creation order
            elems = list(range(len(cc.parent)))
        cur = elems[:k]
        for a in cur:
            cc.prod(a, cur[-1])
            cc.prod(cur[-1], a)
        cc.saturate()
        for x in cur:
            for y in cur:
                for z in cur:
                    if max(cur.index(x), cur.index(y), cur.index(z)) != k - 1:
                        continue
                    a = cc.prod(y, x)
                    b = cc.prod(a, y)
                    c = cc.prod(y, z)
                    d = cc.prod(x, c)
                    r = cc.get(b, d)
                    if r is None:
                        cc.setp(b, d, x)
                    elif r != cc.find(x):
                        cc.union(r, x, ("drive", (x, y, z)))
        cc.saturate()
        elems = list(range(len(cc.parent)))
        collapsed = cc.find(g0) == cc.find(g1)
        print(json.dumps({"k": k, "nodes": len(cc.parent), "classes": cc.classes(), "products": len(cc.T),
                          "merges": cc.nmerge, "g0~g1": collapsed, "secs": round(time.time() - t0, 1)}), flush=True)
        if collapsed:
            status = "COLLAPSE"
            break
        if time.time() - t0 > secs:
            status = "time"
            break
    return cc, status, k


if __name__ == "__main__":
    kmax = int(sys.argv[1])
    secs = float(sys.argv[2]) if len(sys.argv) > 2 else 600
    cc, status, k = run(kmax, secs)
    print(json.dumps({"status": status, "k": k, "merges": cc.nmerge,
                      "first_merges": [str(m) for m in cc.merges_log[:10]]}), flush=True)
