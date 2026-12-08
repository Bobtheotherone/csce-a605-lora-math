"""runs9/tifree/tigreedy_ab.py (2026-12-03 13:2x): the TI greedy of tigreedy.py on the FREE ABELIAN group
(elements = sorted tuples of (atom, coeff)); same (Phi), same propagation, same conflict log.  Exploratory."""
import sys
import tigreedy as T


def mul(a, b):
    d = dict(a)
    for g, k in b:
        d[g] = d.get(g, 0) + k
        if d[g] == 0:
            del d[g]
    return tuple(sorted(d.items()))


def inv(a):
    return tuple((g, -k) for g, k in a)


T.mul = mul
T.inv = inv


class TIab(T.TI):
    def fresh(self):
        self.ngen += 1
        return ((self.ngen, 1),)


if __name__ == "__main__":
    import json, time
    levels, maxp = int(sys.argv[1]), int(sys.argv[2])
    M = TIab(); elems = [()]; seen = {()}
    t0 = time.time()
    for lev in range(levels):
        cur = list(elems); new = []
        for x in cur:
            for y in cur:
                p = M.prod(x, y)
                if p not in seen:
                    seen.add(p); new.append(p)
                if len(M.F) > maxp or M.conflicts: break
            if len(M.F) > maxp or M.conflicts: break
        elems += new
        for u in [u for u in list(M.F) if u not in M.C and inv(M.F[u]) not in M.F]:
            if M.conflicts: break
            ai = inv(M.F[u])
            if ai not in M.F:
                M.define(ai, M.fresh(), ("fresh-c",)); M.propagate()
        print(json.dumps({"level": lev + 1, "points": len(M.F), "C": len(M.C), "forced": M.nforced,
                          "conflicts": len(M.conflicts), "secs": round(time.time() - t0, 1)}), flush=True)
        if M.conflicts or len(M.F) > maxp: break
    for c in M.conflicts[:3]: print(c)
