"""injnorm.py: normalisation with the injectivity of f_s (agent-derived tool, 2026-12-02 ~16:40).
f_s(x) = x*(x*s) is one-to-one in every model of E9663 (the law gives x = y*((z*y)*f_y(x))) and in every GA state
(proved invariant 'inj'). So in any pattern, x*s = p, x*p = f, x'*s = p', x'*p' = f forces x = x'. inj_normalize
applies this merge (and functionality, via pre.normalize) to a fixpoint; None if the pending pair becomes defined.
  python3 injnorm.py TARGETS.txt  -> how many targets change / become vacuous"""
import sys

import pre


def inj_normalize(atoms):
    cur = pre.normalize(list(atoms))
    while cur is not None:
        T = {(x, y): z for (x, y, z) in cur}
        groups = {}
        for (x, s, p) in cur:
            f = T.get((x, p))
            if f is not None:
                groups.setdefault((s, f), set()).add(x)
        eqs = []
        for g in groups.values():
            if len(g) > 1:
                g = sorted(g)
                eqs += [("=", g[0], v) for v in g[1:]]
        if not eqs:
            return cur
        cur = pre.normalize(list(cur) + eqs)
    return None


if __name__ == "__main__":
    import closure2 as C2
    import collections
    st = collections.Counter()
    shrink = []
    for line in open(sys.argv[1]):
        p = line.rstrip("\n").split("\t")
        D = pre.normalize(C2.parse_spec(p[2]))
        if D is None:
            st["vacuous before"] += 1
            continue
        E = inj_normalize(D)
        if E is None:
            st["VACUOUS by inj"] += 1
        elif len(E) < len(D):
            st["smaller"] += 1
            shrink.append(len(D) - len(E))
        else:
            st["unchanged"] += 1
    shrink.sort()
    print(dict(st), "atoms removed: median", shrink[len(shrink) // 2] if shrink else 0, "max", shrink[-1] if shrink else 0)
