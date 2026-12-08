"""Independent check of a ti9663 greedy state: evaluate the E9663 law x = y*((z*y)*(x*(x*y))) DIRECTLY in the TI
magma a*b = a f(a^-1 b), using only defined values of f, over many (x, y, z) from the visited set; count instances
that are fully defined and those that fail.  Also: randomized schedules (define f at random points, random order)."""
import random, sys, json
import ti9663 as T
from ti9663 import mul, inv


def prod_def(M, a, b):
    q = mul(inv(a), b)
    v = M.F.get(q)
    return None if v is None else mul(a, v)


def law_check(M, pts, ntrip, rng):
    full = bad = 0
    pts = list(pts)
    for _ in range(ntrip):
        x, y, z = rng.choice(pts), rng.choice(pts), rng.choice(pts)
        xy = prod_def(M, x, y)
        if xy is None: continue
        xxy = prod_def(M, x, xy)
        zy = prod_def(M, z, y)
        if xxy is None or zy is None: continue
        w = prod_def(M, zy, xxy)
        if w is None: continue
        r = prod_def(M, y, w)
        if r is None: continue
        full += 1
        if r != x:
            bad += 1
    return full, bad


def bfs(M, levels, maxp):
    elems = [()]; seen = {()}
    for lev in range(levels):
        cur = list(elems); new = []
        for x in cur:
            for y in cur:
                p = M.prod(x, y)
                if p not in seen: seen.add(p); new.append(p)
                if len(M.F) > maxp or M.conflicts: return elems + new
        elems += new
    return elems


def random_word(rng, ngen, L):
    w = ()
    for _ in range(L):
        g = rng.randint(1, ngen) * rng.choice((1, -1))
        w = mul(w, (g,))
    return w


if __name__ == "__main__":
    mode = sys.argv[1]
    rng = random.Random(int(sys.argv[2]))
    M = T.TI9663()
    if mode == "bfs":
        elems = bfs(M, int(sys.argv[3]), int(sys.argv[4]))
        pts = set(elems) | set(M.F) | set(M.F.values())
        full, bad = law_check(M, pts, int(sys.argv[5]), rng)
        print(json.dumps({"mode": mode, "points": len(M.F), "forced": M.nforced, "conflicts": len(M.conflicts),
                          "law_full": full, "law_bad": bad}))
    elif mode == "random":
        # random schedule: products of random visited elements, and f at random words over existing generators
        steps, maxp = int(sys.argv[3]), int(sys.argv[4])
        elems = [()]
        for i in range(steps):
            if M.conflicts or len(M.F) > maxp: break
            r = rng.random()
            if r < 0.5:
                x, y = rng.choice(elems), rng.choice(elems)
                elems.append(M.prod(x, y))
            elif r < 0.8:
                t = random_word(rng, max(1, M.ngen), rng.randint(1, 4))
                M.val(t); elems.append(t)
            else:
                # adversarial: d in Col times an existing value  (candidate forced point)
                if M.Col and M.F:
                    d = rng.choice(list(M.Col)); q = rng.choice(list(M.F))
                    p = mul(d, M.F[q]); M.val(p); elems.append(p)
        pts = set(elems) | set(M.F)
        full, bad = law_check(M, pts, 200000, rng)
        print(json.dumps({"mode": mode, "seed": sys.argv[2], "points": len(M.F), "forced": M.nforced,
                          "conflicts": len(M.conflicts), "law_full": full, "law_bad": bad}))
        for c in M.conflicts[:2]:
            print(json.dumps(c, default=str)[:700])
