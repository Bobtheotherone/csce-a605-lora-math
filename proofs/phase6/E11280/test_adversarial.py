"""Adversarial structured triples for E11280 in the trace-tree magma.
Usage: test_adversarial.py n_per_worker nproc lfp_every"""
import sys, time, random
from multiprocessing import Pool
from collections import Counter
HERE = r"C:\Users\dimen\AppData\Local\Temp\claude\19cd19359377df48\f5ce81ed-2ce6-42cd-abe2-11f701434e24\scratchpad\verify_E11280"
sys.path.insert(0, HERE)
import e11280 as M

NATOMS = 3


def rtree(rng, maxp, natoms=NATOMS):
    k = rng.randint(0, maxp)
    def go(k):
        if k == 0:
            return rng.randrange(natoms)
        i = rng.randint(0, k - 1)
        return M.pair(go(i), go(k - 1 - i))
    return go(k)


def make_exc(a, zw, o, wm, um):
    """b = <<a,w>,u> with S(zw,a,w), S(o,a,u) so that C(a,b,o): w,u are either the free pair or the actual product."""
    w = M.pair(zw, a) if wm == 0 else M.mul(zw, a)[0]
    u = M.pair(o, a) if um == 0 else M.mul(o, a)[0]
    b = M.pair(M.pair(a, w), u)
    assert M.Cr(a, b, o)
    return b


def rbuild(rng, pool, depth):
    if depth == 0 or rng.random() < 0.3:
        return rng.choice(pool)
    k = rng.random()
    if k < 0.3:
        return M.pair(rbuild(rng, pool, depth - 1), rbuild(rng, pool, depth - 1))
    if k < 0.55:
        return M.mul(rbuild(rng, pool, depth - 1), rbuild(rng, pool, depth - 1))[0]
    a = rbuild(rng, pool, depth - 1)
    return make_exc(a, rbuild(rng, pool, depth - 1), rbuild(rng, pool, depth - 1), rng.randrange(2), rng.randrange(2))


def deep(rng, d, pool):
    """(a,b) with a.b exceptional and C-derivation depth >= d (S(o,a,u) witnessed by a depth d-1 exception)."""
    if d == 1:
        a = rbuild(rng, pool, 1)
        return a, make_exc(a, rbuild(rng, pool, 1), rbuild(rng, pool, 1), rng.randrange(2), rng.randrange(2))
    o, a = deep(rng, d - 1, pool)            # o.a exceptional
    zw = o if rng.random() < 0.5 else rbuild(rng, pool, 1)   # zw=o with wm=1 puts E(a,w) through C as well
    return a, make_exc(a, zw, o, rng.randrange(2), 1)


def template(rng, pool):
    t = rng.randrange(10)
    rb = lambda d=2: rbuild(rng, pool, d)
    if t == 0:                                   # x.y exceptional
        x = rb(); tt = rb(); o = rb(); y = make_exc(x, tt, o, rng.randrange(2), rng.randrange(2))
        z = rng.choice([x, y, tt, o, rb(), M.pair(y, tt), M.mul(x, y)[0], M.mul(y, x)[0]])
    elif t == 1:                                 # z.y exceptional
        z = rb(); tt = rb(); o = rb(); y = make_exc(z, tt, o, rng.randrange(2), rng.randrange(2))
        w = M.mul(z, y)[0]
        x = rng.choice([z, y, tt, o, rb(), w, M.pair(M.pair(y, w), rb()), M.mul(y, w)[0]])
    elif t == 2:                                 # both exceptional (forces x = z)
        x = rb(); tt = rb(); o = rb(); y = make_exc(x, tt, o, rng.randrange(2), rng.randrange(2)); z = x
    elif t == 3:                                 # Claim A near miss: z = <y,<s,y>> so z.y = <<y,<s,y>>,y>
        y = rb(); s = rb(); z = M.pair(y, M.pair(s, y)) if rng.random() < 0.7 else M.pair(y, rb())
        x = rng.choice([rb(), y, z, M.mul(z, y)[0], M.pair(z, y)])
    elif t == 4:                                 # Claim B near miss: y=<o,<s1,o>>, x=<<y,w>,<s2,<y,w>>>, w=z.y
        o = rb(); s1 = rb(); y = M.pair(o, M.pair(s1, o))
        z = rng.choice([rb(), y, o, M.pair(y, M.pair(rb(), y))])
        w = M.mul(z, y)[0]; yw = M.pair(y, w)
        x = M.pair(yw, M.pair(rb(), yw)) if rng.random() < 0.7 else M.pair(yw, rb())
    elif t == 5:                                 # nested x.y exception of depth d
        d = rng.randint(2, 5); x, y = deep(rng, d, pool)
        z = rng.choice([x, rb(), y, M.pair(y, rb()), M.mul(x, y)[0]])
    elif t == 6:                                 # nested z.y exception of depth d
        d = rng.randint(2, 5); z, y = deep(rng, d, pool)
        x = rng.choice([z, rb(), y, M.mul(z, y)[0], M.pair(M.pair(y, M.mul(z, y)[0]), rb())])
    elif t == 7:                                 # random topological build: each var from previous ones
        names = ["x", "y", "z"]; rng.shuffle(names); env = {}
        for nm in names:
            env[nm] = rbuild(rng, pool + list(env.values()) * 3, rng.randint(1, 3))
        x, y, z = env["x"], env["y"], env["z"]
    elif t == 8:                                 # products of one another
        y = rb(); z = rb(); w = M.mul(z, y)[0]; p = M.mul(y, w)[0]
        x = rng.choice([w, p, M.mul(p, rb())[0], M.mul(y, z)[0], y, z, M.pair(p, y)])
        if rng.random() < 0.3:
            z = M.mul(x, y)[0]
    else:                                        # single-atom world with exceptional structure
        a = 0; pool1 = [0, M.pair(0, 0), M.pair(0, M.pair(0, 0)), M.pair(M.pair(0, 0), 0)]
        x = rbuild(rng, pool1, 3); y = make_exc(x, rbuild(rng, pool1, 2), rbuild(rng, pool1, 2), rng.randrange(2), rng.randrange(2))
        z = rng.choice([x, rbuild(rng, pool1, 2), y])
        if rng.random() < 0.5:
            y = make_exc(z, rbuild(rng, pool1, 2), x, rng.randrange(2), rng.randrange(2))
    return t, x, y, z


def work(args):
    nper, seed, lfp_every = args
    rng = random.Random(seed)
    M.init_store(NATOMS)
    pool = list(range(NATOMS)) + [rtree(rng, 3) for _ in range(20)]
    st = Counter(); fails = []
    for it in range(nper):
        t, x, y, z = template(rng, pool)
        ok, (e1, e2, e3, e4, e5), (w, u, p, q, r) = M.law_eval(x, y, z)
        st["triples"] += 1; st[f"template{t}"] += 1
        st["e1_zy_exc"] += e1; st["e2_xy_exc"] += e2; st["e1&e2"] += (e1 and e2)
        st["e3_y(zy)_exc"] += e3; st["e4_q_exc"] += e4; st["e5_outer_free"] += (not e5)
        if e1:
            st[f"zy_depth{M.depthC(z, y, w)}"] += 1
        if e2:
            st[f"xy_depth{M.depthC(x, y, u)}"] += 1
        st["max_pairings"] = max(st["max_pairings"], M.NP[x], M.NP[y], M.NP[z])
        if not ok:
            st["FAIL"] += 1
            if len(fails) < 5:
                fails.append((M.show(x), M.show(y), M.show(z)))
        if lfp_every and it % lfp_every == 0 and max(M.NP[x], M.NP[y], M.NP[z]) <= 150:
            ok2, flags2, vals2 = M.law_eval(x, y, z, mulf=M.mul_lfp)
            st["lfp_checked"] += 1
            st["lfp_e1"] += flags2[0]; st["lfp_e2"] += flags2[1]
            if (ok2, flags2, vals2) != (ok, (e1, e2, e3, e4, e5), (w, u, p, q, r)):
                st["LFP_MISMATCH"] += 1
            if not ok2:
                st["LFP_FAIL"] += 1
    return st, fails


if __name__ == "__main__":
    nper, nproc, lfp_every = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    t0 = time.time()
    with Pool(nproc) as pool:
        res = pool.map(work, [(nper, 1000 + s, lfp_every) for s in range(nproc)])
    tot = Counter(); fails = []
    for st, f in res:
        mp = st.pop("max_pairings", 0)
        tot["max_pairings"] = max(tot["max_pairings"], mp)
        tot.update(st); fails += f
    for k in sorted(tot):
        print(f"  {k}: {tot[k]}")
    print(f"time {time.time()-t0:.1f}s; fails: {fails[:5]}")
