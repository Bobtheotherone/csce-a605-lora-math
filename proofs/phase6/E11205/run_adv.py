"""Adversarial / structured tests for E11205 in the trace-tree magma.
  * exception-rich pool (nested C-shapes, including 'phantom' S-facts: free <o,a> used
    although o.a is exceptional), FC-vs-recursive cross-check on its subtree closure;
  * law on triples built from one another (x,z drawn from subtrees of y, products with y,
    the exceptional values, near-miss shapes for Lemma 2/3, phantom-exception y's);
  * random deep triples."""
import sys, time, random
from multiprocessing import Pool
import tt
from tt import op, show

K = 3


def cshape(t):
    return type(t) is tuple and type(t[0]) is tuple


def phantom_kind(a, b, o):
    """for an exceptional a.b = o with b = <<a,w>,u>: does every derivation need a phantom S-fact?"""
    (_, w), u = b
    pw = (w == (o, a)) and op(o, a) != w
    gen = (type(u) is tuple and u[1] == a and op(u[0], a) == u) or (cshape(a) and tt.C(a[0][0], a, u))
    return pw, (not gen)


def build_pool(seed, levels=7, per_level=60, max_pairs=48):
    rng = random.Random(seed)
    base = list(range(K)) + [(i, j) for i in range(K) for j in range(K)]
    pool, exc = list(base), []
    for lev in range(levels):
        new = []
        for _ in range(per_level):
            a = rng.choice(exc) if (exc and rng.random() < 0.6) else rng.choice(pool)
            o, z = rng.choice(pool), rng.choice(pool)
            mw, mu = rng.randrange(3), rng.randrange(3)
            if mw == 2 and cshape(a):
                o = a[0][0]          # phantom candidate: <o,a> while o.a is exceptional
            w = (o, a) if mw != 1 else op(o, a)
            if mu == 2 and cshape(a):
                z = a[0][0]
            u = (z, a) if mu != 1 else op(z, a)
            y = ((a, w), u)
            if tt.npairs(y) > max_pairs:
                continue
            r = op(a, y)
            assert r == o, ("construction broke", show(a), show(y), show(o), show(r))
            new.append(y)
        pool.extend(new)
        exc.extend(new)
    return pool, exc


def derived(y, rng, cap=36):
    subs = tt.subtrees(y)
    must = [y]
    if cshape(y):
        must += [y[0][0], y[0][1], y[1], y[0], op(y[0][0], y)]
    extra = []
    for s in subs:
        extra.append(s)
        extra.append(op(s, y))
        extra.append(op(y, s))
    for _ in range(10):
        s, t = rng.choice(subs), rng.choice(subs)
        extra.append(op(s, t))
        extra.append((y, (s, y)))               # Lemma-2 near miss shape  x=<y,<o,y>>
    out, seen = [], set()
    for t in must + rng.sample(extra, min(len(extra), 3 * cap)) + list(range(K)):
        if t not in seen:
            seen.add(t)
            out.append(t)
        if len(out) >= cap and t not in must:
            break
    return out


ZERO = dict(triples=0, xy=0, zy=0, both=0, xy_phantom=0, zy_phantom=0, mid1=0, mid2=0, outer=0, fail=0,
            nearmiss2=0, nearmiss3=0)


def law(x, y, z, st, cex):
    w = op(x, y)
    p = op(y, w)
    u = op(z, y)
    s = op(p, u)
    r = op(y, s)
    st['triples'] += 1
    exw, exu = tt.is_exc(x, y, w), tt.is_exc(z, y, u)
    if exw:
        st['xy'] += 1
        st['xy_phantom'] += any(phantom_kind(x, y, w))
    if exu:
        st['zy'] += 1
        st['zy_phantom'] += any(phantom_kind(z, y, u))
    st['both'] += exw and exu
    st['mid1'] += tt.is_exc(y, w, p)
    st['mid2'] += tt.is_exc(p, u, s)
    st['outer'] += tt.is_exc(y, s, r)
    # near-miss bookkeeping: did an inner second argument have the C-shape <<a,.>,.> ?
    st['nearmiss2'] += cshape(w) and w[0][0] == y
    st['nearmiss3'] += cshape(u) and u[0][0] == p
    if r != x:
        st['fail'] += 1
        if len(cex) < 5:
            cex.append((show(x), show(y), show(z), show(r)))


_POOL = None


def _init(seed):
    global _POOL
    _POOL = build_pool(seed)


def work(args):
    yi, seed = args
    pool, exc = _POOL
    rng = random.Random(seed * 1000003 + yi)
    y = pool[yi]
    st, cex = dict(ZERO), []
    D = derived(y, rng)
    small = rng.sample(pool, 24)
    X = D + small
    for x in X:
        for z in X:
            law(x, y, z, st, cex)
    # Lemma-3 near misses: z = <P,<o,P>> with P = y.(x.y)  (then z.y = <<P,<o,P>>,y> is C-shaped)
    for x in D[:12]:
        P = op(y, op(x, y))
        for o in D[:12]:
            law(x, y, (P, (o, P)), st, cex)
            law(x, y, (P, op(o, P)), st, cex)
    # Lemma-2 near misses: x = <y,<o,y>> (then x.y = <<y,<o,y>>,y> is C-shaped)
    for o in D[:12]:
        for z in D[:12]:
            law((y, (o, y)), y, z, st, cex)
            law((y, op(o, y)), y, z, st, cex)
    tt.clear_caches()
    return st, cex


def fc_check_pool(pool):
    U = set()
    for t in pool:
        U.update(tt.subtrees(t))
    U = list(U)
    Cf, rounds, _ = tt.fc_lfp(U)
    shapes = [b for b in U if cshape(b)]
    mism = nexc = pw = pu = nonf = 0
    for b in shapes:
        a = b[0][0]
        F = Cf.get((a, b), set())
        R = set(tt.c_outputs(a, b))
        mism += F != R
        nonf += len(F) > 1
        if F:
            nexc += 1
            o = next(iter(F))
            k1, k2 = phantom_kind(a, b, o)
            pw += k1
            pu += k2
    print(f"FC on subtree-closure of adversarial pool: |U|={len(U)} shapes={len(shapes)} rounds={rounds} "
          f"exceptional={nexc} mismatches={mism} nonfunctional={nonf} phantom_w={pw} phantom_u={pu}")
    return mism == 0 and nonf == 0


def random_deep(seed, n):
    rng = random.Random(seed)
    pool, exc = build_pool(seed)
    st, cex = dict(ZERO), []
    for _ in range(n):
        y = rng.choice(exc) if rng.random() < 0.8 else rng.choice(pool)
        subs = tt.subtrees(y)

        def pick():
            r = rng.random()
            if r < 0.3 and cshape(y):
                return y[0][0]
            if r < 0.6:
                return rng.choice(subs)
            if r < 0.75:
                return op(rng.choice(subs), y)
            if r < 0.9:
                return rng.choice(pool)
            return (rng.choice(subs), rng.choice(subs))
        law(pick(), y, pick(), st, cex)
    return st, cex


if __name__ == "__main__":
    t0 = time.time()
    seeds = [1, 2, 3]
    ok = True
    tot, cexs = dict(ZERO), []
    for seed in seeds:
        pool, exc = build_pool(seed)
        print(f"seed {seed}: pool={len(pool)} exception-rich y's={len(exc)} max pairings={max(tt.npairs(t) for t in pool)}")
        ok &= fc_check_pool(pool)
        with Pool(14, initializer=_init, initargs=(seed,)) as P:
            for st, cex in P.imap_unordered(work, [(i, seed) for i in range(len(pool))], chunksize=4):
                for k in tot:
                    tot[k] += st[k]
                cexs.extend(cex)
        sys.stdout.flush()
    print("STRUCTURED adversarial:", tot)
    for c in cexs[:5]:
        print("   COUNTEREXAMPLE x,y,z,result:", c)
    st, cex = random_deep(7, 300000)
    print("RANDOM deep (300k):", st)
    for c in cex[:5]:
        print("   COUNTEREXAMPLE x,y,z,result:", c)
    print("FC pool checks", "OK" if ok else "FAILED", f"  total {time.time() - t0:.0f}s")
