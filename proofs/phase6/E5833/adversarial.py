"""Adversarial / structured triples for E5833 in the trace-tree magma.
Forces p = z.x and/or q = p.y to be exceptional (with nested exceptional witnesses),
builds x,y,z from one another, and tries near-misses for r = y.q and s = x.r.
All evaluation is naive (tt.op)."""
import random, sys, time
import tt

op, exc, svals, npairs = tt.op, tt.exc, tt.svals, tt.npairs

def rand_tree(rng, atoms, maxp):
    n = rng.randint(0, maxp)
    def build(n):
        if n == 0:
            return rng.choice(atoms)
        k = rng.randint(0, n - 1)
        return (build(k), build(n - 1 - k))
    return build(n)

def val(rng, a, b):
    """random S-value of a.b (prefer the exceptional one when it exists)"""
    vs = svals(a, b)
    return vs[-1] if (len(vs) > 1 and rng.random() < 0.8) else vs[0]

def make_exc_right(rng, a, o, pool):
    """build b = <o,<a,u>> such that a.b is exceptional with output o.
    u is a value of w.a for a value w of z'.o; choose z' to make z'.o exceptional when possible."""
    # try to pick z' such that z'.o is exceptional (nested witness): needs o = <w,<z',_>>
    if type(o) is tuple and type(o[1]) is tuple and exc(o[1][0], o) and rng.random() < 0.7:
        zp = o[1][0]
    else:
        zp = rng.choice(pool)
    w = val(rng, zp, o)
    # try to make w.a exceptional: needs a = <u,<w,_>>
    if type(a) is tuple and type(a[1]) is tuple and a[1][0] == w and exc(w, a) and rng.random() < 0.7:
        u = a[0]
    else:
        u = val(rng, w, a)
    b = (o, (a, u))
    assert exc(a, b), (a, b)
    return b

def make_exc_pair(rng, pool):
    """a tree t = <o,<a,u>> with exc(a, t): useful as a building block (nested exceptions)"""
    a = rng.choice(pool); o = rng.choice(pool)
    return make_exc_right(rng, a, o, pool)

def uses_nested(b):
    """for an exceptional right argument b = <o,<a,u>>: True iff the plain free/free witness
    (u = <w,a>, w = <z',o>) is NOT available, i.e. an exceptional witness value was needed"""
    o, (a, u) = b
    return not (type(u) is tuple and u[1] == a and type(u[0]) is tuple and u[0][1] == o)

def main(N, seed):
    rng = random.Random(seed)
    atoms = [0, 1, 2]
    pool = [rand_tree(rng, atoms, 3) for _ in range(200)] + atoms
    # seed pool with exceptional building blocks (so later witnesses can be nested)
    for _ in range(300):
        t = make_exc_pair(rng, pool)
        if npairs(t) <= 14:
            pool.append(t)
    names = ['p', 'q', 'r', 's', 't']
    H = {}
    fails = []
    near_s = near_r = 0
    nested_p = nested_q = 0
    t0 = time.time()
    for it in range(N):
        mode = rng.randrange(8)
        z = rng.choice(pool)
        # ---- x: force p = z.x exceptional with prob ~ 2/3
        if mode % 3 != 0:
            p0 = rng.choice(pool) if rng.random() < 0.5 else rng.choice([z, (z, z)] + pool[:5])
            x = make_exc_right(rng, z, p0, pool)
        else:
            x = rng.choice(pool)
        p = op(z, x)
        # ---- y: force q = p.y exceptional with prob ~ 2/3; q0 sometimes a near-miss <x,u2>
        r_ = rng.random()
        if mode % 2 == 0 or r_ < 0.3:
            if rng.random() < 0.5:
                # near miss for s: q0 = <x, u2>, u2 a value of w2.x, w2 a value of something
                w2 = val(rng, rng.choice(pool), rng.choice(pool + [x, z]))
                u2 = val(rng, w2, x)
                q0 = (x, u2)
                near_s += 1
            else:
                q0 = rng.choice(pool + [x, z, (x, z), (z, x)])
            y = make_exc_right(rng, p, q0, pool)
        elif mode == 3:
            # built from one another
            y = rng.choice([(x, z), (z, x), (x, (z, x)), ((x, z), x), (p, x), (x, p), (p, (x, p))])
        elif mode == 5:
            # near miss for r: y such that q = p.y free = <p,y>; try y with right part <y?,...> impossible,
            # so instead make y = <o,<p,v>> with v NOT a value (should be free)
            y = (rng.choice(pool), (p, rng.choice(pool)))
            near_r += 1
        else:
            y = rng.choice(pool)
        ok, f = tt.law_eval(x, y, z)
        H[f] = H.get(f, 0) + 1
        if f & 1 and uses_nested(x):
            nested_p += 1
        if f & 2 and uses_nested(y):
            nested_q += 1
        if not ok:
            fails.append((x, y, z))
            if len(fails) < 3:
                print('FAIL', x, y, z)
        # grow pool with some derived trees (keeps sizes bounded)
        if it % 50 == 0:
            for t in (x, y, p, op(p, y)):
                if npairs(t) <= 14:
                    pool.append(t)
            if len(pool) > 3000:
                pool = pool[-2000:]
        if it % 200000 == 0:
            tt._memo.clear()
    print(f'adversarial seed={seed}: triples={N} failures={len(fails)} near-miss(s) attempts={near_s} '
          f'near-miss(r) attempts={near_r} p-exc-with-nested-witness={nested_p} '
          f'q-exc-with-nested-witness={nested_q} ({time.time()-t0:.0f}s)')
    for k in sorted(H):
        tag = ''.join(names[i] if k >> i & 1 else '-' for i in range(5))
        print(f'   exceptional set {tag}: {H[k]}')
    return len(fails)

if __name__ == '__main__':
    N = int(sys.argv[1]); seed = int(sys.argv[2])
    main(N, seed)
