"""Adversarial / structured tests of E5837 in the trace-tree magma + cross-validation of the
closed-form evaluator against the literal LFP evaluator.
usage: python adversarial.py [R3|none]"""
import sys, random, time, itertools
from trees import Store, FastModel, GenericModel

variant = sys.argv[1] if len(sys.argv) > 1 else 'R3'
random.seed(12345)
st = Store(3)
A, B, Cc = st.atoms
mk = st.mk
fm = FastModel(st, clause2=(variant == 'R3'))
gm = GenericModel(st, variant)
lev = st.by_size(2)
small2 = [t for l in lev[:2] for t in l][:0] or [t for t in itertools.chain(*Store.by_size(st, 2))]
small2 = sorted(set(small2), key=lambda t: (st.SZ[t], t))          # <=2 pairings, 3 atoms (=3+9+54)
tiny = [t for t in small2 if st.SZ[t] <= 1]

names = ['h1=z*y', 'h2=h1*y', 'h3=y*h2', 'h4=x*h3', 'r=y*h4']
fam_stats = {}
all_products = set()
fail_examples = []


def check(fam, x, y, z):
    ok, tags, hs = fm.law(x, y, z)
    s = fam_stats.setdefault(fam, {'n': 0, 'fail': 0, 'cnt': [[0, 0, 0] for _ in range(5)]})
    s['n'] += 1
    for i, t in enumerate(tags):
        s['cnt'][i][t] += 1
    prods = [(z, y), (hs[0], y), (y, hs[1]), (x, hs[2]), (y, hs[3])]
    if len(all_products) < 400000:
        all_products.update(prods)
    if not ok:
        s['fail'] += 1
        if len(fail_examples) < 6:
            fail_examples.append((fam, x, y, z))
    return ok


def Es(y, k=None, zs=None):
    zs = tiny if zs is None else zs
    out = sorted(fm.E_samples(y, zs), key=lambda t: (st.SZ[t], t))
    return out if k is None else out[:k]


def specials_from(x, kw=3, kw2=3):
    """y = <<x,w>,<<x,w>,w'>> with w in E(x), w' in E(<x,w>)  (clause-2 trees, y*y = x)"""
    res = []
    for w in Es(x, kw):
        X = mk(x, w)
        for w2 in Es(X, kw2):
            y = mk(X, mk(X, w2))
            assert fm.special(y), st.show(y)
            res.append((x, w, X, w2, y))
    return res


t0 = time.time()
# ---------------- F1: clause-2 trees y, with x,z built from y's components ---------------
F1_x = small2 + [mk(A, mk(A, mk(mk(A, A), A)))]
spec_pool = []
for x in F1_x:
    for (x0, w, X, w2, y) in specials_from(x, 2, 2):
        spec_pool.append(y)
        zs = {X, x0, w, w2, y, mk(X, y), mk(x0, X), mk(y, X), mk(w, X), A, B, mk(A, B)}
        xs = {x0, X, w, w2, y, mk(y, y), mk(X, x0), A, B, mk(A, A), mk(y, X)}
        for z in zs:
            for xx in xs:
                check('F1 special y', xx, y, z)
print('F1 done', len(spec_pool), 'special trees', '%.1fs' % (time.time() - t0), flush=True)

# ---------------- F2: nested specials (special built from special / E via clause-2 branch)
F2_base = spec_pool[:40]
spec2 = []
for x in F2_base:
    for (x0, w, X, w2, y) in specials_from(x, 3, 2):
        spec2.append(y)
        for z in (X, x0, w, y, A):
            for xx in (x0, X, w, A, mk(x0, x0), y):
                check('F2 nested special', xx, y, z)
        # x itself special, y = left(x) etc. (tries clause 2 at step 4)
        P = mk(x0, w)
        for z in (A, x0, w, P, X):
            check('F2 nested special', y, P, z)
            check('F2 nested special', y, x0, z)
print('F2 done', len(spec2), '%.1fs' % (time.time() - t0), flush=True)

# ---------------- F3: y making z*y and/or h1*y exceptional (clause 1) ---------------------
F3_pool = small2[:40] + spec_pool[:10]
for z in F3_pool:
    for hp in Es(z, 3):
        for o in tiny + [z]:
            y = mk(o, mk(z, hp))                 # z*y = o (clause 1)
            for xx in tiny[:6] + [o, z, hp, y, mk(o, z)]:
                check('F3 exc z*y', xx, y, z)
for u in F3_pool:
    for hp in Es(u, 3):
        y = mk(u, mk(u, hp))                     # (z*y = u when z = u), then u*y = u
        for z in tiny[:6] + [u, hp, y]:
            for xx in tiny[:6] + [u, hp, mk(u, hp)]:
                check('F3 exc h1*y', xx, y, z)
print('F3 done %.1fs' % (time.time() - t0), flush=True)

# ---------------- F4: x designed to trigger step 4 (x*<y,h2>) -----------------------------
for y in small2[:60] + spec_pool[:15]:
    for z in tiny[:8] + [y]:
        h1, _ = fm.op(z, y); h2, _ = fm.op(h1, y)
        cands = {h2, h1, y, z, mk(y, h2)}
        if st.L[h2] >= 0:
            cands |= {st.L[h2], st.R[h2]}
        for p in list(cands):
            for t in Es(p, 2) + [p]:
                x = mk(y, t)                     # x = <y,t> (aims at clause 2 at step 4)
                check('F4 aim step4', x, y, z)
            check('F4 aim step4', p, y, z)
print('F4 done %.1fs' % (time.time() - t0), flush=True)

# ---------------- F5: terms built from one another (random magma terms) -------------------
seeds = [A, B, Cc] + spec_pool[:6] + spec2[:4]
reach = list(seeds)
for _ in range(3000):
    u, v = random.choice(reach), random.choice(reach)
    if random.random() < 0.7:
        t, _ = fm.op(u, v)
    else:
        t = mk(u, v)
    if st.SZ[t] < 200:
        reach.append(t)
reach = list(dict.fromkeys(reach))
for _ in range(60000):
    x, y, z = random.choice(reach), random.choice(reach), random.choice(reach)
    check('F5 random terms', x, y, z)
# triples built from one another
for _ in range(20000):
    x = random.choice(reach)
    z = random.choice([x, mk(x, x), fm.op(x, x)[0], random.choice(reach)])
    w = random.choice(Es(x, 4) or [x])
    X = mk(x, w)
    w2 = random.choice(Es(X, 4) or [X])
    y = random.choice([mk(X, mk(X, w2)), mk(x, mk(z, w2)), mk(X, mk(z, w)), mk(w, mk(x, w2)),
                       fm.op(z, x)[0], mk(fm.op(z, x)[0], x)])
    for xx in (x, w, X):
        check('F6 built-from', xx, y, z)
        check('F6 built-from', xx, y, X)
print('F5/F6 done %.1fs' % (time.time() - t0), flush=True)

# ---------------- report -----------------------------------------------------------------
tot = 0; totf = 0
for fam, s in fam_stats.items():
    tot += s['n']; totf += s['fail']
    print('%-20s triples=%7d failures=%d' % (fam, s['n'], s['fail']))
    for i in range(5):
        c = s['cnt'][i]
        print('     %-8s free=%d c1=%d c2=%d' % (names[i], c[0], c[1], c[2]))
print('TOTAL triples', tot, 'failures', totf)
for (fam, x, y, z) in fail_examples:
    print('FAIL', fam, 'x=', st.show(x) if st.SZ[x] < 30 else st.SZ[x],
          '| y pairings', st.SZ[y], '| z=', st.show(z) if st.SZ[z] < 30 else st.SZ[z])

# ---------------- cross-validation: fast vs literal LFP --------------------------------
t1 = time.time()
pairs = list(all_products)
random.shuffle(pairs)
pairs = pairs[:60000]
lev3 = Store.by_size(st, 3)
small3 = [t for l in lev3 for t in l if st.SZ[t] <= 3]
small3 = [t for t in small3 if all(st.L[s] < 0 or True for s in [t])]
pairs += [(a, b) for a in small3[:110] for b in small3[:110]]
pairs += [(a, b) for a in spec_pool[:30] + spec2[:10] for b in spec_pool[:30] + spec2[:10]]
pairs += [(y, y) for y in spec_pool + spec2]
mism = 0; exc = [0, 0, 0]
for (a, b) in pairs:
    r1, tg = fm.op(a, b)
    r2 = gm.op(a, b)
    exc[tg] += 1
    if r1 != r2:
        mism += 1
        if mism < 4:
            print('MISMATCH', st.show(a), st.show(b))
print('cross-validation pairs', len(pairs), 'mismatches', mism, 'fast tags free/c1/c2', exc,
      'generic clause-2 firings', gm.c2_fired, '%.1fs' % (time.time() - t1))
# full law via the literal evaluator on a random subset of the tested triples
sub = 0; subf = 0
for (fam, s) in list(fam_stats.items()):
    pass
random.seed(7)
for _ in range(3000):
    x, y, z = random.choice(reach), random.choice(spec_pool + reach), random.choice(reach)
    ok, _ = gm.law(x, y, z)
    sub += 1; subf += (not ok)
for (x0, w, X, w2, y) in specials_from(A, 3, 3) + specials_from(mk(A, B), 2, 2):
    ok, _ = gm.law(x0, y, X)
    sub += 1; subf += (not ok)
print('literal-LFP law checks', sub, 'failures', subf)
