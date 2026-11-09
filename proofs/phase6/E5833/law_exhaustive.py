"""Exhaustive test of y.(x.(y.((z.x).y))) = x on all small triples (naive evaluation, no
use of the proof's lemmas)."""
import sys, time
from multiprocessing import Pool
import tt

CFG = {}


def setup(cfg):
    global TREES, ZMODE, SMALLZ
    atoms, maxp, zmode = cfg
    TREES = tt.all_trees(atoms, maxp)
    ZMODE = zmode
    SMALLZ = tt.all_trees(atoms, 1)


def subtrees(t):
    out, st, seen = [], [t], set()
    while st:
        s = st.pop()
        if s in seen:
            continue
        seen.add(s)
        out.append(s)
        if type(s) is tuple:
            st.append(s[0]); st.append(s[1])
    return out


def work(xi):
    op = tt.op
    x = TREES[xi]
    cnt = 0
    hist = {}
    fails = []
    for y in TREES:
        if ZMODE == 'all':
            zs = TREES
        else:
            zs = list({*subtrees(x), *subtrees(y), *SMALLZ})
        for z in zs:
            p = op(z, x)
            q = op(p, y)
            r = op(y, q)
            s = op(x, r)
            t = op(y, s)
            cnt += 1
            f = 0
            if not (type(p) is tuple and p[0] is z and p[1] is x): f |= 1
            if not (type(q) is tuple and q[0] is p and q[1] is y): f |= 2
            if not (type(r) is tuple and r[0] is y and r[1] is q): f |= 4
            if not (type(s) is tuple and s[0] is x and s[1] is r): f |= 8
            if not (type(t) is tuple and t[0] is y and t[1] is s): f |= 16
            hist[f] = hist.get(f, 0) + 1
            if t != x and len(fails) < 3:
                fails.append((x, y, z, t))
    tt._memo.clear()
    return cnt, hist, fails


def run(atoms, maxp, zmode, procs=16):
    t0 = time.time()
    setup((atoms, maxp, zmode))
    n = len(TREES)
    with Pool(procs, initializer=setup, initargs=((atoms, maxp, zmode),)) as pool:
        tot = 0
        H = {}
        F = []
        for cnt, hist, fails in pool.imap_unordered(work, range(n), chunksize=4):
            tot += cnt
            for k, v in hist.items():
                H[k] = H.get(k, 0) + v
            F.extend(fails)
    print(f'atoms={len(atoms)} maxpairs={maxp} zmode={zmode}: |T|={n} triples={tot} '
          f'failures={len(F)} ({time.time()-t0:.0f}s)')
    names = ['p', 'q', 'r', 's', 't']
    for k in sorted(H):
        tag = ''.join(names[i] if k >> i & 1 else '-' for i in range(5))
        print(f'   exceptional set {tag}: {H[k]}')
    for f in F[:5]:
        print('   FAIL', f)
    sys.stdout.flush()
    return len(F)


if __name__ == '__main__':
    which = sys.argv[1]
    if which == 'E1':
        run([0, 1], 4, 'all')
    elif which == 'E2':
        run([0, 1, 2], 3, 'all')
    elif which == 'E3':
        run([0, 1], 5, 'rel')
    elif which == 'small':
        run([0, 1], 3, 'all')
