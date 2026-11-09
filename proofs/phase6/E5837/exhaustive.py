"""Exhaustive check of E5837 on ALL triples of trees over 2 atoms with <= MAXN pairings.
usage: python exhaustive.py [R3|none] [MAXN] [workers]
Steps 1-3 use interned trees; steps 4-5 use 'virtual' (non-interned) pairs so that the
166M outer products are never stored. Every product is computed by the model's op."""
import sys, time
from multiprocessing import Pool
from trees import Store, FastModel

VARIANT = 'R3'
MAXN = 4


def build():
    st = Store(2)
    lev = st.by_size(MAXN)
    return st, [t for l in lev for t in l]


def run_chunk(args):
    ys, variant, maxn = args
    global MAXN
    MAXN = maxn
    st, allT = build()
    c2 = (variant == 'R3')
    fm = FastModel(st, clause2=c2)
    L, R, pid = st.L, st.R, st.pid
    inE, special = fm.inE, fm.special
    tup = tuple

    def isp(t):
        return type(t) is tup or L[t] >= 0

    def lf(t):
        return t[0] if type(t) is tup else L[t]

    def rt(t):
        return t[1] if type(t) is tup else R[t]

    def eq(t, u):
        a, b = type(t) is tup, type(u) is tup
        if not a and not b:
            return t == u
        if a != b:
            return False
        return eq(t[0], u[0]) and eq(t[1], u[1])

    def mkv(a, b):
        if type(a) is not tup and type(b) is not tup:
            i = pid.get((a, b))
            if i is not None:
                return i
        return (a, b)

    def op_any(a, b):
        if isp(b):
            rb = rt(b)
            if isp(rb) and eq(lf(rb), a):
                h = rt(rb)
                assert type(h) is not tup and type(a) is not tup
                if inE(h, a):
                    return lf(b), 1
        if c2 and eq(a, b):
            assert type(a) is not tup
            if special(a):
                return lf(lf(a)), 2
        return mkv(a, b), 0

    NX = len(allT)
    cnt = [[0, 0, 0] for _ in range(5)]
    nfail = 0
    fails = []
    ntrip = 0
    for yi in ys:
        y = allT[yi]
        for z in allT:
            h1, t1 = fm.op(z, y)
            h2, t2 = fm.op(h1, y)
            h3, t3 = fm.op(y, h2)
            cnt[0][t1] += NX; cnt[1][t2] += NX; cnt[2][t3] += NX
            c3 = cnt[3]; c4 = cnt[4]
            for x in allT:
                h4, t4 = op_any(x, h3)
                r, t5 = op_any(y, h4)
                c3[t4] += 1; c4[t5] += 1
                if not eq(r, x):
                    nfail += 1
                    if len(fails) < 5:
                        fails.append((st.show(x), st.show(y), st.show(z)))
            ntrip += NX
    return ntrip, cnt, nfail, fails


if __name__ == '__main__':
    variant = sys.argv[1] if len(sys.argv) > 1 else 'R3'
    maxn = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    nw = int(sys.argv[3]) if len(sys.argv) > 3 else 14
    MAXN = maxn
    st, allT = build()
    n = len(allT)
    print('variant', variant, 'trees with <=%d pairings over 2 atoms:' % maxn, n, 'triples:', n ** 3, flush=True)
    chunks = [(list(range(i, n, nw * 4)), variant, maxn) for i in range(nw * 4)]
    t0 = time.time()
    tot = 0; cnt = [[0, 0, 0] for _ in range(5)]; nfail = 0; fails = []
    with Pool(nw) as pool:
        for ntrip, c, nf, fl in pool.imap_unordered(run_chunk, chunks):
            tot += ntrip; nfail += nf; fails += fl
            for i in range(5):
                for j in range(3):
                    cnt[i][j] += c[i][j]
    print('triples checked:', tot, 'failures:', nfail, 'time %.1fs' % (time.time() - t0))
    names = ['h1=z*y', 'h2=h1*y', 'h3=y*h2', 'h4=x*h3', 'r=y*h4']
    for i in range(5):
        print('  %-8s free=%d clause1=%d clause2=%d' % (names[i], cnt[i][0], cnt[i][1], cnt[i][2]))
    for f in fails[:5]:
        print('  FAIL x=%s y=%s z=%s' % f)
