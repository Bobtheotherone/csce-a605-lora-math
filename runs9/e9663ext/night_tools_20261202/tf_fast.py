"""Fast time-free tests of the open member families on GA states (agent-derived tool, 2026-12-02, clock ~10:45).
(A, B) is ANY pair of elements; Y(A,B) = {Y : A in Rt+(Y), X*(X*Y) = B for some X}; a level-2 argument for Y is
U = CU*(Y*XY) with XY an x-value of Y and CU virtual (CU*A = B) or cross (CU an x-value of some W in Y(A,B)).
Families (a hit = a time-free counterexample; the member itself is about the pending pair only):
  M7     a level-2 argument U lies in Y(A,B)
  M2     a level-2 argument U is an x-value of some Y' in Y(A,B)
  ub     a level-2 argument U = Z*(Z*B)
  cs3    a level-2 argument U with U*A = B          aUb   ... with A*U = B
  uyy    a level-2 argument U for Y with U*Y defined and NOT a birth
  Zcode  a level-2 argument U for Y codes Y: Y = C2*F2 birth, C2 in Rt+(U), F2 = X2*(X2*U)
  ZFrt   a level-2 argument U for Y with Y*(X*(X*U)) defined but Y not in Rt+(U)
  YRt    Y1, Y2 in Y(A,B) with Y1 in Rt+(Y2)
  R2     A*S = B, Y in Y(A,B), Y in Rt+(S)
  sameq  Y1, Y2 in Y(A,B) with XY1*Y1 != XY2*Y2
  rtwb   C x-value of Y1 in Y(A,B), Y2 in Y(A,B) with x-value X2 != C, C*(Y2*X2) defined and NOT a birth
  upb    the same with C virtual (C*A = B)
  L2CTL  control: a level-2 argument exists
  python3 tf_fast.py LABDIR SECONDS SEED0 [adv]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import os
import random
import sys
import time

LAB = sys.argv[1]
sys.path.insert(0, LAB)
sys.path.insert(0, os.path.join(LAB, "runs9", "e9663ext"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pateval as PE  # noqa: E402
from p9 import greedy9663 as G  # noqa: E402

FAMS = ["M7", "M2", "ub", "cs3", "aUb", "uyy", "Zcode", "ZFrt", "YRt", "R2", "sameq", "rtwb", "upb", "L2CTL"]


def scan(g):
    T, how = g.T, g.how
    found = set()
    rtp = collections.defaultdict(set)
    for (x, s), v in list(T.items()):
        rtp[s].add(v)
    for (y, x), q in list(T.items()):
        s = T.get((x, q))
        if s is not None:
            rtp[s].add(y)
    fvs = collections.defaultdict(list)            # B -> [(Y, XY)]
    ff = collections.defaultdict(set)              # U -> {X*(X*U)}
    for (x, y), d in list(T.items()):
        bb = T.get((x, d))
        if bb is not None:
            fvs[bb].append((y, x))
            ff[y].add(bb)
    born = {}
    for (x, y), v in list(T.items()):
        if how.get((x, y)) == "fresh":
            born[v] = (x, y)
    for bb, lst in fvs.items():
        ys = collections.defaultdict(set)          # Y -> {XY}
        xv = collections.defaultdict(set)          # XY -> {Y}
        for (y, x) in lst:
            ys[y].add(x)
            xv[x].add(y)
        virt = collections.defaultdict(set)        # CU -> {A : CU*A = B}
        for (cu, a_) in list(g.rev.get(bb, ())):
            virt[cu].add(a_)
        # YRt, sameq, R2
        for y2 in ys:
            for y1 in rtp[y2] & set(ys):
                if rtp[y1] & rtp[y2]:
                    found.add("YRt")
        bya = collections.defaultdict(set)         # A -> {XY*Y}
        for (y, x) in lst:
            q1 = T.get((x, y))
            for a_ in rtp[y]:
                bya[a_].add(q1)
        if any(len(v) > 1 for v in bya.values()):
            found.add("sameq")
        for (a_, s) in list(g.rev.get(bb, ())):
            for y in rtp[s] & set(ys):
                if a_ in rtp[y]:
                    found.add("R2")
        # x-value coefficients: CU -> A-set
        cross = collections.defaultdict(set)
        for x, ws in xv.items():
            for w in ws:
                cross[x] |= rtp[w]
        # rtwb / upb: C*F with F = Y2*X2, Y2 in Y(A,B), C an x-value (rtwb) or virtual (upb), C != X2, not a birth
        for (y2, x2) in lst:
            f = T.get((y2, x2))
            if f is None:
                continue
            for c, u in list(g.right[f].items()):
                if c == x2 or how.get((c, f)) == "fresh":
                    continue
                if rtp[y2] & cross.get(c, set()):
                    found.add("rtwb")
                if rtp[y2] & virt.get(c, set()):
                    found.add("upb")
        # level-2 arguments
        for (y, x) in lst:
            q = T.get((y, x))
            if q is None:
                continue
            for cu, u in list(g.right[q].items()):
                aset = rtp[y] & (virt.get(cu, set()) | cross.get(cu, set()))
                if not aset:
                    continue
                found.add("L2CTL")
                if u in ys and aset & rtp[u]:
                    found.add("M7")
                if u in xv and any(aset & rtp[y_] for y_ in xv[u]):
                    found.add("M2")
                if bb in ff.get(u, set()):
                    pass
                for z, pz in list(g.right[bb].items()):
                    if T.get((z, pz)) == u:
                        found.add("ub")
                        break
                for a_ in aset:
                    if T.get((u, a_)) == bb:
                        found.add("cs3")
                    if T.get((a_, u)) == bb:
                        found.add("aUb")
                s = T.get((u, y))
                if s is not None and how.get((u, y)) != "fresh":
                    found.add("uyy")
                if y in born:
                    c2, f2 = born[y]
                    if c2 in rtp[u] and f2 in ff.get(u, set()):
                        found.add("Zcode")
                for f in ff.get(u, ()):
                    if T.get((y, f)) is not None and y not in rtp[u]:
                        found.add("ZFrt")
                        break
    return found


def walk(g, rnd, pool):
    x = rnd.choice(pool)
    for _ in range(rnd.choice([0, 1, 1, 2, 2, 3])):
        y = rnd.choice(pool)
        v = g.T.get((x, y)) if rnd.random() < 0.5 else g.T.get((y, x))
        if v is not None:
            x = v
    return x


def advdrive(g, rnd, steps, pool_small, recent, pdrive, padv):
    for _ in range(steps):
        n = g.n
        pool = list(range(min(n, pool_small))) + (list(range(max(0, n - recent), n)) if recent else [])
        r = rnd.random()
        if r < padv:
            g.step(walk(g, rnd, pool), walk(g, rnd, pool))
        elif r < padv + (1 - padv) * pdrive:
            x, y, z = rnd.choice(pool), rnd.choice(pool), rnd.choice(pool)
            g.step(z, y); p1 = g.T[(z, y)]; g.step(x, y); p2 = g.T[(x, y)]
            g.step(x, p2); p3 = g.T[(x, p2)]; g.step(p1, p3); p4 = g.T[(p1, p3)]; g.step(y, p4)
        else:
            g.step(rnd.choice(pool), rnd.choice(pool))


def main():
    secs, seed = float(sys.argv[2]), int(sys.argv[3])
    adv = len(sys.argv) > 4 and sys.argv[4] == "adv"
    s0 = seed
    hits = collections.Counter()
    ex = {}
    t0 = time.time()
    PE.DEADLINE[0] = t0 + secs
    ns = 0
    steps_total = 0
    try:
        while time.time() - t0 < secs:
            rnd = random.Random(seed)
            g = G.GA(rnd.choice([2, 2, 3, 4]))
            try:
                if adv and rnd.random() < 0.6:
                    st = rnd.choice([1500, 3000])
                    advdrive(g, rnd, st, rnd.choice([6, 10, 14, 24]), rnd.choice([0, 10, 25]), rnd.choice([0.3, 0.6, 0.9]),
                             rnd.choice([0.1, 0.3, 0.5]))
                else:
                    st = rnd.choice([300, 800, 1500, 3000])
                    PE.drive(g, rnd, st, rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]),
                             rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0]))
            except G.Conflict:
                seed += 1
                continue
            ns += 1
            steps_total += st
            for k in scan(g):
                hits[k] += 1
                ex.setdefault(k, seed)
            seed += 1
    except PE.Deadline:
        pass
    print(f"states {ns} (drive steps {steps_total}); seeds {s0}..{seed}; adv={adv}", flush=True)
    for k in FAMS:
        print(f"{hits[k]:7d}  {k:6s} first seed {ex.get(k)}", flush=True)


if __name__ == "__main__":
    main()
