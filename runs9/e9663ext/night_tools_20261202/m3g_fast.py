"""General time-free lm_M3 configuration on GA states (agent-derived tool, 2026-12-02, clock ~10:30).
  G3:  Y, Y2 in Y(A,B)  (A in Rt+(Y), XY*(XY*Y) = B; Rt+(s) = {x*s} u {y : s = x*(y*x)}),
       Q = Y*XY, U = CU*Q, S = U*Y, Q2 = Y2*XY2, U2 = CU2*Q2, U2 = Z*(Z*S),
       each coefficient CU, CU2 virtual (CU*A = B) or cross (CU*(CU*W) = B for some W with A in Rt+(W);
       the regular CU = XY is the cross case W = Y)
  G3v / G3x: only virtual / only cross coefficients.   CTL: the A-condition dropped (control).
A and B are arbitrary elements (not a pending pair).  Counts the GA states with at least one match.
  python3 m3g_fast.py SECONDS SEED0
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import random
import sys
import time

sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G


def scan(g):
    T = g.T
    found = set()
    rtp = collections.defaultdict(set)                 # s -> Rt+(s)
    for (x, s), v in list(T.items()):
        rtp[s].add(v)
    for (y, x), q in list(T.items()):                  # s = x*(y*x): y in Up(s)
        s = T.get((x, q))
        if s is not None:
            rtp[s].add(y)
    fvs = collections.defaultdict(list)                # B -> [(Y, XY)] with XY*(XY*Y) = B
    for (x, y), d in list(T.items()):
        bb = T.get((x, d))
        if bb is not None:
            fvs[bb].append((y, x))
    wof = collections.defaultdict(set)                 # (B, CU) -> {W : CU*(CU*W) = B}
    for bb, lst in fvs.items():
        for (y, x) in lst:
            wof[(bb, x)].add(y)

    def okA(cu, bb):
        """A-values making cu a virtual / cross coefficient for B"""
        virt = {a for a, v in g.left[cu].items() if v == bb}
        cross = set()
        for w in wof.get((bb, cu), ()):
            cross |= rtp.get(w, set())
        return virt, cross

    for bb, lst in list(fvs.items()):
        for (Y, XY) in lst:
            Q = T.get((Y, XY))
            if Q is None:
                continue
            for CU, U in list(g.right[Q].items()):
                S = T.get((U, Y))
                if S is None:
                    continue
                for Z, P in list(g.right[S].items()):
                    U2 = T.get((Z, P))
                    if U2 is None:
                        continue
                    for (CU2, Q2) in list(g.rev.get(U2, ())):
                        for (Y2, XY2) in list(g.rev.get(Q2, ())):
                            D2 = T.get((XY2, Y2))
                            if D2 is None or T.get((XY2, D2)) != bb:
                                continue
                            v1, c1 = okA(CU, bb)
                            v2, c2 = okA(CU2, bb)
                            if (v1 | c1) and (v2 | c2):
                                found.add("CTL")
                            base = rtp.get(Y, set()) & rtp.get(Y2, set())
                            if not base:
                                continue
                            if base & (v1 | c1) & (v2 | c2):
                                found.add("G3")
                            if base & v1 & v2:
                                found.add("G3v")
                            if base & c1 & c2:
                                found.add("G3x")
                            if base & ((v1 & c2) | (c1 & v2)):
                                found.add("G3vx")
    return found


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2])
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
            ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
            st = rnd.choice([300, 800, 1500, 3000])
            try:
                PE.drive(g, rnd, st, ps, rc, pd)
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
    print(f"states {ns} (drive steps {steps_total}); seeds {sys.argv[2]}..{seed}")
    for k in ("G3", "G3v", "G3x", "G3vx", "CTL"):
        print(f"{hits[k]:7d}  {k}   first seed {ex.get(k)}")


if __name__ == "__main__":
    main()
