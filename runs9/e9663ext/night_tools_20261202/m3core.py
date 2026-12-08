"""Does the COLLAPSED lm_M3 configuration (pattern 0: all rt-witnesses of a are births, so by bthinj and inj
Y = Y2 = W0 = W1 and XY = XY2 = CU0 = CU1) occur in GA states, and if so, what happens to the pair (XY, XY*Y)?
  configuration K(R,Y,A,C,D,Q,U,S,Z,P):  R*Y = A (kind: birth or not), C*Y = D, Y*C = Q, C*Q = U, U*Y = S,
                                         Z*S = P, Z*P = U
  For a match: B = C*D (defined or not).  If B is defined, Y is in Y(A,B) (A in Rt(Y), C*(C*Y) = B), so the lm_M3
  configuration exists for the pair (A,B) unless A*B is defined.  Reported: counts by (A*B defined?, B youngest?).
  python3 m3core.py SECONDS SEED0
Agent-derived tool, 2026-12-02 (clock ~10:08).  Human-written (rule A1): Claude, lab agent."""
import collections
import random
import sys
import time

sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G


def matches(g):
    T, how = g.T, g.how
    for Y in range(g.n):
        rts = [(R, A, how.get((R, Y)) == "fresh") for R, A in list(g.right[Y].items())]
        if not rts:
            continue
        for C, D in list(g.right[Y].items()):
            Q = T.get((Y, C))
            if Q is None:
                continue
            U = T.get((C, Q))
            if U is None:
                continue
            S = T.get((U, Y))
            if S is None:
                continue
            for Z, P in list(g.right[S].items()):
                if T.get((Z, P)) != U:
                    continue
                for R, A, born in rts:
                    yield dict(R=R, Y=Y, A=A, C=C, D=D, Q=Q, U=U, S=S, Z=Z, P=P, born=born)


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    PE.DEADLINE[0] = t0 + secs
    stats = collections.Counter()
    ex = {}
    ns = 0
    try:
        while time.time() - t0 < secs:
            rnd = random.Random(seed)
            g = G.GA(rnd.choice([2, 2, 3, 4]))
            ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
            try:
                PE.drive(g, rnd, rnd.choice([300, 800, 1500]), ps, rc, pd)
            except G.Conflict:
                seed += 1
                continue
            ns += 1
            for m in matches(g):
                B = g.T.get((m["C"], m["D"]))
                if B is None:
                    k = ("B undefined", "A-birth" if m["born"] else "A-nonbirth")
                else:
                    others = [m[v] for v in ("R", "Y", "A", "C", "D", "Q", "U", "S", "Z", "P")]
                    youngest = all(B > o for o in others)
                    ab = g.T.get((m["A"], B))
                    k = ("B defined", "A-birth" if m["born"] else "A-nonbirth",
                         "B youngest" if youngest else "B not youngest",
                         "A*B defined" if ab is not None else "A*B UNDEFINED")
                stats[k] += 1
                if k not in ex:
                    ex[k] = (seed, m, B)
            seed += 1
    except PE.Deadline:
        pass
    print(f"states {ns}")
    for k, v in sorted(stats.items()):
        print(f"{v:7d}  {k}")
    for k, (sd, m, B) in ex.items():
        print(k, "seed", sd, m, "B", B)


if __name__ == "__main__":
    main()
