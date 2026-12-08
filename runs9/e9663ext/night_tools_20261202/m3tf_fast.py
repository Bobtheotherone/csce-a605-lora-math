"""Fast dedicated search for the time-free lm_M3 configurations on GA states (agent-derived tool, 2026-12-02, clock
~10:16).  Patterns (B, A are arbitrary elements, not a pending pair):
  K2     U = C*(Y*C), S = U*Y, U = Z*(Z*S)
  REG    C*(C*Y) = B = E*(E*Y2), U = C*(Y*C), S = U*Y, U2 = E*(Y2*E), U2 = Z*(Z*S)          (= st_M3TF)
  XF     cross on both sides, no a-links: U = F*(Y*C), U2 = G*(Y2*E) with F*(F*W) = B = G*(G*W1),
         C*(C*Y) = B = E*(E*Y2), S = U*Y, U2 = Z*(Z*S)
  K4ctl  control (must occur): U2 = Z*(Z*(C*(Y*C)*Y)) of the form E*(Y2*E), no B-link
  XA     XF plus a-links: one A with A in Rt(Y), Rt(W), Rt(Y2), Rt(W1)  (Rt(s) = {x*s})
  python3 m3tf_fast.py SECONDS SEED0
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
    ff = collections.defaultdict(list)            # B -> [(x, y)] with x*(x*y) = B
    for (x, y), d in list(T.items()):
        bb = T.get((x, d))
        if bb is not None:
            ff[bb].append((x, y))
    up = collections.defaultdict(list)            # u -> [(e, y2)] with e*(y2*e) = u
    for (y2, e), q in list(T.items()):
        u = T.get((e, q))
        if u is not None:
            up[u].append((e, y2))
    rt = collections.defaultdict(set)             # s -> Rt(s)
    for (x, s), v in list(T.items()):
        rt[s].add(v)
    xof = collections.defaultdict(set)            # B -> {F : F*(F*W) = B for some W}
    wsof = collections.defaultdict(set)           # (B, F) -> {W}
    for bb, lst in ff.items():
        for (x, y) in lst:
            xof[bb].add(x)
            wsof[(bb, x)].add(y)
    for (Y, C), Q in list(T.items()):
        # regular / K2: U = C*Q
        U = T.get((C, Q))
        if U is not None:
            S = T.get((U, Y))
            if S is not None:
                B1 = T.get((C, T.get((C, Y)))) if T.get((C, Y)) is not None else None
                for Z, P in list(g.right[S].items()):
                    U2 = T.get((Z, P))
                    if U2 is None:
                        continue
                    if U2 == U:
                        found.add("K2")
                    if up.get(U2):
                        found.add("K4ctl")            # control: the B-link dropped (must occur)
                    if B1 is not None and U2 is not None:
                        for (E, Y2) in up.get(U2, ()):
                            D2 = T.get((E, Y2))
                            if D2 is not None and T.get((E, D2)) is not None:
                                found.add("K4ctl_fv")     # control: both sides have an fv-value, not equal
                    if B1 is not None:
                        for (E, Y2) in up.get(U2, ()):
                            D2 = T.get((E, Y2))
                            if D2 is not None and T.get((E, D2)) == B1:
                                found.add("REG")
        # cross: U = F*Q with F an x-value for the same B
        if T.get((C, Y)) is None:
            continue
        B1 = T.get((C, T[(C, Y)]))
        if B1 is None:
            continue
        for F in xof.get(B1, ()):
            U = T.get((F, Q))
            if U is None:
                continue
            S = T.get((U, Y))
            if S is None:
                continue
            for Z, P in list(g.right[S].items()):
                U2 = T.get((Z, P))
                if U2 is None:
                    continue
                for (G_, Q2) in list(g.rev.get(U2, ())):
                    if G_ not in xof.get(B1, ()):
                        continue
                    for (Y2, E) in list(g.rev.get(Q2, ())):
                        D2 = T.get((E, Y2))
                        if D2 is None or T.get((E, D2)) != B1:
                            continue
                        found.add("XF")
                        if "XA" in found:
                            continue
                        common = rt[Y] & rt[Y2]
                        if not common:
                            continue
                        for W in wsof[(B1, F)]:
                            c2 = common & rt[W]
                            if not c2:
                                continue
                            for W1 in wsof[(B1, G_)]:
                                if c2 & rt[W1]:
                                    found.add("XA")
                                    break
                            if "XA" in found:
                                break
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
    print(f"states {ns} (drive steps {steps_total}); seeds from {sys.argv[2]} to {seed}")
    for k in ("K2", "REG", "XF", "XA", "K4ctl", "K4ctl_fv"):
        print(f"{hits[k]:7d}  {k}   first seed {ex.get(k)}")


if __name__ == "__main__":
    main()
