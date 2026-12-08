"""Time-free versions of open member families on GA states (agent-derived tool, 2026-12-02, clock ~10:40).
A member's statement with the pending pair (a, b) replaced by ARBITRARY elements A, B (and old() dropped) is expanded
into conjunctive patterns: every rtp(S,C) link in its two forms (rt: R*S = C; up: S = X*(C*X)), every level-2
coefficient CU as virtual (CU*A = B) or cross (CU an x-value of some W in Y(A,B)).  A family is "time-free" if none
of its patterns occurs in any GA state.  Implication members are tested through their negated head (bth -> non-birth
atom '~'; equality heads -> '!=' constraints).
  python3 tf_members.py SECONDS SEED0 [FAMILY...]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import itertools
import random
import sys
import time

sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G

CNT = [0]


def fresh(p):
    CNT[0] += 1
    return f"{p}_{CNT[0]}"


def rtp(s, c, form):
    if form == 0:
        return [(fresh("R"), s, c, None)]
    x, q = fresh("X"), fresh("Q")
    return [(c, x, q, None), (x, q, s, None)]


def fv(s, x, f):
    p = fresh("P")
    return [(x, s, p, None), (x, p, f, None)]


def yy(y, form, xv=None):
    xv = xv or fresh("X")
    return rtp(y, "A", form) + fv(y, xv, "B")


def coef(cu, form):
    """0: virtual; 1/2: cross with W's rt link in form 0/1"""
    if form == 0:
        return [(cu, "A", "B", None)]
    w = fresh("W")
    return yy(w, form - 1, xv=cu)


def lev2(y, xy, q, cu, u, fy, fc):
    """U = CU*(Y*XY), Y in Y(A,B) with x-value XY, CU a coefficient"""
    return yy(y, fy, xv=xy) + [(y, xy, q, None), (cu, q, u, None)] + coef(cu, fc)


def fam_patterns(name):
    out = []
    F2, F3 = (0, 1), (0, 1, 2)
    if name == "M7":                       # no level-2 argument U in Y(A,B)
        for fy, fc, fu in itertools.product(F2, F3, F2):
            out.append(lev2("Y", "XY", "Q", "CU", "U", fy, fc) + yy("U", fu))
    elif name == "M2":                     # no x-value XY that is a level-2 argument
        for fy, fy2, fc in itertools.product(F2, F2, F3):
            out.append(yy("Y", fy, xv="XY") + lev2("Y2", "XY2", "Q", "CU", "XY", fy2, fc))
    elif name == "ub":                     # no level-2 argument U = Z*(Z*B)
        for fy, fc in itertools.product(F2, F3):
            out.append(lev2("Y", "XY", "Q", "CU", "U", fy, fc) + fv("B", "Z", "U"))
    elif name == "cs3":                    # no level-2 argument U with U*A = B
        for fy, fc in itertools.product(F2, F3):
            out.append(lev2("Y", "XY", "Q", "CU", "U", fy, fc) + [("U", "A", "B", None)])
    elif name == "aUb":                    # no level-2 argument U with A*U = B
        for fy, fc in itertools.product(F2, F3):
            out.append(lev2("Y", "XY", "Q", "CU", "U", fy, fc) + [("A", "U", "B", None)])
    elif name == "uyy":                    # U level-2 argument for Y, U*Y = S  =>  birth
        for fy, fc in itertools.product(F2, F3):
            out.append(lev2("Y", "XY", "Q", "CU", "U", fy, fc) + [("U", "Y", "S", "nbth")])
    elif name == "Zcode":                  # no level-2 argument U (for Z) coding Z: Z = C2*F2 birth, C2 in Rt+(U), U*(U*?)..
        for fy, fc, fr in itertools.product(F2, F3, F2):
            out.append(lev2("Z", "XZ", "Q", "C", "U", fy, fc) + [("C2", "F2", "Z", "bth")] + rtp("U", "C2", fr) +
                       fv("U", "X2", "F2"))
    elif name == "YRt":                    # no Y1, Y2 in Y(A,B) with Y1 in Rt+(Y2)
        for f1, f2, fr in itertools.product(F2, F2, F2):
            out.append(yy("Y1", f1) + yy("Y2", f2) + rtp("Y2", "Y1", fr))
    elif name == "R2":                     # no S with A*S = B, Y in Y(A,B), Y in Rt+(S)
        for fy, fr in itertools.product(F2, F2):
            out.append([("A", "S", "B", None)] + yy("Y", fy) + rtp("S", "Y", fr))
    elif name == "M3G":                    # control: the st_M3G family (must not occur)
        for fy, fc, fy2, fc2 in itertools.product(F2, F3, F2, F3):
            out.append(lev2("Y", "XY", "Q", "CU", "U", fy, fc) + [("U", "Y", "S", None)] +
                       lev2("Y2", "XY2", "Q2", "CU2", "U2", fy2, fc2) + fv("S", "Z", "U2"))
    elif name == "CTL":                    # control: a level-2 argument exists (must occur)
        for fy, fc in itertools.product(F2, F3):
            out.append(lev2("Y", "XY", "Q", "CU", "U", fy, fc))
    return out


class Budget(Exception):
    pass


def find(g, atoms, budget=300000):
    T, how = g.T, g.how
    nodes = [0]
    order, bound, rest = [], set(), list(atoms)
    while rest:
        rest.sort(key=lambda a: -sum(v in bound for v in a[:3]))
        a = rest.pop(0)
        order.append(a)
        bound |= set(a[:3])

    def ext(i, e):
        if i == len(order):
            return True
        nodes[0] += 1
        if nodes[0] > budget:
            raise Budget()
        X, Y, Z, kind = order[i]
        x, y, z = e.get(X), e.get(Y), e.get(Z)
        if x is not None and y is not None:
            v = T.get((x, y))
            cands = [(x, y, v)] if v is not None else []
        elif x is not None:
            cands = [(x, yy_, v) for yy_, v in list(g.left[x].items())]
        elif y is not None:
            cands = [(xx, y, v) for xx, v in list(g.right[y].items())]
        elif z is not None:
            cands = [(xx, yy_, z) for (xx, yy_) in list(g.rev.get(z, ()))]
        else:
            cands = [(xx, yy_, v) for (xx, yy_), v in list(T.items())]
        for (xx, yy_, v) in cands:
            if z is not None and v != z:
                continue
            fr = how.get((xx, yy_)) == "fresh"
            if (kind == "bth" and not fr) or (kind == "nbth" and fr):
                continue
            e2 = dict(e)
            ok = True
            for var, val in ((X, xx), (Y, yy_), (Z, v)):
                if var in e2 and e2[var] != val:
                    ok = False
                    break
                e2[var] = val
            if ok and ext(i + 1, e2):
                return True
        return False

    return ext(0, {})


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2])
    fams = sys.argv[3:] or ["CTL", "M7", "M2", "ub", "cs3", "aUb", "uyy", "Zcode", "YRt", "R2"]
    pats = {f: fam_patterns(f) for f in fams}
    hits = collections.Counter()
    unk = collections.Counter()
    ex = {}
    t0 = time.time()
    PE.DEADLINE[0] = t0 + secs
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
            for f, lst in pats.items():
                for i, pat in enumerate(lst):
                    try:
                        if find(g, pat):
                            hits[f] += 1
                            ex.setdefault(f, (seed, i))
                            break
                    except Budget:
                        unk[f] += 1
                if time.time() > PE.DEADLINE[0]:
                    raise PE.Deadline()
            seed += 1
            if ns % 100 == 0:
                print(f"  .. {ns} states: " + " ".join(f"{f}:{hits[f]}/{unk[f]}" for f in fams), flush=True)
    except PE.Deadline:
        pass
    print(f"states {ns}; seeds {sys.argv[2]}..{seed}")
    for f in fams:
        print(f"{hits[f]:6d}  {f:6s} ({len(pats[f])} patterns; budget-outs {unk[f]})  first {ex.get(f)}")


if __name__ == "__main__":
    main()
