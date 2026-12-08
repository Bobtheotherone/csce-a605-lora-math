"""runs9/tifree/ti9663_fuzz2.py (2026-12-03 14:5x): GRAMMAR fuzzer for the EAGER closure of the E9663 TI greedy.
Observed grammar (14:4x, level/random/fuzz): every NEW fact of the cascade of a fresh letter l contains l exactly once,
as the LAST letter (shape aL) or as the FIRST letter inverted (shape la): points aL (value old) and la (value la),
column elements aL/la (real or virtual), m elements aL/la.  A VIOLATION is any cascade fact that is OLD and new
(L1-eager), any other shape, or a conflict.  Hostile schedules mix 8 operation types (see hop()).
Each violation is written with its operation list (replayable).
  python ti9663_fuzz2.py SEED NSCHED NOPS MAXPOINTS OUT.jsonl"""
import json, random, sys, time, collections
from ti9663 import mul, inv
import ti9663_eager as TE
from ti9663_drive import drive

OK_SHAPES = {"aL", "L", "la", "l"}


def pat(t, l):
    s, old = [], False
    for a in t:
        if a == l:
            s.append("L"); old = False
        elif a == -l:
            s.append("l"); old = False
        else:
            if not old:
                s.append("a"); old = True
    return "".join(s) or "e"


class GF(TE.Eager):
    def __init__(self):
        super().__init__(("R2",))
        self.cur = None
        self.viol = []
        self.shapes = collections.Counter()

    def flag(self, kind, obj, info):
        self.viol.append({"kind": kind, "l": self.cur, "obj": list(obj), "info": info})

    def define(self, t, v, why):
        l = self.cur
        if l is not None and why[0] != "fresh" and t not in self.F:
            s = pat(t, l)
            self.shapes[("point", s, pat(v, l))] += 1
            if s not in OK_SHAPES:
                self.flag("point-shape" if s != "a" and s != "e" else "OLD-point", t, {"shape": s, "why": str(why)[:120]})
        super().define(t, v, why)

    def add_col(self, d, tag):
        l = self.cur
        if l is not None and d not in self.Col:
            s = pat(d, l)
            self.shapes[("col", s)] += 1
            if s not in OK_SHAPES:
                self.flag("col-shape" if s not in ("a", "e") else "OLD-col", d, {"shape": s, "tag": str(tag)[:120]})
        super().add_col(d, tag)

    def add_m(self, x):
        l = self.cur
        a = self.F.get(inv(x))
        if l is not None and a is not None and a in self.F:
            m = mul(x, self.F[a])
            if m not in self.M:
                s = pat(m, l)
                self.shapes[("m", s)] += 1
                if s not in OK_SHAPES:
                    self.flag("m-shape" if s not in ("a", "e") else "OLD-m", m, {"shape": s, "x": list(x)})
        super().add_m(x)

    def val(self, t):
        if t not in self.F:
            self.cur = self.ngen + 1
            TE.Eager.define(self, t, self.fresh(), ("fresh",))
            self.propagate()
            self.cur = None
        return self.F[t]


def rword(rng, n, L, lo=1):
    w = ()
    for _ in range(rng.randint(0, L)):
        w = mul(w, (rng.randint(lo, n) * rng.choice((1, -1)),))
    return w


def pick(rng, s):
    return rng.choice(s) if s else ()


def hop(rng, M, lists):
    """8 hostile operation types"""
    P, V, C, Mm = lists
    r = rng.random()
    n = M.ngen
    if n == 0 or r < 0.10:
        return ("val", rword(rng, max(n, 1), 3) if n else ())
    if r < 0.22:                                     # short words over the 6 newest letters
        return ("val", rword(rng, n, 4, max(1, n - 5)))
    if r < 0.34:                                     # completion points q = d^-1 m
        return ("val", mul(inv(pick(rng, C)), pick(rng, Mm)))
    if r < 0.44:                                     # x^-1 and f(x^-1) for M; c_x for R2
        x = pick(rng, V + P)
        k = rng.random()
        if k < 0.4: return ("val", inv(x))
        if k < 0.7: return ("val", M.F.get(inv(x), inv(x)))
        return ("val", mul(inv(x), M.F[x]) if x in M.F else x)
    if r < 0.56:                                     # u f(q): points that a future column element could force
        q = pick(rng, P)
        u = rng.choice([inv(pick(rng, V)), pick(rng, C), inv(pick(rng, Mm)), rword(rng, n, 2),
                        mul(pick(rng, C), pick(rng, C)), mul(inv(pick(rng, Mm)), pick(rng, V))])
        return ("val", mul(u, M.F[q]) if q in M.F else u)
    if r < 0.68:                                     # products of two structure elements
        S = [P, V, C, Mm]
        a, b = pick(rng, rng.choice(S)), pick(rng, rng.choice(S))
        return ("val", mul(rng.choice((a, inv(a))), rng.choice((b, inv(b)))))
    if r < 0.80:                                     # danger shapes: c^-1 x, m_x^-1 n_x, d^-1 x with d in Col
        x = pick(rng, V)
        return ("val", rng.choice([mul(inv(pick(rng, C)), x), inv(x), mul(pick(rng, C), x)]))
    K = P + V + C + Mm
    return ("drive", pick(rng, K), pick(rng, K))


def lists(M):
    P = list(M.F)
    return P, list(set(M.F.values())), [d for d in M.Col], list(M.M)


def apply(M, op):
    if op[0] == "val":
        M.val(op[1])
    else:
        drive(M, op[1], op[2])


def main():
    seed, nsched, nops, maxp, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    rng = random.Random(seed)
    t0 = time.time()
    tot = collections.Counter()
    nv = 0
    with open(out, "a") as f:
        for s in range(nsched):
            M = GF()
            ops = []
            L = lists(M)
            for i in range(nops):
                if i % 20 == 0:
                    L = lists(M)
                op = hop(rng, M, L)
                ops.append(op)
                apply(M, op)
                if M.viol or M.conflicts or len(M.F) > maxp:
                    break
            tot.update(M.shapes)
            if M.viol or M.conflicts:
                nv += 1
                f.write(json.dumps({"seed": seed, "sched": s, "nops": len(ops), "ops": ops,
                                    "viol": M.viol[:3], "conflict": M.conflicts[:1]}, default=list) + "\n")
                f.flush()
    print(json.dumps({"seed": seed, "schedules": nsched, "violations": nv, "secs": round(time.time() - t0, 1),
                      "shapes": {" ".join(k): v for k, v in tot.most_common(12)}}), flush=True)


if __name__ == "__main__":
    main()
