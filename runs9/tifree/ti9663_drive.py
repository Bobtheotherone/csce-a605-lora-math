"""runs9/tifree/ti9663_drive.py: DRIVEN greedy for TI models of E9663 on a free group.
An instance (x, z) (y = e by translation invariance) is DRIVEN: f is defined (fresh, unless forced) at x^-1,
alpha = f(x^-1), z^-1 and q = d^-1 m_x (d = z f(z^-1), m_x = x f(alpha)); propagation then forces f(d f(q)) = x.
Schedules: 'level' (all pairs of the current element set, then add new elements = all points and values) and
'random' (random pairs, with a seed).  After the run, the law is checked DIRECTLY on random triples of the touched
set (only fully defined instances count).
  python ti9663_drive.py level|random SEED ROUNDS MAXPOINTS NTRIP"""
import json, random, sys, time
import ti9663 as T
from ti9663 import mul, inv
from ti9663_check import law_check


def drive(M, x, z):
    a = M.val(inv(x))
    if M.conflicts: return
    M.val(a)
    if M.conflicts: return
    g = M.val(inv(z))
    if M.conflicts: return
    d = mul(z, g)
    m = mul(x, M.F[a])
    q = mul(inv(d), m)
    M.val(q)
    if M.conflicts: return
    W = mul(d, M.F[q])
    if W not in M.F:
        M.define(W, x, ("drive", d, x)); M.propagate()
    elif M.F[W] != x:
        M.conflicts.append({"drive_conflict": W, "old": M.F[W], "new": x, "why_old": M.why.get(W)})


def main():
    mode, seed, rounds, maxp, ntrip = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    rng = random.Random(seed)
    M = T.TI9663()
    elems = [()]
    t0 = time.time()
    for r in range(rounds):
        if mode == "level":
            cur = list(elems)
            for x in cur:
                for z in cur:
                    drive(M, x, z)
                    if M.conflicts or len(M.F) > maxp: break
                if M.conflicts or len(M.F) > maxp: break
            s = set(elems)
            for p in list(M.F) + list(M.F.values()):
                if p not in s:
                    s.add(p); elems.append(p)
        else:
            pool = list(set(list(M.F) + list(M.F.values()) + [()]))
            for _ in range(2000):
                drive(M, rng.choice(pool), rng.choice(pool))
                if M.conflicts or len(M.F) > maxp: break
        print(json.dumps({"round": r + 1, "points": len(M.F), "gens": M.ngen, "forced": M.nforced,
                          "Col": len(M.Col), "M": len(M.M), "conflicts": len(M.conflicts),
                          "secs": round(time.time() - t0, 1)}), flush=True)
        if M.conflicts or len(M.F) > maxp: break
    pts = set(M.F) | set(M.F.values())
    full, bad = law_check(M, pts, ntrip, rng)
    print(json.dumps({"law_full": full, "law_bad": bad}), flush=True)
    for c in M.conflicts[:3]:
        print(json.dumps(c, default=str)[:900])


if __name__ == "__main__":
    main()
