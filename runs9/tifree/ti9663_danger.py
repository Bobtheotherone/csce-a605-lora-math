"""Reachability of the hand-derived danger configuration (case 2) in large greedy states.
In ANY TI model of E9663: if c in Col and rho(c)^-1 in Col (rho(c) = c f(c^-1)), then f(y^-1) = y^-1 for
y = f(c^-1) (via Psi(c, c) and Psi(rho(c)^-1, y^-1)).  Count such c in states built by several schedules.
  python ti9663_danger.py MODE SEED MAXPOINTS"""
import sys, random, json
import ti9663 as T
from ti9663 import mul, inv
from ti9663_drive import drive

mode, seed, maxp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
M = T.TI9663()
elems = [()]
while not M.conflicts and len(M.F) <= maxp:
    if mode == "level":
        cur = list(elems)
        for x in cur:
            for z in cur:
                drive(M, x, z)
                if M.conflicts or len(M.F) > maxp: break
            if M.conflicts or len(M.F) > maxp: break
        s = set(elems)
        for p in list(M.F) + list(M.F.values()):
            if p not in s: s.add(p); elems.append(p)
    else:
        pool = list(set(list(M.F) + list(M.F.values()) + [()]))
        for _ in range(300):
            drive(M, rng.choice(pool), rng.choice(pool))
            if M.conflicts or len(M.F) > maxp: break
n_c = n_y = n_danger = n_inv_col = 0
ex = []
colset = set(M.Col)
for c in colset:
    if inv(c) in colset:
        n_inv_col += 1
    y = M.F.get(inv(c))
    if y is None: continue
    n_c += 1
    r = mul(c, y)
    if inv(r) in colset:
        n_danger += 1
        if len(ex) < 5:
            ex.append({"c": c, "y": y, "f(y^-1)": M.F.get(inv(y)), "y^-1": inv(y)})
print(json.dumps({"mode": mode, "seed": seed, "points": len(M.F), "Col": len(colset), "c_with_y": n_c,
                  "Col_closed_under_inverse_pairs": n_inv_col, "danger_c": n_danger, "conflicts": len(M.conflicts)}))
for e in ex: print(json.dumps(e, default=str)[:400])
