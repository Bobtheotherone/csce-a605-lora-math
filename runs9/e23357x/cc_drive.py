"""runs9/e23357x/cc_drive.py (2026-12-03): congruence closure for E23357 driven BEYOND the friendly level schedule.
Base: level schedule to K0.  Then (1) the L1-counterexample configuration (g, y' = (g*g)*g, a = g*y', u0 = g*a,
y = u0*g, x = a*(g*h)) and the instances that force (y*x)*y = u0; then (2) random triples over the touched classes,
with saturation after each batch.  Every merge is a law consequence; g0 ~ g1 would be a collapse.  Evidence only."""
import json, random, sys, time, io, contextlib
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e23357x")
import cc23357

K0, ROUNDS, BATCH, SEED, SECS = (int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]),
                                 float(sys.argv[5]))
rnd = random.Random(SEED)
with contextlib.redirect_stdout(io.StringIO()):
    cc, st, k = cc23357.run(K0, 600)
P, F = cc.prod, cc.find
g, h = 0, 1

def drive(x, y, z):
    a = P(y, x); b = P(a, y); c = P(y, z); d = P(x, c)
    r = cc.get(b, d)
    if r is None:
        cc.setp(b, d, x)
    elif r != F(x):
        cc.union(r, x, ("drive", (x, y, z)))
    return (x, y, z, a, b, c, d)

t0 = time.time()
m0 = cc.nmerge
gg = P(g, g); yp = P(gg, g); a = P(g, yp); u0 = P(g, a); y = P(u0, g); gh = P(g, h); x = P(a, gh)
w = P(g, gg)
for inst in ((g, g, yp), (g, g, g), (a, g, h), (u0, yp, w)):
    drive(*inst)
cc.saturate()
yx = cc.get(y, x); b = cc.get(yx, y) if yx is not None else None
print(json.dumps({"stage": "config", "y*x==a": yx == F(a), "(y*x)*y==u0": b == F(u0), "merges": cc.nmerge - m0,
                  "g0~g1": F(g) == F(h)}), flush=True)
touched = set(F(e) for e in (g, h, gg, yp, a, u0, y, gh, x, w))
for e in drive(x, y, g):
    touched.add(F(e))
cc.saturate()
pool = sorted(touched)
for rd in range(ROUNDS):
    for _ in range(BATCH):
        tr = drive(rnd.choice(pool), rnd.choice(pool), rnd.choice(pool))
        for e in tr[3:]:
            if rnd.random() < 0.15:
                pool.append(F(e))
    cc.saturate()
    pool = sorted(set(F(e) for e in pool))
    col = F(g) == F(h)
    print(json.dumps({"round": rd, "pool": len(pool), "nodes": len(cc.parent), "classes": cc.classes(),
                      "merges": cc.nmerge - m0, "g0~g1": col, "g0~prod": any(F(g) == F(v) for v in pool if v not in (F(g),)),
                      "secs": round(time.time() - t0, 1)}), flush=True)
    if col or time.time() - t0 > SECS:
        break
print(json.dumps({"first_merges": [str(m) for m in cc.merges_log[:12]]}), flush=True)
