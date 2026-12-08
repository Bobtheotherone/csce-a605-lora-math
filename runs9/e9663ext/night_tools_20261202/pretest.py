"""pretest.py SECONDS SEED0 'NAME: x*y=z, ...' ...: occurrence of patterns on GA states, sampled in chunks (no state
kept); timeouts counted separately.  Agent-derived tool (Claude, lab agent), 2026-12-02 ~11:15."""
import sys, time, random, os
sys.argv_saved = list(sys.argv)
import pre
def parse(spec):
    name, body = spec.split(":", 1)
    atoms = []
    for a in body.split(","):
        lhs, z = a.strip().split("=")
        x, y = lhs.split("*")
        atoms.append((x.strip(), y.strip(), z.strip()))
    return name.strip(), atoms
secs, seed = float(sys.argv[1]), int(sys.argv[2])
pats = [parse(s) for s in sys.argv[3:]]
hits = {n: 0 for n, _ in pats}; tos = {n: 0 for n, _ in pats}; ex = {}
t0 = time.time(); ns = 0
while time.time() - t0 < secs:
    st = pre.ga_sample(5, seed, 10)
    seed = int(st[-1].label) + 1 if st else seed + 10
    for S in st:
        ns += 1
        for n, atoms in pats:
            try:
                m = pre.match(S, atoms, budget=200000)
            except TimeoutError:
                tos[n] += 1
                continue
            if m is not None:
                hits[n] += 1
                ex.setdefault(n, (S.label, m))
print(f"states {ns}; {time.time()-t0:.0f}s")
for n, atoms in pats:
    print(f"{hits[n]:6d} hits {tos[n]:4d} timeouts  {n}  e.g. {ex.get(n)}")
