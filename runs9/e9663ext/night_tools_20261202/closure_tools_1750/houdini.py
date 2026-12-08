"""houdini.py: the largest self-supporting subset of a core set (agent-derived tool, 2026-12-02 ~16:55).
Fixed patterns (base, family conjuncts, Lq variants: everything in KNOWN_SPECS that is not a core of CORE_SPEC) are
assumed. For each core, every pre-image of every non-age position (as in round2.py) must be covered by a fixed pattern
or by a core that is still alive; cores with an uncovered pre-image are removed until nothing changes (Houdini).
The survivors form a set whose generic cases are all excluded relative to fixed + survivors (simultaneous induction).
Then the family targets (TARGETS file, closure format) are checked against fixed + survivors.
  python3 houdini.py G28D KNOWN_SPECS CORE_SPEC TARGETS OUT_ALIVE_SPEC"""
import re
import sys
import time

import pre
import classify2 as C2
import closure2 as CL
import injnorm as IN
import onestep as O

g28d, specs, corespec, tfile, outp = sys.argv[1:6]
F = pre.Fresh()
K = C2.known(g28d, specs, F)
lines = {}
for line in open(corespec):
    if ":" in line:
        nm = re.fullmatch(r"\s*(\w+)\s*(?:\[[^\]]*\])?\s*", line.split(":", 1)[0]).group(1)
        lines[nm] = line
cores = [n for n in K if n in lines]
fixed = sorted((n for n in K if n not in lines), key=lambda n: len(K[n][0]))
corder = sorted(cores, key=lambda n: len(K[n][0]))
ren = {"Aa": "Aa0", "Bb": "Bb0"}
t0 = time.time()
need = {}             # core -> list of sets (each: cores that cover one pre-image not covered by fixed patterns)
dead0 = set()
for name in cores:
    atoms, _, und = K[name]
    rn = O.safe_ren({v for a in atoms for v in a} | {v for q in und for v in q})   # v2: fresh names (no collision)
    atoms = [tuple(rn.get(v, v) for v in a) for a in atoms]
    und = [tuple(rn.get(v, v) for v in q) for q in und]
    P = pre.normalize(atoms)
    reqs = []
    for V in sorted({v for a in P for v in a}):
        if pre.age_pruned(P, {V}):
            continue
        for D, Dp in C2.preimages_pend(P, V, und, F):
            if Dp == {(pre.PA, pre.PB)}:
                E = IN.inj_normalize(D)
                if E is None:
                    continue
                D = E
            if any(C2.covers(K[k], D, Dp) for k in fixed):
                continue
            cov = {k for k in corder if C2.covers(K[k], D, Dp)}
            if not cov:
                dead0.add(name)
            reqs.append(cov)
    need[name] = reqs
print(f"# requirements built: {len(cores)} cores, {sum(len(r) for r in need.values())} pre-images needing a core, "
      f"{len(dead0)} cores with a pre-image no core covers ({time.time()-t0:.0f}s)", flush=True)
alive = set(cores) - dead0
rounds = 0
while True:
    rounds += 1
    drop = {c for c in alive if any(not (r & alive) for r in need[c])}
    if not drop:
        break
    alive -= drop
print(f"# Houdini: {len(alive)} of {len(cores)} cores survive after {rounds} rounds")
with open(outp, "w") as f:
    for c in sorted(alive, key=lambda n: len(K[n][0])):
        f.write(lines[c] if lines[c].endswith("\n") else lines[c] + "\n")
# family targets covered by fixed + survivors
import collections
ok = collections.Counter(); tot = collections.Counter()
for line in open(tfile):
    p = line.rstrip("\n").split("\t")
    case = p[0].split("#")[0]
    D = pre.normalize(CL.parse_spec(p[2]))
    if D is None:
        continue
    E = IN.inj_normalize(D)
    tot[case] += 1
    if E is None or any(C2.covers(K[k], E, {(pre.PA, pre.PB)}) for k in sorted(alive, key=lambda n: len(K[n][0]))):
        ok[case] += 1
full = sum(1 for c in tot if ok[c] == tot[c])
print(f"# family targets: {sum(ok.values())} of {sum(tot.values())} covered by the survivors; "
      f"{full} of {len(tot)} open cases fully covered ({time.time()-t0:.0f}s)")
