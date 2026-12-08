"""houdini_merge.py: merge the slices of houdini_req.py, run the Houdini fixpoint, and check the family targets
(agent-derived tool, 2026-12-02 ~18:00; same fixpoint and family check as houdini.py).
Prints the round-2 measure against the whole pool (open positions / pre-images per core, by role), the survivors,
and the family targets and open cases fully covered by fixed patterns + survivors.
  [HOUDINI_EXCLUDE=bad.txt] python3 houdini_merge.py G28D KNOWN_SPECS CORE_SPEC TARGETS OUT_ALIVE_SPEC REQ.json ...
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import json
import re
import sys
import time

import pre
import classify2 as C2
import closure2 as CL
import injnorm as IN


def main():
    g28d, specs, corespec, tfile, outp = sys.argv[1:6]
    t0 = time.time()
    need = {}
    for f in sys.argv[6:]:
        need.update(json.load(open(f)))
    lines = {}
    for line in open(corespec):
        if ":" in line:
            nm = re.fullmatch(r"\s*(\w+)\s*(?:\[[^\]]*\])?\s*", line.split(":", 1)[0]).group(1)
            lines[nm] = line
    missing = [n for n in lines if n not in need]
    cores = [n for n in lines if n in need]
    npos = sum(need[c]["pos"] for c in cores)
    nage = sum(need[c]["age"] for c in cores)
    nop = sum(need[c]["open_pos"] for c in cores)
    nopre = sum(need[c]["open_pre"] for c in cores)
    roles = collections.Counter(r for c in cores for r in need[c]["roles"].values())
    print(f"# {len(cores)} cores ({len(missing)} without requirements); positions {npos}, age {nage}, "
          f"OPEN positions {nop} ({nop/max(1,len(cores)):.2f} per core), open pre-images {nopre}")
    print("# open positions by role: " + ", ".join(f"{k}:{v}" for k, v in roles.most_common()))
    print("# cores with 0 open positions: " + str(sum(1 for c in cores if need[c]["open_pos"] == 0)))
    excl = set()
    import os
    if os.environ.get("HOUDINI_EXCLUDE"):                 # cores that failed validation: dead from the start
        excl = set(open(os.environ["HOUDINI_EXCLUDE"]).read().split())
        print(f"# excluded by validation: {len(excl & set(cores))}")
    alive = {c for c in cores if c not in excl and all(r for r in need[c]["reqs"])}
    rounds = 0
    while True:
        rounds += 1
        drop = {c for c in alive if any(not (set(r) & alive) for r in need[c]["reqs"])}
        if not drop:
            break
        alive -= drop
    print(f"# Houdini: {len(alive)} of {len(cores)} cores survive after {rounds} rounds", flush=True)
    with open(outp, "w") as f:
        for c in sorted(alive):
            f.write(lines[c] if lines[c].endswith("\n") else lines[c] + "\n")
    F = pre.Fresh()
    K = C2.known(g28d, specs, F)
    inset = set(lines)
    fixed = [n for n in K if n not in inset]
    use = sorted([n for n in K if n in alive] + fixed, key=lambda n: len(K[n][0]))
    ok = collections.Counter()
    tot = collections.Counter()
    for line in open(tfile):
        p = line.rstrip("\n").split("\t")
        case = p[0].split("#")[0]
        D = pre.normalize(CL.parse_spec(p[2]))
        if D is None:
            continue
        E = IN.inj_normalize(D)
        tot[case] += 1
        if E is None or any(C2.covers(K[k], E, {(pre.PA, pre.PB)}) for k in use):
            ok[case] += 1
    full = sum(1 for c in tot if ok[c] == tot[c])
    print(f"# family targets: {sum(ok.values())} of {sum(tot.values())} covered by fixed + survivors; "
          f"{full} of {len(tot)} open cases fully covered ({time.time()-t0:.0f}s)")


if __name__ == "__main__":
    main()
