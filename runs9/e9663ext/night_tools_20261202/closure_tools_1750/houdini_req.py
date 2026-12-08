"""houdini_req.py: the requirement table of houdini.py for ONE SLICE of the cores, so that a large pool can be done in
parallel (agent-derived tool, 2026-12-02 ~18:00; same logic as houdini.py v2, fresh names via onestep.safe_ren).
For each core of the slice (index % NSLICES == SLICE in CORE_SPEC order) and each non-age position V: the pre-images
(classify2.preimages_pend, injectivity normalisation); a pre-image covered by a FIXED pattern (everything in KNOWN_SPECS
that is not a core of CORE_SPEC) needs nothing; otherwise the set of cores that cover it is recorded.
Writes JSON {core: {"pos", "age", "open_pos", "open_pre", "reqs": [[covering cores], ...], "roles": {V: role}}}.
open_pos/open_pre count positions / pre-images that NO pattern covers (round-2 measure against the whole pool).
  python3 houdini_req.py G28D KNOWN_SPECS CORE_SPEC SLICE NSLICES OUT_JSON
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import json
import re
import sys
import time

import pre
import classify2 as C2
import injnorm as IN
import onestep as O


def main():
    g28d, specs, corespec, sl, ns, outp = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), \
        sys.argv[6]
    F = pre.Fresh()
    K = C2.known(g28d, specs, F)
    names = []
    for line in open(corespec):
        if ":" in line:
            names.append(re.fullmatch(r"\s*(\w+)\s*(?:\[[^\]]*\])?\s*", line.split(":", 1)[0]).group(1))
    inset = set(names)
    cores = [n for n in names if n in K]
    fixed = sorted((n for n in K if n not in inset), key=lambda n: len(K[n][0]))
    corder = sorted(cores, key=lambda n: len(K[n][0]))
    t0 = time.time()
    out = {}
    for i, name in enumerate(cores):
        if i % ns != sl:
            continue
        atoms, _, und = K[name]
        rn = O.safe_ren({v for a in atoms for v in a} | {v for q in und for v in q})
        atoms = [tuple(rn.get(v, v) for v in a) for a in atoms]
        und = [tuple(rn.get(v, v) for v in q) for q in und]
        P = pre.normalize(atoms)
        if P is None:
            continue
        r = {"pos": 0, "age": 0, "open_pos": 0, "open_pre": 0, "reqs": [], "roles": {}}
        for V in sorted({v for a in P for v in a}):
            r["pos"] += 1
            if pre.age_pruned(P, {V}):
                r["age"] += 1
                continue
            nopen = 0
            for D, Dp in C2.preimages_pend(P, V, und, F):
                if Dp == {(pre.PA, pre.PB)}:
                    E = IN.inj_normalize(D)
                    if E is None:
                        continue
                    D = E
                if any(C2.covers(K[k], D, Dp) for k in fixed):
                    continue
                cov = sorted(k for k in corder if C2.covers(K[k], D, Dp))
                if not cov:
                    nopen += 1
                r["reqs"].append(cov)
            if nopen:
                r["open_pos"] += 1
                r["open_pre"] += nopen
                r["roles"][V] = "".join(sorted({"L" if a[0] == V else "" for a in P} |
                                               {"r" if a[1] == V else "" for a in P} |
                                               {"R" if a[2] == V else "" for a in P}))
        out[name] = r
    json.dump(out, open(outp, "w"))
    print(f"# slice {sl}/{ns}: {len(out)} cores, pool {len(K)} ({len(fixed)} fixed); "
          f"open positions {sum(r['open_pos'] for r in out.values())}, "
          f"open pre-images {sum(r['open_pre'] for r in out.values())} ({time.time()-t0:.0f}s)", flush=True)


if __name__ == "__main__":
    main()
