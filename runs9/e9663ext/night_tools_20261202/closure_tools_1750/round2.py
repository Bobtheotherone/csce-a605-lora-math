"""round2.py: the next closure round for a set of cores, without proof files (agent-derived tool, 2026-12-02 ~16:50).
For each core c of CORE_SPEC and each variable V of c (V the newest element, born as $a*$b with ($a,$b) pending):
pre-images by the step model (classify2.preimages_pend; the core's own pending pairs tracked), injectivity
normalisation (injnorm; single-pair pre-images only), coverage by the known patterns (base, families, Lq, every core of
KNOWN_SPECS, which should include CORE_SPEC itself: simultaneous induction). Open pre-images are written as closure
targets.  python3 round2.py G28D KNOWN_SPECS CORE_SPEC OUT_TSV OUT_TARGETS [NAME_REGEX]"""
import re
import sys
import time

import pre
import classify2 as C2
import injnorm as IN
import onestep as O

g28d, specs, corespec, outp, tgtp = sys.argv[1:6]
rx = sys.argv[6] if len(sys.argv) > 6 else "."
F = pre.Fresh()
K = C2.known(g28d, specs, F)
order = sorted(K, key=lambda n: len(K[n][0]))
ext = lambda v: {"$a": "Aa", "$b": "Bb"}.get(v, v)
ren = {"Aa": "Aa0", "Bb": "Bb0"}
out = open(outp, "w")
tg = open(tgtp, "w")
out.write("core\tpos\tn_pre\tn_open\tnote\n")
t0 = time.time()
tot = {"cores": 0, "positions": 0, "age": 0, "excluded": 0, "open": 0, "pre": 0, "open_pre": 0, "vacuous_inj": 0}
for line in open(corespec):
    if ":" not in line:
        continue
    n, body = line.split(":", 1)
    m = re.fullmatch(r"\s*(\w+)\s*(?:\[([^\]]*)\])?\s*", n)
    name = m.group(1)
    if not re.search(rx, name):
        continue
    name, atoms, und = O.parse_line(line)              # v2 (~17:00): fresh names for Aa/Bb (no Aa0/Bb0 collision)
    P = pre.normalize(atoms)
    if P is None:
        continue
    tot["cores"] += 1
    for V in sorted({v for a in P for v in a}):
        tot["positions"] += 1
        if pre.age_pruned(P, {V}):
            tot["age"] += 1
            out.write(f"{name}\t{V}\t0\t0\tage\n")
            continue
        pres = C2.preimages_pend(P, V, und, F)
        nopen = 0
        for i, (D, Dp) in enumerate(pres):
            tot["pre"] += 1
            if Dp == {(pre.PA, pre.PB)}:
                E = IN.inj_normalize(D)
                if E is None:
                    tot["vacuous_inj"] += 1
                    continue
                D = E
            if any(C2.covers(K[k], D, Dp) for k in order):
                continue
            nopen += 1
            ex = sorted(q for q in Dp if q != (pre.PA, pre.PB))
            col = ("\t" + ",".join(f"{ext(x)}.{ext(y)}" for x, y in ex)) if ex else ""
            tg.write(f"k_st_{name}__g{V}#{i}\t{len(D)}\t{', '.join(f'{ext(x)}*{ext(y)}={ext(z)}' for x, y, z in D)}{col}\n")
        tot["open_pre"] += nopen
        tot["excluded" if nopen == 0 else "open"] += 1
        out.write(f"{name}\t{V}\t{len(pres)}\t{nopen}\t\n")
    out.flush()
    tg.flush()
print(f"{tot} ({time.time()-t0:.0f}s)")
